/-
  Runs the executable model (P2MR.Bytes with the real SHA-256):

    lake exe genvectors check <construction.json>...   check official vectors
    lake exe genvectors gen <seed> <out.json>          write vectors for btcd

  The check computes each official vector's Merkle root and control blocks
  with `root` and `proofs`, the functions the theorems are about. The
  generator writes random trees with their roots and control blocks (from
  `proofs`), and commitment checks (from `verifyCommitment`) on valid and
  mutated control blocks.
-/
import P2MR
import Lean.Data.Json

open P2MR Lean

instance : Inhabited Tree := ⟨.leaf 0xc0 [0x51]⟩
instance : Inhabited Digest := ⟨toDigest []⟩

/-! ## Trees as JSON (the format of the official vectors) -/

partial def treeOfJson (j : Json) : Except String Tree := do
  match j with
  | .arr #[l, r] => return .node (← treeOfJson l) (← treeOfJson r)
  | .arr a => throw s!"branch with {a.size} children"
  | .obj _ =>
      let s ← j.getObjValAs? String "script"
      let v ← j.getObjValAs? Nat "leafVersion"
      match Sha256.ofHex s with
      | some b => return .leaf v.toUInt8 b
      | none => throw "bad hex"
  | _ => throw "bad tree node"

def treeToJson : Tree → Json
  | .leaf v s => Json.mkObj [("script", Sha256.toHex s), ("leafVersion", v.toNat)]
  | .node l r => Json.arr #[treeToJson l, treeToJson r]

def hexD (d : Digest) : String := Sha256.toHex d.val

def rootOf (T : Tree) : Digest := root digestLt realH T

def controlBlocks (T : Tree) : List String :=
  (proofs digestLt realH T).map fun x => Sha256.toHex (serializeControlBlock x.1.1 x.2)

/-! ## Checking the official vectors -/

def checkFile (path : String) : IO Nat := do
  let raw ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse raw)
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "test_vectors")
  let mut n := 0
  for v in vs do
    let id := (v.getObjValAs? String "id").toOption.getD "?"
    let tj := (v.getObjVal? "given").toOption.bind (·.getObjVal? "scriptTree" |>.toOption)
    match tj with
    | none | some .null => continue
    | some tj =>
      let T ← IO.ofExcept (treeOfJson tj)
      let wantRoot ← IO.ofExcept ((v.getObjVal? "intermediary").bind (·.getObjValAs? String "merkleRoot"))
      let wantCBs ← IO.ofExcept ((v.getObjVal? "expected").bind
        (·.getObjValAs? (List String) "scriptPathControlBlocks"))
      if hexD (rootOf T) != wantRoot then throw (IO.userError s!"{id}: root mismatch")
      if controlBlocks T != wantCBs then throw (IO.userError s!"{id}: control block mismatch")
      -- Every control block passes the byte-level check against the root.
      for x in proofs digestLt realH T do
        if !verifyCommitment (rootOf T) x.1.2 (serializeControlBlock x.1.1 x.2) then
          throw (IO.userError s!"{id}: control block does not verify")
      n := n + 1
  return n

/-! ## Generating vectors -/

/-- A small deterministic PRNG (xorshift64*). -/
structure Rng where
  s : UInt64

instance : Inhabited Rng := ⟨⟨1⟩⟩

def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s ^^^ (r.s >>> 12)
  let x := x ^^^ (x <<< 25)
  let x := x ^^^ (x >>> 27)
  (x * 0x2545F4914F6CDD1D, ⟨x⟩)

def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let (x, r) := r.next; ((x.toNat % n), r)

def Rng.bytes (r : Rng) (n : Nat) : List UInt8 × Rng := Id.run do
  let mut r := r
  let mut out := []
  for _ in [0:n] do
    let (x, r') := r.below 256; r := r'; out := x.toUInt8 :: out
  return (out, r)

/-- A random leaf: mostly 0xc0, sometimes another even version; scripts of
1 to 40 bytes, sometimes 253 to 300 (3-byte CompactSize). -/
def genLeaf (r : Rng) : Tree × Rng := Id.run do
  let (k, r) := r.below 8
  let (vv, r) := r.below 128
  let v : UInt8 := if k == 0 then (2 * vv).toUInt8 else 0xc0
  let (k2, r) := r.below 16
  let (len, r) := if k2 == 0 then
      let (x, r) := r.below 48; (253 + x, r)
    else
      let (x, r) := r.below 40; (1 + x, r)
  let (s, r) := r.bytes len
  return (.leaf v s, r)

/-- A random tree with `n ≥ 1` leaves and a random shape. -/
partial def genTree (r : Rng) (n : Nat) : Tree × Rng :=
  if n ≤ 1 then genLeaf r
  else
    let (k, r) := r.below (n - 1)
    let (l, r) := genTree r (k + 1)
    let (rt, r) := genTree r (n - k - 1)
    (.node l rt, r)

/-- A chain of the given depth: its deepest leaves are at that depth. -/
def chain : Nat → Tree
  | 0 => .leaf 0xc0 [0x51]
  | d + 1 => .node (.leaf 0xc0 [0x01, d.toUInt8, 0x75, 0x51]) (chain d)

def flipBit (l : List UInt8) (i : Nat) (bit : Nat) : List UInt8 :=
  l.modify i (fun b => b ^^^ (1 <<< bit.toUInt8))

/-- One commitment check: the witness program, the script, the control block,
and whether BIP-360's commitment check accepts it. -/
def checkCase (kind : String) (q : Digest) (s cb : List UInt8) : Json :=
  Json.mkObj [("kind", kind), ("merkleRoot", hexD q), ("script", Sha256.toHex s),
    ("controlBlock", Sha256.toHex cb), ("valid", verifyCommitment q s cb)]

/-- Valid and mutated control blocks for every leaf of a tree. -/
def casesFor (T : Tree) (r : Rng) : List Json × Rng := Id.run do
  let q := rootOf T
  let ps := proofs digestLt realH T
  let mut r := r
  let mut out := []
  for x in ps do
    let (v, s) := x.1
    let cb := serializeControlBlock v x.2
    out := checkCase "valid" q s cb :: out
    -- A flipped bit anywhere in the control block (byte 0's low bit is the
    -- parity bit; its other bits are the leaf version).
    let (i, r1) := r.below cb.length
    let (b, r2) := r1.below 8
    r := r2
    out := checkCase "flip_control_block_bit" q s (flipBit cb i b) :: out
    out := checkCase "parity_zero" q s (flipBit cb 0 0) :: out
    -- A flipped bit in the script.
    let (i, r1) := r.below s.length
    let (b, r2) := r1.below 8
    r := r2
    out := checkCase "flip_script_bit" q (flipBit s i b) cb :: out
    -- Lengths that are not 1 + 32m.
    out := checkCase "truncated" q s cb.dropLast :: out
    out := checkCase "extra_byte" q s (cb ++ [0]) :: out
    -- One more (zero) path element.
    out := checkCase "extra_node" q s (cb ++ List.replicate 32 0) :: out
    -- Path elements in the wrong order.
    if x.2.length ≥ 2 then
      let p := x.2
      let swapped := p.set 0 p[1]! |>.set 1 p[0]!
      out := checkCase "swapped_nodes" q s (serializeControlBlock v swapped) :: out
    -- Another leaf's script with this control block.
    for y in ps do
      if y.1.2 != s then
        out := checkCase "other_script" q y.1.2 cb :: out
        break
  return (out.reverse, r)

def gen (seed : Nat) (path : String) : IO Unit := do
  let mut r : Rng := ⟨seed.toUInt64 ||| 1⟩
  let mut trees := #[]
  let mut cases := #[]
  for i in [0:24] do
    let (n, r1) := r.below 12
    let (T, r2) := genTree r1 (n + 2)
    r := r2
    trees := trees.push (Json.mkObj [("id", s!"lean_tree_{i}"),
      ("scriptTree", treeToJson T), ("merkleRoot", hexD (rootOf T)),
      ("scriptPathControlBlocks", toJson (controlBlocks T))])
    if i < 8 then
      let (cs, r3) := casesFor T r
      r := r3
      cases := cases ++ cs.toArray
  -- The depth limit: the deepest leaf at depth 128 is accepted, at 129 its
  -- control block is too long.
  for d in [128, 129] do
    let T := chain d
    match (proofs digestLt realH T).getLast? with
    | some x =>
        cases := cases.push (checkCase s!"depth_{d}" (rootOf T) x.1.2
          (serializeControlBlock x.1.1 x.2))
    | none => pure ()
  -- A wrong witness program.
  let T := chain 3
  match (proofs digestLt realH T).head? with
  | some x =>
      let q := rootOf T
      cases := cases.push (checkCase "wrong_root" (toDigest (flipBit q.val 31 0)) x.1.2
        (serializeControlBlock x.1.1 x.2))
  | none => pure ()
  let out := Json.mkObj [("generator", "p2mr-lean GenVectors"), ("seed", seed),
    ("trees", Json.arr trees), ("commitmentChecks", Json.arr cases)]
  IO.FS.writeFile path (out.pretty ++ "\n")
  IO.println s!"wrote {trees.size} trees and {cases.size} commitment checks to {path}"

def main : List String → IO UInt32
  | "check" :: files => do
      for f in files do
        let n ← checkFile f
        IO.println s!"{f}: {n} trees match"
      return 0
  | ["gen", seed, path] => do
      gen seed.toNat! path
      return 0
  | _ => do
      IO.eprintln "usage: genvectors check <file>... | gen <seed> <out.json>"
      return 2
