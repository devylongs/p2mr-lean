/-
  The byte level of the P2MR commitment: 32-byte digests and their order,
  the CompactSize and tagged-hash encodings of the two preimages, and the
  BIP-360 control block.

  * `digestLt` (byte-wise order) is a strict total order, so the model's
    `branchHash` is symmetric.
  * The encodings of the preimages are injective (for scripts shorter than
    2^64 bytes), so a collision of the model's `H` is a collision of SHA-256.
  * `parseControlBlock` accepts exactly the control blocks of BIP-360
    (1 + 32m bytes, m ≤ 128, low bit of c[0] set) and serializes back to its
    input.
-/
import P2MR.Model
import P2MR.Sha256

namespace P2MR

/-- A 32-byte digest. -/
abbrev Digest := { l : List UInt8 // l.length = 32 }

/-- The first 32 bytes of a byte list, padded with zeros: the identity on
SHA-256 outputs, which are 32 bytes. -/
def toDigest (l : List UInt8) : Digest :=
  ⟨(l ++ List.replicate 32 0).take 32, by simp⟩

/-! ## Byte-wise order -/

/-- Lexicographic comparison of byte strings, as BIP 341 sorts branch
children. -/
def ltBytes : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else ltBytes as bs

def digestLt (a b : Digest) : Bool := ltBytes a.val b.val

theorem ltBytes_asymm : ∀ a b : List UInt8, ltBytes a b = true → ltBytes b a = false
  | [], [], h => by simp [ltBytes] at h
  | [], _ :: _, _ => by simp [ltBytes]
  | _ :: _, [], h => by simp [ltBytes] at h
  | x :: xs, y :: ys, h => by
      simp only [ltBytes] at h ⊢
      by_cases h1 : x < y
      · have : ¬ y < x := by
          intro h'
          have := UInt8.lt_iff_toNat_lt.mp h1
          have := UInt8.lt_iff_toNat_lt.mp h'
          omega
        simp [h1, this]
      · by_cases h2 : y < x
        · simp [h1, h2] at h
        · simp [h1, h2] at h ⊢; exact ltBytes_asymm xs ys h

theorem ltBytes_total : ∀ a b : List UInt8, a ≠ b → ltBytes a b = true ∨ ltBytes b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => by simp [ltBytes]
  | _ :: _, [], _ => by simp [ltBytes]
  | x :: xs, y :: ys, h => by
      simp only [ltBytes]
      by_cases h1 : x < y
      · simp [h1]
      · by_cases h2 : y < x
        · simp [h2]
        · have hxy : x = y := by
            have a := mt UInt8.lt_iff_toNat_lt.mpr h1
            have b := mt UInt8.lt_iff_toNat_lt.mpr h2
            exact UInt8.toNat_inj.mp (by omega)
          subst hxy
          have hne : xs ≠ ys := fun h' => h (by rw [h'])
          simpa [h1] using ltBytes_total xs ys hne

theorem digestLt_strictTotal : StrictTotal digestLt where
  asymm a b h := ltBytes_asymm a.val b.val h
  total a b h := ltBytes_total a.val b.val (fun h' => h (Subtype.ext h'))

/-! ## CompactSize -/

/-- `n` as `k` little-endian bytes. -/
def leBytes (n : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => (n % 256).toUInt8 :: leBytes (n / 256) k

/-- Read `k` little-endian bytes. -/
def readLE : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, s => some (0, s)
  | _ + 1, [] => none
  | k + 1, b :: s => (readLE k s).map fun (m, r) => (b.toNat + 256 * m, r)

theorem readLE_leBytes : ∀ (k n : Nat) (s : List UInt8),
    readLE k (leBytes n k ++ s) = some (n % 256 ^ k, s)
  | 0, n, s => by simp [readLE, leBytes, Nat.mod_one]
  | k + 1, n, s => by
      simp only [leBytes, List.cons_append, readLE, readLE_leBytes k (n / 256) s,
        Option.map_some]
      have h1 : ((n % 256).toUInt8).toNat = n % 256 := by
        simp [Nat.toUInt8]
      rw [h1, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]

/-- Bitcoin's CompactSize encoding of a length (BIP 341's compact_size). -/
def compactSize (n : Nat) : List UInt8 :=
  if n < 253 then [n.toUInt8]
  else if n < 2 ^ 16 then 0xfd :: leBytes n 2
  else if n < 2 ^ 32 then 0xfe :: leBytes n 4
  else 0xff :: leBytes n 8

/-- Read a CompactSize. -/
def readCompactSize : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: s =>
      if b.toNat < 253 then some (b.toNat, s)
      else if b = 0xfd then readLE 2 s
      else if b = 0xfe then readLE 4 s
      else readLE 8 s

theorem readCompactSize_compactSize (n : Nat) (hn : n < 2 ^ 64) (s : List UInt8) :
    readCompactSize (compactSize n ++ s) = some (n, s) := by
  unfold compactSize
  by_cases h1 : n < 253
  · have : (n.toUInt8).toNat = n := by simp [Nat.toUInt8]; omega
    simp [h1, readCompactSize, this]
  · by_cases h2 : n < 2 ^ 16
    · simp [h1, h2, readCompactSize, readLE_leBytes]
    · by_cases h3 : n < 2 ^ 32
      · simp [h1, h2, h3, readCompactSize, readLE_leBytes]
      · simp [h1, h2, h3, readCompactSize, readLE_leBytes]; omega

/-! ## Tagged-hash preimages -/

/-- The message of a TapLeaf hash: v ‖ compact_size(|s|) ‖ s. -/
def leafMsg (v : UInt8) (s : List UInt8) : List UInt8 :=
  v :: (compactSize s.length ++ s)

theorem leafMsg_inj {v v' : UInt8} {s s' : List UInt8} (hs : s.length < 2 ^ 64)
    (hs' : s'.length < 2 ^ 64) (h : leafMsg v s = leafMsg v' s') : v = v' ∧ s = s' := by
  simp only [leafMsg, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have := congrArg readCompactSize h
  rw [readCompactSize_compactSize _ hs, readCompactSize_compactSize _ hs'] at this
  simp at this
  exact ⟨rfl, this.2⟩

/-- The prefix of a BIP 340 tagged hash: SHA256(tag) ‖ SHA256(tag). -/
def tagPrefix (tag : String) : List UInt8 :=
  let t := Sha256.sha256 tag.toUTF8.toList
  t ++ t

/-- The bytes SHA-256 hashes for a preimage: the tag prefix, then the leaf
message or the two 32-byte children. -/
def preimageBytes : Preimage Digest → List UInt8
  | .leaf v s => tagPrefix "TapLeaf" ++ leafMsg v s
  | .branch a b => tagPrefix "TapBranch" ++ (a.val ++ b.val)

/-- What the encoding needs of the two tag prefixes: both are 64 bytes and
they differ. `tagPrefixes_ok` checks it by evaluating SHA-256. -/
def TagPrefixesOk : Prop :=
  (tagPrefix "TapLeaf").length = 64 ∧ (tagPrefix "TapBranch").length = 64 ∧
    tagPrefix "TapLeaf" ≠ tagPrefix "TapBranch"

/-- Checked by running the SHA-256 implementation (`native_decide` trusts the
compiled code; it is the only such step, and only this lemma uses it). -/
theorem tagPrefixes_ok : TagPrefixesOk := by
  unfold TagPrefixesOk; native_decide

/-- A preimage whose script, if any, has a CompactSize: shorter than 2^64
bytes. Every script in a transaction is. -/
def Bounded : Preimage Digest → Prop
  | .leaf _ s => s.length < 2 ^ 64
  | .branch _ _ => True

/-- The encoding of bounded preimages is injective. -/
theorem preimageBytes_inj (ht : TagPrefixesOk) {p q : Preimage Digest}
    (hp : Bounded p) (hq : Bounded q)
    (h : preimageBytes p = preimageBytes q) : p = q := by
  cases p with
  | leaf v s =>
    cases q with
    | leaf v' s' =>
      simp only [preimageBytes] at h
      obtain ⟨rfl, rfl⟩ := leafMsg_inj hp hq (List.append_cancel_left h)
      rfl
    | branch a b =>
      simp only [preimageBytes] at h
      have := (List.append_inj h (by rw [ht.1, ht.2.1])).1
      exact absurd this ht.2.2
  | branch a b =>
    cases q with
    | leaf v' s' =>
      simp only [preimageBytes] at h
      have := (List.append_inj h (by rw [ht.1, ht.2.1])).1
      exact absurd this.symm ht.2.2
    | branch a' b' =>
      simp only [preimageBytes] at h
      have h2 := List.append_cancel_left h
      have := List.append_inj h2 (by rw [a.property, a'.property])
      rw [Subtype.ext this.1, Subtype.ext this.2]

/-- The real hash of the model: SHA-256 of the tagged preimage. -/
def realH (p : Preimage Digest) : Digest := toDigest (Sha256.sha256 (preimageBytes p))

/-- A collision of `realH` on bounded preimages is a collision of SHA-256 (as
cut to 32 bytes by `toDigest`, which does nothing to its 32-byte outputs). -/
theorem sha256_collision_of (ht : TagPrefixesOk) {p q : Preimage Digest}
    (hp : Bounded p) (hq : Bounded q)
    (hne : p ≠ q) (h : realH p = realH q) :
    ∃ x y : List UInt8, x ≠ y ∧
      toDigest (Sha256.sha256 x) = toDigest (Sha256.sha256 y) :=
  ⟨preimageBytes p, preimageBytes q, fun h' => hne (preimageBytes_inj ht hp hq h'), h⟩

/-! ## Control blocks -/

/-- A statement about every byte, from the 256 values. -/
theorem uint8_forall {P : UInt8 → Prop} (h : ∀ n, n < 256 → P (UInt8.ofNat n)) :
    ∀ v, P v := fun v => by
  have := h v.toNat (UInt8.toNat_lt v)
  simpa using this

-- Bit facts about the control byte, checked by the kernel on all 256 bytes.
section
set_option maxRecDepth 100000

theorem or_one_low (v : UInt8) : (v ||| 1) &&& 1 = 1 :=
  uint8_forall (P := fun v => (v ||| 1) &&& 1 = 1) (by decide) v
theorem or_one_version (v : UInt8) (hv : v &&& 1 = 0) : (v ||| 1) &&& 0xfe = v :=
  uint8_forall (P := fun v => v &&& 1 = 0 → (v ||| 1) &&& 0xfe = v) (by decide) v hv
theorem mask_low (c : UInt8) : (c &&& 0xfe) &&& 1 = 0 :=
  uint8_forall (P := fun c => (c &&& 0xfe) &&& 1 = 0) (by decide) c
theorem mask_or_one (c : UInt8) (h : c &&& 1 = 1) : (c &&& 0xfe) ||| 1 = c :=
  uint8_forall (P := fun c => c &&& 1 = 1 → (c &&& 0xfe) ||| 1 = c) (by decide) c h

end

/-- Split bytes into 32-byte digests (the length is a multiple of 32). -/
def chunks : Nat → List UInt8 → List Digest
  | 0, _ => []
  | m + 1, l => toDigest (l.take 32) :: chunks m (l.drop 32)

/-- Parse a BIP-360 control block: 1 + 32m bytes with m ≤ 128, and the low
bit of the first byte set. Returns the leaf version (c[0] & 0xfe) and the
Merkle path. -/
def parseControlBlock : List UInt8 → Option (UInt8 × List Digest)
  | [] => none
  | c0 :: rest =>
      if rest.length % 32 = 0 ∧ rest.length / 32 ≤ 128 ∧ c0 &&& 1 = 1 then
        some (c0 &&& 0xfe, chunks (rest.length / 32) rest)
      else none

/-- Serialize a control block: the leaf version with the low bit set, then the
Merkle path. -/
def serializeControlBlock (v : UInt8) (path : List Digest) : List UInt8 :=
  (v ||| 1) :: (path.map (·.val)).flatten

theorem chunks_flatten : ∀ (m : Nat) (l : List UInt8), l.length = 32 * m →
    ((chunks m l).map (·.val)).flatten = l
  | 0, l, h => by simp at h; simp [chunks, h]
  | m + 1, l, h => by
      have ht : (l.take 32).length = 32 := by simp; omega
      have hd : (toDigest (l.take 32)).val = l.take 32 := by
        simp only [toDigest]
        rw [List.take_append_of_le_length (by omega)]
        simp [List.take_take]
      simp only [chunks, List.map_cons, List.flatten_cons, hd]
      rw [chunks_flatten m (l.drop 32) (by simp; omega), List.take_append_drop]

theorem chunks_length : ∀ (m : Nat) (l : List UInt8), (chunks m l).length = m
  | 0, _ => rfl
  | m + 1, l => by simp [chunks, chunks_length m]

/-- What the parser accepts is a BIP-360 control block: its path has at most
128 elements, and serializing the result gives back the input. -/
theorem parseControlBlock_sound {c : List UInt8} {v : UInt8} {path : List Digest}
    (h : parseControlBlock c = some (v, path)) :
    path.length ≤ 128 ∧ v &&& 1 = 0 ∧ serializeControlBlock v path = c ∧
      c.length = 1 + 32 * path.length := by
  match c, h with
  | c0 :: rest, h =>
    simp only [parseControlBlock] at h
    split at h
    · rename_i hc
      obtain ⟨hmod, hm, hbit⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlen : rest.length = 32 * (rest.length / 32) := by omega
      refine ⟨by rw [chunks_length]; exact hm, mask_low c0, ?_, ?_⟩
      · simp only [serializeControlBlock]
        rw [chunks_flatten _ _ hlen]
        congr 1
        exact mask_or_one c0 hbit
      · rw [chunks_length]; simp; omega
    · cases h

/-- The parser accepts every well-formed control block. -/
theorem flatten_digests_length : ∀ path : List Digest,
    ((path.map (·.val)).flatten).length = 32 * path.length
  | [] => rfl
  | d :: ds => by
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        d.property, flatten_digests_length ds]
      omega

theorem chunks_flatten_digests : ∀ path : List Digest,
    chunks path.length ((path.map (·.val)).flatten) = path
  | [] => rfl
  | d :: ds => by
      have hd := d.property
      simp only [List.map_cons, List.flatten_cons, List.length_cons, chunks]
      congr 1
      · have h1 : (d.val ++ (ds.map (·.val)).flatten).take 32 = d.val := by
          rw [List.take_append_of_le_length (by omega)]
          exact List.take_of_length_le (by omega)
        rw [h1]
        apply Subtype.ext
        simp only [toDigest]
        rw [List.take_append_of_le_length (by omega)]
        exact List.take_of_length_le (by omega)
      · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
          List.nil_append]
        exact chunks_flatten_digests ds

/-- The parser accepts every well-formed control block. -/
theorem parseControlBlock_complete (v : UInt8) (path : List Digest)
    (hv : v &&& 1 = 0) (hp : path.length ≤ 128) :
    parseControlBlock (serializeControlBlock v path) = some (v, path) := by
  have hlen := flatten_digests_length path
  have hbit := or_one_low v
  have hver := or_one_version v hv
  have hdiv : 32 * path.length / 32 = path.length := by omega
  simp only [serializeControlBlock, parseControlBlock]
  rw [hlen, hdiv, if_pos ⟨by omega, hp, hbit⟩, hver, chunks_flatten_digests]

/-! ## The spend check, on bytes -/

/-- BIP-360's commitment check for a revealed script and control block
against the witness program `q`: the control block parses and the Merkle root
it gives equals `q`. -/
def verifyCommitment (q : Digest) (script : List UInt8) (cb : List UInt8) : Bool :=
  match parseControlBlock cb with
  | none => false
  | some (v, path) => decide (pathRoot digestLt realH v script path = q)

/-- If the check passes for the output of tree `T`, the revealed leaf is a
leaf of `T` at the position the control block gives, or `realH` has a
collision. -/
theorem verifyCommitment_binding (T : Tree) (script cb : List UInt8)
    (h : verifyCommitment (root digestLt realH T) script cb = true) :
    ∃ v path, parseControlBlock cb = some (v, path) ∧
      (((v, script), path) ∈ proofs digestLt realH T ∨ Collision realH) := by
  unfold verifyCommitment at h
  split at h
  · cases h
  · rename_i v path hparse
    exact ⟨v, path, hparse, binding digestLt realH T v script path (of_decide_eq_true h)⟩

end P2MR
