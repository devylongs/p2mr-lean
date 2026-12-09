/-
  A model of the BIP-360 (P2MR) Merkle commitment, over an abstract hash.

  A P2MR output commits to the BIP 341 script tree root `q`. A spend reveals a
  leaf (leaf version `v`, script `s`) and a control block whose Merkle path is
  a list of sibling digests, from the leaf upwards. The verifier computes

    k₀ = H(TapLeaf, v ‖ compact_size(|s|) ‖ s)
    kⱼ₊₁ = H(TapBranch, min(kⱼ, eⱼ) ‖ max(kⱼ, eⱼ))

  and accepts if the last `k` equals `q`.

  Here the two tagged hashes are one function `H` on a sum type of preimages,
  so that "two different preimages with the same digest" (a collision) covers
  collisions within a tag and across the two tags. `Bytes.lean` shows that
  the byte encodings of the preimages are injective, so a collision here is a
  collision of the tagged hash on byte strings.
-/

namespace P2MR

/-- The preimage of one of the two tagged hashes: a TapLeaf (leaf version and
script) or a TapBranch (two child digests, already in sorted order). -/
inductive Preimage (D : Type) where
  | leaf (v : UInt8) (s : List UInt8)
  | branch (a b : D)

/-- A collision of `H`: two different preimages with the same digest. -/
def Collision {D : Type} (H : Preimage D → D) : Prop :=
  ∃ p q : Preimage D, p ≠ q ∧ H p = H q

/-- A script tree: a leaf, or a branch with two subtrees. -/
inductive Tree where
  | leaf (v : UInt8) (s : List UInt8)
  | node (l r : Tree)

variable {D : Type} (lt : D → D → Bool) (H : Preimage D → D)

/-- The two children of a branch in hashing order: the smaller first, by the
byte-wise comparison `lt`. -/
def sortPair (a b : D) : D × D :=
  if lt b a then (b, a) else (a, b)

/-- The TapBranch hash of two child digests, in either order. -/
def branchHash (a b : D) : D :=
  H (.branch (sortPair lt a b).1 (sortPair lt a b).2)

/-- The Merkle root of a tree: the digest a P2MR output commits to. -/
def root : Tree → D
  | .leaf v s => H (.leaf v s)
  | .node l r => branchHash lt H (root l) (root r)

/-- The root a verifier computes from a revealed leaf and a Merkle path
(siblings from the leaf upwards). -/
def pathRoot (v : UInt8) (s : List UInt8) (path : List D) : D :=
  path.foldl (fun k e => branchHash lt H k e) (H (.leaf v s))

/-- The leaves of a tree with their Merkle paths, in depth-first, left to
right order: what a wallet computes for each spending path (btcd's
`NewP2MRScriptTree`). Each subtree's paths gain the other subtree's root as
their next sibling. -/
def proofs : Tree → List ((UInt8 × List UInt8) × List D)
  | .leaf v s => [((v, s), [])]
  | .node l r =>
      (proofs l).map (fun x => (x.1, x.2 ++ [root lt H r])) ++
      (proofs r).map (fun x => (x.1, x.2 ++ [root lt H l]))

/-! ## Facts about sorted pairs -/

/-- Sorting returns the same two elements. Needs nothing of `lt`. -/
theorem sortPair_cases (a b : D) :
    sortPair lt a b = (a, b) ∨ sortPair lt a b = (b, a) := by
  unfold sortPair
  split <;> simp

/-- Equal sorted pairs come from the same two elements, in some order. -/
theorem sortPair_inj {a b c d : D} (h : sortPair lt a b = sortPair lt c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases sortPair_cases lt a b with h1 | h1 <;>
  rcases sortPair_cases lt c d with h2 | h2 <;>
  rw [h1, h2] at h <;> simp only [Prod.mk.injEq] at h <;>
  rcases h with ⟨rfl, rfl⟩ <;> simp

/-- `lt` is a strict order that compares any two different digests. The
byte-wise comparison of 32-byte digests is one (see `Bytes.lean`). -/
structure StrictTotal : Prop where
  asymm : ∀ a b, lt a b = true → lt b a = false
  total : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true

/-- With a strict total order, the branch hash does not depend on the order
of its arguments. -/
theorem branchHash_comm (hlt : StrictTotal lt) (a b : D) :
    branchHash lt H a b = branchHash lt H b a := by
  unfold branchHash sortPair
  by_cases hab : a = b
  · subst hab; rfl
  · rcases hlt.total a b hab with h | h
    · simp [h, hlt.asymm a b h]
    · simp [h, hlt.asymm b a h]

/-! ## Paths -/

theorem pathRoot_append (v : UInt8) (s : List UInt8) (p : List D) (e : D) :
    pathRoot lt H v s (p ++ [e]) = branchHash lt H (pathRoot lt H v s p) e := by
  simp [pathRoot, List.foldl_append]

/-- The depth of a tree: the longest path from the root to a leaf. -/
def depth : Tree → Nat
  | .leaf _ _ => 0
  | .node l r => max (depth l) (depth r) + 1

/-- Every path that `proofs` returns has at most one sibling per level. -/
theorem proofs_length_depth :
    ∀ (T : Tree) (x : (UInt8 × List UInt8) × List D),
      x ∈ proofs lt H T → x.2.length ≤ depth T
  | .leaf _ _, x, hx => by simp [proofs] at hx; subst hx; simp [depth]
  | .node l r, x, hx => by
      simp only [proofs, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have := proofs_length_depth l y hy; simp [depth]; omega
      · have := proofs_length_depth r y hy; simp [depth]; omega

/-! ## Completeness: the wallet's proofs verify -/

/-- Every leaf proof a wallet computes from a tree verifies against the
tree's root. -/
theorem proofs_verify (hlt : StrictTotal lt) :
    ∀ (T : Tree) (x : (UInt8 × List UInt8) × List D),
      x ∈ proofs lt H T → pathRoot lt H x.1.1 x.1.2 x.2 = root lt H T
  | .leaf v s, x, hx => by
      simp [proofs] at hx; subst hx; simp [pathRoot, root]
  | .node l r, x, hx => by
      simp only [proofs, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · simp only [pathRoot_append, root]
        rw [proofs_verify hlt l y hy]
      · simp only [pathRoot_append, root]
        rw [proofs_verify hlt r y hy, branchHash_comm lt H hlt]

/-! ## Binding: a verifying control block reveals a committed leaf -/

/-- If a leaf and a Merkle path verify against the root of a tree `T`, then
the leaf is a leaf of `T` and the path is exactly its sibling path there
(one of the proofs a wallet computes), unless `H` has a collision.

No property of `lt` is needed. -/
theorem binding :
    ∀ (T : Tree) (v : UInt8) (s : List UInt8) (path : List D),
      pathRoot lt H v s path = root lt H T →
      ((v, s), path) ∈ proofs lt H T ∨ Collision H := by
  intro T
  induction T with
  | leaf v' s' =>
      intro v s path h
      rcases List.eq_nil_or_concat path with rfl | ⟨p, e, rfl⟩
      · -- No path: the leaf hash equals the leaf hash of `T`.
        simp only [pathRoot, List.foldl_nil, root] at h
        by_cases heq : v = v' ∧ s = s'
        · left; rcases heq with ⟨rfl, rfl⟩; simp [proofs]
        · right
          refine ⟨.leaf v s, .leaf v' s', ?_, h⟩
          intro hp; cases hp; exact heq ⟨rfl, rfl⟩
      · -- A path: a branch hash equals a leaf hash.
        right
        rw [List.concat_eq_append, pathRoot_append] at h
        unfold branchHash at h
        simp only [root] at h
        refine ⟨_, _, ?_, h⟩
        intro hp; cases hp
  | node l r ihl ihr =>
      intro v s path h
      rcases List.eq_nil_or_concat path with rfl | ⟨p, e, rfl⟩
      · -- No path: a leaf hash equals a branch hash.
        right
        simp only [pathRoot, List.foldl_nil, root, branchHash] at h
        refine ⟨_, _, ?_, h⟩
        intro hp; cases hp
      · rw [List.concat_eq_append]
        rw [List.concat_eq_append, pathRoot_append] at h
        simp only [root, branchHash] at h
        let k := pathRoot lt H v s p
        by_cases hpre :
            (Preimage.branch (sortPair lt k e).1 (sortPair lt k e).2 : Preimage D) =
            .branch (sortPair lt (root lt H l) (root lt H r)).1
                    (sortPair lt (root lt H l) (root lt H r)).2
        · -- Same preimage: the path's top sibling is one child, and the
          -- rest of the path verifies against the other.
          have hpair : sortPair lt k e = sortPair lt (root lt H l) (root lt H r) := by
            have := Preimage.branch.inj hpre
            exact Prod.ext this.1 this.2
          rcases sortPair_inj lt hpair with ⟨hk, he⟩ | ⟨hk, he⟩
          · rcases ihl v s p hk with hm | hc
            · left
              simp only [proofs, List.mem_append, List.mem_map]
              exact Or.inl ⟨_, hm, by simp [he]⟩
            · exact Or.inr hc
          · rcases ihr v s p hk with hm | hc
            · left
              simp only [proofs, List.mem_append, List.mem_map]
              exact Or.inr ⟨_, hm, by simp [he]⟩
            · exact Or.inr hc
        · exact Or.inr ⟨_, _, hpre, h⟩

/-- The statement the milestone asks for: without a collision of the tagged
hash, a control block that verifies against a P2MR output proves that the
revealed leaf is committed in the output, at the position its path gives. -/
theorem committed_of_verifies (hH : ¬ Collision H) (T : Tree) (v : UInt8)
    (s : List UInt8) (path : List D) (h : pathRoot lt H v s path = root lt H T) :
    ((v, s), path) ∈ proofs lt H T :=
  (binding lt H T v s path h).resolve_right hH

end P2MR
