# p2mr-lean: the BIP-360 Merkle commitment in Lean 4

A Lean 4 model of the BIP-360 (P2MR) Merkle commitment check, with proofs, and
a generator of test vectors for btcd's implementation. Lean 4.32.2, no Mathlib.

    lake build                      # checks every proof
    lake exe genvectors check <construction.json>...
    lake exe genvectors gen 360 p2mr_lean_vectors.json

## What is proved

`P2MR/Model.lean`, over an abstract hash `H` of TapLeaf/TapBranch preimages:

- `binding`: if a leaf and a Merkle path verify against the root of a script
  tree `T`, then that leaf is a leaf of `T` and the path is its sibling path
  there (one of `proofs T`), or `H` has a collision.
- `committed_of_verifies`: the same, assuming `H` has no collision: a valid
  control block implies the leaf is committed in the output.
- `proofs_verify`: every leaf proof a wallet computes verifies against the
  root (given a strict total order on digests).

`P2MR/Bytes.lean`, on bytes, with `H` = SHA-256 of the BIP 340 tagged preimage:

- `digestLt_strictTotal`: byte-wise order of digests is strict and total.
- `preimageBytes_inj`, `sha256_collision_of`: the TapLeaf / TapBranch
  encodings (tag prefix, CompactSize, 32-byte children) are injective for
  scripts under 2^64 bytes, so a collision of the model's hash is a collision
  of SHA-256.
- `parseControlBlock_sound` / `_complete`: the parser accepts exactly the
  BIP-360 control blocks (1 + 32m bytes, m ≤ 128, low bit of c[0] set) and
  round-trips them.
- `verifyCommitment_binding`: the byte-level check (`verifyCommitment`, what
  the vectors use) implies the leaf is committed, or SHA-256 has a collision.

`#print axioms` on each shows only `propext`, `Classical.choice` and
`Quot.sound`. The one fact computed with SHA-256 (the two tag prefixes are 64
bytes and differ) is a hypothesis, `TagPrefixesOk`, discharged separately by
`tagPrefixes_ok` with `native_decide`.

## What is not proved

- The SHA-256 implementation (`P2MR/Sha256.lean`) is only tested (FIPS vectors,
  the official BIP-360 vectors); `toDigest` keeps the first 32 bytes of its
  output, which is all of it.
- The model is the BIP text, not btcd's Go code. The link is by testing:
  `genvectors check` reproduces every official construction vector, and btcd's
  `TestP2MRLeanVectors` checks its tree builder and commitment check against
  vectors this model generates.
- Only the commitment: not script execution, signatures or the rest of the
  witness rules.
