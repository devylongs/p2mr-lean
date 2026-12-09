# p2mr-lean: the BIP-360 Merkle commitment in Lean 4

A Lean 4 model of the commitment check of BIP-360 (Pay-to-Merkle-Root, P2MR), version
0.12.1. It proves that a control block that verifies against a P2MR output implies the
revealed leaf script is committed in that output, unless SHA-256 has a collision. It also
generates the test vectors that btcd's P2MR implementation checks itself against.

- Lean 4 `v4.32.2` (pinned in `lean-toolchain`), no Mathlib, no other dependencies.
- About 900 lines.
- Every main theorem uses only Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), and `lake build` checks that (see `P2MR/Axioms.lean`).

## Build

Install [elan](https://github.com/leanprover/elan), Lean's toolchain manager, then:

    lake build

The first run downloads the pinned toolchain. After that a clean build takes about 10
seconds and checks every proof, the SHA-256 test vectors and the axiom audit. A failing
proof, a `sorry` or an unexpected axiom fails the build.

### Check the model against the official vectors

With a checkout of [bitcoin/bips](https://github.com/bitcoin/bips):

    lake exe genvectors check \
      <bips>/bip-0360/ref-impl/common/tests/data/p2mr_construction.json \
      <bips>/bip-0360/ref-impl/common/tests/data/p2mr_pqc_construction.json

For every vector with a script tree, this computes the Merkle root with `root` and the
control blocks with `proofs`, the functions the theorems are about, and compares them with
the expected values. It also checks that every control block passes `verifyCommitment`.
At bips 0eb2775: 7 and 6 trees match (the other 3 vectors are error cases without a tree).

### Regenerate btcd's vectors

    lake exe genvectors gen 360 p2mr_lean_vectors.json
    sha256sum p2mr_lean_vectors.json
    # b6de2b93fa77895402d6252ac03ea9788d4ff136bfd8b446b430df678201d9a4

The output is deterministic (seed 360, a fixed xorshift generator):
- 24 random trees, each with its root and control blocks;
- 621 commitment checks: valid control blocks plus mutations (a flipped bit in the control
  block or in the script, parity bit 0, truncated, an extra byte, an extra or swapped path
  node, another leaf's script, depth 128 and 129, a wrong root).

btcd freezes this file as `txscript/data/p2mr/p2mr_lean_vectors.json`. Its
`TestP2MRLeanVectors` checks two things against it:
- `NewP2MRScriptTree` gives the same roots and control blocks;
- `ParseP2MRControlBlock` with `VerifyP2MRLeafCommitment` accepts exactly the cases the
  model accepts.

## What is proved

### `P2MR/Model.lean`: the commitment, over any hash function

The hash is an arbitrary function `H : Preimage D → D`. A `Preimage` is a leaf (version,
script) or a branch (two digests), so a TapLeaf input can never equal a TapBranch input
by construction. `lt` is the order used to sort branch children.

| Theorem | Statement |
|---|---|
| `binding` | For every tree `T`, leaf version `v`, script `s` and path: if folding the path from `H(leaf v s)` gives `root T`, then `((v, s), path)` is one of the leaf proofs of `T`, or `H` has a collision. No assumption on `lt`. |
| `committed_of_verifies` | The same, given that `H` has no collision: **a valid control block implies the leaf is committed in the output, at the position the path describes.** |
| `proofs_verify` | Every leaf proof of a tree verifies against its root (completeness), given that `lt` is a strict total order. |

`proofs T` lists each leaf with its sibling path, as a wallet computes it. `pathRoot` is the
verifier's fold, with each step hashing the sorted pair as in BIP 341.

### `P2MR/Bytes.lean`: the same check on bytes, with SHA-256

| Theorem | Statement |
|---|---|
| `digestLt_strictTotal` | Byte-wise lexicographic order of 32-byte digests is a strict total order, so `proofs_verify` applies. |
| `readCompactSize_compactSize` | CompactSize encoding round-trips for lengths below 2^64. |
| `preimageBytes_inj` | The bytes SHA-256 hashes, `SHA256(tag) ‖ SHA256(tag) ‖ v ‖ compact_size(len s) ‖ s` for a leaf and `... ‖ a ‖ b` for a branch, are injective on preimages whose scripts are shorter than 2^64 bytes. |
| `sha256_collision_of` | So a collision of the model's hash `realH` gives two different byte strings with the same SHA-256 digest. |
| `parseControlBlock_sound` / `_complete` | The parser accepts exactly the BIP-360 control blocks (`1 + 32m` bytes, `m ≤ 128`, low bit of the first byte set), and parsing and serializing are inverse. |
| `verifyCommitment_binding` | If the byte-level check `verifyCommitment q s c` passes for the root `q` of tree `T`, then `c` parses, and the leaf is committed in `T` at that position or `realH` has a collision. |

Together: a control block that passes the BIP-360 commitment check for a P2MR output
reveals a leaf of the committed tree, or exhibits a SHA-256 collision.

## What is assumed or only tested

- **The Lean kernel and the three standard axioms.**
- **SHA-256 collision resistance.** This is the cryptographic assumption. The theorems are a
  reduction: a forged control block yields a SHA-256 collision.
- **The SHA-256 implementation** (`P2MR/Sha256.lean`) is tested, not proved correct. It is
  checked against FIPS 180-4 examples (empty, `abc`, the 448-bit message) and 1000 × `a`,
  and the model reproduces the official BIP-360 vectors. `toDigest` keeps the first 32
  bytes of the output, which is all of it.
- **One evaluated fact**: the two tag prefixes are 64 bytes each and differ. It is an explicit
  hypothesis, `TagPrefixesOk`, of the theorems that need it, and is discharged once by
  `tagPrefixes_ok` with `native_decide`, which trusts the Lean compiler. The axiom audit shows
  it is the only such step.
- **Scripts shorter than 2^64 bytes** (every script in a transaction is far shorter).
- **The model is of the BIP text, not of any implementation.** The link to btcd's Go code is
  by testing (the vectors above), not by proof.

## What is not covered

Only the commitment check (Script Validation steps: parse the control block, compute the
leaf hash, fold the path, compare with the witness program). The proof does **not** cover:
- the rest of witness handling: annex, element count, the false witness program check;
- the depth-0 rule (success without execution);
- script execution, signatures, sighashes or the sigop budget.

## Layout

| File | Contents |
|---|---|
| `P2MR/Model.lean` | Trees, `root`, `proofs`, `pathRoot`; `binding`, `proofs_verify` |
| `P2MR/Sha256.lean` | Executable SHA-256, tagged hash, hex helpers; FIPS test vectors (`#guard`) |
| `P2MR/Bytes.lean` | Digests and their order, CompactSize, preimage encoding, control block parser, `verifyCommitment` |
| `P2MR/Axioms.lean` | Axiom audit (`#guard_msgs` over `#print axioms`) |
| `GenVectors.lean` | `genvectors check` and `genvectors gen` |

## License

ISC, the same license as btcd. See [LICENSE](LICENSE).
