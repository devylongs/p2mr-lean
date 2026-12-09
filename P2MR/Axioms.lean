/-
  Axiom audit, checked on every `lake build`: each main theorem depends only
  on Lean's three standard axioms. A `sorry`, a new axiom, or a use of
  `native_decide` in one of these proofs changes the output and fails the
  build. (`native_decide` appears only in `tagPrefixes_ok`, audited last.)
-/
import P2MR.Model
import P2MR.Bytes

/-- info: 'P2MR.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P2MR.binding

/-- info: 'P2MR.committed_of_verifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P2MR.committed_of_verifies

/-- info: 'P2MR.proofs_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P2MR.proofs_verify

/-- info: 'P2MR.digestLt_strictTotal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms P2MR.digestLt_strictTotal

/-- info: 'P2MR.preimageBytes_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P2MR.preimageBytes_inj

/-- info: 'P2MR.sha256_collision_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P2MR.sha256_collision_of

/-- info: 'P2MR.parseControlBlock_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms P2MR.parseControlBlock_sound

/-- info: 'P2MR.parseControlBlock_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms P2MR.parseControlBlock_complete

/-- info: 'P2MR.verifyCommitment_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P2MR.verifyCommitment_binding

-- The one evaluated fact: it trusts the compiler through `native_decide`.
#print axioms P2MR.tagPrefixes_ok
