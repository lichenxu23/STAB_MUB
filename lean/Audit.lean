import StabilizerFlatness
import Lean.Util.CollectAxioms

set_option pp.funBinderTypes true
set_option pp.piBinderTypes true

#check @StabilizerFlatness.Qutrit.qutrit_classification
#print axioms StabilizerFlatness.Qutrit.qutrit_classification
#check @StabilizerFlatness.Qutrit.single_qutrit
#print axioms StabilizerFlatness.Qutrit.single_qutrit
#check @StabilizerFlatness.Qutrit.standard_single_qutrit
#print axioms StabilizerFlatness.Qutrit.standard_single_qutrit
#check @StabilizerFlatness.Qutrit.flat_equiv
#print axioms StabilizerFlatness.Qutrit.flat_equiv
#print axioms StabilizerFlatness.Qutrit.stabilizer_iff_basis
#print axioms StabilizerFlatness.Qutrit.match_basis
#print axioms StabilizerFlatness.Qutrit.qutrit_phase
#print axioms StabilizerFlatness.Qutrit.two_zeros
#print axioms StabilizerFlatness.Qutrit.orbit_born
#print axioms StabilizerFlatness.Qutrit.two_each_iff
#print axioms StabilizerFlatness.Qutrit.flat_magic_iff
#print axioms StabilizerFlatness.Qutrit.support_test

#check @StabilizerFlatness.Mixed.mixed_rigidity
#print axioms StabilizerFlatness.Mixed.mixed_rigidity
#check @StabilizerFlatness.Mixed.mixed_flatness
#print axioms StabilizerFlatness.Mixed.mixed_flatness
#check @StabilizerFlatness.Mixed.flatness_complete_iff
#print axioms StabilizerFlatness.Mixed.flatness_complete_iff
#check @StabilizerFlatness.Mixed.mixed_strange
#print axioms StabilizerFlatness.Mixed.mixed_strange
#print StabilizerFlatness.Mixed.Allowed
#print StabilizerFlatness.Mixed.System.MatrixJoint
#print axioms StabilizerFlatness.Mixed.joint_product
#print axioms StabilizerFlatness.Mixed.flat_split
#print axioms StabilizerFlatness.Mixed.partial_transpose_minors
#print axioms StabilizerFlatness.Mixed.Allowed.certified
#print axioms StabilizerFlatness.Mixed.System.Physical.joint_iff
#print axioms StabilizerFlatness.Prime.stabilizerState_iff_joint_all
#check @StabilizerFlatness.Ternary.ternary_rigidity
#print axioms StabilizerFlatness.Ternary.ternary_rigidity
#check @StabilizerFlatness.Ternary.standard_ternary_rigidity
#print axioms StabilizerFlatness.Ternary.standard_ternary_rigidity
#print axioms StabilizerFlatness.Ternary.field_complete
#print axioms StabilizerFlatness.Ternary.relative_six
#check @StabilizerFlatness.Ternary.measured_threshold
#print axioms StabilizerFlatness.Ternary.measured_threshold
#print axioms StabilizerFlatness.Ternary.measured_dvd
#print axioms StabilizerFlatness.Ternary.measured_difference
#print axioms StabilizerFlatness.Ternary.full_quadratic
#print axioms StabilizerFlatness.Ternary.decode_back
#check @StabilizerFlatness.Ternary.strange_qutrit
#print axioms StabilizerFlatness.Ternary.strange_qutrit
#print axioms StabilizerFlatness.Ternary.strangeBlock_finite_count
#print axioms StabilizerFlatness.Ternary.strangeBlock_magic

#check @StabilizerFlatness.Binary.proposition_S2_12
#print axioms StabilizerFlatness.Binary.proposition_S2_12
#check @StabilizerFlatness.Binary.proposition_S2_12_of_spread
#print axioms StabilizerFlatness.Binary.proposition_S2_12_of_spread
#print axioms StabilizerFlatness.Binary.binary_complete_iff_spread
#print axioms StabilizerFlatness.Binary.binary_flat_of_stabilizer
#print axioms StabilizerFlatness.Binary.exists_vertical_frame
#print axioms StabilizerFlatness.Binary.vertical_born
#print axioms StabilizerFlatness.Binary.decoded_born
#print axioms StabilizerFlatness.Binary.shear_matrix
#print axioms StabilizerFlatness.Binary.decG_shear
#check @StabilizerFlatness.Binary.lemma_S2_2
#print axioms StabilizerFlatness.Binary.lemma_S2_2
#print axioms StabilizerFlatness.Binary.Decodes.on_basis
#print axioms StabilizerFlatness.Binary.GateLattice.gate_word_lattice
#print axioms StabilizerFlatness.Binary.GateLattice.run_inner
#print axioms StabilizerFlatness.Binary.complex_pairing_criterion
#print axioms StabilizerFlatness.Binary.decG_inner
#print axioms StabilizerFlatness.Binary.lemma_S2_8_full
#check @StabilizerFlatness.Binary.lemma_S2_9
#print axioms StabilizerFlatness.Binary.lemma_S2_9
#print axioms StabilizerFlatness.Binary.real_lattice
#check @StabilizerFlatness.Binary.lemma_S2_10
#print axioms StabilizerFlatness.Binary.lemma_S2_10
#print axioms StabilizerFlatness.Binary.translation_trichotomy
#check @StabilizerFlatness.Binary.lemma_S2_11
#print axioms StabilizerFlatness.Binary.lemma_S2_11
#print axioms StabilizerFlatness.Binary.support_compare
#print axioms StabilizerFlatness.Binary.collision_sum
#print axioms StabilizerFlatness.Binary.support_eq
#print axioms StabilizerFlatness.Binary.canonical_constant
#print axioms StabilizerFlatness.Binary.decoded_rigidity

#check @StabilizerFlatness.flatness_iff_stabilizer
#print axioms StabilizerFlatness.flatness_iff_stabilizer
#print axioms StabilizerFlatness.flatness_iff_stabilizer_of_spread

#check @StabilizerFlatness.Binary.lemma_S2_7
#print axioms StabilizerFlatness.Binary.lemma_S2_7
#check @StabilizerFlatness.Binary.DecodedSpread.selected_reduction
#print axioms StabilizerFlatness.Binary.DecodedSpread.selected_reduction
#print axioms StabilizerFlatness.Binary.DecodedSpread.selected_involution
#print axioms StabilizerFlatness.Binary.DecodedSpread.selected_independent
#check @StabilizerFlatness.Binary.DecodedSpread.selected_span_mod_eta
#print axioms StabilizerFlatness.Binary.DecodedSpread.selected_span_mod_eta
#check @StabilizerFlatness.Binary.lift_all_powers
#print axioms StabilizerFlatness.Binary.lift_all_powers
#print axioms StabilizerFlatness.Binary.lift_from_one_basis
#check @StabilizerFlatness.Binary.DecodedSpread.sparse_generation
#print axioms StabilizerFlatness.Binary.DecodedSpread.sparse_generation

#check @StabilizerFlatness.proposition_S2_13
#print axioms StabilizerFlatness.proposition_S2_13
#check @StabilizerFlatness.proposition_S2_13_of_spread
#print axioms StabilizerFlatness.proposition_S2_13_of_spread
#print axioms StabilizerFlatness.rational_iff_lagrangian
#print axioms StabilizerFlatness.StabilizerBases.complete_iff_spread
#print axioms StabilizerFlatness.StabilizerBases.toCover_preserves_data
#print axioms StabilizerFlatness.stabilizerState_iff_joint

#check @StabilizerFlatness.TernaryGraphNine.nine_support_affine
#print axioms StabilizerFlatness.TernaryGraphNine.nine_support_affine
#print axioms StabilizerFlatness.TernaryGraphNine.normalized_slice

open Lean in
-- Check every declaration in the project modules, including private helpers.
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut modules : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`StabilizerFlatness).isPrefixOf m then
      modules := modules + 1
      roots := roots ++ data.constNames
  unless roots.contains ``StabilizerFlatness.proposition_S2_13 do
    throwError "Main theorem missing from the declaration set"
  unless roots.contains ``StabilizerFlatness.flatness_iff_stabilizer do
    throwError "Flatness theorem missing from the declaration set"
  unless roots.contains ``StabilizerFlatness.Binary.lemma_S2_7 do
    throwError "Lemma S2.7 missing from the declaration set"
  unless roots.contains ``StabilizerFlatness.Binary.lemma_S2_2 do
    throwError "Missing lemma_S2_2"
  unless roots.contains ``StabilizerFlatness.Binary.lemma_S2_9 do
    throwError "Missing lemma_S2_9"
  unless roots.contains ``StabilizerFlatness.Binary.lemma_S2_10 do
    throwError "Missing lemma_S2_10"
  unless roots.contains ``StabilizerFlatness.Binary.lemma_S2_11 do
    throwError "Missing lemma_S2_11"
  unless roots.contains ``StabilizerFlatness.Binary.proposition_S2_12 do
    throwError "Missing proposition_S2_12"
  unless roots.contains ``StabilizerFlatness.Binary.proposition_S2_12_of_spread do
    throwError "Missing proposition_S2_12_of_spread"
  for name in #[``StabilizerFlatness.Qutrit.qutrit_classification, ``StabilizerFlatness.Qutrit.single_qutrit,
      ``StabilizerFlatness.Qutrit.flat_equiv, ``StabilizerFlatness.Qutrit.standard_single_qutrit,
      ``StabilizerFlatness.Mixed.mixed_rigidity, ``StabilizerFlatness.Mixed.mixed_flatness,
      ``StabilizerFlatness.Mixed.mixed_strange, ``StabilizerFlatness.Mixed.flatness_complete_iff,
      ``StabilizerFlatness.Ternary.ternary_rigidity, ``StabilizerFlatness.Ternary.strange_qutrit,
      ``StabilizerFlatness.TernaryGraphNine.nine_support_affine] do
    unless roots.contains name do throwError "Missing theorem {name}"
  let (_, s) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for dep in s.axioms do
    unless allowed.contains dep do
      throwError "Unexpected axiom dependency {dep}"
  logInfo m!"Verified {roots.size} declarations in {modules} project modules. Axioms {s.axioms}"
