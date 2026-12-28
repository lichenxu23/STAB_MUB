import StabilizerFlatness
import Lean.Util.CollectAxioms

open Lean StabilizerFlatness StabilizerFlatness.Qutrit

-- Inspect the convention and the phase quotient before printing the result.
#print Qutrit.SameRay
#print Qutrit.phaseSetoid
#print Qutrit.orbit
#print Qutrit.four
#print Qutrit.gap
#print Qutrit.raysOf
#print Qutrit.stabilizerRays
#print Qutrit.strangeRays
#print Qutrit.flatRays
#check @support_cases
#check @qutrit_phase
#check @orbit_born
#check @from_gaps
#check @two_each_iff
#check @standard_single_qutrit
#check @single_qutrit
#check @flat_equiv
#check @qutrit_classification
#print axioms Qutrit.qutrit_classification
#print axioms Qutrit.standard_single_qutrit
#print axioms Qutrit.flat_equiv

-- Specialize the whole statement to the four actual trace bases.
-- Each cardinality is the cardinality of a subset of the quotient.
example :
    flatRays four = stabilizerRays ∪ strangeRays ∧
    Disjoint stabilizerRays strangeRays ∧
    stabilizerRays.ncard = 12 ∧ strangeRays.ncard = 9 ∧ (flatRays four).ncard = 21 ∧
    ∀ u v, ∀ j, Binary.supportCount (fun i => bornProbability (four.basis j i) (orbit u v)) = 2 :=
  qutrit_classification four four_complete

-- The labels (u,v) are recovered from the two missing outcomes themselves.
example (u v : ZMod 3) (i : X) :
    (bornProbability (four.basis none i) (orbit u v) = 0 ↔ i 0 = u) ∧
    (bornProbability (four.basis (some 0) i) (orbit u v) = 0 ↔ i 0 = v) := by
  simp [orbit_born, gap]

-- Inspect proof constants rather than imports. The characteristic-three
-- theorem with the support test, and the mixed-dimension result, are not
-- needed to classify the solutions without the test.
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (``standard_single_qutrit, #[``four_complete, ``single_qutrit, ``support_cases,
      ``reciprocal_sum, ``Qutrit.collision_sum, ``StabilizerFlatness.Prime.second_moment,
      ``singleton_basis, ``match_basis, ``from_gaps, ``two_zeros, ``qutrit_phase,
      ``translated_eq_displace, ``orbit_born, ``decode_displaced, ``Ternary.strange_finite_probability]),
    (``flat_equiv, #[``enumerate_range, ``enumerate_injective, ``basis_distinct,
      ``orbit_distinct, ``branches_disjoint, ``orbit_magic, ``ray_eq, ``stabilizer_iff_basis]),
    (``qutrit_classification, #[``single_qutrit, ``flat_partition, ``branches_disjoint,
      ``stabilizer_count, ``strange_count, ``flat_count, ``flat_equiv, ``orbit_two])]
  for (root, expected) in checks do
    let (_, s) := ((CollectAxioms.collect root).run env).run {}
    for dep in s.axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "Unexpected axiom {dep} in {root}"
    for dep in expected do
      unless s.visited.contains dep do throwError "Missing proof dependency {dep} in {root}"
      logInfo m!"{root} uses {dep}"
    for dep in #[``Ternary.ternary_rigidity, ``Mixed.mixed_rigidity,
        ``Ternary.measured_dvd, ``Qutrit.support_test] do
      if s.visited.contains dep then throwError "Unexpected dependency {dep} in {root}"
  logInfo "Single-qutrit dependency checks passed."
