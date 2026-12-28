import StabilizerFlatness.MixedStrange
import Lean.Util.CollectAxioms

open Lean StabilizerFlatness StabilizerFlatness.Ternary StabilizerFlatness.Mixed

namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate
set_option autoImplicit false
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    {n : ℕ} (hn : 1 ≤ n) (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K)

local notation "T" => Algebra.trace (ZMod 3) K
local notation "X" => Labels (Fin n) 3

include hn in
/-- Standalone end-to-end test of the published interface. A user supplies
only the original normalized amplitudes and the two Born tests. The basis,
relative Eisenstein units, support exponents and exact orders are outputs. -/
theorem eisenstein_from_born (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (h : ∀ j, IsFlat (fun i => bornProbability ((fieldBases e).basis j i) ψ) ∧
      Binary.supportCount (fun i => bornProbability ((fieldBases e).basis j i) ψ) ∣ 3^n) :
    ∃ (j : Option K) (φ : K → ℂ) (z : K → E),
      (∀ i, φ (e i) = ∑ x, conj ((fieldBases e).basis j i x) * ψ x) ∧
      Full φ ∧ (∀ x, φ x = φ 0 * emb (z x)) ∧ (∀ x, star (z x) * z x = 1) ∧
      Uniform T z n ∧ DiffBound T z n ∧
      ∀ a, ∃ m ≤ n, Binary.supportCount (fun i => Complex.normSq (decode T (-a) φ i)) = 3^m ∧
        (∀ b, W T z a b ≠ 0 → ∀ r : ℕ, π₃^r ∣ W T z a b ↔ r ≤ 2*n-m) ∧
        (m < n → ∀ b, π₃^(n+1) ∣ W T z a b) := by
  letI : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
  have ht := trace_ne_zero K
  have hq := card_of_equiv e
  let u := fun x => ψ (e.symm x)
  have hu : Good T u := by
    apply (good_iff T ht e u).mpr
    have he : (fun x => u (e x)) = ψ := by ext x; simp [u]
    rw [he]
    exact ⟨by simpa [u] using hψ,h⟩
  have chart : ∃ (j : Option K) (φ : K → ℂ), Good T φ ∧ Full φ ∧
      ∀ i, φ (e i) = ∑ x, conj ((fieldBases e).basis j i x) * ψ x := by
    rcases full_chart T ht hq hu with hf|⟨a,hf⟩
    · refine ⟨none,u,hu,hf,fun i => ?_⟩
      change u (e i) = ∑ x, conj (if i = x then (1 : ℂ) else 0) * ψ x
      simp [ite_mul,u]
    · refine ⟨some a,decode T a u,decode_good T ht hu a,hf,fun i => ?_⟩
      unfold decode
      rw [← e.toEquiv.sum_comp (fun x => conj (ket T a (e i) x) * u x)]
      change (∑ x, conj (ket T a (e i) (e x)) * u (e x)) =
        ∑ x, conj (ket T a (e i) (e x)) * ψ x
      simp [u]
  obtain ⟨j,φ,hg,hf,he⟩ := chart
  obtain ⟨z,hz,hu'⟩ := relative_units T ht hq hg hf
  obtain ⟨ha,hb⟩ := measured_dvd T ht hq hg hf hz
  refine ⟨j,φ,z,he,hf,hz,hu',ha,measured_difference T ht hn hq hg hf hz,fun a => ?_⟩
  obtain ⟨m,hm,hk⟩ := support_power hq (hg.finite (-a))
  refine ⟨m,hm,hk,fun b => measured_threshold T ht hq hg hf hz a b hm hk,fun hm' => hb a ?_⟩
  intro hall
  have hh := (full_iff_support _).mp hall
  rw [hk,hq] at hh
  exact (Nat.pow_lt_pow_right (by decide : 1 < 3) hm').ne hh

end StabilizerFlatness.Ternary

#check @StabilizerFlatness.Ternary.eisenstein_from_born
#print axioms StabilizerFlatness.Ternary.eisenstein_from_born
-- Check actual transitive proof dependencies. A successful import alone
-- would not certify use of the arithmetic argument or the block split.
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (``eisenstein_from_born, #[``good_iff, ``full_chart, ``relative_units, ``measured_threshold,
      ``measured_dvd, ``measured_difference]),
    (``ternary_rigidity, #[``good_iff, ``full_chart, ``decode_good, ``decode_back,
      ``relative_six, ``reconstruct_offdiag, ``six_units, ``measured_threshold, ``measured_norm,
      ``constant_sign, ``measured_difference, ``phase_bounds, ``uniform_moment, ``enhanced_moment,
      ``phase_weight_le_two, ``square_isolation, ``phase_quadratic, ``quadratic_stabilizer,
      ``StabilizerFlatness.Prime.stabilizer_pass]),
    (``mixed_rigidity, #[``ternary_rigidity, ``field_complete, ``Binary.proposition_S2_12,
      ``proposition_S2_13_of_spread, ``StabilizerFlatness.Prime.recon, ``StabilizerFlatness.Prime.projector_poly,
      ``certified_prod, ``Mixed.split, ``selective_polynomial, ``partial_transpose_minors,
      ``ket_minors, ``count_prod, ``divides_left, ``divides_right,
      ``Mixed.System.tensor_joint, ``Mixed.System.Physical.joint_iff]),
    (``mixed_strange, #[``strangeBlock_finite_probability, ``strangeBlock_finite_count,
      ``Allowed.basis_joint, ``two_thirds_not_dvd]),
    (``flatness_complete_iff, #[``mixed_flatness, ``mixed_strange])]
  for (root, expected) in checks do
    let (_, s) := ((CollectAxioms.collect root).run env).run {}
    for dep in s.axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "Unexpected axiom {dep} in {root}"
    for dep in expected do
      unless s.visited.contains dep do throwError "Missing proof dependency {dep} in {root}"
      logInfo m!"{root} uses {dep}"
    if root == ``eisenstein_from_born then
      if s.visited.contains ``ternary_rigidity then throwError "Circular test of arithmetic interface"
    if root == ``ternary_rigidity then
      for dep in #[``Binary.proposition_S2_12, ``proposition_S2_13, ``proposition_S2_13_of_spread] do
        if s.visited.contains dep then throwError "Unexpected external rigidity theorem {dep}"
  logInfo "Ternary and product dependency checks passed."
