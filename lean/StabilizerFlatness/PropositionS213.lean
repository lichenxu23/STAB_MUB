import StabilizerFlatness.Orbit
import StabilizerFlatness.Rationality
import StabilizerFlatness.Reps

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate
set_option autoImplicit false

variable {p n : ℕ} [Fact p.Prime] {B : Type*}

/-- A vector in an orthonormal joint eigenbasis of some Lagrangian.
The witnessing basis need not be in the tested family. -/
def IsStabilizerState (ψ : Labels (Fin n) p → ℂ) : Prop :=
  ∃ (L : Submodule (ZMod p) (PhaseSpace (Fin n) p))
    (b : Labels (Fin n) p → Labels (Fin n) p → ℂ),
    Lagrangian L ∧
    (∀ i k, ∑ x, conj (b i x) * b k x = if i = k then 1 else 0) ∧
    (∀ i, ∀ v ∈ L, ∃ c : ℂ, EigenAt (primeRoot p) 0 (b i) v c) ∧
    ∃ i, b i = ψ

/-- Complete any normalized joint eigenvector to a stabilizer basis.
Choose one Weyl displacement per coset of the original Lagrangian. Its
spectrum vanishes off the Lagrangian, giving orthogonality for distinct
cosets. The zero representative retains the input exactly. -/
theorem stabilizerState_iff_joint (hp : 5 ≤ p)
    {ψ : Labels (Fin n) p → ℂ} (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔ IsStabilizer (primeRoot p) 0 ψ := by
  constructor
  · rintro ⟨L, b, hl, _, hj, i, hi⟩
    rw [← hi]
    exact (isStabilizer_iff_lagrangian _ _ _).mpr ⟨L, hl, hj i⟩
  · intro hs
    obtain ⟨L, hl, he⟩ := (isStabilizer_iff_lagrangian _ _ _).mp hs
    have hω := primeRoot_primitive p
    obtain ⟨a, ha⟩ := exists_half (p := p) hp
    have hcenter : ∀ v ∈ L.toAddSubgroup, ∃ c, EigenAt (primeRoot p) a ψ v c :=
      fun v hv => (eigen_exists_centered_iff hω a ψ v).mpr (he v hv)
    obtain ⟨_, _, hoff⟩ := spectrum_on_block hω ha hψ L.toAddSubgroup
      (lagrangian_card hl) hcenter
    obtain ⟨r, hr0, hr⟩ := exists_representatives L.toAddSubgroup (lagrangian_card hl)
    refine ⟨L, fun i => displace (primeRoot p) (r i) ψ, hl, ?_, ?_, 0, ?_⟩
    · intro i k
      by_cases hik : i = k
      · subst k
        rw [if_pos rfl]
        exact displace_norm hω hψ (r i)
      · rw [if_neg hik]
        exact displace_ortho hω ha ψ (r i) (r k) (hoff _ (hr i k (Ne.symm hik)))
    · intro i v hv
      obtain ⟨_, hc⟩ := he v hv
      exact displace_eigen hω hc (r i)
    · change displace (primeRoot p) (r 0) ψ = ψ
      rw [hr0, displace_zero]

/-- Proposition S2.13 for an arbitrary symplectic spread, without a choice
of coordinates or parametrization for the spread itself. -/
theorem proposition_S2_13_of_spread (hp : 5 ≤ p) (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsSpread)
    (ψ : Labels (Fin n) p → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔
      ∀ j i, ∃ q : ℚ, (q : ℝ) = bornProbability (F.basis j i) ψ :=
  (stabilizerState_iff_joint hp hψ).trans
    (rational_iff_stabilizer_of_spread hp hn (primeRoot_primitive p) F hF ψ hψ).symm

/-- Proposition S2.13, sm:odd-rational-rigidity. A normalized pure state is
a stabilizer state iff all Born probabilities in any fixed complete family
of stabilizer MUBs are rational. The measurement hypothesis specifies the
number of bases and mutual unbiasedness, with no coverage hypothesis. -/
theorem proposition_S2_13 [Fintype B] (hp : 5 ≤ p) (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB)
    (ψ : Labels (Fin n) p → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔
      ∀ j i, ∃ q : ℚ, (q : ℝ) = bornProbability (F.basis j i) ψ :=
  proposition_S2_13_of_spread hp hn F
    ((F.complete_iff_spread hp hn (primeRoot_primitive p)).mp hF) ψ hψ

end StabilizerFlatness

#print axioms StabilizerFlatness.stabilizerState_iff_joint
#print axioms StabilizerFlatness.proposition_S2_13_of_spread
#print axioms StabilizerFlatness.proposition_S2_13
