import StabilizerFlatness.MUB
import StabilizerFlatness.Rigidity

namespace StabilizerFlatness

open scoped BigOperators
set_option autoImplicit false

/-- The computational representative uses exp(2πi/p). -/
noncomputable def primeRoot (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

theorem primeRoot_primitive (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (primeRoot p) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

variable {p n : ℕ} [Fact p.Prime] {B : Type*} {ω : ℂ}

/-- The stabilizer-to-rational direction works even for a single basis. -/
theorem rational_of_stabilizer (hp : 5 ≤ p) (hω : IsPrimitiveRoot ω p)
    (F : StabilizerBases p n B ω) {ψ : Labels (Fin n) p → ℂ}
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) (hs : IsStabilizer ω 0 ψ)
    (j : B) (i : Labels (Fin n) p) :
    ∃ q : ℚ, (q : ℝ) = bornProbability (F.basis j i) ψ := by
  obtain ⟨a, ha⟩ := exists_half (p := p) hp
  apply (rational_born_iff _ _).mpr
  exact stabilizer_overlap hω ha (basis_norm (F.orthonormal j) i) hψ
    (F.outcome_stabilizer hω a j i) ((isStabilizer_centered_iff hω a ψ).mpr hs)

/-- S2.13 with the spread given by its partition property. The family
may use any index type and any primitive root. -/
theorem rational_iff_stabilizer_of_spread (hp : 5 ≤ p) (hn : 1 ≤ n)
    (hω : IsPrimitiveRoot ω p) (F : StabilizerBases p n B ω) (hs : F.IsSpread)
    (ψ : Labels (Fin n) p → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (∀ j i, ∃ q : ℚ, (q : ℝ) = bornProbability (F.basis j i) ψ) ↔
      IsStabilizer ω 0 ψ := by
  constructor
  · intro hr
    obtain ⟨a, ha⟩ := exists_half (p := p) hp
    apply (isStabilizer_centered_iff hω a ψ).mp
    exact stabilizer_of_rational_cover hp hω ha (F.toCover hn hω ha hs) hψ
      (fun j i => (rational_born_iff _ _).mp (hr j i))
  · exact rational_of_stabilizer hp hω F hψ

/-- S2.13 in terms of the uncentered joint eigenvector equation on a
Lagrangian of dimension n. Completeness is numerical and operational. -/
theorem rational_iff_lagrangian [Fintype B] (hp : 5 ≤ p) (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB)
    (ψ : Labels (Fin n) p → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (∀ j i, ∃ q : ℚ, (q : ℝ) = bornProbability (F.basis j i) ψ) ↔
      ∃ L : Submodule (ZMod p) (PhaseSpace (Fin n) p), Lagrangian L ∧
        ∀ v ∈ L, ∃ c : ℂ, EigenAt (primeRoot p) 0 ψ v c := by
  have hω := primeRoot_primitive p
  exact (rational_iff_stabilizer_of_spread hp hn hω F
    ((F.complete_iff_spread hp hn hω).mp hF) ψ hψ).trans (isStabilizer_iff_lagrangian _ _ _)

end StabilizerFlatness

#print axioms StabilizerFlatness.rational_of_stabilizer
#print axioms StabilizerFlatness.rational_iff_stabilizer_of_spread
#print axioms StabilizerFlatness.rational_iff_lagrangian
