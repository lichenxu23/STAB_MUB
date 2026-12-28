import StabilizerFlatness.Structure
import StabilizerFlatness.Transport

namespace StabilizerFlatness

open scoped BigOperators
set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  {ω : ℂ} {a : ZMod p} {ψ : Labels ι p → ℂ}

/-- Normalization of the reshuffled ket fixes the product of the squared
norms. The two factors may individually have arbitrary scales. -/
theorem factor_norms (ha : a + a = 1) (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (f g : Labels ι p → ℂ)
    (hfg : ∀ x y, pureKernel ψ (x - scaled a (y - x)) (y + scaled a (y - x)) = f x * g y) :
    (∑ x, Complex.normSq (f x)) * (∑ y, Complex.normSq (g y)) = 1 := by
  have h := reshuffle_normSq a ha ψ hn
  rw [Fintype.sum_prod_type] at h
  simp only [hfg, Complex.normSq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
  exact h

/-- The two permuted squared spectra have the same mass. Their pointwise
product has that very mass too, by transport and Parseval for the first factor. -/
theorem binary_of_reshuffle (hp : 5 ≤ p) (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (hn : ∑ x, Complex.normSq (ψ x) = 1) (f g : Labels ι p → ℂ)
    (hfg : ∀ x y, pureKernel ψ (x - scaled a (y - x)) (y + scaled a (y - x)) = f x * g y) :
    ∀ v, Complex.normSq (expectation ω a ψ v) = 0 ∨
         Complex.normSq (expectation ω a ψ v) = 1 := by
  obtain ⟨e₁, e₂, he⟩ := transport_normSq hω ha hp ψ f g hfg
  let s (v : PhaseSpace ι p) := Complex.normSq (expectation ω a ψ v)
  have hs (e : PhaseSpace ι p ≃ PhaseSpace ι p) :
      (∑ v, s (e v)) = (Fintype.card (Labels ι p) : ℝ) := by
    rw [e.sum_comp s]
    simp only [s, centered_parseval hω ha, hn, one_pow, mul_one]
  have hprod : (∑ v, s (e₁ v) * s (e₂ v)) = ∑ v, s (e₁ v) := by
    rw [hs e₁]
    simp only [s, ← he, ← Finset.sum_mul, centered_parseval hω ha]
    rw [mul_assoc, ← mul_pow, factor_norms ha hn f g hfg, one_pow, mul_one]
  intro v
  obtain ⟨u, rfl⟩ := e₁.surjective v
  exact (purity_product_binary (fun w => s (e₁ w)) (fun w => s (e₂ w))
    (fun _ => Complex.normSq_nonneg _) (fun w => expectation_bound hω ha hn (e₁ w))
    (fun _ => Complex.normSq_nonneg _) (fun w => expectation_bound hω ha hn (e₂ w))
    hprod ((hs e₁).trans (hs e₂).symm) u).2

/-- Rational probabilities imply the stabilizer property for any cover
by complete joint eigenbases. -/
theorem stabilizer_of_rational_cover {A B : Type*} [Fintype A]
    (hp : 5 ≤ p) (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (C : WeylEigenbasisCover ι A B p ω a) (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hr : ∀ j i, ∃ q : ℚ, algebraMap ℚ ℂ q = bornWeight (C.basis j i) ψ) :
    IsStabilizer ω a ψ := by
  classical
  have hprime := (Fact.out : p.Prime)
  have hodd : Nat.Coprime 2 p :=
    (hprime.coprime_iff_not_dvd.mpr
      (fun h => (Nat.not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h))).symm
  have hnz : ∃ x, ψ x ≠ 0 := by
    by_contra! h
    simp [h] at hn
  obtain ⟨x, hx⟩ := hnz
  obtain ⟨f, g, hfg⟩ := reshuffle_factors_of_rational_born hprime.pos hodd hω a ha C ψ
    (fun j i => (hr j i).choose) (fun j i => (hr j i).choose_spec) hx
  exact stabilizer_of_binary hω ha hn (binary_of_reshuffle hp hω ha hn f g hfg)

end StabilizerFlatness

#print axioms StabilizerFlatness.binary_of_reshuffle
#print axioms StabilizerFlatness.stabilizer_of_rational_cover
