import StabilizerFlatness.WeylBasic
import StabilizerFlatness.Purity

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  {a : ZMod p} {ω : ℂ}

/-- Reindex the centered kernel by the input of the Weyl permutation. -/
theorem expectation_as_sum (ω : ℂ) (ha : a + a = 1) (ψ : Labels ι p → ℂ)
    (v : PhaseSpace ι p) :
    expectation ω a ψ v = ∑ x, phaseValue ω (coordinateDot v.2 (x + scaled a v.1)) *
      ψ x * conj (ψ (x + v.1)) := by
  have hd : scaled a v.1 + scaled a v.1 = v.1 := by
    funext i
    change a * v.1 i + a * v.1 i = v.1 i
    rw [← add_mul, ha, one_mul]
  unfold expectation centeredSpectrum
  rw [← Equiv.sum_comp (Equiv.addRight (scaled a v.1)) (fun u =>
    pureKernel ψ (u - scaled a v.1) (u + scaled a v.1) * phaseValue ω (coordinateDot v.2 u))]
  apply Finset.sum_congr rfl
  intro x _
  change pureKernel ψ (x + scaled a v.1 - scaled a v.1)
    (x + scaled a v.1 + scaled a v.1) * phaseValue ω (coordinateDot v.2 (x + scaled a v.1)) = _
  rw [add_sub_cancel_right, add_assoc, hd]
  unfold pureKernel
  ring

/-- A normalized eigenvector's expectation recovers its eigenvalue. -/
theorem expectation_of_eigen (ha : a + a = 1) {ψ : Labels ι p → ℂ}
    (hn : ∑ x, Complex.normSq (ψ x) = 1)
    {v : PhaseSpace ι p} {c : ℂ} (he : EigenAt ω a ψ v c) :
    expectation ω a ψ v = c := by
  have hg : (∑ x, Complex.normSq (ψ (x + v.1))) = 1 :=
    (Equiv.sum_comp (Equiv.addRight v.1) (fun x => Complex.normSq (ψ x))).trans hn
  have hcast : (∑ x, (Complex.normSq (ψ (x + v.1)) : ℂ)) = 1 := by
    change (∑ x, Complex.ofRealHom (Complex.normSq (ψ (x + v.1)))) = 1
    rw [← map_sum, hg, map_one]
  rw [expectation_as_sum ω ha]
  unfold EigenAt at he
  simp only [he]
  simp only [mul_assoc, Complex.mul_conj, ← Finset.mul_sum, hcast, mul_one]

private theorem residual_sum {X : Type*} [Fintype X] (f g : X → ℂ) (c : ℂ)
    (hf : ∑ x, Complex.normSq (f x) = 1) (hg : ∑ x, Complex.normSq (g x) = 1)
    (hc : (∑ x, f x * conj (g x)) = c) :
    (∑ x, Complex.normSq (f x - c * g x)) = 1 - Complex.normSq c := by
  have hcross : (∑ x, (f x * conj (c * g x)).re) = Complex.normSq c := by
    have h : (∑ x, f x * conj (c * g x)) = c * conj c := by
      calc
        _ = ∑ x, f x * conj (g x) * conj c := by
          apply Finset.sum_congr rfl
          intro x _
          rw [map_mul]
          ring
        _ = _ := by rw [← Finset.sum_mul, hc]
    have hre (u : X → ℂ) : (∑ x, (u x).re) = (∑ x, u x).re :=
      (map_sum Complex.reAddGroupHom u _).symm
    rw [hre, h, Complex.mul_conj, Complex.ofReal_re]
  simp only [Complex.normSq_sub, Complex.normSq_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg, hcross]
  ring

/-- Squared error in the Weyl eigenvector equation is exactly the deficit
of its squared expectation from one. -/
theorem expectation_residual (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {ψ : Labels ι p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (v : PhaseSpace ι p) :
    (∑ x, Complex.normSq (phaseValue ω (coordinateDot v.2 (x + scaled a v.1)) * ψ x -
      expectation ω a ψ v * ψ (x + v.1))) = 1 - Complex.normSq (expectation ω a ψ v) := by
  refine residual_sum (fun x => phaseValue ω (coordinateDot v.2 (x + scaled a v.1)) * ψ x)
    (fun x => ψ (x + v.1)) _ ?_ ?_ (expectation_as_sum ω ha ψ v).symm
  · simp only [Complex.normSq_mul, phaseValue_normSq hω, one_mul, hn]
  · exact (Equiv.sum_comp (Equiv.addRight v.1) (fun x => Complex.normSq (ψ x))).trans hn

theorem expectation_bound (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {ψ : Labels ι p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (v : PhaseSpace ι p) : Complex.normSq (expectation ω a ψ v) ≤ 1 := by
  apply sub_nonneg.mp
  rw [← expectation_residual hω ha hn v]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem eigen_of_unit (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {ψ : Labels ι p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (v : PhaseSpace ι p) (he : Complex.normSq (expectation ω a ψ v) = 1) :
    EigenAt ω a ψ v (expectation ω a ψ v) := by
  have hz := expectation_residual hω ha hn v
  rw [he, sub_self] at hz
  intro x
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hz
    x (Finset.mem_univ x)

end StabilizerFlatness

#print axioms StabilizerFlatness.expectation_of_eigen
#print axioms StabilizerFlatness.expectation_bound
#print axioms StabilizerFlatness.eigen_of_unit
