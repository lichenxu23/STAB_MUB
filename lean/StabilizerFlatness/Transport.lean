import StabilizerFlatness.WeylBasic
import Mathlib.Algebra.Field.ZMod

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

variable {ι : Type*} {p : ℕ} {a : ZMod p}

/-- Diagonal change of variables on the computational labels. -/
private noncomputable def scalePerm [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) :
    Labels ι p ≃ Labels ι p where
  toFun := scaled c
  invFun := scaled c⁻¹
  left_inv x := by
    funext i
    change c⁻¹ * (c * x i) = x i
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv x := by
    funext i
    change c * (c⁻¹ * x i) = x i
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- For the reshuffled coordinates U, V, the original first coordinate is
    a(1+a)U + a²V. This is the pullback rule for the phase. -/
private theorem reshuffle_dot [Fintype ι] (ha : a + a = 1) (x y z : Labels ι p) :
    coordinateDot z x =
      coordinateDot (scaled (a * (1 + a)) z) (x - scaled a (y - x)) +
      coordinateDot (scaled (a * a) z) (y + scaled a (y - x)) := by
  unfold coordinateDot
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : a * (1 + (a + a)) = 1 := by
    rw [ha, mul_add, mul_one, ha]
  simp only [scaled, Pi.add_apply, Pi.sub_apply]
  calc
    z i * x i = (a * (1 + (a + a))) * (z i * x i) := by rw [h, one_mul]
    _ = _ := by ring

variable [Fintype ι] [Fact p.Prime] {ω : ℂ}

/-- The first coordinate moves by (1+a)h, while the second moves by −ah.
    Swapping the source and destination in the conjugated ket gives +ah. -/
private theorem transport_pair (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (ψ f g : Labels ι p → ℂ)
    (hfg : ∀ x y, pureKernel ψ (x - scaled a (y - x)) (y + scaled a (y - x)) = f x * g y)
    (h z x y : Labels ι p) :
    (pureKernel f (x - scaled a h) (x + scaled a h) * phaseValue ω (coordinateDot z x)) *
      (Complex.normSq (g y) : ℂ) =
    (pureKernel ψ (x - scaled a (y - x) - scaled a (scaled (1 + a) h))
      (x - scaled a (y - x) + scaled a (scaled (1 + a) h)) *
      phaseValue ω (coordinateDot (scaled (a * (1 + a)) z) (x - scaled a (y - x)))) *
    (pureKernel ψ (y + scaled a (y - x) - scaled a (scaled a h))
      (y + scaled a (y - x) + scaled a (scaled a h)) *
      phaseValue ω (coordinateDot (scaled (a * a) z) (y + scaled a (y - x)))) := by
  have hm₁ : x - scaled a h - scaled a (y - (x - scaled a h)) =
      x - scaled a (y - x) - scaled a (scaled (1 + a) h) := by
    funext i
    simp only [scaled, Pi.sub_apply]
    ring
  have hm₂ : y + scaled a (y - (x - scaled a h)) =
      y + scaled a (y - x) + scaled a (scaled a h) := by
    funext i
    simp only [scaled, Pi.sub_apply, Pi.add_apply]
    ring
  have hp₁ : x + scaled a h - scaled a (y - (x + scaled a h)) =
      x - scaled a (y - x) + scaled a (scaled (1 + a) h) := by
    funext i
    simp only [scaled, Pi.sub_apply, Pi.add_apply]
    ring
  have hp₂ : y + scaled a (y - (x + scaled a h)) =
      y + scaled a (y - x) - scaled a (scaled a h) := by
    funext i
    simp only [scaled, Pi.sub_apply, Pi.add_apply]
    ring
  calc
    _ = (f (x - scaled a h) * g y) * conj (f (x + scaled a h) * g y) *
        phaseValue ω (coordinateDot z x) := by
      rw [← Complex.mul_conj, pureKernel, map_mul]
      ring
    _ = _ := by
      rw [← hfg, ← hfg, hm₁, hm₂, hp₁, hp₂, reshuffle_dot ha x y z,
        phaseValue_add (Fact.out : Nat.Prime p).pos hω]
      simp only [pureKernel, map_mul, Complex.conj_conj]
      ring

variable [DecidableEq ι]

private theorem sum_mul_reshuffle (ha : a + a = 1) (F G H K : Labels ι p → ℂ)
    (he : ∀ x y, F x * G y = H (x - scaled a (y - x)) * K (y + scaled a (y - x))) :
    (∑ x, F x) * (∑ y, G y) = (∑ x, H x) * (∑ y, K y) := by
  rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  rw [← (reshuffleEquiv a ha).sum_comp (fun xy => H xy.1 * K xy.2)]
  apply Finset.sum_congr rfl
  intro xy _
  exact he xy.1 xy.2

/-- First-factor Weyl expectation of the reshuffled ket. Both factors
    on the right are evaluated on the original ket. The formula works
    before normalizing the product factors or requiring p ≥ 5. -/
theorem transport_expectation (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (ψ f g : Labels ι p → ℂ)
    (hfg : ∀ x y, pureKernel ψ (x - scaled a (y - x)) (y + scaled a (y - x)) = f x * g y)
    (h z : Labels ι p) :
    expectation ω a f (h, z) * ((∑ x, Complex.normSq (g x) : ℝ) : ℂ) =
      expectation ω a ψ (scaled (1 + a) h, scaled (a * (1 + a)) z) *
      expectation ω a ψ (scaled a h, scaled (a * a) z) := by
  have hsum : ((∑ x, Complex.normSq (g x) : ℝ) : ℂ) = ∑ x, (Complex.normSq (g x) : ℂ) :=
    map_sum Complex.ofRealHom (fun x => Complex.normSq (g x)) Finset.univ
  rw [hsum]
  unfold expectation centeredSpectrum
  apply sum_mul_reshuffle ha
  exact transport_pair hω ha ψ f g hfg h z

/-- Changing the ket to its entrywise conjugate reverses the displacement
    in the centered expectation, leaving the modulation unchanged. -/
theorem expectation_conjugate_ket (ω : ℂ) (a : ZMod p)
    (ψ : Labels ι p → ℂ) (h z : Labels ι p) :
    expectation ω a (fun x => conj (ψ x)) (h, z) = expectation ω a ψ (-h, z) := by
  have hneg : scaled a (-h) = -scaled a h := by
    funext i
    simp [scaled]
  unfold expectation centeredSpectrum
  apply Finset.sum_congr rfl
  intro u _
  simp only [pureKernel, hneg, sub_neg_eq_add, ← sub_eq_add_neg, Complex.conj_conj]
  rw [mul_comm (conj _)]

/-- In the manuscript's convention the second ket is conjugated, so its
    two label coefficients are β = −a and −β/2 = a². -/
theorem transport_two_arms (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (ψ f g : Labels ι p → ℂ)
    (hfg : ∀ x y, pureKernel ψ (x - scaled a (y - x)) (y + scaled a (y - x)) = f x * g y)
    (h z : Labels ι p) :
    expectation ω a f (h, z) * ((∑ x, Complex.normSq (g x) : ℝ) : ℂ) =
      expectation ω a ψ (scaled (1 + a) h, scaled (a * (1 + a)) z) *
      expectation ω a (fun x => conj (ψ x)) (scaled (-a) h, scaled (a * a) z) := by
  have hneg : -scaled (-a) h = scaled a h := by
    funext i
    simp [scaled]
  rw [expectation_conjugate_ket, hneg]
  exact transport_expectation hω ha ψ f g hfg h z

/-- At p ≥ 5 both changes of Weyl labels are permutations. -/
theorem transport_normSq (hω : IsPrimitiveRoot ω p) (ha : a + a = 1) (hp : 5 ≤ p)
    (ψ f g : Labels ι p → ℂ)
    (hfg : ∀ x y, pureKernel ψ (x - scaled a (y - x)) (y + scaled a (y - x)) = f x * g y) :
    ∃ e₁ e₂ : PhaseSpace ι p ≃ PhaseSpace ι p, ∀ v,
      Complex.normSq (expectation ω a f v) * (∑ x, Complex.normSq (g x)) ^ 2 =
      Complex.normSq (expectation ω a ψ (e₁ v)) * Complex.normSq (expectation ω a ψ (e₂ v)) := by
  have ha₀ : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hα : 1 + a ≠ 0 := by
    intro h
    have hc : ((3 : ℕ) : ZMod p) = 0 := by
      calc
        ((3 : ℕ) : ZMod p) = 1 + 1 + 1 := by ring
        _ = 1 + 1 + (a + a) := by rw [ha]
        _ = (1 + a) + (1 + a) := by ring
        _ = 0 := by rw [h, zero_add]
    exact (Nat.not_le.mpr (show 3 < p by omega)) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 p).mp hc))
  refine ⟨Equiv.prodCongr (scalePerm (1 + a) hα) (scalePerm _ (mul_ne_zero ha₀ hα)),
    Equiv.prodCongr (scalePerm a ha₀) (scalePerm _ (mul_ne_zero ha₀ ha₀)), ?_⟩
  rintro ⟨h, z⟩
  have he := congrArg Complex.normSq (transport_expectation hω ha ψ f g hfg h z)
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul, ← sq] at he
  exact he

end StabilizerFlatness

#print axioms StabilizerFlatness.transport_expectation
#print axioms StabilizerFlatness.transport_two_arms
#print axioms StabilizerFlatness.transport_normSq
