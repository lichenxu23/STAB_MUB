import StabilizerFlatness.Strange

/-! The computational and Fourier zeros of a qutrit determine its ray. -/
namespace StabilizerFlatness.Qutrit
open scoped ComplexConjugate
open Ternary
set_option autoImplicit false
local notation "ω" => primeRoot 3

private theorem sum_centered {A : Type*} [AddCommMonoid A] (u : ZMod 3) (f : ZMod 3 → A) :
    (∑ x, f x) = f u + (f (u+1) + f (u-1)) := by
  have h : ∀ t : ZMod 3, (Finset.univ : Finset (ZMod 3)) = {t,t+1,t-1} := by decide
  have h₀ : ∀ t : ZMod 3, t ∉ ({t+1,t-1} : Finset (ZMod 3)) := by decide
  have h₁ : ∀ t : ZMod 3, t+1 ∉ ({t-1} : Finset (ZMod 3)) := by decide
  rw [h u, Finset.sum_insert (h₀ u), Finset.sum_insert (h₁ u), Finset.sum_singleton]

/-- Equation sm:qutrit-phase with the missing computational outcome
left at u. A vanishing Fourier coefficient fixes the ratio without any
prior restriction on the phase or either of the nonzero magnitudes. -/
theorem qutrit_phase (u v : ZMod 3) (f : ZMod 3 → ℂ) (hu : f u = 0)
    (hv : decode LinearMap.id 0 f v = 0) :
    f (u-1) = -phaseValue ω (-2*v) * f (u+1) := by
  let k (x : ZMod 3) := conj (ket LinearMap.id 0 v x)
  have hne : k (u-1) ≠ 0 := by
    apply (map_ne_zero (starRingEnd ℂ)).mpr
    exact div_ne_zero (phaseValue_ne_zero (primeRoot_primitive 3) _)
      (Complex.ofReal_ne_zero.mpr (by positivity))
  have hr : k (u+1) = k (u-1) * phaseValue ω (-2*v) := by
    simp only [k, ket, chirp, C, LinearMap.id_apply, zero_mul, zero_add, map_div₀,
      phaseValue_conj (primeRoot_primitive 3), div_mul_eq_mul_div,
      ← phaseValue_add (by decide) (primeRoot_primitive 3)]
    rw [show -(v*(u+1)) = -(v*(u-1)) + -2*v by ring]
  change ∑ x, k x * f x = 0 at hv
  rw [sum_centered u, hu, mul_zero, zero_add, hr, mul_assoc, ← mul_add] at hv
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hv).resolve_left hne)

private theorem half_of_zeros (u v : ZMod 3) (f : ZMod 3 → ℂ)
    (hn : ∑ x, Complex.normSq (f x) = 1) (hu : f u = 0)
    (hv : decode LinearMap.id 0 f v = 0) : Complex.normSq (f (u+1)) = 1/2 := by
  rw [sum_centered u, hu, map_zero, qutrit_phase u v f hu hv, map_mul, Complex.normSq_neg,
    phaseValue_normSq (primeRoot_primitive 3), one_mul] at hn
  linarith

/-- Any two normalized states with those two zeros differ by a unit
complex scalar. Flatness of the other two bases is not needed here. -/
theorem two_zeros (u v : ZMod 3) (f g : ZMod 3 → ℂ)
    (hf : ∑ x, Complex.normSq (f x) = 1) (hg : ∑ x, Complex.normSq (g x) = 1)
    (hfu : f u = 0) (hgu : g u = 0)
    (hfv : decode LinearMap.id 0 f v = 0) (hgv : decode LinearMap.id 0 g v = 0) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ x, f x = c * g x := by
  have h₁ := half_of_zeros u v f hf hfu hfv
  have h₂ := half_of_zeros u v g hg hgu hgv
  have hn : g (u+1) ≠ 0 := Complex.normSq_pos.mp (by rw [h₂]; norm_num)
  let c := f (u+1) / g (u+1)
  have he : f (u+1) = c * g (u+1) := (div_mul_cancel₀ _ hn).symm
  refine ⟨c, ?_, fun x => ?_⟩
  · rw [show c = f (u+1) / g (u+1) from rfl, Complex.normSq_div, h₁, h₂]
    norm_num
  · have hall : ∀ x t : ZMod 3, x = t ∨ x = t+1 ∨ x = t-1 := by decide
    rcases hall x u with h|h|h
    · rw [h, hfu, hgu, mul_zero]
    · rw [h, he]
    · rw [h, qutrit_phase u v f hfu hfv, qutrit_phase u v g hgu hgv, he, mul_left_comm]

end StabilizerFlatness.Qutrit

#print axioms StabilizerFlatness.Qutrit.qutrit_phase
#print axioms StabilizerFlatness.Qutrit.two_zeros
