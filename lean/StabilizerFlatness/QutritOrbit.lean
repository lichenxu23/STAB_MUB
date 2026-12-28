import StabilizerFlatness.Strange

/-! The orbit of the Strange state under translations and modulations.
Field labels identify the missing outcome in each of the four tested bases. -/
namespace StabilizerFlatness.Qutrit
open Ternary
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section

local notation "ω" => primeRoot 3

/-- Applying Z^v first and X^u second gives the modulation at x − u. -/
def translated (u v x : ZMod 3) : ℂ :=
  phaseValue ω (v * (x-u)) * strange (x-u)

/-- The field convention agrees exactly with the project's one-site
Weyl action, including the global phase. -/
theorem translated_eq_displace (u v : ZMod 3) :
    (fun x : Labels (Fin 1) 3 => translated u v (x 0)) =
      displace ω ((fun _ => u), (fun _ => v)) (fun x => strange (x 0)) := by
  funext x
  simp only [displace, coordinateDot, Fin.sum_univ_one, Pi.sub_apply, translated]

theorem translated_norm (u v : ZMod 3) :
    ∑ x, Complex.normSq (translated u v x) = 1 := by
  simp only [translated, Complex.normSq_mul, phaseValue_normSq (primeRoot_primitive 3), one_mul]
  exact (Equiv.sum_comp (Equiv.subRight u) (fun x => Complex.normSq (strange x))).trans strange_norm

theorem translated_comp (u v x : ZMod 3) :
    Complex.normSq (translated u v x) = if x = u then 0 else 1/2 := by
  simp only [translated, Complex.normSq_mul, phaseValue_normSq (primeRoot_primitive 3), one_mul,
    strange_comp_probability, sub_eq_zero]

/-- On each finite slope a displacement induces an outcome permutation
and a unit phase. This identity holds without a flatness hypothesis. -/
theorem decode_displaced (ψ : ZMod 3 → ℂ) (u v a b : ZMod 3) :
    decode LinearMap.id a (fun x => phaseValue ω (v * (x-u)) * ψ (x-u)) b =
      phaseValue ω (-(a*u^2 + b*u)) * decode LinearMap.id a ψ (b - (v - 2*a*u)) := by
  unfold decode
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun x =>
    conj (ket LinearMap.id a b x) * (phaseValue ω (v * (x-u)) * ψ (x-u))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have he : -(a*(x+u)^2 + b*(x+u)) + v*x =
      -(a*u^2 + b*u) + -(a*x^2 + (b - (v - 2*a*u))*x) := by ring
  change conj (ket LinearMap.id a b (x+u)) *
    (phaseValue ω (v * (x+u-u)) * ψ (x+u-u)) = _
  simp only [add_sub_cancel_right, ket, chirp, C, LinearMap.id_apply, map_div₀,
    phaseValue_conj (primeRoot_primitive 3)]
  rw [← mul_assoc, div_mul_eq_mul_div, ← mul_assoc, ← mul_div_assoc,
    ← phaseValue_add (by decide) (primeRoot_primitive 3),
    ← phaseValue_add (by decide) (primeRoot_primitive 3), he]

/-- On slope a the unique missing label is v − 2au. In particular the
missing Fourier label is v, independently of the translation u. -/
theorem translated_finite (u v a b : ZMod 3) :
    Complex.normSq (decode LinearMap.id a (translated u v) b) =
      if b = v - 2*a*u then 0 else 1/2 := by
  unfold translated
  rw [decode_displaced]
  simp only [Complex.normSq_mul, phaseValue_normSq (primeRoot_primitive 3),
    one_mul, strange_finite_probability, sub_eq_zero]

end
end StabilizerFlatness.Qutrit

#print axioms StabilizerFlatness.Qutrit.translated_eq_displace
#print axioms StabilizerFlatness.Qutrit.decode_displaced
#print axioms StabilizerFlatness.Qutrit.translated_finite
