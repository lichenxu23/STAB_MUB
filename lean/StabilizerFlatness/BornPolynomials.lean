import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.ZMod.Basic

namespace StabilizerFlatness

open Polynomial
open scoped BigOperators

set_option autoImplicit false

/-- The phase exponent in `ZMod p` is interpreted by its canonical
natural-number representative. -/
def phaseValue {K : Type*} [Monoid K] {p : ℕ} (ω : K) (t : ZMod p) : K :=
  ω ^ t.val

theorem phaseValue_double {K : Type*} [Field K] {p : ℕ}
    {ω : K} (hp : 0 < p) (hω : IsPrimitiveRoot ω p) (t : ZMod p) :
    phaseValue (ω ^ 2) t = phaseValue ω (t + t) := by
  unfold phaseValue
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hmod := pow_mod_orderOf ω (2 * t.val)
  rw [← hω.eq_orderOf] at hmod
  rw [ZMod.val_add, ← two_mul, hmod, pow_mul]

/-- The Pauli character sum with rational (Born) coefficients. -/
noncomputable def spectrumPolynomial {A : Type*} [Fintype A] {p : ℕ}
    (weights : A → ℚ) (exponent : A → ZMod p) : ℚ[X] :=
  ∑ a, C (weights a) * X ^ (exponent a).val

theorem eval_spectrumPolynomial {K A : Type*} [Field K] [CharZero K] [Fintype A]
    {p : ℕ} (ω : K) (weights : A → ℚ) (exponent : A → ZMod p) :
    aeval ω (spectrumPolynomial weights exponent) =
      ∑ a, algebraMap ℚ K (weights a) * phaseValue ω (exponent a) := by
  simp only [spectrumPolynomial, map_sum, map_mul, aeval_C, aeval_X_pow, phaseValue]

/-- Evaluating a rational Born-weighted character sum at the squared root
doubles each character exponent without modifying its weights. -/
theorem eval_spectrumPolynomial_square {K A : Type*} [Field K] [CharZero K] [Fintype A]
    {p : ℕ} {ω : K} (hp : 0 < p) (hω : IsPrimitiveRoot ω p)
    (weights : A → ℚ) (exponent : A → ZMod p) :
    aeval (ω ^ 2) (spectrumPolynomial weights exponent) =
      ∑ a, algebraMap ℚ K (weights a) * phaseValue ω (exponent a + exponent a) := by
  rw [eval_spectrumPolynomial]
  simp only [phaseValue_double hp hω]

/-- Polynomial inverse Fourier transform, to be applied to the
rational-coefficient spectrum polynomials. -/
noncomputable def fourierEntryPolynomial {H Z U : Type*} [Fintype Z] {p : ℕ}
    (qInv : ℚ) (R : H → Z → ℚ[X]) (phase : Z → U → ZMod p)
    (h : H) (u : U) : ℚ[X] :=
  C qInv * ∑ z, R h z * X ^ (phase z u).val

theorem eval_fourierEntryPolynomial {K H Z U : Type*}
    [Field K] [CharZero K] [Fintype Z] {p : ℕ} (ω : K)
    (qInv : ℚ) (R : H → Z → ℚ[X]) (phase : Z → U → ZMod p)
    (h : H) (u : U) :
    aeval ω (fourierEntryPolynomial qInv R phase h u) =
      algebraMap ℚ K qInv * ∑ z, aeval ω (R h z) * phaseValue ω (phase z u) := by
  simp only [fourierEntryPolynomial, map_mul, aeval_C, map_sum, aeval_X_pow, phaseValue]

theorem eval_fourierEntryPolynomial_square {K H Z U : Type*}
    [Field K] [CharZero K] [Fintype Z] {p : ℕ} {ω : K}
    (hp : 0 < p) (hω : IsPrimitiveRoot ω p)
    (qInv : ℚ) (R : H → Z → ℚ[X]) (phase : Z → U → ZMod p)
    (eH : H → H) (eZ : Z ≃ Z)
    (hR : ∀ h z, aeval (ω ^ 2) (R h z) = aeval ω (R (eH h) (eZ z)))
    (hPhase : ∀ z u, phase z u + phase z u = phase (eZ z) u)
    (h : H) (u : U) :
    aeval (ω ^ 2) (fourierEntryPolynomial qInv R phase h u) =
      aeval ω (fourierEntryPolynomial qInv R phase (eH h) u) := by
  simp only [eval_fourierEntryPolynomial, hR, phaseValue_double hp hω, hPhase]
  exact congrArg (algebraMap ℚ K qInv * ·)
    (eZ.sum_comp (fun z => aeval ω (R (eH h) z) * phaseValue ω (phase z u)))

end StabilizerFlatness

#print axioms StabilizerFlatness.eval_spectrumPolynomial_square

#print axioms StabilizerFlatness.eval_fourierEntryPolynomial_square
