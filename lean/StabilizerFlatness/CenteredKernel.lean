import StabilizerFlatness.CyclotomicTransfer
import StabilizerFlatness.ComputationalFourier
import Mathlib.Tactic.Ring

namespace StabilizerFlatness

open Polynomial
open scoped BigOperators

set_option autoImplicit false

abbrev Labels (ι : Type*) (p : ℕ) := ι → ZMod p

def scaled {ι : Type*} {p : ℕ} (a : ZMod p) (x : Labels ι p) : Labels ι p :=
  fun i => a * x i

def doubleEquiv {ι : Type*} {p : ℕ} (half : ZMod p) (hh : half + half = 1) :
    Labels ι p ≃ Labels ι p where
  toFun x := x + x
  invFun x := scaled half x
  left_inv x := by
    funext i
    change half * (x i + x i) = x i
    rw [mul_add, ← add_mul, hh, one_mul]
  right_inv x := by
    funext i
    change half * x i + half * x i = x i
    rw [← add_mul, hh, one_mul]

def centeredSpectrum {K ι : Type*} [Field K] [Fintype ι] {p : ℕ}
    [Fintype (Labels ι p)] (ω : K) (half : ZMod p)
    (ρ : Labels ι p → Labels ι p → K) (h z : Labels ι p) : K :=
  ∑ u, ρ (u - scaled half h) (u + scaled half h) * phaseValue ω (coordinateDot z u)

private theorem dot_double {ι : Type*} [Fintype ι] {p : ℕ} (z u : Labels ι p) :
    coordinateDot (z + z) (-u) = coordinateDot z (-u) + coordinateDot z (-u) := by
  simp only [coordinateDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem eval_centeredKernel {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {p : ℕ}
    [Fintype (Labels ι p)] (hp : 0 < p) {ω : K} (hω : IsPrimitiveRoot ω p)
    (half : ZMod p) (ρ : Labels ι p → Labels ι p → K)
    (R : Labels ι p → Labels ι p → ℚ[X])
    (hR : ∀ h z, aeval ω (R h z) = centeredSpectrum ω half ρ h z)
    (h u : Labels ι p) :
    aeval ω (fourierEntryPolynomial ((Fintype.card (Labels ι p) : ℚ)⁻¹)
      R (fun z u => coordinateDot z (-u)) h u) =
      ρ (u - scaled half h) (u + scaled half h) := by
  rw [eval_fourierEntryPolynomial]
  simp only [hR, centeredSpectrum]
  rw [coordinate_fourier_inversion hp hω (fun v => ρ (v - scaled half h) (v + scaled half h))]
  have hcard : (Fintype.card (Labels ι p) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [map_inv₀, map_natCast, mul_left_comm, inv_mul_cancel₀ hcard, mul_one]

/-- The odd-prime proof's rearranged kernel has rank at most one.
The spectral input here consists of the evaluated rational character sums
at both roots; this theorem does not assume a Galois action on the kernel. -/
theorem centeredKernel_minors {K ι : Type*} [Field K] [CharZero K] [Fintype ι] {p : ℕ}
    [Fintype (Labels ι p)] (hp : 0 < p) (hodd : Nat.Coprime 2 p)
    {ω : K} (hω : IsPrimitiveRoot ω p)
    (half : ZMod p) (hh : half + half = 1) (ρ : Labels ι p → Labels ι p → K)
    (R : Labels ι p → Labels ι p → ℚ[X])
    (hR : ∀ h z, aeval ω (R h z) = centeredSpectrum ω half ρ h z)
    (hR₂ : ∀ h z, aeval (ω ^ 2) (R h z) = aeval ω (R (h + h) (z + z)))
    (hρ : VanishingMinors ρ) :
    VanishingMinors (fun x y : Labels ι p =>
      ρ (x - scaled half (y - x)) (y + scaled half (y - x))) := by
  let P (h u : Labels ι p) : ℚ[X] :=
    fourierEntryPolynomial ((Fintype.card (Labels ι p) : ℚ)⁻¹)
      R (fun z u => coordinateDot z (-u)) h u
  let F (x y : Labels ι p) := P (y - x) (x + scaled half (y - x))
  have hP (h u : Labels ι p) :
      aeval ω (P h u) = ρ (u - scaled half h) (u + scaled half h) :=
    eval_centeredKernel hp hω half ρ R hR h u
  have hF (x y : Labels ι p) : aeval ω (F x y) = ρ x y := by
    dsimp [F]
    rw [hP, add_sub_cancel_right]
    congr 1
    funext i
    change x i + half * (y i - x i) + half * (y i - x i) = y i
    rw [add_assoc, ← add_mul, hh, one_mul]
    ring
  have hF₂ (x y : Labels ι p) : aeval (ω ^ 2) (F x y) =
      ρ (x - scaled half (y - x)) (y + scaled half (y - x)) := by
    dsimp [F]
    have heval (h u : Labels ι p) : aeval (ω ^ 2) (P h u) = aeval ω (P (h + h) u) :=
      eval_fourierEntryPolynomial_square hp hω _ R _ (fun h => h + h)
        (doubleEquiv half hh) hR₂ (fun z u => (dot_double z u).symm) h u
    rw [heval, hP]
    congr 1 <;> funext i
    · change x i + half * (y i - x i) - half * ((y i - x i) + (y i - x i)) =
        x i - half * (y i - x i)
      ring
    · change x i + half * (y i - x i) + half * ((y i - x i) + (y i - x i)) =
        y i + half * (y i - x i)
      have hxy : half * (y i - x i) + half * (y i - x i) = y i - x i := by
        rw [← add_mul, hh, one_mul]
      rw [mul_add, hxy]
      ring
  have hm : VanishingMinors (fun x y => aeval ω (F x y)) := by
    intro i i' j j'
    simpa only [hF] using hρ i i' j j'
  have hm₂ := root_squaring_minors hp hω hodd F hm
  intro i i' j j'
  simpa only [hF₂] using hm₂ i i' j j'

/-- Bridge from two character evaluations in the same stabilizer basis.
The two hypotheses are spectral identities with the same rational weights.
They are not an assumption of any field-map covariance. -/
theorem centeredKernel_minors_of_rational_spectra {K ι A : Type*}
    [Field K] [CharZero K] [Fintype ι] [Fintype A] {p : ℕ}
    [Fintype (Labels ι p)] (hp : 0 < p) (hodd : Nat.Coprime 2 p)
    {ω : K} (hω : IsPrimitiveRoot ω p)
    (half : ZMod p) (hh : half + half = 1) (ρ : Labels ι p → Labels ι p → K)
    (weight : Labels ι p → Labels ι p → A → ℚ)
    (exp : Labels ι p → Labels ι p → A → ZMod p)
    (h₁ : ∀ h z, centeredSpectrum ω half ρ h z =
      ∑ a, algebraMap ℚ K (weight h z a) * phaseValue ω (exp h z a))
    (h₂ : ∀ h z, centeredSpectrum ω half ρ (h + h) (z + z) =
      ∑ a, algebraMap ℚ K (weight h z a) * phaseValue ω (exp h z a + exp h z a))
    (hρ : VanishingMinors ρ) :
    VanishingMinors (fun x y : Labels ι p =>
      ρ (x - scaled half (y - x)) (y + scaled half (y - x))) := by
  let R h z := spectrumPolynomial (weight h z) (exp h z)
  have hR h z : aeval ω (R h z) = centeredSpectrum ω half ρ h z := by
    rw [h₁]
    exact eval_spectrumPolynomial ω _ _
  have hR₂ h z : aeval (ω ^ 2) (R h z) = aeval ω (R (h + h) (z + z)) := by
    rw [hR, h₂]
    exact eval_spectrumPolynomial_square hp hω _ _
  exact centeredKernel_minors hp hodd hω half hh ρ R hR hR₂ hρ

end StabilizerFlatness

#print axioms StabilizerFlatness.centeredKernel_minors

#print axioms StabilizerFlatness.centeredKernel_minors_of_rational_spectra
