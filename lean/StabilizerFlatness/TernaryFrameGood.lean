import StabilizerFlatness.TernaryFrameBases
import StabilizerFlatness.BinaryMeasurements

namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0)

local notation "ω" => primeRoot 3


local notation "R" => (Real.sqrt (Fintype.card K : ℝ) : ℂ)

/-- Unnormalized quadratic Fourier sum. -/
private noncomputable def gauss (b z : K) : ℂ :=
  ∑ y, phaseValue ω (T (-(b*y^2+z*y)))

private theorem double_decode (a b : K) (ψ : K → ℂ) (z : K) :
    decode T b (decode T a ψ) z =
      ∑ x, gauss T b (z+x) / R * (conj (ket T a 0 x) * ψ x) := by
  simp only [decode, gauss, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [← div_eq_mul_inv]
  simp only [ket, chirp, C, map_div₀, Complex.conj_ofReal, phaseValue_conj (primeRoot_primitive 3),
    ← mul_assoc, div_mul_div_comm]
  simp only [← phaseValue_add (by decide) (primeRoot_primitive 3), ← map_neg, ← map_add]
  congr 4
  ring

include ht in
private theorem double_decode_zero (a : K) (ψ : K → ℂ) (z : K) :
    decode T 0 (decode T a ψ) z = conj (chirp T a 0 (-z)) * ψ (-z) := by
  classical
  have hg (x : K) : gauss T 0 (z+x) = if x = -z then (Fintype.card K : ℂ) else 0 := by
    simpa only [gauss, zero_mul, zero_add, neg_mul, neg_eq_zero, add_eq_zero_iff_neg_eq, eq_comm (a := -z) (b := x)] using trace_orthogonal T ht (-(z+x))
  rw [double_decode]
  simp only [hg, ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hc : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ket, map_div₀, Complex.conj_ofReal, ← mul_assoc, div_mul_div_comm, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast, mul_comm (Fintype.card K : ℂ),
      mul_div_cancel_right₀ _ hc]

private theorem gauss_shift (b r z : K) (hr : 2*b*r = 1) :
    gauss T b z = phaseValue ω (T ((b*r^2)*z^2)) * gauss T b 0 := by
  unfold gauss
  rw [← Equiv.sum_comp (Equiv.addRight (r*z)) (fun y => phaseValue ω (T (-(b*y^2+0*y)))),
      Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← phaseValue_add (by decide) (primeRoot_primitive 3), ← map_add]
  congr 2
  change -(b*y^2+z*y) = b*r^2*z^2 + -(b*(y+r*z)^2+0*(y+r*z))
  calc
    _ = -(b*y^2+(2*b*r)*z*y) := by rw [hr, one_mul]
    _ = _ := by ring

private theorem phase_comp (d a z x : K) :
    phaseValue ω (T (d*(z+x)^2)) * conj (ket T a 0 x) =
      phaseValue ω (T (d*z^2)) * conj (ket T (a-d) (-(2*d)*z) x) := by
  simp only [ket, chirp, C, map_div₀, Complex.conj_ofReal, phaseValue_conj (primeRoot_primitive 3),
    ← mul_div_assoc]
  simp only [← phaseValue_add (by decide) (primeRoot_primitive 3), ← map_neg, ← map_add]
  congr 3
  ring

private theorem double_decode_nonzero (a b r : K) (ψ : K → ℂ) (z : K) (hr : 2*b*r = 1) :
    decode T b (decode T a ψ) z =
      gauss T b 0 / R * phaseValue ω (T ((b*r^2)*z^2)) *
      decode T (a-b*r^2) ψ (-(2*(b*r^2))*z) := by
  rw [double_decode, decode, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [gauss_shift T b r (z+x) hr]
  rw [mul_assoc (gauss T b 0 / R), ← mul_assoc (phaseValue ω (T (b*r^2*z^2))),
      ← phase_comp]
  ring

include ht in
theorem double_decode_probs {ψ : K → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (a b : K) (hb : b ≠ 0) :
    ∃ d : K, ∃ p : Equiv.Perm K, ∀ z,
      Complex.normSq (decode T b (decode T a ψ) z) = Complex.normSq (decode T d ψ (p z)) := by
  let r := (2*b)⁻¹
  have hr : 2*b*r = 1 := mul_inv_cancel₀ (mul_ne_zero field_two_ne hb)
  let d := b*r^2
  have hd : d ≠ 0 := mul_ne_zero hb (pow_ne_zero _ (inv_ne_zero (mul_ne_zero field_two_ne hb)))
  let p := Equiv.mulLeft₀ (-(2*d)) (neg_ne_zero.mpr (mul_ne_zero field_two_ne hd))
  refine ⟨a-d, p, ?_⟩
  let g := Complex.normSq (gauss T b 0 / R)
  have he (z : K) : Complex.normSq (decode T b (decode T a ψ) z) =
      g * Complex.normSq (decode T (a-d) ψ (p z)) := by
    rw [double_decode_nonzero T a b r ψ z hr, map_mul, map_mul,
      phaseValue_normSq (primeRoot_primitive 3), mul_one]
    rfl
  have hg : 1 = g := by
    have ht' := Finset.sum_congr (rfl : (Finset.univ : Finset K) = _) (fun z _ => he z)
    rw [decode_norm T ht, decode_norm T ht, hn, ← Finset.mul_sum,
      Equiv.sum_comp p (fun x => Complex.normSq (decode T (a-d) ψ x)), decode_norm T ht,
      hn, mul_one] at ht'
    exact ht'
  intro z
  rw [he, ← hg, one_mul]

include ht in
theorem decode_good {ψ : K → ℂ} (h : Good T ψ) (a : K) :
    Good T (decode T a ψ) := by
  refine ⟨(decode_norm T ht a ψ).trans h.norm, h.finite a, ?_⟩
  intro b
  by_cases hb : b = 0
  · subst b
    have he (z : K) : Complex.normSq (decode T 0 (decode T a ψ) z) =
        Complex.normSq (ψ (Equiv.neg K z)) := by
      rw [double_decode_zero T ht, map_mul, Complex.normSq_conj, chirp,
          phaseValue_normSq (primeRoot_primitive 3), one_mul]
      rfl
    refine ⟨Binary.flat_perm (Equiv.neg K) he h.comp.1, ?_⟩
    rw [Binary.supportCount_perm (Q := fun x => Complex.normSq (ψ x)) (Equiv.neg K) he]
    exact h.comp.2
  · obtain ⟨d,p,he⟩ := double_decode_probs T ht h.norm a b hb
    refine ⟨Binary.flat_perm p he (h.finite d).1, ?_⟩
    rw [Binary.supportCount_perm (Q := fun x => Complex.normSq (decode T d ψ x)) p he]
    exact (h.finite d).2

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.decode_good
