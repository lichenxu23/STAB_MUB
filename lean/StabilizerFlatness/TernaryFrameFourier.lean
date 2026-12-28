import StabilizerFlatness.TernaryBasic
import StabilizerFlatness.Basis

namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0)

local notation "ω" => primeRoot 3

/- Every nonzero field multiplier preserves nontriviality of the character. -/
include ht in
omit [Fintype K] in
theorem trace_nondegenerate {b : K} (h : ∀ x, T (b * x) = 0) : b = 0 := by
  by_contra hb
  apply ht
  ext x
  simpa [mul_div_cancel₀ _ hb] using h (x / b)

include ht in
theorem trace_orthogonal [DecidableEq K] (b : K) :
    (∑ x, phaseValue ω (T (b * x))) =
      if b = 0 then (Fintype.card K : ℂ) else 0 := by
  let χ : AddChar K ℂ :=
    { toFun x := phaseValue ω (T (b*x))
      map_zero_eq_one' := by simp [phaseValue]
      map_add_eq_mul' x y := by
        rw [mul_add, map_add, phaseValue_add (by decide) (primeRoot_primitive 3)] }
  have hz : χ = 0 ↔ b = 0 := by
    constructor
    · intro h
      apply trace_nondegenerate T ht
      intro x
      apply phaseValue_injective (primeRoot_primitive 3)
      rw [phaseValue_zero]
      exact DFunLike.congr_fun h x
    · intro h
      ext x
      change phaseValue ω (T (b*x)) = 1
      rw [h, zero_mul, map_zero, phaseValue_zero]
  change ∑ x, χ x = _
  rw [AddChar.sum_eq_ite]
  simp only [hz]

/- Each finite-slope basis is orthonormal for the nondegenerate trace pairing. -/
include ht in
theorem ket_orthonormal [DecidableEq K] (a b d : K) :
    (∑ x, conj (ket T a b x) * ket T a d x) = if b = d then 1 else 0 := by
  have hx (x : K) : conj (chirp T a b x) * chirp T a d x =
      phaseValue ω (T ((d-b)*x)) := by
    unfold chirp C
    rw [phaseValue_conj (primeRoot_primitive 3),
      ← phaseValue_add (by decide) (primeRoot_primitive 3), ← map_neg, ← map_add]
    congr 2
    ring
  have hc : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ket, map_div₀, Complex.conj_ofReal, div_mul_div_comm, hx]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast,
    trace_orthogonal T ht]
  simp only [sub_eq_zero, eq_comm (a := d) (b := b)]
  split
  · exact mul_inv_cancel₀ hc
  · exact zero_mul _

include ht in
theorem decode_inner (a : K) (ψ φ : K → ℂ) :
    (∑ x, conj (decode T a ψ x) * decode T a φ x) =
      ∑ x, conj (ψ x) * φ x := by
  classical
  have hr := basis_resolution (ket_orthonormal T ht a)
  calc
    _ = ∑ t, ∑ x, ∑ y, (ket T a t x * conj (ket T a t y)) * (conj (ψ x) * φ y) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [decode, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hr, ite_mul]

include ht in
theorem decode_norm (a : K) (ψ : K → ℂ) :
    (∑ x, Complex.normSq (decode T a ψ x)) = ∑ x, Complex.normSq (ψ x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  simp only [Complex.normSq_eq_conj_mul_self]
  exact decode_inner T ht a ψ ψ

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.trace_orthogonal
#print axioms StabilizerFlatness.Ternary.ket_orthonormal
#print axioms StabilizerFlatness.Ternary.decode_norm
