import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.FieldTheory.Finite.Basic

namespace StabilizerFlatness.Ternary

set_option autoImplicit false
noncomputable section

variable {K : Type} [Field K] [Fintype K] {q : ℕ}

/-- The zero exponent contributes the field cardinality, which is zero
in the field. For positive exponents we may sum only over units. -/
private theorem power_sum (hq : Fintype.card K = q) (d : ℕ) :
    (∑ x : K, x ^ d) = if d ≠ 0 ∧ q - 1 ∣ d then -1 else 0 := by
  by_cases hd : d = 0
  · simp [hd]
  classical
  have hu : (∑ x : Kˣ, (x : K) ^ d) = ∑ x : K, x ^ d := by
    apply Fintype.sum_of_injective (fun x : Kˣ => (x : K)) Units.val_injective
    · intro x hx
      have he : x = 0 := by
        by_contra h
        exact hx ⟨Units.mk0 x h, rfl⟩
      exact he.symm ▸ zero_pow hd
    · intro x
      rfl
  rw [← hu, FiniteField.sum_pow_units, hq]
  simp only [hd, ne_eq, not_false_eq_true, true_and]

/-- Coefficients of the polynomial representative of degree below q.
The constant coefficient uses the value at zero. -/
def polyCoeff (f : K → K) (i : Fin q) : K :=
  if i.val = 0 then f 0 else -(∑ x, f x * x ^ (q - 1 - i.val))

/-- Power sums certify both directions of interpolation. The coefficient
matrix is a left inverse to the evaluation matrix and hence a right
inverse, since their index types have equal cardinality. -/
theorem poly_expansion (hq : Fintype.card K = q) (f : K → K) (x : K) :
    (∑ i : Fin q, x ^ i.val * polyCoeff f i) = f x := by
  classical
  let A : Matrix (Fin q) K K := Matrix.of fun i t =>
    if i.val = 0 then (if t = 0 then 1 else 0) else -(t ^ (q - 1 - i.val))
  let B : Matrix K (Fin q) K := Matrix.of fun t i => t ^ i.val
  have hAB : A * B = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i.val = 0
    · simp only [A, B, Matrix.of_apply, if_pos hi, ite_mul, one_mul, zero_mul,
        Fintype.sum_ite_eq']
      by_cases hj : j.val = 0
      · rw [hj, pow_zero, if_pos (Fin.ext (hi.trans hj.symm))]
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        rw [zero_pow hj, if_neg hne]
    simp only [A, B, Matrix.of_apply, if_neg hi, neg_mul, ← pow_add, Finset.sum_neg_distrib,
      power_sum hq]
    by_cases hij : i = j
    · subst j
      have he : q - 1 - i.val + i.val = q - 1 := by omega
      rw [he, if_pos ⟨by omega, dvd_refl _⟩, neg_neg, if_pos rfl]
    · have hn : ¬ (q - 1 - i.val + j.val ≠ 0 ∧ q - 1 ∣ q - 1 - i.val + j.val) := by
        rintro ⟨h, h'⟩
        have he := Nat.eq_of_dvd_of_lt_two_mul h h' (by omega)
        exact hij (Fin.ext (by omega))
      rw [if_neg hn, neg_zero, if_neg hij]
  have hBA : B * A = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq hq).symm).mp hAB
  have hA : A.mulVec f = polyCoeff f := by
    funext i
    by_cases hi : i.val = 0
    · simp [A, Matrix.mulVec, dotProduct, polyCoeff, hi]
    · simp only [A, Matrix.mulVec, dotProduct, polyCoeff, Matrix.of_apply, if_neg hi,
        mul_neg, Finset.sum_neg_distrib, mul_comm]
  change B.mulVec (polyCoeff f) x = _
  rw [← hA, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]

/-- A nonzero coefficient at positive degree d forces the corresponding
moment at exponent q−1−d to be nonzero. -/
theorem poly_moment_ne {f : K → K} {i : Fin q}
    (hi : i.val ≠ 0) (hc : polyCoeff f i ≠ 0) :
    (∑ x, f x * x ^ (q - 1 - i.val)) ≠ 0 := by
  rw [polyCoeff, if_neg hi, neg_ne_zero] at hc
  exact hc

private theorem square_expansion (hq : Fintype.card K = q) (f : K → K) (j : ℕ) :
    (∑ x, f x ^ 2 * x ^ j) = ∑ s : Fin q, ∑ t : Fin q,
      (polyCoeff f s * polyCoeff f t) * ∑ x : K, x ^ (s.val + t.val + j) := by
  calc
    _ = ∑ x, ∑ s : Fin q, ∑ t : Fin q,
        (polyCoeff f s * polyCoeff f t) * x ^ (s.val + t.val + j) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← poly_expansion hq f x, sq, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [pow_add, pow_add]
      ac_rfl
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- At twice a positive exponent r, a term of the square contributes
only if its exponents add to 2r or 2r+q−1. If only the diagonal pair is
possible, the corresponding moment equals minus the squared coefficient. -/
theorem square_isolation (hq : Fintype.card K = q) (f : K → K) (r : Fin q)
    (hr : 0 < r.val) (hr2 : 2 * r.val < q)
    (hisol : ∀ s t : Fin q, polyCoeff f s ≠ 0 → polyCoeff f t ≠ 0 →
      (s.val + t.val = 2 * r.val ∨ s.val + t.val = 2 * r.val + (q - 1)) →
      s = r ∧ t = r) :
    (∑ x, f x ^ 2 * x ^ (q - 1 - 2 * r.val)) = -(polyCoeff f r ^ 2) := by
  let j := q - 1 - 2 * r.val
  have hz (s t : Fin q) (h : ¬ (s = r ∧ t = r)) :
      (polyCoeff f s * polyCoeff f t) * (∑ x : K, x ^ (s.val + t.val + j)) = 0 := by
    rw [power_sum hq]
    by_cases hs : polyCoeff f s = 0
    · rw [hs, zero_mul, zero_mul]
    by_cases ht : polyCoeff f t = 0
    · rw [ht, mul_zero, zero_mul]
    split
    · next he =>
        obtain ⟨he, hd⟩ := he
        exfalso
        apply h
        apply hisol s t hs ht
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero he) hd
        by_cases hsmall : s.val + t.val + j = q - 1
        · left; omega
        have hdiv := Nat.dvd_sub hd (dvd_refl (q - 1))
        have heq := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
        right; omega
    · exact mul_zero _
  rw [square_expansion hq f, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · rw [power_sum hq, show r.val + r.val + (q - 1 - 2 * r.val) = q - 1 by omega,
        if_pos ⟨by omega, dvd_refl _⟩, mul_neg_one, sq]
    · exact fun t _ ht => hz r t (fun h => ht h.2)
  · exact fun s _ hs => Finset.sum_eq_zero (fun t _ => hz s t (fun h => hs h.1))

end
end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.poly_expansion
#print axioms StabilizerFlatness.Ternary.square_isolation
