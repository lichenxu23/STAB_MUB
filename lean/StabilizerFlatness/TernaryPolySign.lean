import StabilizerFlatness.TernaryPolyBasis
import StabilizerFlatness.TernaryDigits
import StabilizerFlatness.TernaryBasic

namespace StabilizerFlatness.Ternary

set_option autoImplicit false
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K] {n : ℕ}

/-- The uniform moment bound leaves only ternary digits zero and one in
the sign polynomial. Doubling its highest positive exponent therefore
fits below the field cardinality. The corresponding moment of the square
isolates a nonzero coefficient, contradicting the constant square. -/
theorem constant_sign (hn : 1 ≤ n) (hq : Fintype.card K = 3 ^ n) {s : K → ZMod 3}
    (hs : ∀ x, s x = 1 ∨ s x = -1)
    (hm : ∀ j : ℕ, nu j < n →
      (∑ x, algebraMap (ZMod 3) K (s x) * x ^ j) = 0) :
    ∀ x, s x = s 0 := by
  classical
  let f := fun x => algebraMap (ZMod 3) K (s x)
  have hsq (x) : f x ^ 2 = 1 := by
    rcases hs x with h | h <;> simp [f, h]
  let S := Finset.univ.filter (fun i : Fin (3^n) => polyCoeff f i ≠ 0)
  have hdeg (r : Fin (3^n)) (hr : r ∈ S) : 2 * r.val < 3^n := by
    by_cases hz : r.val = 0
    · rw [hz, mul_zero]
      exact lt_trans Nat.zero_lt_one (Nat.one_lt_pow (Nat.ne_of_gt hn) (by decide))
    apply nu_full r.isLt
    have hle := nu_le (show 3^n-1-r.val < 3^n by omega)
    by_contra he
    exact poly_moment_ne hz (Finset.mem_filter.mp hr).2 (hm _ (by omega))
  have hzero (i : Fin (3^n)) (hi : polyCoeff f i ≠ 0) : i.val = 0 := by
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image S Fin.val ⟨i, hiS⟩
    by_contra hz
    have hrpos : 0 < r.val := lt_of_lt_of_le (Nat.pos_of_ne_zero hz) (hmax i hiS)
    have hr2 := hdeg r hr
    have he := square_isolation hq f r hrpos hr2 (by
      intro a b ha hb hab
      have h1 := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      have h2 := hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
    simp only [hsq, one_mul] at he
    rw [FiniteField.sum_pow_lt_card_sub_one K _ (by rw [hq]; omega), eq_neg_iff_add_eq_zero,
      zero_add] at he
    exact pow_ne_zero 2 (Finset.mem_filter.mp hr).2 he
  intro x
  apply (algebraMap (ZMod 3) K).injective
  change f x = f 0
  rw [← poly_expansion hq f x, ← poly_expansion hq f 0]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : polyCoeff f i = 0
  · rw [hi, mul_zero, mul_zero]
  · rw [hzero i hi, pow_zero, pow_zero]

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.constant_sign
