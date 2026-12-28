import StabilizerFlatness.TernaryPolySign

namespace StabilizerFlatness.Ternary

set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

/-- The enhanced moments exclude all exponents with a digit two
except for isolated twos, whose digit sum is already at most two. -/
private theorem high_weight_digits (hn : 1 ≤ n)
    (f : K → K) (hm : ∀ j : ℕ, nu j < n - 1 ∨ (nu j = n - 1 ∧ hasOne j) →
      (∑ x, f x * x ^ j) = 0)
    {i : Fin (3^n)} (hi : polyCoeff f i ≠ 0) (hw : 2 < weight i.val) :
    nu (3^n - 1 - i.val) = n := by
  have hpos : i.val ≠ 0 := by
    intro h
    simp [h] at hw
  have hne := poly_moment_ne hpos hi
  have h₁ : n - 1 ≤ nu (3^n - 1 - i.val) :=
    le_of_not_gt fun h => hne (hm _ (Or.inl h))
  have h₂ (ho : hasOne (3^n - 1 - i.val)) : n ≤ nu (3^n - 1 - i.val) := by
    by_contra h
    exact hne (hm _ (Or.inr ⟨by omega, ho⟩))
  rcases nu_split i.isLt h₁ h₂ with h | ⟨k, _, he⟩
  · exact h
  · rw [he, weight_two_pow] at hw
    exact (lt_irrefl _ hw).elim

/-- Maximal digit sum removes the need to separate a trace polynomial.
If the maximal weight m exceeds two, an exponent r attaining m has
only zero and one digits. A pair contributing to the moment at 2r has
weight sum at least 2m, even if the exponent wraps by the field period.
Thus both members have weight m, so neither can have a digit two.
Their sum is carry free and only the pair (r,r) can contribute. -/
theorem phase_weight_le_two (hn : 1 ≤ n) (hq : Fintype.card K = 3^n) (f : K → K)
    (hm : ∀ j : ℕ, nu j < n - 1 ∨ (nu j = n - 1 ∧ hasOne j) →
      (∑ x, f x * x ^ j) = 0)
    (h2 : ∀ j : ℕ, nu j < n - 2 → (∑ x, f x ^ 2 * x ^ j) = 0)
    (i : Fin (3^n)) (hi : polyCoeff f i ≠ 0) : weight i.val ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun i : Fin (3^n) => polyCoeff f i ≠ 0)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨r, hr, hmax⟩ :=
    Finset.exists_max_image S (fun l => weight l.val) ⟨i, hiS⟩
  apply le_trans (hmax i hiS)
  by_contra! hbig
  have hrpos : 0 < r.val := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hbig
  have hrc := (Finset.mem_filter.mp hr).2
  have hfr := high_weight_digits hn f hm hrc hbig
  have hr2 := nu_full r.isLt hfr
  obtain ⟨hnu, hw₂⟩ := nu_double r.isLt hfr
  have he := square_isolation hq f r hrpos hr2 (by
    intro s t hs ht hsum
    have hs₁ := hmax s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    have ht₁ := hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    have hs₂ : weight (2 * r.val) ≤ weight s.val + weight t.val := by
      apply le_trans _ (weight_add s.val t.val)
      rcases hsum with he | he
      · exact le_of_eq (congrArg weight he.symm)
      · rw [he]
        exact weight_wrap hr2
    have hfs := high_weight_digits hn f hm hs (by omega)
    have hft := high_weight_digits hn f hm ht (by omega)
    have hs₃ := nu_full s.isLt hfs
    have ht₃ := nu_full t.isLt hft
    obtain ⟨es, et⟩ := nu_unique r.isLt s.isLt t.isLt hfr hfs hft (by omega)
    exact ⟨Fin.ext es, Fin.ext et⟩)
  rw [h2 _ (by omega), eq_neg_iff_add_eq_zero, zero_add] at he
  exact pow_ne_zero 2 hrc he

variable [Algebra (ZMod 3) K] [CharP K 3]

/-- The phase has affine first differences. The square moments are only
needed for the original phase, without subtracting a quadratic chirp. -/
theorem phase_quadratic (hn : 1 ≤ n) (hq : Fintype.card K = 3^n) (f : K → ZMod 3)
    (hm : ∀ j : ℕ, nu j < n - 1 ∨ (nu j = n - 1 ∧ hasOne j) →
      (∑ x, algebraMap (ZMod 3) K (f x) * x ^ j) = 0)
    (h2 : ∀ j : ℕ, nu j < n - 2 →
      (∑ x, algebraMap (ZMod 3) K (f x ^ 2) * x ^ j) = 0) :
    Quadratic f := by
  let g (x : K) := algebraMap (ZMod 3) K (f x)
  have hsq (j) (hj : nu j < n - 2) : (∑ x, g x ^ 2 * x ^ j) = 0 := by
    simpa only [g, map_pow] using h2 j hj
  intro a x y
  apply (algebraMap (ZMod 3) K).injective
  simp only [map_sub, map_add]
  change g (x+y+a) - g (x+y) = (g (x+a) - g x) + (g (y+a) - g y) - (g a - g 0)
  simp only [← poly_expansion hq g, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : polyCoeff g i = 0
  · simp [hi]
  rcases weight_small i.isLt (phase_weight_le_two hn hq g hm hsq i hi) with
    h | ⟨j, _, h⟩ | ⟨j, _, k, _, h⟩
  · simp [h]
  · simp only [h, add_pow_char_pow, zero_pow (pow_ne_zero j (by decide : (3 : ℕ) ≠ 0))]
    ring
  · simp only [h, pow_add, add_pow_char_pow,
      zero_pow (pow_ne_zero j (by decide : (3 : ℕ) ≠ 0))]
    ring

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.phase_weight_le_two
#print axioms StabilizerFlatness.Ternary.phase_quadratic
