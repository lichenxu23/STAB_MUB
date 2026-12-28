import StabilizerFlatness.BinaryBasic
import Mathlib.Algebra.Star.BigOperators

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

theorem signBit_add (x y : ZMod 2) : signBit (x + y) = signBit x * signBit y := by
  fin_cases x <;> fin_cases y <;> decide

theorem walsh_add (y z x : Bits n) : walsh (y + z) x = walsh y x * walsh z x := by
  simp only [walsh, Pi.add_apply, add_mul, signBit_add, Finset.prod_mul_distrib]

theorem walsh_zero (x : Bits n) : walsh 0 x = 1 := by
  simp [walsh, signBit]

theorem walsh_comm (x y : Bits n) : walsh x y = walsh y x := by
  simp only [walsh, mul_comm]

theorem walsh_star (y x : Bits n) : star (walsh y x) = walsh y x := by
  unfold walsh
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  unfold signBit
  split <;> simp

private theorem signBit_orthogonal (a b : ZMod 2) :
    (∑ t : ZMod 2, signBit (a * t) * signBit (b * t)) = if a = b then (2 : G) else 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- Orthogonality over the Gaussian integers, by factoring the sum into bits. -/
theorem walsh_orthogonal (y z : Bits n) :
    (∑ x, walsh y x * walsh z x) = if y = z then (2 : G)^n else 0 := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (t : ZMod 2) =>
    signBit (y i * t) * signBit (z i * t))]
  simp only [signBit_orthogonal]
  by_cases h : y = z
  · subst z
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Each diagonal and controlled phase has norm one. -/
theorem chirp_unit (M : BinMat n) (x : Bits n) : star (chirp M x) * chirp M x = 1 := by
  have prod_unit (f : Fin n → G) (hf : ∀ j, star (f j) * f j = 1) :
      star (∏ j, f j) * ∏ j, f j = 1 := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun j _ => hf j)
  have mul_unit (a b : G) (ha : star a * a = 1) (hb : star b * b = 1) :
      star (a * b) * (a * b) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc (star a) a b, ha, one_mul, hb]
  unfold chirp
  apply mul_unit
  · apply prod_unit
    intro j
    unfold diagPhase
    split
    · simp
    · rw [star_ii, neg_mul, ← sq, ii_sq, neg_neg]
  · apply prod_unit
    intro j
    apply prod_unit
    intro k
    unfold signBit
    split_ifs <;> simp

theorem graph_orthogonal (M : BinMat n) (y z : Bits n) :
    innerG (graph M y) (graph M z) = if y = z then (2 : G)^n else 0 := by
  rw [← walsh_orthogonal]
  unfold innerG
  apply Finset.sum_congr rfl
  intro x _
  rw [graph, graph, star_mul, walsh_star, mul_assoc, ← mul_assoc (star (chirp M x)),
    chirp_unit, one_mul]

/-- Completeness, with the dimension factor left on the diagonal. -/
theorem graph_complete (M : BinMat n) (t x : Bits n) :
    (∑ y, star (graph M y t) * graph M y x) = if t = x then (2 : G)^n else 0 := by
  calc
    _ = star (chirp M t) * chirp M x * ∑ y, walsh t y * walsh x y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [graph, graph, star_mul, walsh_star, walsh_comm y t, walsh_comm y x]
      ring
    _ = _ := by
      rw [walsh_orthogonal]
      split
      · subst t
        rw [chirp_unit, one_mul]
      · rw [mul_zero]

/-- Fourier reconstruction with no division in the Gaussian integers. -/
theorem graph_reconstruction (M : BinMat n) (f : Bits n → G) :
    ∑ y, innerG (graph M y) f • graph M y = (2 : G)^n • f := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, innerG, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ t, (∑ y, star (graph M y t) * graph M y x) * f t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      simp only [graph_complete, ite_mul, zero_mul, Fintype.sum_ite_eq']

/-- One graph basis generates all arrays divisible by the dimension. -/
theorem graph_fourier_span (M : BinMat n) (f : Bits n → G) :
    (2 : G)^n • f ∈ Submodule.span G (Set.range (graph M)) := by
  rw [← graph_reconstruction M]
  apply Submodule.sum_mem
  intro y _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.walsh_orthogonal
#print axioms StabilizerFlatness.Binary.chirp_unit
#print axioms StabilizerFlatness.Binary.graph_orthogonal
#print axioms StabilizerFlatness.Binary.graph_fourier_span
