import StabilizerFlatness.Polarization
import Mathlib.Algebra.Star.BigOperators

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

/-- Multiplying a chirp by a Walsh sign preserves unit norm. -/
theorem graph_point_unit (M : BinMat n) (y x : Bits n) :
    star (graph M y x) * graph M y x = 1 := by
  rw [graph, star_mul, walsh_star, mul_assoc, ← mul_assoc (star (chirp M x)), chirp_unit,
    one_mul, ← walsh_add]
  have h : y + y = 0 := by
    funext i
    change y i + y i = 0
    exact (show ∀ t : ZMod 2, t + t = 0 by decide) (y i)
  rw [h, walsh_zero]

/-- Index pairs of points by the first point and the difference. -/
private theorem sum_correlation (f : Bits n → G) :
    star (∑ x, f x) * (∑ x, f x) = ∑ h, ∑ x, star (f x) * f (x + h) := by
  rw [star_sum, Finset.sum_mul, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  exact congrArg (star (f x) * ·) (Equiv.sum_comp (Equiv.addLeft x) f).symm

/-- For two symmetric graph matrices with disjoint graphs away from zero,
all nonzero shifts give zero correlation by Walsh orthogonality. This is
the unnormalized mutually unbiased overlap in the Gaussian integers. -/
theorem graph_overlap (M N : BinMat n) (hm : ∀ j k, M j k = M k j)
    (hn : ∀ j k, N j k = N k j) (hd : ∀ h : Bits n, M.mulVec h = N.mulVec h → h = 0)
    (y z : Bits n) :
    star (innerG (graph M y) (graph N z)) * innerG (graph M y) (graph N z) = (2 : G)^n := by
  let f (x : Bits n) := star (graph M y x) * graph N z x
  have hunit (x) : star (f x) * f x = 1 := by
    dsimp only [f]
    rw [star_mul, star_star]
    calc
      _ = (star (graph M y x) * graph M y x) * (star (graph N z x) * graph N z x) := by
        ac_rfl
      _ = 1 := by rw [graph_point_unit, graph_point_unit, one_mul]
  have hshift (h x) : star (f x) * f (x + h) =
      f h * (walsh (M.mulVec h) x * walsh (N.mulVec h) x) := by
    have hadd : f (x + h) = f x * (f h * (walsh (M.mulVec h) x * walsh (N.mulVec h) x)) := by
      dsimp only [f]
      rw [graph_add M hm, graph_add N hn, star_mul, star_mul, walsh_star]
      ac_rfl
    rw [hadd, ← mul_assoc, hunit, one_mul]
  change star (∑ x, f x) * (∑ x, f x) = _
  rw [sum_correlation, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [add_zero, hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_bits, Nat.cast_pow, Nat.cast_ofNat]
  · intro h _ hh
    simp only [hshift, ← Finset.mul_sum, walsh_orthogonal, if_neg (mt (hd h) hh), mul_zero]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.graph_point_unit
#print axioms StabilizerFlatness.Binary.graph_overlap
