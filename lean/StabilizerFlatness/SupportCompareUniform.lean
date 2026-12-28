import StabilizerFlatness.GraphOverlap
import StabilizerFlatness.SupportCompareSelector
import StabilizerFlatness.GraphDecoder

namespace StabilizerFlatness.Binary

set_option autoImplicit false
variable {n : ℕ}

private theorem graph_sum_norm (M : BinMat n) (hm : ∀ j k, M j k = M k j) (y : Bits n) :
    star (∑ x, graph M y x) * (∑ x, graph M y x) =
      ∑ h, graph M y h * (if M.mulVec h = 0 then (2 : G)^n else 0) := by
  calc
    _ = ∑ h, ∑ x, star (graph M y x) * graph M y (x + h) := by
      rw [star_sum, Finset.sum_mul, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      exact congrArg (star (graph M y x) * ·)
        (Equiv.sum_comp (Equiv.addLeft x) (graph M y)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      rw [← walsh_orthogonal (M.mulVec h) 0, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [graph_add M hm, walsh_zero, mul_one, ← mul_assoc, mul_left_comm _ (graph M y h),
        graph_point_unit, mul_one]

private theorem graph_sum_trivial (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {y : Bits n} (hy : ∑ x, graph M y x ≠ 0) (h : Bits n) (hh : M.mulVec h = 0) :
    graph M y h = 1 := by
  apply mul_right_cancel₀ hy
  rw [one_mul, Finset.mul_sum]
  have e := Equiv.sum_comp (Equiv.addRight h) (graph M y)
  change (∑ x, graph M y (x + h)) = _ at e
  simpa only [graph_add M hm y h, hh, walsh_zero, mul_one] using e

private theorem graph_sum_eq (M : BinMat n) (y : Bits n) :
    star (∑ x, graph M y x) = η ^ n * decG M 1 y := by
  rw [decG_spec _ (lattice_one _)]
  simp only [star_sum, innerG, Pi.one_apply, mul_one]

private theorem graph_sum_ne (M : BinMat n) {y : Bits n} (hy : decG M 1 y ≠ 0) :
    ∑ x, graph M y x ≠ 0 := by
  intro h
  have he := graph_sum_eq M y
  rw [h, star_zero] at he
  exact mul_ne_zero (pow_ne_zero _ eta_ne_zero) hy he.symm

/-- A nonzero coefficient forces the graph phase to be trivial on the
kernel. The converse condition on a second label gives equal squared
magnitudes, including nonvanishing at that label. -/
private theorem graph_same_norm (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {u v : Bits n} (hu : decG M 1 u ≠ 0)
    (hv : ∀ h, M.mulVec h = 0 → graph M v h = 1) :
    star (decG M 1 v) * decG M 1 v = star (decG M 1 u) * decG M 1 u := by
  have he : star (∑ x, graph M v x) * (∑ x, graph M v x) =
      star (∑ x, graph M u x) * (∑ x, graph M u x) := by
    rw [graph_sum_norm M hm, graph_sum_norm M hm]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : M.mulVec h = 0
    · rw [hv h hh, graph_sum_trivial M hm (graph_sum_ne M hu) h hh]
    · rw [if_neg hh, mul_zero, mul_zero]
  have hh (y : Bits n) : star (∑ x, graph M y x) * (∑ x, graph M y x) =
      (2 : G)^n * (star (decG M 1 y) * decG M 1 y) := by
    have hs := congrArg star (graph_sum_eq M y)
    rw [star_star, star_mul, star_pow] at hs
    rw [graph_sum_eq, hs, ← star_eta_mul, mul_pow]
    ac_rfl
  rw [hh, hh] at he
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) he

/-- The support of the decoded constant vector is affine for every
symmetric binary graph. This follows from the phase on the kernel. -/
theorem uniform_affine (M : BinMat n) (hm : ∀ j k, M j k = M k j) :
    AffineBits (Finset.univ.filter (fun y => decG M 1 y ≠ 0)) := by
  intro u hu v hv w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv hw ⊢
  have htriv (h) (hh : M.mulVec h = 0) : graph M (u + v + w) h = 1 := by
    have hu' := graph_sum_trivial M hm (graph_sum_ne M hu) h hh
    have hv' := graph_sum_trivial M hm (graph_sum_ne M hv) h hh
    have hw' := graph_sum_trivial M hm (graph_sum_ne M hw) h hh
    have hmul : graph M (u + v + w) h = graph M u h * star (graph M v h) * graph M w h := by
      simp only [graph, walsh_add, star_mul, walsh_star]
      calc
        _ = chirp M h * (walsh u h * walsh v h * walsh w h) *
            (star (chirp M h) * chirp M h) := by rw [chirp_unit, mul_one]
        _ = _ := by ac_rfl
    rw [hmul, hu', hv', hw', star_one, mul_one, mul_one]
  have he := graph_same_norm M hm hu htriv
  intro hz
  rw [hz, mul_zero] at he
  exact mul_ne_zero (star_ne_zero.mpr hu) hu he.symm

/-- Each nonzero decoded entry of the constant vector has squared
magnitude equal to the dimension divided by the support size. -/
theorem uniform_flat (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    (u : Bits n) (hu : decG M 1 u ≠ 0) :
    ((Finset.univ.filter (fun y => decG M 1 y ≠ 0)).card : G) *
      (star (decG M 1 u) * decG M 1 u) = 2^n := by
  have hdec := decG_inner M (lattice_one n) (lattice_one n)
  calc
    _ = ∑ _y ∈ Finset.univ.filter (fun y => decG M 1 y ≠ 0),
          star (decG M 1 u) * decG M 1 u := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ y ∈ Finset.univ.filter (fun y => decG M 1 y ≠ 0),
          star (decG M 1 y) * decG M 1 y := by
      apply Finset.sum_congr rfl
      intro y hy
      exact (graph_same_norm M hm hu
        (graph_sum_trivial M hm (graph_sum_ne M (Finset.mem_filter.mp hy).2))).symm
    _ = innerG (decG M 1) (decG M 1) := by
      apply Finset.sum_filter_of_ne
      intro y _ hne h
      exact hne (by rw [h, mul_zero])
    _ = _ := by
      rw [hdec]
      simp [innerG]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.uniform_affine
#print axioms StabilizerFlatness.Binary.uniform_flat
