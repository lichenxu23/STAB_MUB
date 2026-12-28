import StabilizerFlatness.GraphDecoder
import StabilizerFlatness.BinaryLiftReconstruction

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ} {B : Type*} [Fintype B]

/-- The graph contribution to one matrix entry before normalization. -/
private def graphEntry (M : BinMat n) (z : Bits n → G) (x t : Bits n) : G :=
  ∑ y, (star (innerG (graph M y) z) * innerG (graph M y) z) *
    (graph M y x * star (graph M y t))

private theorem graph_norm_scale (M : BinMat n) {z : Bits n → G} (hz : z ∈ lattice n)
    (y : Bits n) :
    star (innerG (graph M y) z) * innerG (graph M y) z =
      2^n * (star (decG M z y) * decG M z y) := by
  rw [← decG_spec M hz, star_mul, star_pow, ← star_eta_mul, mul_pow]
  ac_rfl

private theorem graph_entry_diag (M : BinMat n) {z : Bits n → G} (hz : z ∈ lattice n)
    {Q : G} (hu : ∀ x, star (z x) * z x = Q) (x : Bits n) :
    graphEntry M z x x = 2^(2*n) * Q := by
  have he (y) : graph M y x * star (graph M y x) = 1 :=
    (mul_comm _ _).trans (graph_point_unit M y x)
  simp only [graphEntry, he, mul_one, graph_norm_scale M hz, ← Finset.mul_sum]
  change (2 : G)^n * innerG (decG M z) (decG M z) = _
  rw [decG_inner M hz hz, two_mul, pow_add, mul_assoc]
  simp [innerG, hu]

/-- Contract a single row against the input. Every supported outcome
contributes the same weight. A zero coefficient already contributes zero
to the linear synthesis. -/
private theorem graph_row_flat (M : BinMat n) {z : Bits n → G} (hz : z ∈ lattice n)
    {Q : G} {k : ℕ} (hk : ∀ y, decG M z y ≠ 0 →
      (k : G) * (star (decG M z y) * decG M z y) = 2^n * Q) (x : Bits n) :
    (k : G) * (∑ t, graphEntry M z x t * z t) =
      2^n * (2^(2*n) * (Q * z x)) := by
  have hrow : ∑ t, graphEntry M z x t * z t =
      ∑ y, (star (innerG (graph M y) z) * innerG (graph M y) z) *
        (innerG (graph M y) z * graph M y x) := by
    simp only [graphEntry, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [mul_comm (innerG (graph M y) z) (graph M y x)]
    rfl
  rw [hrow, Finset.mul_sum]
  calc
    _ = (2^(2*n) * Q) * ∑ y, innerG (graph M y) z * graph M y x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : decG M z y = 0
      · rw [← decG_spec M hz, hy, mul_zero, zero_mul, mul_zero, mul_zero, mul_zero]
      rw [graph_norm_scale M hz, ← mul_assoc (k : G), mul_left_comm (k : G), hk y hy,
        two_mul, pow_add, ← mul_assoc ((2 : G)^n)]
    _ = _ := by
      have hs := congrFun (graph_reconstruction M z) x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
      rw [hs]
      ac_rfl

/-- The sum of the contracted rows follows directly from the off-diagonal
reconstruction and the diagonal norm identity. -/
private theorem graph_row_total (F : DecodedSpread n B) {z : Bits n → G} (hz : z ∈ lattice n)
    {Q : G} (hu : ∀ x, star (z x) * z x = Q) (x : Bits n) :
    (∑ j, ∑ t, graphEntry (F.matrix j) z x t * z t) =
      ((Fintype.card B : G) + 2^n - 1) * (2^(2*n) * (Q * z x)) := by
  have h (t) : ∑ j, graphEntry (F.matrix j) z x t * z t =
      (1 + (if t = x then (Fintype.card B : G) - 1 else 0)) * (2^(2*n) * (Q * z x)) := by
    by_cases ht : t = x
    · subst t
      simp only [graph_entry_diag _ hz hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        if_true]
      ring
    · rw [if_neg ht, add_zero, one_mul, ← Finset.sum_mul]
      unfold graphEntry
      rw [graph_reconstruct_offdiag_G F z (Ne.symm ht), mul_assoc, mul_assoc, hu, mul_comm (z x)]
  rw [Finset.sum_comm]
  simp only [h, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_bits, Nat.cast_pow, Nat.cast_ofNat, Fintype.sum_ite_eq']
  ring

/-- Collision identity for all the graph bases together. The input has
constant squared modulus Q in computational coordinates, and each graph
table is flat with the indicated positive support size. -/
theorem collision_sum (F : DecodedSpread n B) {z : Bits n → G} (hz : z ∈ lattice n)
    {Q : G} (hQ : Q ≠ 0) (hu : ∀ x, star (z x) * z x = Q)
    (k : B → ℕ) (hp : ∀ j, 0 < k j)
    (hk : ∀ j y, decG (F.matrix j) z y ≠ 0 →
      (k j : G) * (star (decG (F.matrix j) z y) * decG (F.matrix j) z y) = 2^n * Q) :
    (∑ j, (k j : ℝ)⁻¹) * (2 : ℝ)^n = (Fintype.card B : ℝ) + 2^n - 1 := by
  let c := (2 : G)^(2*n) * (Q * z 0)
  have hc : GaussianInt.toComplex c ≠ 0 := by
    intro h
    have h' := GaussianInt.toComplex_injective (h.trans (map_zero _).symm)
    have h0 : z 0 ≠ 0 := right_ne_zero_of_mul (by rw [hu]; exact hQ)
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (mul_ne_zero hQ h0) h'
  let R (j : B) := ∑ t, graphEntry (F.matrix j) z 0 t * z t
  have hrow (j) : GaussianInt.toComplex (R j) =
      (k j : ℂ)⁻¹ * ((2 : ℂ)^n * GaussianInt.toComplex c) := by
    have h := congrArg GaussianInt.toComplex (graph_row_flat (F.matrix j) hz (hk j) 0)
    change GaussianInt.toComplex ((k j : G) * R j) = GaussianInt.toComplex ((2 : G)^n * c) at h
    rw [map_mul, map_natCast, map_mul, map_pow, map_ofNat] at h
    rw [← h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hp j)))]
  have ht := congrArg GaussianInt.toComplex (graph_row_total F hz hu 0)
  change GaussianInt.toComplex (∑ j, R j) =
    GaussianInt.toComplex (((Fintype.card B : G) + 2^n - 1) * c) at ht
  rw [map_sum, map_mul, map_sub, map_add, map_natCast, map_pow, map_ofNat, map_one] at ht
  simp only [hrow, ← Finset.sum_mul] at ht
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one]
  apply mul_right_cancel₀ hc
  rw [mul_assoc]
  exact ht

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.collision_sum
