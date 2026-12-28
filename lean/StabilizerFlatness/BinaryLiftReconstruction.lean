import StabilizerFlatness.BinaryLiftBasic

namespace StabilizerFlatness.Binary

open scoped ComplexConjugate
set_option autoImplicit false

variable {n : ℕ} {B : Type*} [Fintype B]

/-- Resolving a displacement in its graph eigenbasis recovers a Walsh
coefficient of one diagonal of the projector. -/
private theorem graph_displacement (M : BinMat n) (hm : ∀ i j, M i j = M j i)
    (ψ : Bits n → ℂ) (h x : Bits n) :
    (∑ y, (bornProbability (normalizedGraph M y) ψ : ℂ) *
      GaussianInt.toComplex (graph M y x * star (graph M y (x + h)))) =
    ∑ u, (ψ u * conj (ψ (u + h))) *
      GaussianInt.toComplex (walsh (M.mulVec h) u * walsh (M.mulVec h) x) := by
  simp only [bornProbability_coe]
  symm
  apply weightedPermutation_born (Equiv.addRight h) (normalizedGraph M) ψ
    (fun u => GaussianInt.toComplex (walsh (M.mulVec h) u * walsh (M.mulVec h) x))
    (fun y => GaussianInt.toComplex (graph M y x * star (graph M y (x + h))))
    (basis_resolution (normalizedGraph_orthonormal M))
  intro y u
  have hp : graph M y x * star (graph M y (x + h)) =
      star (graph M y h) * walsh (M.mulVec h) x := by
    rw [graph_add M hm, star_mul, star_mul, walsh_star]
    calc
      _ = star (graph M y h) * walsh (M.mulVec h) x * (star (graph M y x) * graph M y x) := by
        ac_rfl
      _ = _ := by rw [graph_point_unit, mul_one]
  rw [hp, normalizedGraph, normalizedGraph, show (Equiv.addRight h) u = u + h from rfl, ← mul_div_assoc,
    ← mul_div_assoc, ← map_mul, ← map_mul]
  congr 2
  rw [mul_right_comm _ _ (graph M y u), graph_eigen M hm, mul_right_comm]

/-- For a fixed nonzero displacement, every modulation occurs once,
regardless of the choice of binary symplectic spread. -/
theorem graph_reconstruct_offdiag (F : DecodedSpread n B) (ψ : Bits n → ℂ)
    {x t : Bits n} (hxt : x ≠ t) :
    (∑ j, ∑ y, (bornProbability (normalizedGraph (F.matrix j) y) ψ : ℂ) *
      GaussianInt.toComplex (graph (F.matrix j) y x * star (graph (F.matrix j) y t))) =
    (2 : ℂ)^n * (ψ x * conj (ψ t)) := by
  let h := t - x
  have hh : h ≠ 0 := sub_ne_zero.mpr (Ne.symm hxt)
  have ht : x + h = t := add_sub_cancel _ _
  have hsum (u : Bits n) :
      (∑ j, GaussianInt.toComplex (walsh ((F.matrix j).mulVec h) u *
        walsh ((F.matrix j).mulVec h) x)) = if u = x then (2 : ℂ)^n else 0 := by
    have he : (∑ j, walsh ((F.matrix j).mulVec h) u * walsh ((F.matrix j).mulVec h) x) =
        ∑ v, walsh u v * walsh x v := by
      rw [← (Equiv.ofBijective _ (F.eval_bijective h hh)).sum_comp
        (fun v => walsh u v * walsh x v)]
      apply Finset.sum_congr rfl
      intro j _
      rw [walsh_comm _ u, walsh_comm _ x]
      rfl
    rw [← map_sum, he, walsh_orthogonal]
    split <;> simp only [map_pow, map_ofNat, map_zero]
  rw [← ht]
  simp only [fun j => graph_displacement _ (F.symmetric j) ψ h x]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hsum, mul_ite, mul_zero, Fintype.sum_ite_eq']
  rw [mul_comm]

/-- Recover the ordinary graph overlap from the normalized measurement
probability, keeping the scaling of the input vector explicit. -/
theorem scaled_graph_probability (M : BinMat n) (y : Bits n) (z : Bits n → G)
    (c : ℂ) :
    (2 : ℂ)^n * (bornProbability (normalizedGraph M y)
      (fun x => c * GaussianInt.toComplex (z x)) : ℂ) =
      (c * conj c) * GaussianInt.toComplex
        (star (innerG (graph M y) z) * innerG (graph M y) z) := by
  let s : ℂ := (Real.sqrt ((2 : ℝ)^n) : ℂ)
  have hs : s * s = (2 : ℂ)^n := by
    dsimp [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_pow,
      Complex.ofReal_ofNat]
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs
    exact pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0) hs.symm
  have hsum : s * (∑ x, conj (normalizedGraph M y x) * (c * GaussianInt.toComplex (z x))) =
      c * GaussianInt.toComplex (innerG (graph M y) z) := by
    rw [innerG, map_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [normalizedGraph, map_div₀, Complex.conj_ofReal, map_mul, GaussianInt.toComplex_star]
    rw [← mul_assoc, mul_div_cancel₀ _ hs0]
    ring
  have hconj := congrArg (starRingEnd ℂ) hsum
  have hcs : conj s = s := Complex.conj_ofReal _
  rw [map_mul, hcs, map_mul] at hconj
  rw [bornProbability_coe, bornWeight, ← hs, mul_mul_mul_comm, hsum, hconj, map_mul,
    GaussianInt.toComplex_star]
  ring

/-- Integral version of the off-diagonal reconstruction. -/
theorem graph_reconstruct_offdiag_G (F : DecodedSpread n B) (z : Bits n → G)
    {x t : Bits n} (hxt : x ≠ t) :
    (∑ j, ∑ y, (star (innerG (graph (F.matrix j) y) z) * innerG (graph (F.matrix j) y) z) *
      (graph (F.matrix j) y x * star (graph (F.matrix j) y t))) =
    (2 : G)^(2*n) * (z x * star (z t)) := by
  have hp (M : BinMat n) (y : Bits n) := scaled_graph_probability M y z 1
  simp only [map_one, one_mul] at hp
  apply GaussianInt.toComplex_injective
  simp only [map_sum]
  have h := congrArg ((2 : ℂ)^n * ·)
    (graph_reconstruct_offdiag F (fun x => GaussianInt.toComplex (z x)) hxt)
  simp only [Finset.mul_sum, ← mul_assoc, hp] at h
  simpa only [map_mul, map_pow, map_ofNat, GaussianInt.toComplex_star, two_mul, pow_add, mul_assoc] using h

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.graph_reconstruct_offdiag
#print axioms StabilizerFlatness.Binary.graph_reconstruct_offdiag_G
