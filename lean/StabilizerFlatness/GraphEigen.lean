import StabilizerFlatness.GraphOverlap
import StabilizerFlatness.GraphSpread

namespace StabilizerFlatness.Binary

open scoped ComplexConjugate

set_option autoImplicit false

variable {n : ℕ} {B : Type*}

/-- The uncentered displacement with shift h and modulation M h has
eigenvalue the conjugate of the graph vector evaluated at h. -/
theorem graph_eigen (M : BinMat n) (hs : ∀ j k, M j k = M k j)
    (y h x : Bits n) :
    walsh (M.mulVec h) x * graph M y x =
      star (graph M y h) * graph M y (x + h) := by
  rw [graph_add M hs y h x, ← mul_assoc, ← mul_assoc, graph_point_unit, one_mul, mul_comm]

theorem DecodedSpread.graph_eigen_on_block (F : DecodedSpread n B) (j : B)
    (y : Bits n) {h z : Bits n} (hv : (h, z) ∈ F.block j) (x : Bits n) :
    walsh z x * graph (F.matrix j) y x =
      star (graph (F.matrix j) y h) * graph (F.matrix j) y (x + h) := by
  rw [(F.graph_iff j h z).mp hv]
  exact graph_eigen _ (F.symmetric j) y h x

/-- Casting the Walsh sign gives the same phase as the computational
representative with the primitive second root of unity. -/
theorem walsh_toComplex {ω : ℂ} (hω : IsPrimitiveRoot ω 2) (z x : Bits n) :
    GaussianInt.toComplex (walsh z x) = phaseValue ω (coordinateDot z x) := by
  have he (b : ZMod 2) : GaussianInt.toComplex (signBit b) = phaseValue ω b := by
    rw [hω.eq_neg_one_of_two_right]
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl <;>
      simp [signBit, phaseValue, show (1 : ZMod 2).val = 1 by decide]
  unfold walsh coordinateDot
  rw [map_prod]
  simp only [he]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [phaseValue]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ih, phaseValue_add (by decide) hω]

/-- Complex graph vectors with the normalization used for measurement. -/
noncomputable def normalizedGraph (M : BinMat n) (y x : Bits n) : ℂ :=
  GaussianInt.toComplex (graph M y x) / (Real.sqrt ((2 : ℝ)^n) : ℂ)

theorem normalizedGraph_orthonormal (M : BinMat n) (y z : Bits n) :
    (∑ x, conj (normalizedGraph M y x) * normalizedGraph M z x) =
      if y = z then 1 else 0 := by
  have hg := congrArg GaussianInt.toComplex (graph_orthogonal M y z)
  simp only [innerG, map_sum, map_mul, GaussianInt.toComplex_star, apply_ite
    GaussianInt.toComplex, map_pow, map_ofNat, map_zero] at hg
  simp only [normalizedGraph, map_div₀, Complex.conj_ofReal, div_mul_div_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, hg, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  split
  · exact div_self (pow_ne_zero _ two_ne_zero)
  · exact zero_div _

/-- The normalized vector is a joint eigenvector for the original block,
in the same computational convention as EigenAt with offset zero. -/
theorem DecodedSpread.normalizedGraph_eigen (F : DecodedSpread n B) {ω : ℂ}
    (hω : IsPrimitiveRoot ω 2) (j : B) (y : Bits n) (v : PhaseSpace (Fin n) 2)
    (hv : v ∈ F.block j) :
    EigenAt ω 0 (normalizedGraph (F.matrix j) y) v
      (GaussianInt.toComplex (star (graph (F.matrix j) y v.1))) := by
  intro x
  have hz : scaled 0 v.1 = 0 := by
    funext i
    exact zero_mul _
  rw [hz, add_zero, ← walsh_toComplex hω, normalizedGraph, normalizedGraph,
    ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul,
    F.graph_eigen_on_block j y (h := v.1) (z := v.2) hv x]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.graph_eigen
#print axioms StabilizerFlatness.Binary.DecodedSpread.graph_eigen_on_block
#print axioms StabilizerFlatness.Binary.normalizedGraph_orthonormal
#print axioms StabilizerFlatness.Binary.DecodedSpread.normalizedGraph_eigen
