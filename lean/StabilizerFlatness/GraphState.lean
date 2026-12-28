import StabilizerFlatness.GraphEigen
import StabilizerFlatness.PropositionS213

namespace StabilizerFlatness.Binary
open scoped ComplexConjugate
set_option autoImplicit false

variable {n : ℕ}

/-- Graph of a binary matrix in the translation and modulation coordinates. -/
def graphBlock (M : BinMat n) : Submodule (ZMod 2) (PhaseSpace (Fin n) 2) where
  carrier := {v | v.2 = M.mulVec v.1}
  zero_mem' := (M.mulVec_zero).symm
  add_mem' := by
    intro v w hv hw
    change v.2 + w.2 = M.mulVec (v.1 + w.1)
    exact (congrArg₂ (· + ·) hv hw).trans (M.mulVec_add _ _).symm
  smul_mem' c v hv := by
    change c • v.2 = M.mulVec (c • v.1)
    exact (congrArg (c • ·) hv).trans (M.mulVec_smul _ _).symm

theorem mem_graphBlock (M : BinMat n) (h z : Bits n) :
    (h, z) ∈ graphBlock M ↔ z = M.mulVec h := Iff.rfl

theorem graph_lagrangian (M : BinMat n) (hm : ∀ i j, M i j = M j i) :
    Lagrangian (graphBlock M) := by
  constructor
  · apply (lagrangian_dimension_iff_card _).mpr
    let e : (graphBlock M) ≃ Bits n :=
      { toFun := fun v => v.val.1
        invFun := fun h => ⟨(h, M.mulVec h), rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext rfl (Eq.symm v.property))
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  · rintro ⟨h, z⟩ hv ⟨k, w⟩ hw
    obtain rfl := (mem_graphBlock M h z).mp hv
    obtain rfl := (mem_graphBlock M k w).mp hw
    have ht : M.transpose = M := by ext i j; exact hm j i
    apply sub_eq_zero.mpr
    change dotProduct (M.mulVec h) k = dotProduct (M.mulVec k) h
    rw [dotProduct_comm _ h, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht]

/-- A normalized scalar multiple of a graph vector lies in a stabilizer
basis. The matrix need not be a member of the tested family. -/
theorem graph_state (M : BinMat n) (hm : ∀ i j, M i j = M j i) (y : Bits n)
    {ψ : Bits n → ℂ} (hψ : ∑ x, Complex.normSq (ψ x) = 1) (c : ℂ)
    (he : ∀ x, ψ x = c * GaussianInt.toComplex (graph M y x)) :
    IsStabilizerState ψ := by
  let b (i x : Bits n) := c * GaussianInt.toComplex (graph M i x)
  have hy : b y = ψ := funext (fun x => (he x).symm)
  have hb (i k : Bits n) : (∑ x, conj (b i x) * b k x) =
      (conj c * c) * (if i = k then (2 : ℂ)^n else 0) := by
    have hg := congrArg GaussianInt.toComplex (graph_orthogonal M i k)
    simp only [innerG, map_sum, map_mul, GaussianInt.toComplex_star, apply_ite
      GaussianInt.toComplex, map_pow, map_ofNat, map_zero] at hg
    rw [← hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [b, map_mul]
    ring
  have hn : (conj c * c) * (2 : ℂ)^n = 1 := by
    have h := hb y y
    rw [hy, if_pos rfl] at h
    rw [← h]
    change _ = Complex.ofRealHom 1
    rw [← hψ, map_sum]
    simp only [Complex.ofRealHom_eq_coe, Complex.normSq_eq_conj_mul_self]
  refine ⟨graphBlock M, b, graph_lagrangian M hm, ?_, ?_, y, hy⟩
  · intro i k
    rw [hb]
    split
    · exact hn
    · exact mul_zero _
  · rintro i ⟨h, z⟩ hv
    obtain rfl := (mem_graphBlock M h z).mp hv
    refine ⟨GaussianInt.toComplex (star (graph M i h)), ?_⟩
    intro x
    have hz : scaled 0 h = 0 := by funext j; exact zero_mul _
    have hg := congrArg GaussianInt.toComplex (graph_eigen M hm i h x)
    rw [map_mul, map_mul, walsh_toComplex (primeRoot_primitive 2)] at hg
    simp only [b, hz, add_zero]
    rw [mul_left_comm, hg, mul_left_comm]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.graph_lagrangian
#print axioms StabilizerFlatness.Binary.graph_state
