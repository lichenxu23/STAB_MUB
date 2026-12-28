import StabilizerFlatness.BinaryBasic
import StabilizerFlatness.SpreadCount

namespace StabilizerFlatness.Binary

set_option autoImplicit false

/-- A binary symplectic spread with the computational (vertical) class removed.
The remaining Lagrangians partition all labels with a nonzero shift. -/
structure DecodedSpread (n : ℕ) (B : Type*) where
  block : B → Submodule (ZMod 2) (PhaseSpace (Fin n) 2)
  lagrangian : ∀ j, Lagrangian (block j)
  vertical : ∀ j (z : Bits n), (0, z) ∈ block j → z = 0
  partition : ∀ h z : Bits n, h ≠ 0 → ∃! j, (h, z) ∈ block j

namespace DecodedSpread

variable {n : ℕ} {B : Type*} (F : DecodedSpread n B)

/-- Projection of a nonvertical block onto shifts is injective by transversality
and surjective by the Lagrangian dimension. -/
noncomputable def projectEquiv (j : B) : F.block j ≃ₗ[ZMod 2] Bits n := by
  classical
  let p := (LinearMap.fst (ZMod 2) (Bits n) (Bits n)).comp (F.block j).subtype
  refine LinearEquiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨?_, ?_⟩)
  · rintro ⟨⟨h, z⟩, hz⟩ ⟨⟨k, w⟩, hw⟩ he
    change h = k at he
    subst k
    have hd := (F.block j).sub_mem hz hw
    rw [Prod.mk_sub_mk, sub_self] at hd
    exact Subtype.ext (Prod.ext rfl (sub_eq_zero.mp (F.vertical j _ hd)))
  · have hc : Nat.card (F.block j) = Nat.card (Bits n) := lagrangian_card (F.lagrangian j)
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc

/-- The matrix of the phase component as a linear function of the shift. -/
noncomputable def matrix (j : B) : BinMat n :=
  LinearMap.toMatrix' ((LinearMap.snd (ZMod 2) (Bits n) (Bits n)).comp
    ((F.block j).subtype.comp (F.projectEquiv j).symm.toLinearMap))

theorem graph_iff (j : B) (h z : Bits n) :
    (h, z) ∈ F.block j ↔ z = (F.matrix j).mulVec h := by
  rw [matrix, LinearMap.toMatrix'_mulVec]
  change _ ↔ z = ((F.projectEquiv j).symm h).val.2
  constructor
  · intro hz
    exact congrArg (fun v : F.block j => v.val.2)
      ((F.projectEquiv j).symm_apply_apply ⟨(h, z), hz⟩).symm
  · intro hz
    have hh : ((F.projectEquiv j).symm h).val.1 = h := (F.projectEquiv j).apply_symm_apply h
    have he : ((F.projectEquiv j).symm h).val = (h, z) := Prod.ext hh hz.symm
    rw [← he]
    exact ((F.projectEquiv j).symm h).property

/-- Isotropy on pairs of coordinate shifts gives symmetry entry by entry. -/
theorem symmetric (j : B) (k l : Fin n) : F.matrix j k l = F.matrix j l k := by
  have hm (i : Fin n) : (Pi.single i 1, (F.matrix j).col i) ∈ F.block j :=
    (F.graph_iff j _ _).mpr ((F.matrix j).mulVec_single_one i).symm
  have hs := (F.lagrangian j).2 _ (hm l) _ (hm k)
  simpa [symp, coordinateDot, Pi.single_apply, Matrix.col, sub_eq_zero] using hs

/-- Distinct blocks have a common image only at zero for the same shift. -/
theorem disjoint (j k : B) (hjk : j ≠ k) (h : Bits n) :
    (F.matrix j).mulVec h = (F.matrix k).mulVec h → h = 0 := by
  intro he
  by_contra hh
  exact hjk ((F.partition h _ hh).unique ((F.graph_iff j _ _).mpr rfl)
    ((F.graph_iff k _ _).mpr he))

/-- At any fixed nonzero shift, the resulting phase labels enumerate all bit strings. -/
theorem eval_bijective (h : Bits n) (hh : h ≠ 0) :
    Function.Bijective (fun j => (F.matrix j).mulVec h) := by
  constructor
  · intro j k he
    by_contra hjk
    exact hh (F.disjoint j k hjk h he)
  · intro z
    obtain ⟨j, hj⟩ := (F.partition h z hh).exists
    exact ⟨j, ((F.graph_iff j h z).mp hj).symm⟩

include F in
theorem count [Fintype B] (hn : 1 ≤ n) : Fintype.card B = 2 ^ n := by
  let i : Fin n := ⟨0, hn⟩
  have hh : (Pi.single i 1 : Bits n) ≠ 0 := by
    intro he
    have hi := congrFun he i
    simp at hi
  exact (Fintype.card_congr (Equiv.ofBijective _ (F.eval_bijective _ hh))).trans (card_bits n)

end DecodedSpread

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.DecodedSpread.graph_iff
#print axioms StabilizerFlatness.Binary.DecodedSpread.symmetric
#print axioms StabilizerFlatness.Binary.DecodedSpread.disjoint
#print axioms StabilizerFlatness.Binary.DecodedSpread.count
