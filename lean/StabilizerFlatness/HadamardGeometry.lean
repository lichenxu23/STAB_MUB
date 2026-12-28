import StabilizerFlatness.SwapLabel
import StabilizerFlatness.GraphState

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}
local notation "V" => PhaseSpace (Fin n) 2

/-- Over the two-element field the alternating form is unchanged by
exchanging the shift and modulation on just one wire. -/
theorem swapLabel_symp (j : Fin n) (v w : V) :
    symp (swapLabel j v) (swapLabel j w) = symp v w := by
  obtain ⟨h, z⟩ := v
  obtain ⟨k, t⟩ := w
  rw [swapLabel_apply, swapLabel_apply]
  unfold symp coordinateDot
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst i
    simp only [Function.update_self]
    exact (show ∀ a b c d : ZMod 2, a * b - c * d = d * c - b * a by decide) _ _ _ _
  · simp [Function.update_of_ne hi]

theorem swapLabel_lagrangian (L : Submodule (ZMod 2) V) (hl : Lagrangian L) (j : Fin n) :
    Lagrangian (L.map (swapLabel j).toLinearMap) := by
  refine ⟨((swapLabel j).submoduleMap L).finrank_eq.symm.trans hl.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (swapLabel_symp j x y).trans (hl.2 x hx y hy)

/-- A Lagrangian transverse to the computational block is the graph of a
symmetric matrix. This argument needs no other members of a spread. -/
theorem transverse_graph (L : Submodule (ZMod 2) V) (hl : Lagrangian L)
    (hv : ∀ z : Bits n, (0, z) ∈ L → z = 0) :
    ∃ M : BinMat n, (∀ i j, M i j = M j i) ∧ L = graphBlock M := by
  classical
  let p := (LinearMap.fst (ZMod 2) (Bits n) (Bits n)).comp L.subtype
  have hp : Function.Bijective p := by
    refine (Fintype.bijective_iff_injective_and_card p).mpr ⟨?_, ?_⟩
    · rintro ⟨⟨h, z⟩, hz⟩ ⟨⟨k, w⟩, hw⟩ he
      change h = k at he
      subst k
      have hd := L.sub_mem hz hw
      rw [Prod.mk_sub_mk, sub_self] at hd
      exact Subtype.ext (Prod.ext rfl (sub_eq_zero.mp (hv _ hd)))
    · have hc : Nat.card L = Nat.card (Bits n) := lagrangian_card hl
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  let e := LinearEquiv.ofBijective p hp
  let M := LinearMap.toMatrix' ((LinearMap.snd (ZMod 2) (Bits n) (Bits n)).comp
    (L.subtype.comp e.symm.toLinearMap))
  have hm (h z : Bits n) : (h, z) ∈ L ↔ z = M.mulVec h := by
    unfold M
    rw [LinearMap.toMatrix'_mulVec]
    change _ ↔ z = (e.symm h).val.2
    constructor
    · intro hz
      exact congrArg (fun v : L => v.val.2) (e.symm_apply_apply ⟨(h, z), hz⟩).symm
    · intro hz
      have hh : (e.symm h).val.1 = h := e.apply_symm_apply h
      have he : (e.symm h).val = (h, z) := Prod.ext hh hz.symm
      rw [← he]
      exact (e.symm h).property
  refine ⟨M, ?_, ?_⟩
  · intro k l
    have hc (i : Fin n) : (Pi.single i 1, M.col i) ∈ L :=
      (hm _ _).mpr (M.mulVec_single_one i).symm
    have hs := hl.2 _ (hc l) _ (hc k)
    simpa [symp, coordinateDot, Pi.single_apply, Matrix.col, sub_eq_zero] using hs
  · ext v
    exact hm v.1 v.2

open scoped Classical in
private noncomputable def verticalPart (L : Submodule (ZMod 2) V) : Finset (Bits n) :=
  Finset.univ.filter fun z => (0, z) ∈ L

/-- If a vertical label uses bit j, the swap gains no new vertical labels.
Indeed the preimage of any such label can have a shift only at j, and
isotropy against the chosen label rules out that shift. -/
private theorem swap_decreases (L : Submodule (ZMod 2) V) (hl : Lagrangian L)
    (z : Bits n) (hz : (0, z) ∈ L) (j : Fin n) (hj : z j ≠ 0) :
    (verticalPart (L.map (swapLabel j).toLinearMap)).card < (verticalPart L).card := by
  classical
  apply Finset.card_lt_card
  have hpre (w : Bits n) (hw : w ∈ verticalPart (L.map (swapLabel j).toLinearMap)) :
      w j = 0 ∧ (0, w) ∈ L := by
    have hp := (Submodule.mem_map_equiv (e := swapLabel j) L).mp (Finset.mem_filter.mp hw).2
    rw [swapLabel_symm, swapLabel_apply] at hp
    have h := hl.2 _ hz _ hp
    have hdot : coordinateDot z (Function.update (0 : Bits n) j (w j)) = z j * w j := by
      unfold coordinateDot
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), Function.update_self]
      intro k _ hk
      simp [Function.update_of_ne hk]
    have h0 : z j * w j = 0 := by
      simp only [symp, hdot] at h
      simpa [coordinateDot] using h
    have hwj := (mul_eq_zero.mp h0).resolve_left hj
    refine ⟨hwj, ?_⟩
    have he : Function.update w j 0 = w := by rw [← hwj, Function.update_eq_self]
    rw [hwj, show Function.update (0 : Bits n) j 0 = 0 from Function.update_eq_self j 0,
      Pi.zero_apply, he] at hp
    exact hp
  constructor
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hpre w hw).2⟩
  · intro h
    exact hj (hpre z (h (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩))).1

/-- Reduce an arbitrary binary Lagrangian to a graph by one-wire swaps.
Induction is on the size of its intersection with the computational block. -/
theorem lagrangian_swap_induction (P : Submodule (ZMod 2) V → Prop)
    (base : ∀ M : BinMat n, (∀ j k, M j k = M k j) → P (graphBlock M))
    (step : ∀ L, Lagrangian L → ∀ j : Fin n, P (L.map (swapLabel j).toLinearMap) → P L)
    (L : Submodule (ZMod 2) V) (hl : Lagrangian L) : P L := by
  induction L using (measure fun A : Submodule (ZMod 2) V =>
      (verticalPart A).card).wf.induction with
  | h L ih =>
    by_cases ht : ∀ z : Bits n, (0, z) ∈ L → z = 0
    · obtain ⟨M, hm, rfl⟩ := transverse_graph L hl ht
      exact base M hm
    · push Not at ht
      obtain ⟨z, hz, hn⟩ := ht
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
      exact step L hl j (ih _ (swap_decreases L hl z hz j hj) (swapLabel_lagrangian L hl j))

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.swapLabel_symp
#print axioms StabilizerFlatness.Binary.transverse_graph
#print axioms StabilizerFlatness.Binary.lagrangian_swap_induction
