import StabilizerFlatness.MixedWeyl

namespace StabilizerFlatness.Mixed.System
set_option autoImplicit false

variable {X Y : Type} [Fintype X] [Fintype Y] (A : System X) (B : System Y)
  (ha : A.Laws) (hb : B.Laws)

omit [Fintype X] [Fintype Y] in
/-- Both coordinate projections of an isotropic subgroup are isotropic.
The subgroup lies in their product. -/
private theorem projections (L : AddSubgroup (A.V × B.V)) (hl : (A.tensor B).iso L) :
    ∃ U : AddSubgroup A.V, ∃ V : AddSubgroup B.V,
      A.iso U ∧ B.iso V ∧ L ≤ U.prod V := by
  refine ⟨L.map (AddMonoidHom.fst _ _), L.map (AddMonoidHom.snd _ _), ?_, ?_, ?_⟩
  · intro v hv w hw
    obtain ⟨s,hs,rfl⟩ := AddSubgroup.mem_map.mp hv
    obtain ⟨t,ht,rfl⟩ := AddSubgroup.mem_map.mp hw
    exact (hl s hs t ht).1
  · intro v hv w hw
    obtain ⟨s,hs,rfl⟩ := AddSubgroup.mem_map.mp hv
    obtain ⟨t,ht,rfl⟩ := AddSubgroup.mem_map.mp hw
    exact (hl s hs t ht).2
  · intro v hv
    exact AddSubgroup.mem_prod.mpr ⟨⟨v,hv,rfl⟩,⟨v,hv,rfl⟩⟩

include ha hb

theorem tensor_bound (L : AddSubgroup (A.tensor B).V) (hl : (A.tensor B).iso L) :
    Nat.card L ≤ Fintype.card (X × Y) := by
  obtain ⟨U,V,hu,hv,hsub⟩ := projections A B L hl
  have h := AddSubgroup.card_le_of_le hsub
  have hcard : Nat.card (U.prod V) = Nat.card U * Nat.card V := by
    rw [Nat.card_congr (U.prodEquiv V).toEquiv, Nat.card_prod]
  rw [Fintype.card_prod]
  exact (h.trans hcard.le).trans (Nat.mul_le_mul (ha.bound U hu) (hb.bound V hv))

/-- At maximal cardinality the two projected subgroups are maximal and
the inclusion in their product is an equality. -/
theorem tensor_split (L : AddSubgroup (A.tensor B).V)
    (hc : Nat.card L = Fintype.card (X × Y)) (hl : (A.tensor B).iso L) :
    ∃ U : AddSubgroup A.V, ∃ V : AddSubgroup B.V,
      Nat.card U = Fintype.card X ∧ Nat.card V = Fintype.card Y ∧ A.iso U ∧ B.iso V ∧
      (∀ v ∈ U, ((v,0) : A.V × B.V) ∈ L) ∧ (∀ w ∈ V, ((0,w) : A.V × B.V) ∈ L) := by
  obtain ⟨U,V,hu,hv,hsub⟩ := projections A B L hl
  have hu' := ha.bound U hu
  have hv' := hb.bound V hv
  rw [Fintype.card_prod] at hc
  have hcard : Nat.card (U.prod V) = Nat.card U * Nat.card V := by
    rw [Nat.card_congr (U.prodEquiv V).toEquiv, Nat.card_prod]
  have he : L = U.prod V := AddSubgroup.eq_of_le_of_card_ge hsub
    (hcard.le.trans ((Nat.mul_le_mul hu' hv').trans hc.ge))
  have hm : Nat.card (U.prod V) = Nat.card L := by rw [he]; rfl
  have hprod : Nat.card U * Nat.card V = Fintype.card X * Fintype.card Y :=
    hcard.symm.trans (hm.trans hc)
  refine ⟨U,V,?_,?_,hu,hv,?_,?_⟩
  · refine hu'.eq_or_lt.resolve_right fun hlt => ?_
    exact (Nat.mul_lt_mul_of_pos_right hlt (Nat.card_pos (α := V))).not_ge
      ((Nat.mul_le_mul_left _ hv').trans hprod.ge)
  · refine hv'.eq_or_lt.resolve_right fun hlt => ?_
    exact (Nat.mul_lt_mul_of_pos_left hlt (Nat.card_pos (α := U))).not_ge
      ((Nat.mul_le_mul_right _ hu').trans hprod.ge)
  · intro v h
    rw [he]
    exact AddSubgroup.mem_prod.mpr ⟨h,V.zero_mem⟩
  · intro w h
    rw [he]
    exact AddSubgroup.mem_prod.mpr ⟨U.zero_mem,h⟩

end StabilizerFlatness.Mixed.System
