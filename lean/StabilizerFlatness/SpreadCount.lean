import StabilizerFlatness.Lagrangian

namespace StabilizerFlatness

set_option autoImplicit false

private theorem card_nonzero (X : Type*) [Fintype X] [Zero X] [DecidableEq X] :
    Fintype.card {x : X // x ≠ 0} = Fintype.card X - 1 := by
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x : X => x = 0)

/-- For pairwise disjoint Lagrangians away from zero, partitioning all
nonzero labels and having exactly p^n + 1 members are equivalent.
The map being counted simply forgets the block containing a nonzero label. -/
theorem spread_iff_count {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) {B : Type*} [Fintype B]
    (L : B → Submodule (ZMod p) (PhaseSpace (Fin n) p)) (hl : ∀ j, Lagrangian (L j))
    (hd : ∀ i j v, v ≠ 0 → v ∈ L i → v ∈ L j → i = j) :
    (∀ v, v ≠ 0 → ∃! j, v ∈ L j) ↔ Fintype.card B = p ^ n + 1 := by
  classical
  let f : (Σ j : B, {v : L j // v ≠ 0}) → {v : PhaseSpace (Fin n) p // v ≠ 0} :=
    fun z => ⟨z.2.1.1, fun h => z.2.2 (Subtype.ext h)⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, v, hv⟩ ⟨j, w, hw⟩ h
    have e : v.val = w.val := congrArg Subtype.val h
    have hij := hd i j v.val (fun h => hv (Subtype.ext h)) v.property (e.symm ▸ w.property)
    subst j
    have he : v = w := Subtype.ext e
    subst w
    rfl
  have hbij : (∀ v, v ≠ 0 → ∃! j, v ∈ L j) ↔ Function.Bijective f := by
    constructor
    · intro hc
      refine ⟨hinj, ?_⟩
      rintro ⟨v, hv⟩
      obtain ⟨j, hj⟩ := (hc v hv).exists
      exact ⟨⟨j, ⟨⟨v, hj⟩, fun h => hv (congrArg Subtype.val h)⟩⟩, rfl⟩
    · intro hb v hv
      obtain ⟨⟨j, w, _⟩, hw⟩ := hb.2 ⟨v, hv⟩
      have e : w.val = v := congrArg Subtype.val hw
      have hj : v ∈ L j := e ▸ w.property
      exact ⟨j, hj, fun i hi => hd i j v hv hi hj⟩
  have hq : Fintype.card (Labels (Fin n) p) = p ^ n := by
    unfold Labels
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hL (j : B) : Fintype.card (L j) = p ^ n := by
    have hc : Nat.card (L j) = Nat.card (Labels (Fin n) p) := lagrangian_card (hl j)
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hq] at hc
  have hV : Fintype.card (PhaseSpace (Fin n) p) - 1 = (p ^ n + 1) * (p ^ n - 1) := by
    unfold PhaseSpace
    rw [Fintype.card_prod, hq]
    simpa only [one_mul] using Nat.mul_self_sub_mul_self_eq (p ^ n) 1
  rw [hbij, Fintype.bijective_iff_injective_and_card, and_iff_right hinj, Fintype.card_sigma]
  simp only [card_nonzero, hV, hL, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact ⟨Nat.mul_right_cancel (Nat.sub_pos_of_lt
    (Nat.one_lt_pow (Nat.ne_of_gt hn) (Fact.out : p.Prime).one_lt)),
    fun h => by rw [h]⟩

end StabilizerFlatness

#print axioms StabilizerFlatness.spread_iff_count
