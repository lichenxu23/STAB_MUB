import StabilizerFlatness.WeylBasic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace StabilizerFlatness

set_option autoImplicit false

/-- Index the cosets of a subgroup of size equal to the computational
dimension. Translating all representatives by the same vector gives the
zero representative at index zero and preserves all pairwise differences. -/
theorem exists_representatives {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] (L : AddSubgroup (PhaseSpace ι p))
    (hc : Nat.card L = Nat.card (Labels ι p)) :
    ∃ r : Labels ι p → PhaseSpace ι p, r 0 = 0 ∧ ∀ i j, j ≠ i → r j - r i ∉ L := by
  classical
  have hq : Nat.card (Labels ι p) = Nat.card (PhaseSpace ι p ⧸ L) := by
    have h := L.card_eq_card_quotient_mul_card_addSubgroup
    rw [hc, Nat.card_prod] at h
    exact Nat.mul_right_cancel Nat.card_pos h
  letI := Fintype.ofFinite (PhaseSpace ι p ⧸ L)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hq
  let e := Fintype.equivOfCardEq hq
  choose t ht using fun i => QuotientAddGroup.mk_surjective (e i)
  refine ⟨fun i => t i - t 0, sub_self _, ?_⟩
  intro i j hji h
  rw [sub_sub_sub_cancel_right] at h
  apply hji
  apply e.injective
  rw [← ht j, ← ht i]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr h

end StabilizerFlatness

#print axioms StabilizerFlatness.exists_representatives
