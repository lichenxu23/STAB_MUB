import StabilizerFlatness.WeylBasic
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

namespace StabilizerFlatness

set_option autoImplicit false

variable {p n : ℕ} [Fact p.Prime]

/-- An isotropic subspace of half the dimension of the phase space. -/
def Lagrangian (L : Submodule (ZMod p) (PhaseSpace (Fin n) p)) : Prop :=
  Module.finrank (ZMod p) L = n ∧ ∀ v ∈ L, ∀ w ∈ L, symp v w = 0

/-- The dimension condition is equivalent to having one label for each
computational basis vector. -/
theorem lagrangian_dimension_iff_card (L : Submodule (ZMod p) (PhaseSpace (Fin n) p)) :
    Module.finrank (ZMod p) L = n ↔ Nat.card L.toAddSubgroup = Nat.card (Labels (Fin n) p) := by
  change _ ↔ Nat.card L = Nat.card (Fin n → ZMod p)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := L), Nat.card_fun,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.pow_right_inj (Fact.out : p.Prime).one_lt]

theorem lagrangian_card {L : Submodule (ZMod p) (PhaseSpace (Fin n) p)} (hL : Lagrangian L) :
    Nat.card L.toAddSubgroup = Nat.card (Labels (Fin n) p) :=
  (lagrangian_dimension_iff_card L).mp hL.1

/-- Recover the usual linear-subspace formulation of stabilizer states from
the additive formulation. Over the prime field the subgroup already carries
the required scalar multiplication, with the same labels and eigenvectors. -/
theorem isStabilizer_iff_lagrangian (ω : ℂ) (a : ZMod p) (ψ : Labels (Fin n) p → ℂ) :
    IsStabilizer ω a ψ ↔ ∃ L : Submodule (ZMod p) (PhaseSpace (Fin n) p),
      Lagrangian L ∧ ∀ v ∈ L, ∃ c : ℂ, EigenAt ω a ψ v c := by
  constructor
  · rintro ⟨S, hc, hi, he⟩
    exact ⟨AddSubgroup.toZModSubmodule p S, ⟨(lagrangian_dimension_iff_card _).mpr hc, hi⟩, he⟩
  · rintro ⟨L, hL, he⟩
    exact ⟨L.toAddSubgroup, lagrangian_card hL, hL.2, he⟩

end StabilizerFlatness

#print axioms StabilizerFlatness.lagrangian_card
#print axioms StabilizerFlatness.isStabilizer_iff_lagrangian
