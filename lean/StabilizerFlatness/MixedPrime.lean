import StabilizerFlatness.PrimeJoint
import StabilizerFlatness.MixedWeylProduct
import StabilizerFlatness.PrimeData
import StabilizerFlatness.TernaryRigidity

namespace StabilizerFlatness.Mixed
set_option autoImplicit false
variable {p n : ℕ} [Fact p.Prime]

namespace System
theorem prime_eig (f : Labels (Fin n) p → ℂ) (v : PhaseSpace (Fin n) p) (c : ℂ) :
    (prime p n).eig f v c ↔ EigenAt (primeRoot p) 0 f v c := by
  have hz : scaled 0 v.1 = 0 := by funext i; exact zero_mul _
  simp only [EigenAt, hz, add_zero]
  rfl

theorem prime_laws (p n : ℕ) [Fact p.Prime] : (prime p n).Laws where
  bound := Prime.isotropic_bound
  unique := by
    intro L hc hi f g he
    apply Prime.joint_unique L hc hi f g
    intro v hv
    obtain ⟨c,hf,hg⟩ := he v hv
    exact ⟨c,(prime_eig _ _ _).mp hf,(prime_eig _ _ _).mp hg⟩

theorem prime_joint (f : Labels (Fin n) p → ℂ) (hf : ∑ x, Complex.normSq (f x) = 1) :
    (prime p n).Joint f ↔ IsStabilizerState f := by
  rw [Prime.stabilizerState_iff_joint_all hf]
  unfold Joint IsStabilizer
  rw [Nat.card_eq_fintype_card (α := Labels (Fin n) p)]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => prime_eig _ _ _

end System

theorem Certified.congr {X B : Type} [Fintype X] [DecidableEq X] [Fintype B]
    {F : Data X B} {S T : (X → ℂ) → Prop} (h : Certified F S)
    (he : ∀ ψ, (∑ x, Complex.normSq (ψ x) = 1) → (T ψ ↔ S ψ)) : Certified F T where
  sound f hf hs := h.sound f hf ((he f hf).mp hs)
  rigid f hf h₁ h₂ := (he f hf).mpr (h.rigid f hf h₁ h₂)

open Ternary in
theorem ternary_certified {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (hn : 1 ≤ n) (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K) :
    Certified (oneBlock hn (fieldBases e) (field_complete e)) IsStabilizerState where
  sound := oneBlock_sound hn _ _
  rigid := by
    intro ψ hψ hf hd
    apply (ternary_rigidity hn e ψ hψ).mpr
    intro j
    refine ⟨hf j, ?_⟩
    have hd' := hd (by exact dvd_refl 3) j
    rw [Prime.card_labels] at hd'
    exact hd'

end StabilizerFlatness.Mixed
