import StabilizerFlatness.MixedWitness
import StabilizerFlatness.StrangeExtension

namespace StabilizerFlatness.Mixed
open Ternary
set_option autoImplicit false
variable {A : Setup}

theorem Allowed.witness (h : Allowed A) (hd : 3 ∣ Fintype.card A.X) : Witness A := by
  have h3 : Nat.Prime 3 := by decide
  induction h with
  | @other p n _ B _ hp hn F hF =>
    change 3 ∣ Fintype.card (Labels (Fin n) p) at hd
    rw [Prime.card_labels] at hd
    exact (hp (((Fact.out : Nat.Prime p).eq_one_or_self_of_dvd 3
      (h3.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm).elim
  | @three n K _ _ _ hn e =>
    refine ⟨strangeBlock e, strangeBlock_norm e, strangeBlock_flat e, some (0 : K), ?_⟩
    change 3 * Binary.supportCount (fun i =>
      bornProbability ((fieldBases e).basis (some (0 : K)) i) (strangeBlock e)) =
      2 * Fintype.card (Labels (Fin n) 3)
    rw [strangeBlock_finite_count hn e, Prime.card_labels, mul_left_comm, ← pow_succ',
      Nat.sub_add_cancel hn]
  | @product A D hA hD hc ha hd' =>
    change 3 ∣ Fintype.card (A.X × D.X) at hd
    rw [Fintype.card_prod] at hd
    rcases h3.dvd_mul.mp hd with h|h
    · exact (ha h).left hD
    · exact (hd' h).right hA

/-- Every allowed family in dimension divisible by three admits a pure
flat nonstabilizer. Even when the dimension is even, at least one joint
basis has support two thirds of the dimension and fails divisibility. -/
theorem mixed_strange (A : Setup) (h : Allowed A) (hd : 3 ∣ Fintype.card A.X) :
    ∃ ψ : A.X → ℂ, (∑ x, Complex.normSq (ψ x) = 1) ∧
      (∀ j, IsFlat (fun i => bornProbability (A.data.basis j i) ψ)) ∧
      (∃ j, 3 * count A.data ψ j = 2 * Fintype.card A.X ∧
        ¬ count A.data ψ j ∣ Fintype.card A.X) ∧ ¬ A.weyl.MatrixJoint ψ := by
  obtain ⟨ψ,hn,hf,j,hj⟩ := h.witness hd
  have hfail := two_thirds_not_dvd Fintype.card_pos hj
  exact ⟨ψ,hn,hf,⟨j,hj,hfail⟩,fun hs => hfail (((mixed_rigidity A h ψ hn).mp hs j).2)⟩

/-- Exactly when one may omit the support test, for each fixed family. -/
theorem flatness_complete_iff (A : Setup) (h : Allowed A) :
    (∀ ψ : A.X → ℂ, (∑ x, Complex.normSq (ψ x) = 1) →
      (A.weyl.MatrixJoint ψ ↔ ∀ j, IsFlat (fun i => bornProbability (A.data.basis j i) ψ))) ↔
    ¬ 3 ∣ Fintype.card A.X := by
  refine ⟨fun hall hd => ?_, mixed_flatness A h⟩
  obtain ⟨ψ,hn,hf,_,hs⟩ := mixed_strange A h hd
  exact hs ((hall ψ hn).mpr hf)

end StabilizerFlatness.Mixed

#print axioms StabilizerFlatness.Mixed.mixed_strange
#print axioms StabilizerFlatness.Mixed.flatness_complete_iff
