import StabilizerFlatness.LemmaS27
import StabilizerFlatness.Flatness

namespace StabilizerFlatness.Binary

set_option autoImplicit false

/-- The support size of a probability table. -/
noncomputable def supportCount {X : Type*} [Fintype X] (P : X → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => 0 < P i)).card

variable {X : Type*} [Fintype X]

theorem supportCount_mul {P : X → ℝ} (hf : IsFlat P) (hp : ∀ i, 0 ≤ P i)
    (hs : ∑ i, P i = 1) {i : X} (hi : 0 < P i) :
    (supportCount P : ℝ) * P i = 1 := by
  classical
  let S := Finset.univ.filter (fun j => 0 < P j)
  have hsum : ∑ j ∈ S, P j = ∑ j, P j :=
    Finset.sum_filter_of_ne (fun j _ hj => lt_of_le_of_ne (hp j) (Ne.symm hj))
  have he : (S.card : ℝ) * P i = 1 := by
    calc
      _ = ∑ _j ∈ S, P i := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ S, P j := Finset.sum_congr rfl fun j hj =>
        hf i j hi (Finset.mem_filter.mp hj).2
      _ = 1 := hsum.trans hs
  exact he

theorem supportCount_pos {P : X → ℝ} (hp : ∀ i, 0 ≤ P i)
    (hs : ∑ i, P i = 1) : 0 < supportCount P := by
  apply Nat.pos_of_ne_zero
  intro hz
  have he (i) : P i = 0 := by
    by_contra hi
    have h : 0 < P i := lt_of_le_of_ne (hp i) (Ne.symm hi)
    exact (Nat.ne_of_gt (show 0 < supportCount P from
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)) hz
  simp [he] at hs

end StabilizerFlatness.Binary
