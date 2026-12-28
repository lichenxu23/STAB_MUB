import StabilizerFlatness.QutritRay
import StabilizerFlatness.QutritCollision

namespace StabilizerFlatness.Qutrit
open scoped ComplexConjugate
open Binary (supportCount)
set_option autoImplicit false

variable {B : Type} (F : Family B)

theorem basis_stabilizer (j : B) (i : X) : IsStabilizerState (F.basis j i) :=
  ⟨F.block j, F.basis j, F.lagrangian j, F.orthonormal j, F.joint j, i, rfl⟩

/-- A singleton Born support selects the entire ray, including the
phase of its only nonzero expansion coefficient. -/
theorem singleton_basis (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (j : B) (hc : supportCount (fun i => bornProbability (F.basis j i) ψ) = 1) :
    ∃ i, SameRay ψ (F.basis j i) := by
  classical
  let a (i : X) := ∑ x, conj (F.basis j i x) * ψ x
  have hcard : (Finset.univ.filter (fun i => 0 < Complex.normSq (a i))).card = 1 := hc
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hcard
  have hz (k : X) (hki : k ≠ i) : a k = 0 := by
    by_contra hne
    have hm : k ∈ Finset.univ.filter (fun i => 0 < Complex.normSq (a i)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Complex.normSq_pos.mpr hne⟩
    rw [hi, Finset.mem_singleton] at hm
    exact hki hm
  refine ⟨i,a i,?_,fun x => ?_⟩
  · have hn : ∑ k, Complex.normSq (a k) = 1 :=
      sum_bornProbability _ ψ (basis_resolution (F.orthonormal j)) hψ
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun k _ hki => by rw [hz k hki, map_zero])] at hn
    exact hn
  · calc
      ψ x = ∑ k, F.basis j k x * a k := by
        simp only [a, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, basis_resolution (F.orthonormal j)]
        simp [ite_mul]
      _ = a i * F.basis j i x := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun k _ hki => by rw [hz k hki, mul_zero]), mul_comm]

variable [Fintype B] (hF : F.IsCompleteMUB)

include hF in
/-- The support dichotomy identifies every stabilizer with a tested
vector. The all-two branch is impossible since two does not divide three. -/
theorem stabilizer_iff_basis (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔ ∃ j i, SameRay ψ (F.basis j i) := by
  constructor
  · intro hs
    have ht := Prime.stabilizer_pass F hψ hs
    rcases support_cases F hF ψ hψ (fun j => (ht j).1) with ⟨j,hj⟩ | htwo
    · exact ⟨j,singleton_basis F ψ hψ j hj⟩
    · have hp : 0 < Fintype.card B := by rw [hF.1]; decide
      obtain ⟨j⟩ := Fintype.card_pos_iff.mp hp
      have hd := (ht j).2
      rw [htwo j] at hd
      exact absurd hd (by decide)
  · rintro ⟨j,i,hr⟩
    exact hr.stabilizer hψ (basis_stabilizer F j i)

include hF in
theorem basis_distinct {j k : B} {i l : X} (hr : SameRay (F.basis j i) (F.basis k l)) :
    j = k ∧ i = l := by
  have hone : bornProbability (F.basis j i) (F.basis k l) = 1 := by
    rw [hr.born_left, bornProbability, F.orthonormal, if_pos rfl, map_one]
  have he : j = k := by
    by_contra h
    rw [hF.2 j k h i l] at hone
    norm_num at hone
  subst k
  refine ⟨rfl, ?_⟩
  by_contra h
  rw [bornProbability, F.orthonormal, if_neg h, map_zero] at hone
  exact zero_ne_one hone

end StabilizerFlatness.Qutrit
