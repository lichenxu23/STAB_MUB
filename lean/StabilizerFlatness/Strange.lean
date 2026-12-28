import StabilizerFlatness.TernarySums

/-! A single qutrit with flat measurement tables of support two. -/

namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section

/-- The Strange state (|1⟩ − |−1⟩)/√2. -/
def strange (x : ZMod 3) : ℂ :=
  if x = 0 then 0 else if x = 1 then 1 / (Real.sqrt 2 : ℂ) else -(1 / (Real.sqrt 2 : ℂ))

theorem strange_comp_probability (x : ZMod 3) :
    Complex.normSq (strange x) = if x = 0 then 0 else 1/2 := by
  unfold strange
  split
  · exact map_zero _
  · split <;> simp only [Complex.normSq_neg, Complex.normSq_div, map_one,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem sum_three {A : Type*} [AddCommMonoid A] (f : ZMod 3 → A) :
    (∑ x, f x) = f 0 + (f 1 + f (-1)) := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0,1,-1} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

theorem strange_norm : ∑ x, Complex.normSq (strange x) = 1 := by
  rw [sum_three]
  norm_num [strange_comp_probability]

theorem strange_comp_flat : IsFlat (fun x => Complex.normSq (strange x)) := by
  intro x y hx hy
  simp only [strange_comp_probability] at hx hy ⊢
  split_ifs at * <;> linarith

theorem strange_comp_count : Binary.supportCount (fun x => Complex.normSq (strange x)) = 2 := by
  classical
  have h : (fun x => 0 < Complex.normSq (strange x)) = (fun x => x ≠ 0) := by
    funext x
    rw [strange_comp_probability]
    split <;> simp_all
  unfold Binary.supportCount
  simp only [h]
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card]

private theorem phase_distance (s t : ZMod 3) (h : s ≠ t) :
    Complex.normSq (phaseValue (primeRoot 3) s - phaseValue (primeRoot 3) t) = 3 := by
  have he : star (eps s - eps t) * (eps s - eps t) = 3 := by
    have h1 : star (eps s) * eps t = eps (t - s) := by
      rw [eps_star, ← eps_add, sub_eq_add_neg, add_comm]
    have h2 : star (eps t) * eps s = eps (s - t) := by
      rw [eps_star, ← eps_add, sub_eq_add_neg, add_comm]
    rw [star_sub, sub_mul, mul_sub, mul_sub, eps_unit, eps_unit, h1, h2]
    have hs : s - t = -(t - s) := (neg_sub t s).symm
    have hk : t - s = 1 ∨ t - s = 2 := by
      clear h1 h2 hs; revert s t
      decide
    rw [hs]
    rcases hk with hk|hk
    · rw [hk, show (-1:ZMod 3) = 2 by decide, eps_two]; ring
    · rw [hk, show (-2:ZMod 3) = 1 by decide, eps_two]; ring
  apply Complex.ofReal_injective
  have hc := congrArg emb he
  rw [map_mul, emb_star, map_sub, emb_eps, emb_eps, mul_comm, Complex.mul_conj,
    map_ofNat] at hc
  rw [Complex.ofReal_ofNat]
  exact hc

theorem strange_finite_probability (a b : ZMod 3) :
    Complex.normSq (decode LinearMap.id a strange b) = if b = 0 then 0 else 1/2 := by
  have h : decode LinearMap.id a strange b =
      conj (phaseValue (primeRoot 3) (a+b) - phaseValue (primeRoot 3) (a-b)) /
        (Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ) := by
    rw [decode, sum_three]
    simp only [strange, ket, chirp, C, LinearMap.id_apply, if_true,
      if_neg (by decide : (1 : ZMod 3) ≠ 0), if_neg (by decide : (-1 : ZMod 3) ≠ 0),
      if_neg (by decide : (-1 : ZMod 3) ≠ 1), ZMod.card, Nat.cast_ofNat, one_pow, neg_sq,
      mul_one, mul_neg, ← sub_eq_add_neg, map_div₀, Complex.conj_ofReal, map_sub]
    ring
  rw [h, Complex.normSq_div, Complex.normSq_div, Complex.normSq_conj, Complex.normSq_ofReal,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3),
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  split
  · subst b; norm_num
  · have hn : a+b ≠ a-b := by clear h; revert a b; decide
    rw [phase_distance _ _ hn]
    norm_num

theorem strange_finite_flat (a : ZMod 3) :
    IsFlat (fun b => Complex.normSq (decode LinearMap.id a strange b)) := by
  simp only [strange_finite_probability, ← strange_comp_probability]
  exact strange_comp_flat

theorem strange_finite_count (a : ZMod 3) :
    Binary.supportCount (fun b => Complex.normSq (decode LinearMap.id a strange b)) = 2 := by
  simp only [strange_finite_probability, ← strange_comp_probability]
  exact strange_comp_count

end
end StabilizerFlatness.Ternary
