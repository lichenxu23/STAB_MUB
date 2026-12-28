import StabilizerFlatness.PrimeOverlap

namespace StabilizerFlatness.Prime

open scoped ComplexConjugate Classical
set_option autoImplicit false

variable {p n : ℕ} [Fact p.Prime] {B : Type*}

local notation "X" => Labels (Fin n) p
local notation "V" => PhaseSpace (Fin n) p
local notation "ω" => primeRoot p
local notation "q" => (p : ℂ)^n

/-- The spectral expansion on one commuting block, written entrywise.
This uses the actual bases of the given measurement. -/
private theorem block_kernel (F : StabilizerBases p n B ω) (j : B) (v : V)
    (hv : v ∈ F.block j) (s t : X) :
    (∑ i, uncentered (F.basis j i) v * (conj (F.basis j i s) * F.basis j i t)) =
      phaseValue ω (coordinateDot v.2 s) * (if t = s + v.1 then 1 else 0) := by
  have he (i : X) :
      uncentered (F.basis j i) v * F.basis j i t =
        phaseValue ω (coordinateDot v.2 (t - v.1)) * F.basis j i (t - v.1) := by
    obtain ⟨c, hc⟩ := F.joint j i v hv
    rw [uncentered_eigen (basis_norm (F.orthonormal j) i) hc]
    have hz : scaled 0 v.1 = 0 := by funext k; exact zero_mul _
    have hx := hc (t - v.1)
    rw [hz, add_zero, sub_add_cancel] at hx
    exact hx.symm
  calc
    _ = phaseValue ω (coordinateDot v.2 (t - v.1)) *
        ∑ i, F.basis j i (t - v.1) * conj (F.basis j i s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (conj _), ← mul_assoc, he, mul_assoc]
    _ = _ := by
      simp only [basis_resolution (F.orthonormal j), sub_eq_iff_eq_add]
      split
      · next h => rw [h, add_sub_cancel_right]
      · rw [mul_zero, mul_zero]

variable [Fintype B]

/-- A nonzero displacement belongs to just one block, while the identity
belongs to every block. The extra dimension factor comes from the latter. -/
private theorem total_kernel (hn : 1 ≤ n) (F : StabilizerBases p n B ω)
    (hF : F.IsCompleteMUB) (v : V) (s t : X) :
    (∑ j, ∑ i, uncentered (F.basis j i) v * (conj (F.basis j i s) * F.basis j i t)) =
      phaseValue ω (coordinateDot v.2 s) * (if t = s + v.1 then 1 else 0) +
        if v = 0 then q * (if t = s then 1 else 0) else 0 := by
  by_cases hv : v = 0
  · subst v
    have hzero (j) := block_kernel F j 0 (F.block j).zero_mem s t
    have hdot : coordinateDot (0 : X) s = 0 := by simp [coordinateDot]
    simp only [hzero, Prod.fst_zero, Prod.snd_zero, hdot, phaseValue_zero, add_zero,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hF.1, Nat.cast_add,
      Nat.cast_pow, Nat.cast_one, if_true]
    ring
  obtain ⟨j, hj, hj'⟩ := complete_spread hn F hF v hv
  rw [if_neg hv, add_zero, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact block_kernel F j v hj s t
  · intro k _ hkj
    have hk : v ∉ F.block k := fun h => hkj (hj' k h)
    apply Finset.sum_eq_zero
    intro i _
    rw [vanish_off (basis_norm (F.orthonormal k) i) (F.lagrangian k) (F.joint k i) v hk,
      zero_mul]

private theorem modulation_sum (x y s t : X) :
    (∑ z : X, (phaseValue ω (coordinateDot z s) * (if t = s + (y-x) then 1 else 0)) *
      phaseValue ω (coordinateDot z (-x))) =
    (if x = s ∧ y = t then 1 else 0) * q := by
  have hd (z : X) : coordinateDot z s + coordinateDot z (-x) = coordinateDot z (s-x) := by
    simp only [sub_eq_add_neg, coordinateDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have he : (∑ z : X, phaseValue ω (coordinateDot z (s-x))) =
      if s = x then q else 0 := by
    simp only [sum_coordinateCharacter (Fact.out : p.Prime).pos (primeRoot_primitive p), sub_eq_zero]
    have hc : Fintype.card (Fin n → ZMod p) = p ^ n := card_labels
    rw [hc, Nat.cast_pow]
  simp only [mul_right_comm _ (if t = s + (y-x) then (1 : ℂ) else 0),
    ← phaseValue_add (Fact.out : p.Prime).pos (primeRoot_primitive p), hd, ← Finset.sum_mul, he]
  by_cases h : s = x
  · subst s
    simp [eq_comm (a := t)]
  · simp [h, Ne.symm h]

private theorem identity_sum (x y s t : X) :
    (∑ z : X, (if ((y-x,z) : V) = 0 then q * (if t = s then 1 else 0) else 0) *
      phaseValue ω (coordinateDot z (-x))) =
    ((if x = y then 1 else 0) * (if t = s then 1 else 0)) * q := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · have hdot : coordinateDot (0 : X) (-x) = 0 := by simp [coordinateDot]
    have hz : ((y-x, (0:X)) : V) = 0 ↔ x = y := by
      rw [Prod.mk_eq_zero, sub_eq_zero, and_iff_left rfl, eq_comm]
    simp only [hdot, phaseValue_zero, mul_one, hz]
    split <;> ring
  · intro z _ hz
    have he : ((y-x,z) : V) ≠ 0 := fun h => hz (congrArg Prod.snd h)
    rw [if_neg he, zero_mul]

/-- Entrywise second moment of a complete stabilizer MUB. -/
theorem second_moment (hn : 1 ≤ n) (F : StabilizerBases p n B ω)
    (hF : F.IsCompleteMUB) (x y s t : X) :
    (∑ j, ∑ i, (F.basis j i x * conj (F.basis j i y)) *
      (conj (F.basis j i s) * F.basis j i t)) =
    (if x = s ∧ y = t then 1 else 0) + (if x = y then 1 else 0) * (if t = s then 1 else 0) := by
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  apply mul_right_cancel₀ hq
  calc
    _ = ∑ j, ∑ i, ∑ z : X, (uncentered (F.basis j i) (y-x,z) *
        (conj (F.basis j i s) * F.basis j i t)) * phaseValue ω (coordinateDot z (-x)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_right_comm, projector, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
    _ = ∑ z : X, (∑ j, ∑ i, uncentered (F.basis j i) (y-x,z) *
        (conj (F.basis j i s) * F.basis j i t)) * phaseValue ω (coordinateDot z (-x)) := by
      simp only [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [total_kernel hn F hF, add_mul, Finset.sum_add_distrib, modulation_sum, identity_sum]

/-- Reconstruction by the centered dual frame of an arbitrary complete
stabilizer MUB on one prime-power block. -/
theorem recon (hn : 1 ≤ n) (F : StabilizerBases p n B ω) (hF : F.IsCompleteMUB)
    (x y s t : X) :
    (∑ j, ∑ i, (F.basis j i x * conj (F.basis j i y) -
      (if x = y then 1 else 0) / (q + 1)) * (conj (F.basis j i s) * F.basis j i t)) =
      if x = s ∧ y = t then 1 else 0 := by
  have hres (j : B) : (∑ i, conj (F.basis j i s) * F.basis j i t) =
      if t = s then 1 else 0 := by
    simpa only [mul_comm (conj _)] using basis_resolution (F.orthonormal j) s t
  have hne : q + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (p^n))
  simp only [sub_mul, Finset.sum_sub_distrib, second_moment hn F hF, ← Finset.mul_sum, hres,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hF.1, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  rw [← mul_assoc _ (q + 1), div_mul_cancel₀ _ hne, add_sub_cancel_right]

end StabilizerFlatness.Prime

#print axioms StabilizerFlatness.Prime.second_moment
#print axioms StabilizerFlatness.Prime.recon
