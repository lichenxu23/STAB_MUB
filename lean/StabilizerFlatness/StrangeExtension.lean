import StabilizerFlatness.TernaryRigidity
import StabilizerFlatness.StrangeRegression

/-! The two-point Strange state on an arbitrary ternary block. -/
namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate Classical
set_option autoImplicit false
noncomputable section

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    {n : ℕ} (hn : 1 ≤ n) (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K)

local notation "X" => Labels (Fin n) 3
local notation "T" => Algebra.trace (ZMod 3) K
local notation "ω" => primeRoot 3

def strangeField (x : K) : ℂ :=
  if x = 1 then 1 / (Real.sqrt 2 : ℂ)
  else if x = -1 then -(1 / (Real.sqrt 2 : ℂ)) else 0

def strangeBlock (x : X) : ℂ := strangeField (e x)

omit [Fintype K] in
private theorem distinct : (1 : K) ≠ -1 := by
  intro h
  exact field_two_ne (K := K) (by rw [← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp h)

omit [Fintype K] [Algebra (ZMod 3) K] in
theorem strangeField_prob (x : K) :
    Complex.normSq (strangeField x) = if x = 1 ∨ x = -1 then 1/2 else 0 := by
  unfold strangeField
  split_ifs <;> simp_all [Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem two_sum (g : K → ℂ) :
    (∑ x, g x * strangeField x) = (g 1 - g (-1)) / (Real.sqrt 2 : ℂ) := by
  have hx (x : K) : g x * strangeField x =
      (if x = 1 then g 1 / (Real.sqrt 2 : ℂ) else 0) -
      (if x = -1 then g (-1) / (Real.sqrt 2 : ℂ) else 0) := by
    by_cases h : x = 1
    · simp [strangeField, h, distinct, div_eq_mul_inv]
    by_cases h' : x = -1
    · simp [strangeField, h', div_eq_mul_inv, Ne.symm (distinct (K := K))]
    simp [strangeField, h, h']
  simp [hx, Finset.sum_sub_distrib, sub_div]

theorem strangeBlock_norm : (∑ x, Complex.normSq (strangeBlock e x)) = 1 := by
  refine (e.toEquiv.sum_comp (fun x => Complex.normSq (strangeField x))).trans ?_
  have hx (x : K) : Complex.normSq (strangeField x) = (if x = 1 then 1/2 else 0) +
      (if x = -1 then 1/2 else 0) := by
    rw [strangeField_prob]
    by_cases h : x = 1
    · simp [h, distinct]
    simp [h]
  simp [hx, Finset.sum_add_distrib]
  norm_num

theorem strangeBlock_comp_probability (i : X) :
    bornProbability ((fieldBases e).basis none i) (strangeBlock e) =
      if e i = 1 ∨ e i = -1 then 1/2 else 0 :=
  (vertical_born T (trace_ne_zero K) e strangeField i).trans (strangeField_prob _)

theorem strangeField_amplitude (a b : K) :
    decode T a strangeField b = phaseValue ω (-(T a)) *
      (phaseValue ω (-(T b)) - phaseValue ω (T b)) /
      (Real.sqrt (Fintype.card K : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) := by
  rw [decode, two_sum]
  simp only [ket, chirp, C, neg_sq, one_pow, mul_one, mul_neg, map_add, map_neg,
    map_div₀, Complex.conj_ofReal, phaseValue_conj (primeRoot_primitive 3),
    map_mul, neg_neg, phaseValue_add (by decide) (primeRoot_primitive 3)]
  ring

private theorem phase_pair (b : ZMod 3) (hb : b ≠ 0) :
    Complex.normSq (phaseValue ω (-b) - phaseValue ω b) = 3 := by
  have he : star (eps (-b) - eps b) * (eps (-b) - eps b) = 3 := by
    rw [star_sub, eps_star, eps_star, neg_neg]
    have hk : b = 1 ∨ b = 2 := by revert b; decide
    rcases hk with rfl | rfl
    · rw [show (-1:ZMod 3) = 2 by decide, eps_two]
      have h := eps_add 1 1
      rw [show (1:ZMod 3)+1 = 2 by decide, eps_two] at h
      linear_combination 4*h
    · rw [show (-2:ZMod 3) = 1 by decide, eps_two]
      have h := eps_add 1 1
      rw [show (1:ZMod 3)+1 = 2 by decide, eps_two] at h
      linear_combination 4*h
  apply Complex.ofReal_injective
  have hc := congrArg emb he
  rw [map_mul, emb_star, map_sub, emb_eps, emb_eps, mul_comm, Complex.mul_conj,
    map_ofNat] at hc
  rw [Complex.ofReal_ofNat]
  exact hc

theorem strangeBlock_finite_probability (a : K) (i : X) :
    bornProbability ((fieldBases e).basis (some a) i) (strangeBlock e) =
      if T (e i) = 0 then 0 else 3 / (2 * (3 : ℝ)^n) := by
  refine (standard_born T (trace_ne_zero K) e strangeField a i).trans ?_
  rw [strangeField_amplitude, Complex.normSq_div, Complex.normSq_div, map_mul,
      phaseValue_normSq (primeRoot_primitive 3), Complex.normSq_ofReal, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.mul_self_sqrt (by positivity),
      card_of_equiv e, Nat.cast_pow, Nat.cast_ofNat]
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [phase_pair _ h]
    ring

theorem strangeBlock_flat (j : Option K) :
    IsFlat (fun i => bornProbability ((fieldBases e).basis j i) (strangeBlock e)) := by
  intro i k hi hk
  cases j with
  | none =>
    simp only [strangeBlock_comp_probability] at hi hk ⊢
    split_ifs at * <;> first | rfl | exact (lt_irrefl _ hi).elim | exact (lt_irrefl _ hk).elim
  | some a =>
    simp only [strangeBlock_finite_probability] at hi hk ⊢
    split_ifs at * <;> first | rfl | exact (lt_irrefl _ hi).elim | exact (lt_irrefl _ hk).elim

private theorem count_eq (j : Option K) (r : ℕ)
    (h : ∀ i, let p := bornProbability ((fieldBases e).basis j i) (strangeBlock e)
              0 < p → (r : ℝ)*p = 1) :
    Binary.supportCount (fun i => bornProbability ((fieldBases e).basis j i) (strangeBlock e)) = r := by
  let P (i : X) := bornProbability ((fieldBases e).basis j i) (strangeBlock e)
  have hs : ∑ i, P i = 1 := sum_bornProbability _ _
    (basis_resolution ((fieldBases e).orthonormal j)) (strangeBlock_norm e)
  obtain ⟨i, hi⟩ : ∃ i, 0 < P i := by
    by_contra! h'
    have hu := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h' i)
    rw [hs] at hu
    exact one_pos.not_ge hu
  have he := Binary.supportCount_mul (strangeBlock_flat e j)
    (fun _ => Complex.normSq_nonneg _) hs hi
  exact (Nat.cast_inj (R := ℝ)).mp (mul_right_cancel₀ hi.ne' (he.trans (h i hi).symm))

theorem strangeBlock_comp_count :
    Binary.supportCount (fun i => bornProbability ((fieldBases e).basis none i) (strangeBlock e)) =
      2 := by
  apply count_eq
  intro i
  simp only [strangeBlock_comp_probability]
  split <;> norm_num

include hn in
theorem strangeBlock_finite_count (a : K) :
    Binary.supportCount (fun i => bornProbability ((fieldBases e).basis (some a) i)
      (strangeBlock e)) = 2 * 3^(n-1) := by
  apply count_eq
  intro i
  simp only [strangeBlock_finite_probability]
  split
  · exact fun h => (lt_irrefl _ h).elim
  intro _
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← mul_div_assoc,
      div_eq_iff (by positivity), one_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

theorem strangeBlock_magic : ¬ IsStabilizerState (strangeBlock e) := by
  intro h
  have hc := (Prime.stabilizer_pass (fieldBases e) (strangeBlock_norm e) h none).2
  rw [strangeBlock_comp_count] at hc
  exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hc)

end
end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.strangeBlock_norm
#print axioms StabilizerFlatness.Ternary.strangeBlock_flat
#print axioms StabilizerFlatness.Ternary.strangeBlock_comp_count
#print axioms StabilizerFlatness.Ternary.strangeBlock_finite_count
#print axioms StabilizerFlatness.Ternary.strangeBlock_magic
