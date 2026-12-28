import StabilizerFlatness.TernaryFrameFourier
import StabilizerFlatness.BinaryLiftBasic

namespace StabilizerFlatness.Ternary

open scoped ComplexConjugate
open Binary (supportCount supportCount_mul)
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
  (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0)

include ht in
/-- A finite slope resolves a displacement by the eigenvalues obtained
from the ratio of two unnormalized chirp entries. -/
private theorem slope_displacement (ψ : K → ℂ) (a d x : K) :
    (∑ b, (Complex.normSq (decode T a ψ b) : ℂ) *
      (chirp T a b x * conj (chirp T a b (x + d)))) =
    ∑ u, (ψ u * conj (ψ (u + d))) *
      phaseValue (primeRoot 3) (T (2 * d * (u - x) * a)) := by
  classical
  have hborn (b : K) :
      (Complex.normSq (decode T a ψ b) : ℂ) = bornWeight (ket T a b) ψ :=
    bornProbability_coe (ket T a b) ψ
  simp only [hborn]
  symm
  apply weightedPermutation_born (Equiv.addRight d) (ket T a) ψ
    (fun u => phaseValue (primeRoot 3) (T (2 * d * (u - x) * a)))
    (fun b => chirp T a b x * conj (chirp T a b (x + d)))
    (basis_resolution (ket_orthonormal T ht a))
  intro b u
  have hc : T (2 * d * (u - x) * a) + C T a b u =
      C T a b x + -C T a b (x + d) + C T a b (u + d) := by
    unfold C
    simp only [← map_neg, ← map_add]
    congr 1
    ring
  rw [ket, ket, show (Equiv.addRight d) u = u + d from rfl,
    ← mul_div_assoc, ← mul_div_assoc]
  simp only [chirp, phaseValue_conj (primeRoot_primitive 3),
    ← phaseValue_add (by decide) (primeRoot_primitive 3), hc]

include ht in
/-- The off-diagonal entries use only finite-slope probabilities. At a
nonzero displacement, varying the slope exhausts all Fourier labels. -/
theorem reconstruct_offdiag (ψ : K → ℂ) {x t : K} (hxt : x ≠ t) :
    (∑ a, ∑ b, (Complex.normSq (decode T a ψ b) : ℂ) *
      (chirp T a b x * conj (chirp T a b t))) =
    (Fintype.card K : ℂ) * (ψ x * conj (ψ t)) := by
  classical
  let d := t - x
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hxt)
  have h2 : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero (algebraMap (ZMod 3) K)).mpr (show (2 : ZMod 3) ≠ 0 by decide)
  have hs (u : K) :
      (∑ a, phaseValue (primeRoot 3) (T (2 * d * (u - x) * a))) =
      if u = x then (Fintype.card K : ℂ) else 0 := by
    rw [trace_orthogonal T ht]
    simp [mul_eq_zero, h2, hd, sub_eq_zero]
  rw [← show x + d = t from add_sub_cancel _ _]
  simp only [slope_displacement T ht ψ]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hs, mul_ite, mul_zero, Fintype.sum_ite_eq']
  rw [mul_comm]

/-- A complete finite-slope resolution with its common normalization
factor left outside the kernel. -/
private theorem chirp_scale (a b x t : K) :
    chirp T a b x * conj (chirp T a b t) =
      (Fintype.card K : ℂ) * (ket T a b x * conj (ket T a b t)) := by
  rw [ket, ket, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

include ht in
private theorem slope_row (ψ : K → ℂ) (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (a : K) (hf : IsFlat (fun b => Complex.normSq (decode T a ψ b))) (x : K) :
    (∑ t, (∑ b, (Complex.normSq (decode T a ψ b) : ℂ) *
      (chirp T a b x * conj (chirp T a b t))) * ψ t) =
    ((supportCount (fun b => Complex.normSq (decode T a ψ b)) : ℂ)⁻¹) *
      ((Fintype.card K : ℂ) * ψ x) := by
  classical
  let k : ℂ := supportCount (fun b => Complex.normSq (decode T a ψ b))
  have he (b) : (Complex.normSq (decode T a ψ b) : ℂ) * decode T a ψ b =
      k⁻¹ * decode T a ψ b := by
    by_cases hb : decode T a ψ b = 0
    · simp [hb]
    have h := supportCount_mul hf (fun _ => Complex.normSq_nonneg _)
      ((decode_norm T ht a ψ).trans hn) (Complex.normSq_pos.mpr hb)
    have hi : k⁻¹ = (Complex.normSq (decode T a ψ b) : ℂ) := by
      unfold k
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, inv_eq_of_mul_eq_one_right h]
    rw [hi]
  have hr : ∑ b, ket T a b x * decode T a ψ b = ψ x := by
    simp only [decode, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, basis_resolution (ket_orthonormal T ht a),
      ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  calc
    _ = ∑ b, (Complex.normSq (decode T a ψ b) : ℂ) *
        ((Fintype.card K : ℂ) * (ket T a b x * decode T a ψ b)) := by
      simp only [chirp_scale, decode, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = k⁻¹ * ((Fintype.card K : ℂ) * ∑ b, ket T a b x * decode T a ψ b) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_left_comm, mul_left_comm _ (ket T a b x), he,
        mul_left_comm (k⁻¹), mul_left_comm (k⁻¹)]
    _ = _ := by rw [hr]


include ht in
private theorem slope_total {ψ : K → ℂ} (h : Good T ψ) (x : K) :
    (∑ a, ∑ t, (∑ b, (Complex.normSq (decode T a ψ b) : ℂ) *
      (chirp T a b x * conj (chirp T a b t))) * ψ t) =
      (2 - (Complex.normSq (ψ x) : ℂ)) * ((Fintype.card K : ℂ) * ψ x) := by
  classical
  let q := (Fintype.card K : ℂ)
  have hunit (a b) : chirp T a b x * conj (chirp T a b x) = 1 := by
    rw [Complex.mul_conj, chirp, phaseValue_normSq (primeRoot_primitive 3), Complex.ofReal_one]
  have hnorm (φ : K → ℂ) (hφ : ∑ t, Complex.normSq (φ t) = 1) :
      (∑ t, (Complex.normSq (φ t) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hφ, Complex.ofReal_one]
  have hs (t) :
      (∑ a, (∑ b, (Complex.normSq (decode T a ψ b) : ℂ) *
      (chirp T a b x * conj (chirp T a b t))) * ψ t) =
      ((Complex.normSq (ψ t) : ℂ) +
        if t = x then 1 - (Complex.normSq (ψ x) : ℂ) else 0) * (q * ψ x) := by
    by_cases he : t = x
    · subst t
      simp only [hunit, mul_one, fun a => hnorm _ ((decode_norm T ht a ψ).trans h.norm),
        if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [q]
      ring
    · rw [if_neg he, add_zero, ← Finset.sum_mul, reconstruct_offdiag T ht ψ (Ne.symm he),
        ← Complex.mul_conj]
      dsimp only [q]
      ac_rfl
  rw [Finset.sum_comm]
  simp only [hs, ← Finset.sum_mul, Finset.sum_add_distrib, hnorm ψ h.norm,
    Fintype.sum_ite_eq']
  dsimp only [q]
  ring

include ht in
/-- Collision sum for a flat pure state, obtained by contracting one
nonzero row of the reconstruction formula. -/
theorem collision_sum {ψ : K → ℂ} (h : Good T ψ) :
    (supportCount (fun x => Complex.normSq (ψ x)) : ℝ)⁻¹ +
    (∑ a, (supportCount (fun b => Complex.normSq (decode T a ψ b)) : ℝ)⁻¹) = 2 := by
  obtain ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra! hz
    have he := h.norm
    simp [hz] at he
  have ht₀ := slope_total T ht h x
  simp only [fun a => slope_row T ht ψ h.norm a (h.finite a).1 x, ← Finset.sum_mul] at ht₀
  have he := mul_right_cancel₀ (mul_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card K : ℂ) ≠ 0) hx) ht₀
  have hi := inv_eq_of_mul_eq_one_right (supportCount_mul h.comp.1
    (fun _ => Complex.normSq_nonneg _) h.norm (Complex.normSq_pos.mpr hx))
  apply Complex.ofReal_injective
  rw [hi]
  simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, he]
  ring

omit [Field K] [Algebra (ZMod 3) K] in
theorem full_iff_support (ψ : K → ℂ) :
    Full ψ ↔ supportCount (fun x => Complex.normSq (ψ x)) = Fintype.card K := by
  classical
  unfold supportCount Full
  rw [← Finset.card_univ, Finset.card_filter_eq_iff]
  simp only [Finset.mem_univ, forall_const, Complex.normSq_pos]

omit [Field K] [Algebra (ZMod 3) K] in
theorem support_power {n : ℕ} (hcard : Fintype.card K = 3^n)
    {ψ : K → ℂ} (hp : Pass ψ) :
    ∃ m ≤ n, supportCount (fun x => Complex.normSq (ψ x)) = 3^m :=
  (Nat.dvd_prime_pow Nat.prime_three).mp (hcard ▸ hp.2)

omit [Algebra (ZMod 3) K] in
private theorem cost_partial {n : ℕ} (hcard : Fintype.card K = 3^n)
    {ψ : K → ℂ} (hp : Pass ψ) (hf : ¬Full ψ) :
    3 / (Fintype.card K : ℝ) ≤ (supportCount (fun x => Complex.normSq (ψ x)) : ℝ)⁻¹ := by
  obtain ⟨m, hm, he⟩ := support_power hcard hp
  have hlt : m < n := lt_of_le_of_ne hm (fun h => hf ((full_iff_support _).mpr
    (he.trans (by rw [h, hcard]))))
  have hd : 3 * supportCount (fun x => Complex.normSq (ψ x)) ≤ Fintype.card K := by
    rw [he, hcard, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hlt
  rw [← one_div, div_le_div_iff₀ (by positivity) (by rw [he]; positivity), one_mul]
  exact_mod_cast hd

include ht in
/-- The finite slopes alone would contribute at least three to the
collision sum if every one had proper support. -/
theorem full_chart {n : ℕ} (hcard : Fintype.card K = 3^n) {ψ : K → ℂ}
    (h : Good T ψ) : Full ψ ∨ ∃ a, Full (decode T a ψ) := by
  right
  by_contra! hf
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => cost_partial hcard (h.finite a) (hf a))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hs
  have hp : 0 ≤ (supportCount (fun x => Complex.normSq (ψ x)) : ℝ)⁻¹ := by positivity
  linarith [collision_sum T ht h]

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.reconstruct_offdiag

#print axioms StabilizerFlatness.Ternary.collision_sum
#print axioms StabilizerFlatness.Ternary.full_chart
