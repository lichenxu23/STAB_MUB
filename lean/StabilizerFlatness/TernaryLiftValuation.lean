import StabilizerFlatness.TernaryLift

namespace StabilizerFlatness.Ternary

open scoped ComplexConjugate
open Binary (supportCount supportCount_mul)
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
  (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0) {n : ℕ} {ψ : K → ℂ}

include ht in
/-- The squared norm of any nonzero measured sum is fixed by the
number of occupied outcomes at the negated slope. -/
theorem measured_norm (hcard : Fintype.card K = 3^n) (h : Good T ψ) (hf : Full ψ)
    {z : K → E} (he : ∀ x, ψ x = ψ 0 * emb (z x)) (a b : K)
    {m : ℕ} (hm : m ≤ n)
    (hk : supportCount (fun t => Complex.normSq (decode T (-a) ψ t)) = 3^m)
    (hw : W T z a b ≠ 0) :
    star (W T z a b) * W T z a b = (3 : E)^(2*n-m) := by
  have hd : decode T (-a) ψ (-b) ≠ 0 := by
    intro hd
    have heq := decode_w T he a b
    rw [hd, mul_zero] at heq
    have hu := (mul_eq_zero.mp heq.symm).resolve_left (hf 0)
    exact hw (emb_injective (hu.trans (map_zero _).symm))
  have hp := supportCount_mul (h.finite (-a)).1 (fun _ => Complex.normSq_nonneg _)
    ((decode_norm T ht (-a) ψ).trans h.norm) (Complex.normSq_pos.mpr hd)
  rw [hk, Nat.cast_pow, Nat.cast_ofNat] at hp
  have hv : Complex.normSq (emb (W T z a b)) = (3 : ℝ)^(2*n-m) := by
    rw [measured_scale T h hf he, hcard, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_left_cancel₀ (pow_ne_zero m (by norm_num : (3 : ℝ) ≠ 0))
    calc
      _ = (3 : ℝ)^n * 3^n * (3^m * Complex.normSq (decode T (-a) ψ (-b))) := by ring
      _ = _ := by
        rw [hp, mul_one, ← pow_add, ← pow_add, show m + (2*n-m) = n+n by omega]
  apply emb_injective
  rw [map_mul, emb_star, ← Complex.normSq_eq_conj_mul_self, hv, Complex.ofReal_pow,
    Complex.ofReal_ofNat, map_pow, map_ofNat]

include ht in
/-- An exact divisibility threshold avoids a separate convention for
the valuation of zero. -/
theorem measured_threshold (hcard : Fintype.card K = 3^n) (h : Good T ψ) (hf : Full ψ)
    {z : K → E} (he : ∀ x, ψ x = ψ 0 * emb (z x)) (a b : K)
    {m : ℕ} (hm : m ≤ n)
    (hk : supportCount (fun t => Complex.normSq (decode T (-a) ψ t)) = 3^m)
    (hw : W T z a b ≠ 0) (r : ℕ) : π₃^r ∣ W T z a b ↔ r ≤ 2*n-m := by
  have hthree : ¬ IsUnit (3 : E) := by
    intro hu
    exact (hu.map red).ne_zero (by rw [map_ofNat]; decide)
  rw [pi_pow_dvd_iff, measured_norm T ht hcard h hf he a b hm hk hw,
    pow_dvd_pow_iff (by norm_num : (3 : E) ≠ 0) hthree]

include ht in
/-- Both bounds include zero sums. A partially supported decode has
at least one additional factor of the Eisenstein prime. -/
theorem measured_dvd (hcard : Fintype.card K = 3^n) (h : Good T ψ) (hf : Full ψ)
    {z : K → E} (he : ∀ x, ψ x = ψ 0 * emb (z x)) :
    (∀ a b, π₃^n ∣ W T z a b) ∧ ∀ a, ¬Full (decode T (-a) ψ) → ∀ b, π₃^(n+1) ∣ W T z a b := by
  constructor
  · intro a b
    by_cases hw : W T z a b = 0
    · rw [hw]; exact dvd_zero _
    obtain ⟨m, hm, hk⟩ := support_power hcard (h.finite (-a))
    exact (measured_threshold T ht hcard h hf he a b hm hk hw n).mpr (by omega)
  · intro a ha b
    by_cases hw : W T z a b = 0
    · rw [hw]; exact dvd_zero _
    obtain ⟨m, hm, hk⟩ := support_power hcard (h.finite (-a))
    have hmn : m ≠ n := fun heq => ha ((full_iff_support _).mpr (hk.trans (by rw [heq, hcard])))
    exact (measured_threshold T ht hcard h hf he a b hm hk hw (n+1)).mpr (by omega)

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.measured_norm
#print axioms StabilizerFlatness.Ternary.measured_threshold
#print axioms StabilizerFlatness.Ternary.measured_dvd
