import StabilizerFlatness.TernaryLiftReconstruction
import StabilizerFlatness.TernarySums

namespace StabilizerFlatness.Ternary

open scoped ComplexConjugate
open Binary (supportCount supportCount_mul)
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
  (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0) {n : ℕ} {ψ : K → ℂ}

omit [Field K] [Algebra (ZMod 3) K] in
/-- A single factor of the dimension clears the denominators of every
probability in a flat, normalized table of admissible support size. -/
private theorem clear_probability {φ : K → ℂ} (hp : Pass φ)
    (hn : ∑ x, Complex.normSq (φ x) = 1) (x : K) :
    ∃ m : E, emb m = (Fintype.card K : ℂ) * (Complex.normSq (φ x) : ℂ) := by
  by_cases hx : φ x = 0
  · exact ⟨0, by simp [hx]⟩
  have he := supportCount_mul hp.1 (fun _ => Complex.normSq_nonneg _) hn
    (Complex.normSq_pos.mpr hx)
  obtain ⟨d, hd⟩ := hp.2
  refine ⟨d, ?_⟩
  rw [hd, map_natCast, Nat.cast_mul, mul_right_comm, ← Complex.ofReal_natCast
    (supportCount _), ← Complex.ofReal_mul, he, Complex.ofReal_one, one_mul]

theorem full_scale (h : Good T ψ) (hf : Full ψ) (x : K) :
    (Fintype.card K : ℝ) * Complex.normSq (ψ x) = 1 := by
  rw [← (full_iff_support ψ).mp hf]
  exact supportCount_mul h.comp.1 (fun _ => Complex.normSq_nonneg _) h.norm
    (Complex.normSq_pos.mpr (hf x))

private theorem full_scale_complex (h : Good T ψ) (hf : Full ψ) (x : K) :
    (Fintype.card K : ℂ) * (ψ x * conj (ψ x)) = 1 := by
  rw [Complex.mul_conj, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    full_scale T h hf x, Complex.ofReal_one]

include ht in
private theorem clear_relative (h : Good T ψ) (hf : Full ψ) (x : K) :
    ∃ w : E, emb w = (Fintype.card K : ℂ) * ((Fintype.card K : ℂ) * (ψ x * conj (ψ 0))) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨Fintype.card K, by rw [map_natCast, full_scale_complex T h hf, mul_one]⟩
  choose m hm using fun a => clear_probability (h.finite a) ((decode_norm T ht a ψ).trans h.norm)
  refine ⟨∑ a, ∑ b, m a b * (eps (C T a b x) * star (eps (C T a b 0))), ?_⟩
  rw [← reconstruct_offdiag T ht ψ hx]
  simp only [map_sum, map_mul, hm, emb_star, emb_eps, chirp, Finset.mul_sum, mul_assoc]

/-- Remove a possible power of three from a complex phase whose scaled
value is integral. Its scaled squared modulus supplies twice the valuation. -/
private theorem cancel_scaled_phase {u : ℂ} (hu : u * conj u = 1)
    {w : E} (hw : emb w = (3 : ℂ)^n * u) :
    ∃ v : E, emb v = u ∧ star v * v = 1 := by
  have hn : star w * w = (3 : E)^(2*n) := by
    apply emb_injective
    rw [map_mul, emb_star, hw, map_mul, map_pow, map_ofNat, map_pow, map_ofNat,
      two_mul, pow_add]
    calc
      _ = (3 : ℂ)^n * 3^n * (u * conj u) := by ring
      _ = _ := by rw [hu, mul_one]
  obtain ⟨v, hv⟩ := (pi_double_pow_dvd_iff w n).mp ((pi_pow_dvd_iff w (2*n)).mpr
    (by rw [hn]))
  have h : emb v = u := by
    rw [hv, map_mul, map_pow, map_ofNat] at hw
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (3 : ℂ) ≠ 0)) hw
  refine ⟨v, h, emb_injective ?_⟩
  rw [map_mul, emb_star, map_one, h, mul_comm, hu]

include ht in
/-- At full computational support the relative amplitudes have unit
Eisenstein norm. The phase convention keeps the original amplitude ψ(0). -/
theorem relative_units (hcard : Fintype.card K = 3^n) (h : Good T ψ) (hf : Full ψ) :
    ∃ z : K → E, (∀ x, ψ x = ψ 0 * emb (z x)) ∧ ∀ x, star (z x) * z x = 1 := by
  let r (x : K) := (Fintype.card K : ℂ) * (ψ x * conj (ψ 0))
  have hr (x) : r x * conj (r x) = 1 := by
    unfold r
    rw [map_mul, map_natCast, map_mul, Complex.conj_conj]
    calc
      _ = ((Fintype.card K : ℂ) * (ψ x * conj (ψ x))) *
          ((Fintype.card K : ℂ) * (ψ 0 * conj (ψ 0))) := by ring
      _ = 1 := by rw [full_scale_complex T h hf, full_scale_complex T h hf, one_mul]
  have hex (x) : ∃ v : E, emb v = r x ∧ star v * v = 1 := by
    obtain ⟨w, hw⟩ := clear_relative T ht h hf x
    apply cancel_scaled_phase (n := n) (w := w) (hr x)
    change emb w = (Fintype.card K : ℂ) * r x at hw
    rwa [hcard, Nat.cast_pow, Nat.cast_ofNat] at hw
  choose z hz hu using hex
  refine ⟨z, fun x => ?_, hu⟩
  rw [hz]
  calc
    _ = ψ x * ((Fintype.card K : ℂ) * (ψ 0 * conj (ψ 0))) := by
      rw [full_scale_complex T h hf, mul_one]
    _ = _ := by dsimp [r]; ring

include ht in
theorem relative_six (hcard : Fintype.card K = 3^n) (h : Good T ψ) (hf : Full ψ) :
    ∃ z : K → E, (∀ x, ψ x = ψ 0 * emb (z x)) ∧
      ∀ x, ∃ t : ZMod 3, z x = eps t ∨ z x = -eps t := by
  obtain ⟨z, he, hu⟩ := relative_units T ht hcard h hf
  exact ⟨z, he, fun x => six_units (hu x)⟩

/-- The positive exponent in W requires negating both measurement labels. -/
theorem decode_w {z : K → E} (he : ∀ x, ψ x = ψ 0 * emb (z x)) (a b : K) :
    (Real.sqrt (Fintype.card K : ℝ) : ℂ) * decode T (-a) ψ (-b) =
      ψ 0 * emb (W T z a b) := by
  have hs : (Real.sqrt (Fintype.card K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc (x : K) : -C T (-a) (-b) x = C T a b x := by
    unfold C
    rw [← map_neg]
    congr 1
    ring
  rw [decode, W, map_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [ket, chirp, map_div₀, Complex.conj_ofReal, phaseValue_conj (primeRoot_primitive 3),
    hc, ← mul_assoc, mul_div_cancel₀ _ hs, he x, map_mul, emb_eps]
  ring

theorem measured_scale (h : Good T ψ) (hf : Full ψ) {z : K → E}
    (he : ∀ x, ψ x = ψ 0 * emb (z x)) (a b : K) :
    Complex.normSq (emb (W T z a b)) =
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) *
        Complex.normSq (decode T (-a) ψ (-b))) := by
  have hn := congrArg Complex.normSq (decode_w T he a b)
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity),
    Complex.normSq_mul] at hn
  rw [hn, ← mul_assoc, full_scale T h hf 0, one_mul]

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.relative_units
#print axioms StabilizerFlatness.Ternary.relative_six
#print axioms StabilizerFlatness.Ternary.decode_w
