import StabilizerFlatness.TernaryLiftValuation
import StabilizerFlatness.TernaryMoment
import StabilizerFlatness.TernaryPoly
import StabilizerFlatness.TernaryQuotients
import StabilizerFlatness.TernaryFrame
import StabilizerFlatness.TernaryMeasurement

namespace StabilizerFlatness.Ternary
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K] [CharP K 3]
    (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hq : Fintype.card K = 3^n) {ψ : K → ℂ}

include ht hn hq in
/-- The residue is a constant sign by the uniform moments. The choice of
the origin as phase reference fixes this sign to be positive. -/
theorem full_phase (h : Good T ψ) (hf : Full ψ) :
    ∃ f : K → ZMod 3, ∀ x, ψ x = ψ 0 * emb (eps (f x)) := by
  obtain ⟨z, he, hu⟩ := relative_six T ht hq h hf
  have hz : z 0 = 1 := by
    apply emb_injective
    rw [map_one]
    apply mul_left_cancel₀ (hf 0)
    rw [mul_one]
    exact (he 0).symm
  have hs (x : K) : red (z x) = 1 ∨ red (z x) = -1 := by
    obtain ⟨t, hw | hw⟩ := hu x <;> simp [hw]
  have hb : Uniform T z n := (measured_dvd T ht hq h hf he).1
  have hc := constant_sign hn hq (s := fun x => red (z x)) hs
    (fun _ hj => uniform_moment ht hb hj)
  have hp (x : K) : ∃ t, z x = eps t := by
    obtain ⟨t, hw | hw⟩ := hu x
    · exact ⟨t, hw⟩
    · have hk := hc x
      simp only [hw, hz, map_neg, red_eps, map_one] at hk
      exact absurd hk (by decide : (-1 : ZMod 3) ≠ 1)
  choose f h₁ using hp
  exact ⟨f, fun x => by rw [← h₁]; exact he x⟩

include ht hn hq in
/-- At a partially occupied slope each coefficient already has the extra
factor. At a full slope the decoded vector has only cubic relative phases. -/
theorem measured_difference (h : Good T ψ) (hf : Full ψ)
    {z : K → E} (he : ∀ x, ψ x = ψ 0 * emb (z x)) : DiffBound T z n := by
  obtain ⟨hu, hp⟩ := measured_dvd T ht hq h hf he
  intro a b t
  by_cases hd : Full (decode T (-a) ψ)
  · obtain ⟨f,hf'⟩ := full_phase T ht hn hq (decode_good T ht h (-a)) hd
    have hw (k : K) : W T z a k = W T z a 0 * eps (f (-k)) := by
      apply emb_injective
      apply mul_left_cancel₀ (hf 0)
      rw [map_mul, ← mul_assoc, ← decode_w T he, ← decode_w T he, neg_zero,
        hf' (-k), mul_assoc]
    rw [hw (b+t), hw b, ← mul_sub, pow_succ]
    exact mul_dvd_mul (hu a 0) ((red_zero_iff _).mp (by simp))
  · exact dvd_sub (hp a hd _) (hp a hd _)

include ht hn hq in
theorem constant_bounds : Uniform T 1 n ∧ DiffBound T 1 n := by
  obtain ⟨e⟩ := equiv_of_card hq
  have h := constant_good T ht e
  have hf : Full (ket T 0 0) := by
    intro x
    rw [constant_ket, one_div]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have he : ∀ x, ket T 0 0 x = ket T 0 0 0 * emb ((1 : K → E) x) := by
    simp [constant_ket]
  exact ⟨(measured_dvd T ht hq h hf he).1, measured_difference T ht hn hq h hf he⟩

end StabilizerFlatness.Ternary
