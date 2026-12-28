import StabilizerFlatness.BinaryLiftReconstruction

namespace StabilizerFlatness.Binary

set_option autoImplicit false

/-- An odd Gaussian integer is coprime to every power of two. -/
theorem odd_coprime_two {a : G} (ha : residue a = 1) : IsCoprime a (2 : G) := by
  obtain ⟨r, hr⟩ := (residue_eq_zero_iff (a - 1)).mp (by rw [map_sub, map_one, ha, sub_self])
  have he : IsCoprime a η := by
    refine ⟨1, -r, ?_⟩
    rw [one_mul, neg_mul, mul_comm r, ← hr]
    abel
  exact (he.pow_right (n := 2)).of_isCoprime_of_dvd_right
    (by rw [eta_sq]; exact dvd_mul_left _ _)

/-- A Gaussian unit congruent to 1 modulo 4 is 1. -/
private theorem unit_mod_four {v : G} (hv : star v * v = 1) (hc : (4 : G) ∣ v - 1) :
    v = 1 := by
  have he := congrArg Zsqrtd.re hv
  simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_one] at he
  have hr : -1 ≤ v.re ∧ v.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg v.im]
  have hi : -1 ≤ v.im ∧ v.im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg v.re]
  obtain ⟨w, hw⟩ := hc
  have h₁ := congrArg Zsqrtd.re hw
  have h₂ := congrArg Zsqrtd.im hw
  simp [Zsqrtd.re_mul, Zsqrtd.im_mul] at h₁ h₂
  ext <;> simp <;> omega

variable {n : ℕ} {B : Type*} [Fintype B]

/-- Final coordinate step of S2.12. Integral reconstruction makes z(0)
divide each coordinate after a power of two is cleared. Its odd residue
removes that power. No global Gaussian primitivity is required. -/
theorem canonical_constant (F : DecodedSpread n B) (z : Bits n → G)
    (h0 : residue (z 0) = 1)
    (hu : ∀ x, star (z x) * z x = star (z 0) * z 0)
    (hcan : ∀ x, (4 : G) ∣ z x - z 0)
    (hdy : ∀ j y, star (z 0) * z 0 ∣
      star (innerG (graph (F.matrix j) y) z) * innerG (graph (F.matrix j) y) z) :
    ∀ x, z x = z 0 := by
  have hn : z 0 ≠ 0 := by
    intro he
    rw [he, map_zero] at h0
    exact zero_ne_one h0
  have hns : star (z 0) ≠ 0 := star_ne_zero.mpr hn
  have hp := odd_coprime_two h0
  intro x
  by_cases hx : x = 0
  · rw [hx]
  have hd : star (z 0) * z 0 ∣ (2 : G)^(2*n) * (z x * star (z 0)) := by
    rw [← graph_reconstruct_offdiag_G F z hx]
    exact Finset.dvd_sum (fun j _ => Finset.dvd_sum (fun y _ =>
      dvd_mul_of_dvd_left (hdy j y) _))
  have hz : z 0 ∣ (2 : G)^(2*n) * z x := by
    obtain ⟨r, hr⟩ := hd
    refine ⟨r, ?_⟩
    apply mul_left_cancel₀ hns
    rw [← mul_assoc (star (z 0)) (z 0), ← hr]
    ac_rfl
  obtain ⟨v, hv⟩ := hp.pow_right.dvd_of_dvd_mul_left hz
  have hv1 : star v * v = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero hns hn)
    rw [mul_one]
    conv_rhs => rw [← hu x, hv, star_mul]
    ac_rfl
  have hc : (4 : G) ∣ v - 1 := by
    have h4 : IsCoprime (4 : G) (z 0) := by
      rw [show (4 : G) = 2 ^ 2 by decide]
      exact hp.symm.pow_left
    apply h4.dvd_of_dvd_mul_left
    rw [mul_sub, mul_one, ← hv]
    exact hcan x
  rw [hv, unit_mod_four hv1 hc, mul_one]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.canonical_constant
