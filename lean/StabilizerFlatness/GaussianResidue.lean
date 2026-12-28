import StabilizerFlatness.BinaryBasic

namespace StabilizerFlatness.Binary

set_option autoImplicit false

/-- Reduction modulo 1 + i sends i to 1 in the two-element field. -/
def residue : G →+* ZMod 2 :=
  Zsqrtd.lift ⟨1, by decide⟩

theorem residue_apply (z : G) : residue z = ((z.re + z.im : ℤ) : ZMod 2) := by
  change (z.re : ZMod 2) + (z.im : ZMod 2) * 1 = _
  rw [mul_one, Int.cast_add]

theorem residue_eta : residue η = 0 := by decide

theorem residue_star_eta : residue (star η) = 0 := by decide

/-- Given z with even coordinate sum 2k, the quotient by 1 + i has
real part k and imaginary part z.im - k. -/
theorem residue_eq_zero_iff (z : G) : residue z = 0 ↔ η ∣ z := by
  constructor
  · intro h
    rw [residue_apply, ZMod.intCast_eq_zero_iff_even] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨⟨k, z.im - k⟩, ?_⟩
    ext <;> simp [η]
    omega
  · rintro ⟨q, rfl⟩
    rw [map_mul, residue_eta, zero_mul]

theorem residue_surjective : Function.Surjective residue := by
  intro x
  exact ⟨(x.val : G), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem norm_one_residue {z : G} (hz : star z * z = 1) : residue z = 1 := by
  have h : residue z ≠ 0 := by
    intro h0
    have he := congrArg residue hz
    rw [map_mul, h0, mul_zero, map_one] at he
    exact zero_ne_one he
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ h

/-- The diagonal quotient 2^n / η^n is the nth power of the conjugate of η. -/
theorem diag_residue {n : ℕ} (hn : 1 ≤ n) {z : G} (hz : η ^ n * z = 2 ^ n) :
    residue z = 0 := by
  have he : z = star η ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
    rw [hz, ← mul_pow, mul_comm η, star_eta_mul]
  rw [he, map_pow, residue_star_eta, zero_pow (Nat.ne_of_gt hn)]

/-- The off-diagonal norm condition makes the divided entry a unit. -/
theorem offdiag_residue {n : ℕ} {z : G}
    (hz : star (η ^ n * z) * (η ^ n * z) = 2 ^ n) : residue z = 1 := by
  apply norm_one_residue
  apply mul_left_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : G) ≠ 0))
  calc
    _ = (star η * η) ^ n * (star z * z) := by rw [star_eta_mul]
    _ = star (η ^ n * z) * (η ^ n * z) := by rw [mul_pow, star_mul, star_pow]; ring
    _ = _ := by rw [hz, mul_one]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.residue_eq_zero_iff
#print axioms StabilizerFlatness.Binary.residue_surjective
#print axioms StabilizerFlatness.Binary.norm_one_residue
#print axioms StabilizerFlatness.Binary.diag_residue
#print axioms StabilizerFlatness.Binary.offdiag_residue
