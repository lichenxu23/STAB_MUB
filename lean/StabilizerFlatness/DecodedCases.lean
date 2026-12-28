import StabilizerFlatness.TranslationBasic

namespace StabilizerFlatness.Binary

set_option autoImplicit false

/-- A power of η divides a Gaussian integer exactly when the same power
of two divides its squared modulus. -/
theorem eta_pow_dvd_iff_norm (m : ℕ) (z : G) :
    η ^ m ∣ z ↔ (2 : G) ^ m ∣ star z * z := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨star u * u, ?_⟩
    rw [star_mul, star_pow, ← star_eta_mul, mul_pow]
    ac_rfl
  · induction m generalizing z with
    | zero => simp
    | succ m ih =>
      intro hd
      rw [pow_succ'] at hd
      have hz : η ∣ z := by
        have h := (residue_eq_zero_iff _).mpr
          (dvd_trans (show η ∣ (2 : G) from ⟨star η, by decide⟩)
            (dvd_trans (dvd_mul_right _ _) hd))
        rw [map_mul, Translation.residue_star] at h
        exact (residue_eq_zero_iff _).mp (or_self_iff.mp (mul_eq_zero.mp h))
      obtain ⟨u, rfl⟩ := hz
      have hu : star (η * u) * (η * u) = 2 * (star u * u) := by
        rw [star_mul, ← star_eta_mul]
        ac_rfl
      rw [hu, mul_dvd_mul_iff_left (two_ne_zero : (2 : G) ≠ 0)] at hd
      rw [pow_succ']
      exact mul_dvd_mul_left η (ih u hd)

theorem two_dvd_iff_norm (z : G) : (2 : G) ∣ z ↔ (4 : G) ∣ star z * z := by
  rw [show (4 : G) = 2 ^ 2 by decide, ← eta_pow_dvd_iff_norm]
  exact ⟨dvd_trans (show η ^ 2 ∣ (2 : G) from ⟨-ii, by decide⟩),
    dvd_trans (show (2 : G) ∣ η ^ 2 from ⟨ii, by decide⟩)⟩

/-- All lattice coordinates have the same residue. If it vanishes,
uniformity on the support forces the next divisibility test to give
the same answer at every occupied coordinate. -/
theorem decoded_cases {n : ℕ} {w : Bits n → G} (hw : w ∈ lattice n)
    {Q : G} (_hQ : residue Q = 1) {k : ℕ} (hk : 0 < k)
    (h : ∀ y, w y ≠ 0 → (k : G) * (star (w y) * w y) = (2 : G) ^ n * Q) :
    (residue (w 0) = 1 ∧ ∀ x, star (w x) * w x = star (w 0) * w 0) ∨
      ((∀ x, η ∣ w x) ∧ ∀ x, w x ≠ 0 → ¬ (2 : G) ∣ w x) ∨
      (∀ x, (2 : G) ∣ w x) := by
  have he (x y : Bits n) (hx : w x ≠ 0) (hy : w y ≠ 0) :
      star (w x) * w x = star (w y) * w y :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k : G) ≠ 0) ((h x hx).trans (h y hy).symm)
  have hr (x : Bits n) : residue (w x) = residue (w 0) := by
    have hd := (residue_eq_zero_iff _).mpr (lattice_congr hw x)
    rw [map_sub, sub_eq_zero] at hd
    exact hd
  by_cases h0 : residue (w 0) = 1
  · have hn (x : Bits n) : w x ≠ 0 := by
      intro hz
      have hm := (hr x).trans h0
      rw [hz, map_zero] at hm
      exact zero_ne_one hm
    exact Or.inl ⟨h0, fun x => he x 0 (hn x) (hn 0)⟩
  right
  by_cases hd : ∀ x, (2 : G) ∣ w x
  · exact Or.inr hd
  left
  refine ⟨fun x => (residue_eq_zero_iff _).mp ((hr x).trans
    ((show ∀ b : ZMod 2, b ≠ 1 → b = 0 by decide) _ h0)), ?_⟩
  intro x hx heven
  apply hd
  intro y
  by_cases hy : w y = 0
  · rw [hy]; exact dvd_zero _
  · rw [two_dvd_iff_norm, he y x hy hx]
    exact (two_dvd_iff_norm _).mp heven

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.eta_pow_dvd_iff_norm
#print axioms StabilizerFlatness.Binary.decoded_cases
