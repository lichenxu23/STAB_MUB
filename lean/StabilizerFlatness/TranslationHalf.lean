import StabilizerFlatness.TranslationDecode
import StabilizerFlatness.Canonical

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

namespace Translation

/-- Dividing a lattice function with vanishing residue by η gives an
affine function after reduction. -/
theorem affine_quotient (w : Bits n → G) (hw : w ∈ lattice n)
    (hη : ∀ x, η ∣ w x) :
    ∃ (u : Bits n → G) (b : Bits n), (∀ x, w x = η * u x) ∧
      ∀ x, residue (u x) - residue (u 0) = coordinateDot b x := by
  choose u hu using hη
  obtain ⟨b, hb⟩ := affine_mod_two w hw
  refine ⟨u, b, hu, ?_⟩
  intro x
  have hd := dvd_trans (show η ^ 2 ∣ (2 : G) from ⟨-ii, by decide⟩) (hb x)
  rw [hu, hu, ← mul_sub, ← mul_sub, sq, mul_dvd_mul_iff_left eta_ne_zero,
    ← residue_eq_zero_iff, map_sub, map_sub, map_natCast, ZMod.natCast_zmod_val] at hd
  exact sub_eq_zero.mp hd

/-- A modulation stabilizing the decoded ket has a translation as its
pullback up to a scalar, so it commutes with all translation labels. -/
theorem support_sign (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (b : Bits n) (ε : G) (hε : ε ^ 2 = 1)
    (he : walsh b * decG M z = ε • decG M z) (a : Bits n) :
    walsh b (M.mulVec a) = 1 := by
  have he' := congrArg (decInvG M) he
  rw [inv_smul M (decG_mem M hz), decInvG_decG M hz] at he'
  have hγ : residue (ε * star (chirp M b)) = 1 := by
    have hr : residue ε = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hε.trans (one_pow 2).symm) with rfl | rfl <;> decide
    rw [map_mul, hr, one_mul, residue_star, norm_one_residue (chirp_unit _ _)]
  have hall (x : Bits n) :
      z x + ε * star (chirp M b) * walsh b (M.mulVec x) * z (x + b) = 2 * z x := by
    have h := congrFun he' x
    rw [inv_mod M hm hz, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_assoc ε, mul_assoc ε, h, ← mul_assoc ε, ← sq, hε, one_mul, two_mul]
  refine canonical_sign (f := z) a b hc hc ho hγ (walsh_sign _ _) hz (hall a) ?_
  simpa only [Matrix.mulVec_zero, walsh_comm b 0, walsh_zero, mul_one, zero_add] using hall 0

end Translation

open Translation

/-- In the valuation-one case, the support indicator is the residue of
the quotient by η. Its affine part is fixed by every tested translation. -/
theorem translation_half (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (hη : ∀ x, η ∣ decG M z x)
    (he : ∀ x, decG M z x ≠ 0 → ¬ (2 : G) ∣ decG M z x)
    (a y : Bits n) : (2 : G) ∣ decG M (z - xlate a z) y := by
  obtain ⟨u,b,hu,hb⟩ := affine_quotient _ (decG_mem M hz) hη
  let ε := signBit (1 - residue (u 0))
  have hε : ε ^ 2 = 1 := (show ∀ d : ZMod 2, signBit d ^ 2 = 1 by decide) _
  have hmod : walsh b * decG M z = ε • decG M z := by
    funext x
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : decG M z x = 0
    · rw [hx, mul_zero, mul_zero]
    have hx' : residue (u x) ≠ 0 := by
      intro hd
      apply he x hx
      rw [hu]
      exact dvd_trans (show (2 : G) ∣ η ^ 2 from ⟨ii, by decide⟩) (by
        rw [sq]
        exact mul_dvd_mul_left η ((residue_eq_zero_iff _).mp hd))
    rw [walsh_dot, ← hb, (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ hx']
  have hs := support_sign M hm hz ho hc b ε hε hmod a
  rw [walsh_dot] at hs
  have h0 := (show ∀ t : ZMod 2, signBit t = 1 → t = 0 by decide) _ hs
  have hres : residue (u (y + M.mulVec a)) = residue (u y) := by
    have h := hb (y + M.mulVec a)
    rw [show coordinateDot b (y + M.mulVec a) =
      coordinateDot b y + coordinateDot b (M.mulVec a) by
        simp only [coordinateDot, Pi.add_apply, mul_add, Finset.sum_add_distrib], h0, add_zero, ← hb y] at h
    exact sub_left_inj.mp h
  rw [dec_diff M hm hz, hu, hu, mul_left_comm, ← mul_sub]
  apply dvd_trans (show (2 : G) ∣ η ^ 2 from ⟨ii, by decide⟩)
  rw [sq]
  apply mul_dvd_mul_left
  rw [← residue_eq_zero_iff, map_sub, map_mul, residue_star,
    norm_one_residue (graph_point_unit _ _ _), one_mul, hres, sub_self]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.translation_half
