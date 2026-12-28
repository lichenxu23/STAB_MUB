import StabilizerFlatness.TranslationDecode
import StabilizerFlatness.RealLattice
import StabilizerFlatness.Canonical

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

namespace Translation

/-- Correct the phase of a full-support output. Its conjugate then agrees
with the negative of the corrected output modulo twice the lattice.
Undoing the correction introduces precisely the Walsh sign of the diagonal. -/
theorem corrected_conjugation {w : Bits n → G} (hw : w ∈ lattice n)
    (ho : residue (w 0) = 1) (he : ∀ x, star (w x) * w x = star (w 0) * w 0)
    (N : BinMat n) (t : Bits n) (hc : ∀ x, (4 : G) ∣ w x - graph N t x * w 0) :
    ∃ f ∈ lattice n, w + walsh N.diag * star w = (2 : G) • f := by
  let v := star (graph N t) * w
  have hv : v ∈ lattice n := lattice_mul (lattice_star (graph_mem _ _)) hw
  have h0 : v 0 = w 0 := by
    simp [v, graph, chirp_zero, walsh_comm t 0, walsh_zero]
  have hvn (x) : star (v x) * v x = star (v 0) * v 0 := by
    rw [h0]
    change star (star (graph N t x) * w x) * (star (graph N t x) * w x) = _
    rw [star_mul, star_star]
    calc
      _ = (star (graph N t x) * graph N t x) * (star (w x) * w x) := by ring
      _ = _ := by rw [graph_point_unit, one_mul, he]
  have hvc (x) : (4 : G) ∣ v x - v 0 := by
    rw [h0]
    have h := dvd_mul_of_dvd_right (hc x) (star (graph N t x))
    rw [mul_sub, ← mul_assoc, graph_point_unit, one_mul] at h
    exact h
  obtain ⟨f, hf, hr⟩ := real_lattice v hv (h0 ▸ ho) hvn hvc
  refine ⟨graph N t * f, lattice_mul (graph_mem _ _) hf, ?_⟩
  funext x
  change w x + walsh N.diag x * star (w x) = 2 * (graph N t x * f x)
  rw [mul_left_comm, ← hr x, ← graph_sq N t x]
  change _ = graph N t x * (star (graph N t x) * w x + star (star (graph N t x) * w x))
  rw [star_mul, star_star, mul_add, ← mul_assoc, mul_comm (graph N t x),
    graph_point_unit, one_mul]
  ring

/-- The inverse decoder carries the corrected conjugation identity to the
canonical input. Comparing the origin and any shift rules out a minus sign. -/
theorem full_sign (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (b : Bits n) (h : ∃ f ∈ lattice n, decG M z + walsh b * star (decG M z) = (2 : G) • f)
    (a : Bits n) : walsh M.diag a * walsh b (M.mulVec a) = 1 := by
  obtain ⟨f,hf,he⟩ := h
  have hw := decG_mem M hz
  have hh := congrArg (decInvG M) he
  rw [inv_add M hw (lattice_mul (walsh_mem b) (lattice_star hw)), decInvG_decG M hz,
    inv_smul M hf] at hh
  have hall (x : Bits n) := congrFun hh x
  simp only [Pi.add_apply, inv_mod_star M hm hz, Pi.smul_apply, smul_eq_mul] at hall
  have hγ : residue (ii ^ n * chirp M b) = 1 := by
    rw [map_mul, map_pow, show residue ii = 1 by decide, one_pow, one_mul,
      norm_one_residue (chirp_unit _ _)]
  have hs : walsh M.diag a * walsh b (M.mulVec a) = 1 ∨
      walsh M.diag a * walsh b (M.mulVec a) = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [mul_pow, walsh_sq, walsh_sq, one_mul, one_pow]
  have hd (x) : (4 : G) ∣ (star z) x - (star z) 0 := by
    obtain ⟨u,hu⟩ := hc x
    refine ⟨star u, ?_⟩
    simp only [Pi.star_apply, ← star_sub, hu, star_mul, star_ofNat, mul_comm]
  refine canonical_sign (d := star z) a b hc hd ?_ hγ hs (decInvG_mem M hf) (hall a) ?_
  · rw [Pi.star_apply, residue_star, ho]
  · simpa only [Matrix.mulVec_zero, walsh_comm b 0, walsh_comm M.diag 0,
      walsh_zero, mul_one, zero_add, Pi.star_apply] using hall 0

end Translation

open Translation

/-- S2.10 in graph coordinates. Once the decoded output is put in canonical
phase, the conjugated translation acts by a signed permutation. The sign
is uniform over all input arrays g in the lattice. -/
theorem translation_reality (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (hw : residue (decG M z 0) = 1)
    (he : ∀ x, star (decG M z x) * decG M z x = star (decG M z 0) * decG M z 0)
    (N : BinMat n) (t : Bits n) (hd : ∀ x, (4 : G) ∣ decG M z x - graph N t x * decG M z 0)
    (a y : Bits n) :
    ∃ ε : G, (ε = 1 ∨ ε = -1) ∧ ∀ g ∈ lattice n,
      star (graph N t y) * decG M (xlate a g) y =
        ε * (star (graph N t (y + M.mulVec a)) * decG M g (y + M.mulVec a)) := by
  have h := full_sign M hm hz ho hc N.diag
    (corrected_conjugation (decG_mem M hz) hw he N t hd) a
  let ε := star (graph N t y) * star (graph M y a) * graph N t (y + M.mulVec a)
  have hs : ε ^ 2 = 1 := by
    rw [show ε = _ from rfl, mul_pow, mul_pow, graph_star_sq, graph_star_sq, graph_sq,
      walsh_mul]
    calc
      _ = walsh N.diag y ^ 2 * (walsh M.diag a * walsh N.diag (M.mulVec a)) := by ring
      _ = 1 := by rw [h, walsh_sq, one_mul]
  refine ⟨ε, sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (one_pow 2).symm), ?_⟩
  intro g hg
  rw [dec_xlate M hm hg]
  dsimp only [ε]
  symm
  calc
    _ = (star (graph N t (y + M.mulVec a)) * graph N t (y + M.mulVec a)) *
        (star (graph N t y) * (star (graph M y a) * decG M g (y + M.mulVec a))) := by ring
    _ = _ := by rw [graph_point_unit, one_mul]

/-- Full-support branch of translation descent. -/
theorem translation_full (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (hw : residue (decG M z 0) = 1)
    (he : ∀ x, star (decG M z x) * decG M z x = star (decG M z 0) * decG M z 0)
    (a y : Bits n) : (2 : G) ∣ decG M (z - xlate a z) y := by
  obtain ⟨N, _, t, hd⟩ := canonicalize _ (decG_mem M hz) hw he
  obtain ⟨ε, hs, hε⟩ := translation_reality M hm hz ho hc hw he N t hd a y
  let w := fun x => star (graph N t x) * decG M z x
  have hw' (x) : (2 : G) ∣ w x - decG M z 0 := by
    have h := dvd_mul_of_dvd_right (hd x) (star (graph N t x))
    rw [mul_sub, ← mul_assoc, graph_point_unit, one_mul] at h
    exact dvd_trans ⟨2, by decide⟩ h
  have hdiff : (2 : G) ∣ w y - w (y + M.mulVec a) := by
    simpa using dvd_sub (hw' y) (hw' (y + M.mulVec a))
  have hsigned : (2 : G) ∣ w y - ε * w (y + M.mulVec a) := by
    rcases hs with rfl | rfl
    · rwa [one_mul]
    · convert dvd_add hdiff (dvd_mul_right (2 : G) (w (y + M.mulVec a))) using 1
      ring
  have hphase : star (graph N t y) * decG M (z - xlate a z) y =
      w y - ε * w (y + M.mulVec a) := by
    rw [dec_diff M hm hz, ← dec_xlate M hm hz, mul_sub, hε z hz]
  rw [← hphase] at hsigned
  have hu := dvd_mul_of_dvd_left hsigned (graph N t y)
  rwa [mul_right_comm, graph_point_unit, one_mul] at hu

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.translation_reality
#print axioms StabilizerFlatness.Binary.translation_full
