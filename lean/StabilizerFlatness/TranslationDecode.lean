import StabilizerFlatness.TranslationBasic
import StabilizerFlatness.GraphDecoder

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

namespace Translation

/-- In the graph basis a translation permutes outcomes by M a and
multiplies each by a Gaussian unit. -/
theorem dec_xlate (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (a y : Bits n) :
    decG M (xlate a z) y = star (graph M y a) * decG M z (y + M.mulVec a) := by
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  rw [decG_spec M (xlate_mem hz a), mul_left_comm, decG_spec M hz, innerG, innerG,
    Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => star (graph M y x) * xlate a z x)]
  apply Finset.sum_congr rfl
  intro x _
  change star (graph M y (x + a)) * z (x + a + a) = _
  rw [add_assoc, twice, add_zero, graph_add M hm y a x,
    show graph M (y + M.mulVec a) x = graph M y x * walsh (M.mulVec a) x by
      rw [graph, graph, walsh_add, mul_assoc]]
  simp only [star_mul]
  ring

theorem dec_diff (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (a y : Bits n) :
    decG M (z - xlate a z) y =
      decG M z y - star (graph M y a) * decG M z (y + M.mulVec a) := by
  rw [← dec_xlate M hm hz, eq_sub_iff_add_eq, ← Pi.add_apply,
    ← decG_add M (xlate_sub_mem hz a) (xlate_mem hz a), sub_add_cancel]

private theorem graph_zero (y x : Bits n) : graph 0 y x = walsh y x := by
  simp [graph, chirp, diagPhase, signBit]

private theorem dec_mod {w : Bits n → G} (hw : w ∈ lattice n) (b x : Bits n) :
    decG 0 (walsh b * w) x = decG 0 w (x + b) := by
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  rw [decG_spec _ (lattice_mul (walsh_mem b) hw), decG_spec _ hw]
  simp only [innerG, graph_zero, walsh_star, Pi.mul_apply]
  simp only [walsh_add, mul_assoc]

private theorem dec_star {w : Bits n → G} (hw : w ∈ lattice n) (x : Bits n) :
    decG 0 (star w) x = star (ii ^ n) * star (decG 0 w x) := by
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  rw [decG_spec _ (lattice_star hw), star_pow, star_ii, ← mul_assoc, ← mul_pow,
    mul_comm η, ← star_eta, ← star_pow, ← star_mul', decG_spec _ hw]
  simp only [innerG, graph_zero, walsh_star, star_sum, star_mul, Pi.star_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem inv_add (M : BinMat n) {f g : Bits n → G} (hf : f ∈ lattice n)
    (hg : g ∈ lattice n) :
    decInvG M (f + g) = decInvG M f + decInvG M g := by
  funext x
  simp only [decInvG, decG_add _ hf hg, Pi.add_apply, mul_add]

theorem inv_smul (M : BinMat n) {f : Bits n → G} (hf : f ∈ lattice n) (c : G) :
    decInvG M (c • f) = c • decInvG M f := by
  funext x
  simp only [decInvG, decG_smul _ hf, Pi.smul_apply, smul_eq_mul]
  ring

/-- Pull a modulation back through the graph decoder. -/
theorem inv_mod (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (b x : Bits n) :
    decInvG M (walsh b * decG M z) x =
      star (chirp M b) * walsh b (M.mulVec x) * z (x + b) := by
  have h : decInvG M (walsh b * decG M z) x =
      chirp M x * star (chirp M (x + b)) * decInvG M (decG M z) (x + b) := by
    rw [decInvG, dec_mod (decG_mem M hz), decInvG,
      mul_assoc (chirp M x) (star _), ← mul_assoc (star _), chirp_unit, one_mul]
  rw [h, decInvG_decG M hz, add_comm x b, chirp_add M hm x b, star_mul, star_mul,
      walsh_star, walsh_comm (M.mulVec x)]
  calc
    _ = (star (chirp M x) * chirp M x) *
      (star (chirp M b) * walsh b (M.mulVec x) * z (b + x)) := by ac_rfl
    _ = _ := by rw [chirp_unit, one_mul]

/-- Pull complex conjugation and a modulation back through the decoder.
The residual sign is the tested obstruction to reality. -/
theorem inv_mod_star (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (b x : Bits n) :
    decInvG M (walsh b * star (decG M z)) x =
      (ii ^ n * chirp M b) * (walsh M.diag x * walsh b (M.mulVec x)) *
      star (z (x + b)) := by
  have h : decInvG M (walsh b * star (decG M z)) x =
      chirp M x * ii ^ n * chirp M (x + b) * star (decInvG M (decG M z) (x + b)) := by
    rw [decInvG, dec_mod (lattice_star (decG_mem M hz)), dec_star (decG_mem M hz),
      decInvG, star_mul, star_mul]
    symm
    calc
      _ = (star (chirp M (x + b)) * chirp M (x + b)) *
          (chirp M x * (ii ^ n * (star (ii ^ n) * star (decG 0 (decG M z) (x + b))))) := by
        ac_rfl
      _ = _ := by rw [chirp_unit, one_mul]
  rw [h, decInvG_decG M hz, add_comm x b, chirp_add M hm x b,
    walsh_comm (M.mulVec x), ← chirp_sq]
  ring

end Translation

/-- Case in which every decoded entry already contains both factors of η. -/
theorem translation_easy (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (he : ∀ x, (2 : G) ∣ decG M z x)
    (a y : Bits n) : (2 : G) ∣ decG M (z - xlate a z) y := by
  rw [Translation.dec_diff M hm hz]
  exact dvd_sub (he y) (dvd_mul_of_dvd_right (he _) _)

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.Translation.dec_xlate
#print axioms StabilizerFlatness.Binary.Translation.inv_mod_star
#print axioms StabilizerFlatness.Binary.translation_easy
