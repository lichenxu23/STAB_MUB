import StabilizerFlatness.BinaryLiftCoordinates
import StabilizerFlatness.BinaryLiftFinal
import StabilizerFlatness.PairCriterion
import StabilizerFlatness.DecodedCases

namespace StabilizerFlatness.Binary

open scoped ComplexConjugate
set_option autoImplicit false

variable {n : ℕ} {B : Type*} [Fintype B]

private theorem lift_prob_at {ψ : Bits n → ℂ} {c : ℂ} {z : Bits n → G}
    (hz : ∀ x, ψ x = c * GaussianInt.toComplex (z x)) (t : Bits n) :
    (Complex.normSq (ψ t) : ℂ) =
      (c * conj c) * GaussianInt.toComplex (star (z t) * z t) := by
  rw [← Complex.mul_conj, hz, map_mul, map_mul, GaussianInt.toComplex_star]
  ac_rfl

private theorem lift_positive {ψ : Bits n → ℂ} {c : ℂ} {z : Bits n → G}
    (hc : c ≠ 0) (hz : ∀ x, ψ x = c * GaussianInt.toComplex (z x))
    {t : Bits n} (ht : z t ≠ 0) : 0 < Complex.normSq (ψ t) := by
  rw [Complex.normSq_pos, hz]
  exact mul_ne_zero hc (fun h => ht (GaussianInt.toComplex_injective (h.trans (map_zero _).symm)))

theorem lift_graph_zero (M : BinMat n) (ψ : Bits n → ℂ) (c : ℂ) (hc : c ≠ 0)
    (z : Bits n → G) (hz : ∀ x, ψ x = c * GaussianInt.toComplex (z x))
    (y : Bits n) (hy : bornProbability (normalizedGraph M y) ψ = 0) :
    innerG (graph M y) z = 0 := by
  have he := scaled_graph_probability M y z c
  rw [← (funext hz), hy, Complex.ofReal_zero, mul_zero, map_mul,
    GaussianInt.toComplex_star] at he
  have h0 := (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hc ((map_ne_zero (starRingEnd ℂ)).mpr hc))
  have hz0 : GaussianInt.toComplex (innerG (graph M y) z) = 0 := by
    by_contra hn
    exact mul_ne_zero ((map_ne_zero _).mpr hn) hn h0
  exact GaussianInt.toComplex_injective (hz0.trans (map_zero _).symm)

/-- Compare a positive graph entry with an occupied computational
coordinate. All scaling constants cancel in the integral equality. -/
theorem lift_graph_ratio (M : BinMat n) (ψ : Bits n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (h0 : IsFlat (fun x => Complex.normSq (ψ x)))
    (hg : IsFlat (fun y => bornProbability (normalizedGraph M y) ψ))
    (c : ℂ) (hc : c ≠ 0) (z : Bits n → G)
    (hz : ∀ x, ψ x = c * GaussianInt.toComplex (z x))
    (t : Bits n) (ht : z t ≠ 0)
    (y : Bits n) (hy : 0 < bornProbability (normalizedGraph M y) ψ) :
    (supportCount (fun y => bornProbability (normalizedGraph M y) ψ) : G) *
      (star (innerG (graph M y) z) * innerG (graph M y) z) =
      (2 : G)^n * (supportCount (fun x => Complex.normSq (ψ x)) : G) *
      (star (z t) * z t) := by
  have hcomp := count_times_entry h0 (fun _ => Complex.normSq_nonneg _) hψ t
    (lift_positive hc hz ht)
  rw [lift_prob_at hz] at hcomp
  have hgraph := count_times_entry hg (fun _ => Complex.normSq_nonneg _)
    (sum_graph_probability M ψ hψ) y hy
  have he := scaled_graph_probability M y z c
  rw [← funext hz] at he
  apply GaussianInt.toComplex_injective
  rw [map_mul, map_natCast, map_mul _ ((2 : G)^n * _), map_mul _ ((2 : G)^n), map_pow,
    map_ofNat, map_natCast]
  apply mul_left_cancel₀ (mul_ne_zero hc ((map_ne_zero (starRingEnd ℂ)).mpr hc))
  rw [mul_left_comm, ← he, mul_left_comm, hgraph, mul_one]
  calc
    _ = (2 : ℂ)^n * 1 := (mul_one _).symm
    _ = _ := by rw [← hcomp]; ac_rfl

/-- Remove the exact dyadic part of the support size on the left.
The remaining odd multiplier is coprime to all powers of two. -/
private theorem lift_eta_dvd {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (hmax : k.factorization 2 ≤ l.factorization 2) {a Q : G}
    (he : (k : G) * (star a * a) = (2 : G)^n * (l : G) * Q) :
    η ^ n ∣ a := by
  let b := k.factorization 2
  obtain ⟨u, hu⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization (k := b) hk).mpr le_rfl
  obtain ⟨v, hv⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hl).mpr hmax
  change l = 2 ^ b * v at hv
  have hodd : ¬ (2 : ℕ) ∣ u := by
    rintro ⟨s, hs⟩
    have h : 2 ^ (b + 1) ∣ k := ⟨s, by rw [pow_succ, mul_assoc, ← hs]; exact hu⟩
    exact (Nat.not_succ_le_self b) ((Nat.prime_two.pow_dvd_iff_le_factorization hk).mp h)
  have hr : residue (u : G) = 1 := by
    rw [map_natCast]
    exact (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ (mt (ZMod.natCast_eq_zero_iff u 2).mp hodd)
  rw [eta_pow_dvd_iff_norm]
  apply (odd_coprime_two hr).symm.pow_left.dvd_of_dvd_mul_left
  refine ⟨(v : G) * Q, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero b (two_ne_zero : (2 : G) ≠ 0))
  rw [hu, hv, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [← mul_assoc _ (u : G), he, mul_assoc, mul_assoc, mul_left_comm ((2 : G)^n)]

omit [Fintype B] in
private theorem lift_mem (hn : 1 ≤ n) (F : DecodedSpread n B)
    (z : Bits n → G) (hd : ∀ j y, η ^ n ∣ innerG (graph (F.matrix j) y) z) :
    z ∈ lattice n := by
  apply (mem_lattice_iff_pairing z).mpr
  intro f hf
  rw [← F.generation hn] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨j, y⟩, rfl⟩ := hf
    exact hd j y
  | zero => simp [innerG]
  | add f g _ _ ih ik =>
    simp only [innerG, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
    exact dvd_add ih ik
  | smul r f _ ih =>
    simpa only [innerG, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum, mul_assoc,
      mul_left_comm (star r)] using dvd_mul_of_dvd_right ih (star r)

/-- S2.8 in coordinates decoded at a basis maximizing the dyadic
valuation of the support. No odd norm factor or lift is assumed. -/
theorem lemma_S2_8 (hn : 1 ≤ n) (F : DecodedSpread n B) (ψ : Bits n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (h0 : IsFlat (fun x => Complex.normSq (ψ x)))
    (hg : ∀ j, IsFlat (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ))
    (hmax : ∀ j, (supportCount (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ)).factorization 2 ≤
      (supportCount (fun x => Complex.normSq (ψ x))).factorization 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ z : Bits n → G,
      (∀ x, ψ x = c * GaussianInt.toComplex (z x)) ∧ z ∈ lattice n ∧
      residue (z 0) = 1 ∧ ∀ x, star (z x) * z x = star (z 0) * z 0 := by
  obtain ⟨c, hc, z, hz, t, ht⟩ := lift_eta_primitive F ψ hψ h0 hg
  have ht0 : z t ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hm : z ∈ lattice n := by
    apply lift_mem hn F
    intro j y
    rcases (Complex.normSq_nonneg _ : 0 ≤ bornProbability (normalizedGraph (F.matrix j) y) ψ).eq_or_lt
      with hy | hy
    · rw [lift_graph_zero _ ψ c hc z hz y hy.symm]
      exact dvd_zero _
    · exact lift_eta_dvd (supportCount_pos (fun _ => Complex.normSq_nonneg _)
        (sum_graph_probability (F.matrix j) ψ hψ)).ne'
        (supportCount_pos (fun _ => Complex.normSq_nonneg _) hψ).ne' (hmax j)
        (lift_graph_ratio _ ψ hψ h0 (hg j) c hc z hz t ht0 y hy)
  have hr (x) : residue (z x) = residue (z 0) := by
    have he := (residue_eq_zero_iff _).mpr (lattice_congr hm x)
    rwa [map_sub, sub_eq_zero] at he
  have hr0 : residue (z 0) = 1 := (hr t).symm.trans ht
  have hpos (x) : 0 < Complex.normSq (ψ x) := by
    apply lift_positive hc hz
    intro h
    have he := (hr x).trans hr0
    rw [h, map_zero] at he
    exact zero_ne_one he
  refine ⟨c, hc, z, hz, hm, hr0, fun x => ?_⟩
  apply GaussianInt.toComplex_injective
  apply mul_left_cancel₀ (mul_ne_zero hc ((map_ne_zero (starRingEnd ℂ)).mpr hc))
  rw [← lift_prob_at hz, ← lift_prob_at hz]
  exact congrArg Complex.ofReal (h0 x 0 (hpos x) (hpos 0))

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.lift_graph_ratio
#print axioms StabilizerFlatness.Binary.lemma_S2_8
