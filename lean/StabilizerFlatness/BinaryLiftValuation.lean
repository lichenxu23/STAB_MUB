import StabilizerFlatness.BinaryLift
import StabilizerFlatness.DecodedNorm

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ} {B : Type*} [Fintype B]

/-- Exact valuation of a decoded coordinate expressed without a convention
for the valuation of zero. The equation concerns occupied coordinates. -/
theorem decoded_eta_threshold {k : ℕ} {Q w : G} (hk : 0 < k) (hQ : residue Q = 1)
    (he : (k : G) * (star w * w) = 2 ^ n * Q) (m : ℕ) :
    η ^ m ∣ w ↔ m + k.factorization 2 ≤ n := by
  let b := k.factorization 2
  obtain ⟨u, hu⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization (k := b) hk.ne').mpr le_rfl
  have hodd : ¬ (2 : ℕ) ∣ u := by
    rintro ⟨s, hs⟩
    have h : 2 ^ (b + 1) ∣ k := ⟨s, by rw [pow_succ, mul_assoc, ← hs]; exact hu⟩
    exact (Nat.not_succ_le_self b) ((Nat.prime_two.pow_dvd_iff_le_factorization hk.ne').mp h)
  have hr : residue (u : G) = 1 := by
    rw [map_natCast]
    exact (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ (mt (ZMod.natCast_eq_zero_iff u 2).mp hodd)
  have htwo : ¬ IsUnit (2 : G) := by
    intro h
    exact (h.map residue).ne_zero (by decide)
  have hu' : (2 : G)^b * (u : G) = k := by
    conv_rhs => rw [hu]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ↔ (2 : G)^m ∣ star w * w := eta_pow_dvd_iff_norm _ _
    _ ↔ (2 : G)^m ∣ (u : G) * (star w * w) :=
      ⟨fun h => dvd_mul_of_dvd_right h _, (odd_coprime_two hr).symm.pow_left.dvd_of_dvd_mul_left⟩
    _ ↔ (2 : G)^(m+b) ∣ (k : G) * (star w * w) := by
      rw [Nat.add_comm m b, pow_add, ← hu', mul_assoc ((2 : G)^b),
        mul_dvd_mul_iff_left (pow_ne_zero b two_ne_zero)]
    _ ↔ (2 : G)^(m+b) ∣ (2 : G)^n := by
      rw [he]
      exact ⟨(odd_coprime_two hQ).symm.pow_left.dvd_of_dvd_mul_right,
        fun h => dvd_mul_of_dvd_left h _⟩
    _ ↔ _ := pow_dvd_pow_iff two_ne_zero htwo

/-- Full support and the norm and valuation statements of S2.8. The
Gaussian decoder decG is used for each noncomputational basis. -/
theorem lemma_S2_8_full (hn : 1 ≤ n) (F : DecodedSpread n B) (ψ : Bits n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (h0 : IsFlat (fun x => Complex.normSq (ψ x)))
    (hg : ∀ j, IsFlat (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ))
    (hmax : ∀ j, (supportCount (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ)).factorization 2 ≤
      (supportCount (fun x => Complex.normSq (ψ x))).factorization 2) :
    supportCount (fun x => Complex.normSq (ψ x)) = 2^n ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∃ z : Bits n → G,
      (∀ x, ψ x = c * GaussianInt.toComplex (z x)) ∧ z ∈ lattice n ∧
      residue (z 0) = 1 ∧ (∀ x, star (z x) * z x = star (z 0) * z 0) ∧
      innerG z z = 2^n * (star (z 0) * z 0) ∧
      ∀ j, decG (F.matrix j) z ∈ lattice n ∧ ∀ y, decG (F.matrix j) z y ≠ 0 →
        let k := supportCount (fun v => bornProbability (normalizedGraph (F.matrix j) v) ψ)
        let w := decG (F.matrix j) z y
        (k : G) * (star w * w) = 2^n * (star (z 0) * z 0) ∧
        ∀ m, η ^ m ∣ w ↔ m + k.factorization 2 ≤ n := by
  obtain ⟨c, hc, z, hz, hm, hr, hu⟩ := lemma_S2_8 hn F ψ hψ h0 hg hmax
  have hQ : residue (star (z 0) * z 0) = 1 := by
    rw [map_mul, Translation.residue_star, hr, one_mul]
  have hpos (x) : 0 < Complex.normSq (ψ x) := by
    rw [Complex.normSq_pos, hz]
    refine mul_ne_zero hc (fun h => ?_)
    have he : z x = 0 := GaussianInt.toComplex_injective (h.trans (map_zero _).symm)
    rw [← hu x, he, mul_zero, map_zero] at hQ
    exact zero_ne_one hQ
  refine ⟨?_, c, hc, z, hz, hm, hr, hu, ?_, fun j => ⟨?_, ?_⟩⟩
  · unfold supportCount
    rw [Finset.filter_true_of_mem (fun i _ => hpos i), Finset.card_univ, card_bits]
  · simp only [innerG, hu, Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  · exact decG_mem _ hm
  · intro y hy
    have he := decoded_norm hm hu hz hψ (F.matrix j) (hg j) y hy
    exact ⟨he, decoded_eta_threshold (supportCount_pos (fun _ => Complex.normSq_nonneg _)
      (sum_graph_probability (F.matrix j) ψ hψ)) hQ he⟩

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.decoded_eta_threshold
#print axioms StabilizerFlatness.Binary.lemma_S2_8_full
