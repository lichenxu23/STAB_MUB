import StabilizerFlatness.BinaryLiftReconstruction

namespace StabilizerFlatness.Binary

open scoped ComplexConjugate
set_option autoImplicit false

variable {X : Type*} [Fintype X] {n : ℕ} {B : Type*} [Fintype B]

theorem count_times_entry {P : X → ℝ} (hf : IsFlat P) (hp : ∀ i, 0 ≤ P i)
    (hs : ∑ i, P i = 1) (i : X) (hi : 0 < P i) :
    (supportCount P : ℂ) * (P i : ℂ) = 1 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, supportCount_mul hf hp hs hi, Complex.ofReal_one]

private theorem clear_weight {P : X → ℝ} (hf : IsFlat P) (hp : ∀ i, 0 ≤ P i)
    (hs : ∑ i, P i = 1) {D : ℕ} (hd : supportCount P ∣ D) (i : X) :
    ∃ a : G, GaussianInt.toComplex a = (D : ℂ) * (P i : ℂ) := by
  by_cases hi : 0 < P i
  · obtain ⟨r, hr⟩ := hd
    refine ⟨r, ?_⟩
    rw [hr, Nat.cast_mul, mul_right_comm, count_times_entry hf hp hs i hi,
      one_mul, map_natCast]
  · exact ⟨0, by rw [le_antisymm (le_of_not_gt hi) (hp i), Complex.ofReal_zero,
      mul_zero, map_zero]⟩

theorem sum_graph_probability (M : BinMat n) (ψ : Bits n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    ∑ y, bornProbability (normalizedGraph M y) ψ = 1 :=
  sum_bornProbability _ _ (basis_resolution (normalizedGraph_orthonormal M)) hψ

/-- Clear a common denominator in one nonzero column of the reconstructed
projector. The graph terms use only the actual measured tables. -/
theorem lift_to_gaussian (F : DecodedSpread n B) (ψ : Bits n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (h0 : IsFlat (fun x => Complex.normSq (ψ x)))
    (hg : ∀ j, IsFlat (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ z : Bits n → G, ∀ x, ψ x = c * GaussianInt.toComplex (z x) := by
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 0 := by
    by_contra! h
    simp [h] at hψ
  let P₀ := fun x => Complex.normSq (ψ x)
  let P := fun j y => bornProbability (normalizedGraph (F.matrix j) y) ψ
  let D := supportCount P₀ * ∏ j, supportCount (P j)
  have hn (j) : ∑ y, P j y = 1 := sum_graph_probability _ _ hψ
  have hp (j y) : 0 ≤ P j y := Complex.normSq_nonneg _
  have hD : D ≠ 0 :=
    mul_ne_zero (supportCount_pos (fun _ => Complex.normSq_nonneg _) hψ).ne'
      (Finset.prod_ne_zero_iff.mpr (fun j _ => (supportCount_pos (hp j) (hn j)).ne'))
  have hd (j) : supportCount (P j) ∣ D := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun i => supportCount (P i)) (Finset.mem_univ j)) _
  choose b hb using fun j y => clear_weight (hg j) (hp j) (hn j) (hd j) y
  have hex (x) : ∃ z : G, GaussianInt.toComplex z =
      (D : ℂ) * ((2 : ℂ)^n * (ψ x * conj (ψ t))) := by
    by_cases hxt : x = t
    · subst x
      obtain ⟨a, ha⟩ := clear_weight h0 (fun _ => Complex.normSq_nonneg _) hψ
        (show supportCount P₀ ∣ D from dvd_mul_right _ _) t
      exact ⟨(2 : G)^n * a, by
        rw [map_mul, map_pow, map_ofNat, ha, Complex.mul_conj, mul_left_comm]⟩
    · refine ⟨∑ j, ∑ y, b j y *
        (graph (F.matrix j) y x * star (graph (F.matrix j) y t)), ?_⟩
      rw [← graph_reconstruct_offdiag F ψ hxt]
      simp only [map_sum, map_mul, hb, Finset.mul_sum, mul_assoc]
  choose z hz using hex
  let d := (D : ℂ) * ((2 : ℂ)^n * conj (ψ t))
  have hd0 : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hD)
    (mul_ne_zero (pow_ne_zero n two_ne_zero) ((map_ne_zero _).mpr ht))
  refine ⟨d⁻¹, inv_ne_zero hd0, z, fun x => ?_⟩
  apply mul_left_cancel₀ hd0
  rw [mul_inv_cancel_left₀ hd0, hz]
  dsimp [d]
  ring

/-- Removing the common factor 1 + i until at least one coordinate is
odd suffices. Odd Gaussian primes need not be removed. -/
theorem lift_eta_primitive (F : DecodedSpread n B) (ψ : Bits n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (h0 : IsFlat (fun x => Complex.normSq (ψ x)))
    (hg : ∀ j, IsFlat (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ z : Bits n → G,
      (∀ x, ψ x = c * GaussianInt.toComplex (z x)) ∧ ∃ t, residue (z t) = 1 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 0 := by
    by_contra! h
    simp [h] at hψ
  let P (m : ℕ) := ∃ c : ℂ, c ≠ 0 ∧ ∃ z : Bits n → G,
    (∀ x, ψ x = c * GaussianInt.toComplex (z x)) ∧ (z t).norm.natAbs = m
  have hex : ∃ m, P m := by
    obtain ⟨c, hc, z, hz⟩ := lift_to_gaussian F ψ hψ h0 hg
    exact ⟨_, c, hc, z, hz, rfl⟩
  obtain ⟨c, hc, z, hz, hm⟩ := Nat.find_spec hex
  refine ⟨c, hc, z, hz, ?_⟩
  by_contra! h
  have hd (x) : η ∣ z x := (residue_eq_zero_iff _).mp
    ((show ∀ b : ZMod 2, b ≠ 1 → b = 0 by decide) _ (h x))
  choose w hw using hd
  have hη : GaussianInt.toComplex η ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ GaussianInt.toComplex_injective
      (mem_nonZeroDivisors_of_ne_zero eta_ne_zero)
  have hp : P ((w t).norm.natAbs) := by
    refine ⟨c * GaussianInt.toComplex η, mul_ne_zero hc hη, w, fun x => ?_, rfl⟩
    rw [hz, hw, map_mul, mul_assoc]
  have hlt : 0 < (w t).norm.natAbs := by
    apply Int.natAbs_pos.mpr
    apply mt GaussianInt.norm_eq_zero.mp
    intro he
    rw [hz, hw, he, mul_zero, map_zero, mul_zero] at ht
    exact ht rfl
  rw [hw, Zsqrtd.norm_mul, show η.norm = 2 from rfl, Int.natAbs_mul,
    show (2 : ℤ).natAbs = 2 from rfl] at hm
  have := Nat.find_min' hex hp
  omega

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.lift_eta_primitive
