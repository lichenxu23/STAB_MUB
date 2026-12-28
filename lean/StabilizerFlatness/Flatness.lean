import StabilizerFlatness.PropositionS213

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate
set_option autoImplicit false

/-- Flatness means equality of all positive probabilities. -/
def IsFlat {X : Type*} (P : X → ℝ) : Prop :=
  ∀ i j, 0 < P i → 0 < P j → P i = P j

/-- For a normalized distribution, a positive entry of a flat table is the
reciprocal of the number of positive entries. -/
theorem IsFlat.rational {X : Type*} [Fintype X] {P : X → ℝ}
    (hf : IsFlat P) (hpos : ∀ i, 0 ≤ P i) (hs : ∑ i, P i = 1) (i : X) :
    ∃ q : ℚ, (q : ℝ) = P i := by
  by_cases hi : 0 < P i
  · let S := Finset.univ.filter (fun j => 0 < P j)
    have hsum : ∑ j ∈ S, P j = ∑ j, P j :=
      Finset.sum_filter_of_ne (fun j _ hj => lt_of_le_of_ne (hpos j) (Ne.symm hj))
    have hone : (S.card : ℝ) * P i = 1 := by
      calc
        _ = ∑ _j ∈ S, P i := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ S, P j := Finset.sum_congr rfl fun j hj =>
          hf i j hi (Finset.mem_filter.mp hj).2
        _ = 1 := hsum.trans hs
    refine ⟨(S.card : ℚ)⁻¹, ?_⟩
    rw [Rat.cast_inv, Rat.cast_natCast]
    exact inv_eq_of_mul_eq_one_right hone
  · refine ⟨0, ?_⟩
    rw [Rat.cast_zero]
    exact le_antisymm (hpos i) (le_of_not_gt hi)

/-- Resolving the identity gives normalization of each Born table, by
specializing the weighted permutation formula to the identity operator. -/
theorem sum_bornProbability {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X]
    (b : A → X → ℂ) (ψ : X → ℂ)
    (hres : ∀ x y, ∑ i, b i y * conj (b i x) = if y = x then 1 else 0)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) : ∑ i, bornProbability (b i) ψ = 1 := by
  have h := weightedPermutation_born (Equiv.refl X) b ψ (fun _ => 1) (fun _ => 1)
    hres (by intro i x; rfl)
  apply Complex.ofReal_injective
  change Complex.ofRealHom (∑ i, bornProbability (b i) ψ) = Complex.ofRealHom 1
  rw [← hψ, map_sum, map_sum]
  simpa only [Equiv.refl_apply, pureKernel, mul_one, Complex.mul_conj,
    Complex.ofRealHom_eq_coe, bornProbability_coe] using h.symm

variable {p n : ℕ} [Fact p.Prime] {B : Type*}

/-- Every positive outcome in this basis has the same numerator, namely
the size of the intersection of the two fixed joint eigenlabel subgroups. -/
theorem flatness_of_stabilizer (hp : 5 ≤ p)
    (F : StabilizerBases p n B (primeRoot p)) {ψ : Labels (Fin n) p → ℂ}
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) (hs : IsStabilizerState ψ) (j : B) :
    IsFlat (fun i => bornProbability (F.basis j i) ψ) := by
  obtain ⟨a, ha⟩ := exists_half (p := p) hp
  have hω := primeRoot_primitive p
  obtain ⟨M, hcM, _, heM⟩ := (isStabilizer_centered_iff hω a ψ).mpr
    ((stabilizerState_iff_joint hp hψ).mp hs)
  let L := (F.block j).toAddSubgroup
  have hd : (Fintype.card (Labels (Fin n) p) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hval (i) (hi : 0 < bornProbability (F.basis j i) ψ) :
      (Fintype.card (Labels (Fin n) p) : ℂ) * bornWeight (F.basis j i) ψ =
        (Nat.card ↥(L ⊓ M) : ℂ) := by
    obtain ⟨χ, hχ⟩ := overlap_character hω ha (basis_norm (F.orthonormal j) i) hψ L M
      (lagrangian_card (F.lagrangian j)) hcM (F.centered_joint hω a j i) heM
    split at hχ
    · exact hχ
    · rw [← bornProbability_coe] at hχ
      exact (mul_ne_zero hd (Complex.ofReal_ne_zero.mpr hi.ne') hχ).elim
  intro i k hi hk
  apply Complex.ofReal_injective
  rw [bornProbability_coe, bornProbability_coe]
  exact mul_left_cancel₀ hd ((hval i hi).trans (hval k hk).symm)

/-- The pure-state flatness criterion for every symplectic spread in
prime characteristic at least five. -/
theorem flatness_iff_stabilizer_of_spread (hp : 5 ≤ p) (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsSpread)
    (ψ : Labels (Fin n) p → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ)) ↔ IsStabilizerState ψ := by
  constructor
  · intro hf
    apply (proposition_S2_13_of_spread hp hn F hF ψ hψ).mpr
    intro j
    exact (hf j).rational (fun _ => Complex.normSq_nonneg _)
      (sum_bornProbability _ ψ (basis_resolution (F.orthonormal j)) hψ)
  · exact flatness_of_stabilizer hp F hψ

/-- Theorem 1 for a single prime-power block of characteristic at least
five. No assumption on support sizes is needed. -/
theorem flatness_iff_stabilizer [Fintype B] (hp : 5 ≤ p) (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB)
    (ψ : Labels (Fin n) p → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ)) ↔ IsStabilizerState ψ :=
  flatness_iff_stabilizer_of_spread hp hn F
    ((F.complete_iff_spread hp hn (primeRoot_primitive p)).mp hF) ψ hψ

end StabilizerFlatness

#print axioms StabilizerFlatness.IsFlat.rational
#print axioms StabilizerFlatness.sum_bornProbability
#print axioms StabilizerFlatness.flatness_of_stabilizer
#print axioms StabilizerFlatness.flatness_iff_stabilizer_of_spread
#print axioms StabilizerFlatness.flatness_iff_stabilizer
