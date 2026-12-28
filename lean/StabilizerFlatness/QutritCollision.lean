import StabilizerFlatness.PrimeReconstruction

/-! The collision identity with no divisibility or full-support hypothesis. -/
namespace StabilizerFlatness.Qutrit
open scoped ComplexConjugate
open Binary (supportCount supportCount_mul supportCount_pos)
set_option autoImplicit false

variable {B : Type*} [Fintype B]
section Collision
variable {p n : ℕ} [Fact p.Prime]
local notation "X" => Labels (Fin n) p

private theorem weight_expansion (b ψ : X → ℂ) :
    bornWeight b ψ = ∑ st : X × X,
      (conj (b st.1) * b st.2) * pureKernel ψ st.1 st.2 := by
  simp only [bornWeight, map_sum, map_mul, Complex.conj_conj,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  unfold pureKernel
  ring

private theorem trace_kernel (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    ∑ x, pureKernel ψ x x = 1 := by
  simp only [pureKernel, Complex.mul_conj, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]

/-- Weighting the measured projectors by their Born probabilities gives
the input projector plus the identity. -/
private theorem weighted_projectors (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB)
    (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) (x y : X) :
    (∑ ji : B × X, (F.basis ji.1 ji.2 x * conj (F.basis ji.1 ji.2 y)) *
      bornWeight (F.basis ji.1 ji.2) ψ) =
      pureKernel ψ x y + if x = y then 1 else 0 := by
  have hpair (st : X × X) :
      (∑ ji : B × X, (F.basis ji.1 ji.2 x * conj (F.basis ji.1 ji.2 y)) *
        (conj (F.basis ji.1 ji.2 st.1) * F.basis ji.1 ji.2 st.2)) =
      (if (x,y) = st then 1 else 0) +
        (if x = y then 1 else 0) * (if st.2 = st.1 then 1 else 0) := by
    rcases st with ⟨s,t⟩
    simpa only [Fintype.sum_prod_type, Prod.mk.injEq] using
      Prime.second_moment hn F hF x y s t
  simp only [weight_expansion, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← mul_assoc] at hpair ⊢
  simp only [hpair, add_mul, Finset.sum_add_distrib]
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  by_cases hxy : x = y <;> simp [hxy, Fintype.sum_prod_type, trace_kernel ψ hψ]

/-- Contract the weighted sum against the input projector. -/
theorem collision_sum (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB)
    (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    ∑ j, ∑ i, bornProbability (F.basis j i) ψ ^ 2 = 2 := by
  have hs (b : X → ℂ) : bornWeight b ψ ^ 2 = ∑ st : X × X,
      ((b st.2 * conj (b st.1)) * bornWeight b ψ) * pureKernel ψ st.1 st.2 := by
    rw [sq]
    conv_lhs => arg 1; rw [weight_expansion]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hk (x y : X) : pureKernel ψ y x * pureKernel ψ x y =
      pureKernel ψ x x * pureKernel ψ y y := by unfold pureKernel; ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_ofNat, bornProbability_coe]
  change (∑ j : B, ∑ i : X, bornWeight (F.basis j i) ψ ^ 2) = (2 : ℂ)
  rw [← Fintype.sum_prod_type (fun ji : B × X => bornWeight (F.basis ji.1 ji.2) ψ ^ 2)]
  simp only [hs]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, weighted_projectors hn F hF ψ hψ,
    add_mul, Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type, trace_kernel ψ hψ,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
  have hsum : (∑ x : X, ∑ y : X, pureKernel ψ y x * pureKernel ψ x y) = (1 : ℂ) := by
    calc
      _ = (∑ x, pureKernel ψ x x) * ∑ y, pureKernel ψ y y := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hk x y
      _ = _ := by rw [trace_kernel ψ hψ, one_mul]
  rw [hsum, one_add_one_eq_two]

/-- Flatness alone turns each basis contribution into a reciprocal. -/
theorem reciprocal_sum (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB)
    (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (hf : ∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ)) :
    ∑ j, (supportCount (fun i => bornProbability (F.basis j i) ψ) : ℝ)⁻¹ = 2 := by
  refine Eq.trans ?_ (collision_sum hn F hF ψ hψ)
  apply Finset.sum_congr rfl
  intro j _
  let P := fun i => bornProbability (F.basis j i) ψ
  have hn' : ∑ i, P i = 1 :=
    sum_bornProbability _ ψ (basis_resolution (F.orthonormal j)) hψ
  have hp (i) : 0 ≤ P i := Complex.normSq_nonneg _
  change (supportCount P : ℝ)⁻¹ = ∑ i, P i ^ 2
  calc
    _ = (supportCount P : ℝ)⁻¹ * ∑ i, P i := by rw [hn', mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0 < P i
      · rw [sq, inv_eq_of_mul_eq_one_right (supportCount_mul (hf j) hp hn' hi)]
      · rw [le_antisymm (le_of_not_gt hi) (hp i), mul_zero, sq, mul_zero]

end Collision

/-- For one qutrit, once singleton supports are excluded, all four
reciprocal supports are at most one half. Their sum forces equality. -/
theorem support_cases
    (F : StabilizerBases 3 1 B (primeRoot 3)) (hF : F.IsCompleteMUB)
    (ψ : Labels (Fin 1) 3 → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (hf : ∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ)) :
    (∃ j, supportCount (fun i => bornProbability (F.basis j i) ψ) = 1) ∨
    ∀ j, supportCount (fun i => bornProbability (F.basis j i) ψ) = 2 := by
  let k := fun j => supportCount (fun i => bornProbability (F.basis j i) ψ)
  by_cases he : ∃ j, k j = 1
  · exact Or.inl he
  right
  have hle (j) (_ : j ∈ Finset.univ) : (k j : ℝ)⁻¹ ≤ ((2 : ℕ) : ℝ)⁻¹ := by
    have hp : 0 < k j := supportCount_pos (fun _ => Complex.normSq_nonneg _)
      (sum_bornProbability _ ψ (basis_resolution (F.orthonormal j)) hψ)
    have hne : k j ≠ 1 := fun h => he ⟨j,h⟩
    exact inv_anti₀ (by norm_num) (Nat.cast_le.mpr (by omega))
  have heq : (∑ j, (k j : ℝ)⁻¹) = ∑ _j : B, ((2 : ℕ) : ℝ)⁻¹ := by
    unfold k
    rw [reciprocal_sum le_rfl F hF ψ hψ hf, Finset.sum_const, Finset.card_univ, hF.1,
      nsmul_eq_mul]
    norm_num
  intro j
  exact Nat.cast_inj (R := ℝ) |>.mp <| inv_injective
    ((Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ _))

end StabilizerFlatness.Qutrit

#print axioms StabilizerFlatness.Qutrit.collision_sum
#print axioms StabilizerFlatness.Qutrit.reciprocal_sum
#print axioms StabilizerFlatness.Qutrit.support_cases
