import StabilizerFlatness.PrimeOverlap
import StabilizerFlatness.BinaryLiftBasic

namespace StabilizerFlatness.Prime

set_option autoImplicit false

variable {p n : ℕ} [Fact p.Prime] {B : Type*}

/-- The number of positive probabilities times the cardinality of the
intersection is exactly the Hilbert-space dimension. -/
theorem joint_support (F : StabilizerBases p n B (primeRoot p))
    {ψ : Labels (Fin n) p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    {M : Submodule (ZMod p) (PhaseSpace (Fin n) p)} (hm : Lagrangian M)
    (he : ∀ v ∈ M, ∃ c : ℂ, EigenAt (primeRoot p) 0 ψ v c) (j : B) :
    IsFlat (fun i => bornProbability (F.basis j i) ψ) ∧
      Binary.supportCount (fun i => bornProbability (F.basis j i) ψ) *
        Nat.card ↥(F.block j ⊓ M) = p^n := by
  let P (i) := bornProbability (F.basis j i) ψ
  have hp (i) : 0 ≤ P i := Complex.normSq_nonneg _
  have hs : ∑ i, P i = 1 := sum_bornProbability _ ψ (basis_resolution (F.orthonormal j)) hn
  have hval (i) (hi : 0 < P i) : (p : ℝ)^n * P i = (Nat.card ↥(F.block j ⊓ M) : ℝ) :=
    joint_overlap (basis_norm (F.orthonormal j) i) hn (F.lagrangian j) hm (F.joint j i) he hi
  have hq : (p : ℝ)^n ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hflat : IsFlat P := fun i k hi hk =>
    mul_left_cancel₀ hq ((hval i hi).trans (hval k hk).symm)
  refine ⟨hflat, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, 0 < P i := by
    by_contra! h
    have hle := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [hs] at hle
    exact one_pos.not_ge hle
  have heq : (Binary.supportCount P : ℝ) * (Nat.card ↥(F.block j ⊓ M) : ℝ) = (p : ℝ)^n := by
    rw [← hval i hi, mul_left_comm, Binary.supportCount_mul hflat hp hs hi, mul_one]
  exact_mod_cast heq

/-- Every stabilizer passes both the flatness and support-size tests in
each stabilizer basis, without requiring a complete family. -/
theorem stabilizer_pass (F : StabilizerBases p n B (primeRoot p))
    {ψ : Labels (Fin n) p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hs : IsStabilizerState ψ) (j : B) :
    IsFlat (fun i => bornProbability (F.basis j i) ψ) ∧
      Binary.supportCount (fun i => bornProbability (F.basis j i) ψ) ∣ p^n := by
  obtain ⟨_, _, hm, _, hb, k, rfl⟩ := hs
  obtain ⟨hf, hc⟩ := joint_support F hn hm (hb k) j
  exact ⟨hf, _, hc.symm⟩

/-- A Lagrangian contains too few labels to meet every member of a
complete stabilizer MUB away from zero. -/
theorem transverse_block [Fintype B] (F : StabilizerBases p n B (primeRoot p))
    (hF : F.IsCompleteMUB) {M : Submodule (ZMod p) (PhaseSpace (Fin n) p)}
    (hm : Lagrangian M) : ∃ j, Nat.card ↥(F.block j ⊓ M) = 1 := by
  classical
  have hsp : F.IsSpread := by
    by_cases hd : 1 ≤ n
    · exact complete_spread hd F hF
    · have hz : n = 0 := by omega
      subst n
      intro v hv
      exact (hv (Subsingleton.elim _ _)).elim
  by_contra! hall
  have hmeet (j : B) : ∃ v : M, v.val ≠ 0 ∧ v.val ∈ F.block j := by
    by_contra! h
    apply hall j
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨0, fun v => Subtype.ext ?_⟩
    change v.val = 0
    by_contra hne
    exact h ⟨v.val, v.property.2⟩ hne v.property.1
  choose f hf using hmeet
  have hinj : Function.Injective f := by
    intro j k hjk
    have hk : (f j).val ∈ F.block k := by rw [hjk]; exact (hf k).2
    exact (hsp _ (hf j).1).unique (hf j).2 hk
  have hcard : Nat.card M = Nat.card (Labels (Fin n) p) := lagrangian_card hm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_labels] at hcard
  have hle := Fintype.card_le_of_injective f hinj
  rw [hF.1, hcard] at hle
  omega

/-- Every stabilizer has full support in at least one basis of an
arbitrary complete stabilizer MUB. -/
theorem stabilizer_full [Fintype B] (F : StabilizerBases p n B (primeRoot p))
    (hF : F.IsCompleteMUB) {ψ : Labels (Fin n) p → ℂ}
    (hn : ∑ x, Complex.normSq (ψ x) = 1) (hs : IsStabilizerState ψ) :
    ∃ j, Binary.supportCount (fun i => bornProbability (F.basis j i) ψ) = p^n := by
  obtain ⟨_, _, hm, _, hb, k, rfl⟩ := hs
  obtain ⟨j, hj⟩ := transverse_block F hF hm
  refine ⟨j, ?_⟩
  have hc := (joint_support F hn hm (hb k) j).2
  rwa [hj, mul_one] at hc

end StabilizerFlatness.Prime

#print axioms StabilizerFlatness.Prime.joint_support
#print axioms StabilizerFlatness.Prime.stabilizer_pass
#print axioms StabilizerFlatness.Prime.transverse_block
#print axioms StabilizerFlatness.Prime.stabilizer_full
