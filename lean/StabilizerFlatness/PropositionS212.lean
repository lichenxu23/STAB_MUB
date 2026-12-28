import StabilizerFlatness.BinaryFrame
import StabilizerFlatness.BinaryMeasurements
import StabilizerFlatness.DecodedRigidity

namespace StabilizerFlatness.Binary
open scoped Classical
set_option autoImplicit false
variable {n : ℕ} {B : Type*} [Fintype B]

/-- The geometric and operational descriptions of the same binary
measurement family are equivalent. -/
theorem binary_complete_iff_spread (hn : 1 ≤ n)
    (F : StabilizerBases 2 n B (primeRoot 2)) : F.IsCompleteMUB ↔ F.IsSpread := by
  refine ⟨binary_spread hn F, fun hs => ?_⟩
  have hd : ∀ j k v, v ≠ 0 → v ∈ F.block j → v ∈ F.block k → j = k :=
    fun _ _ v hv hj hk => (hs v hv).unique hj hk
  refine ⟨(spread_iff_count hn F.block F.lagrangian hd).mp hs, ?_⟩
  intro j k hjk i l
  have he (v : ↥(F.block j ⊓ F.block k)) : v = 0 := by
    apply Subtype.ext
    by_contra hne
    exact hjk (hd j k v hne v.property.1 v.property.2)
  have hone : Nat.card ↥(F.block j ⊓ F.block k) = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨0, he⟩
  let P (s : Bits n) := bornProbability (F.basis j s) (F.basis k l)
  have hle (s : Bits n) (_ : s ∈ Finset.univ) : P s ≤ ((2 : ℝ)^n)⁻¹ := by
    by_cases hp : 0 < P s
    · have h := binary_overlap (basis_norm (F.orthonormal j) s)
        (basis_norm (F.orthonormal k) l) (F.lagrangian j) (F.lagrangian k)
        (F.joint j s) (F.joint k l) hp
      rw [hone, Nat.cast_one] at h
      exact le_of_eq (inv_eq_of_mul_eq_one_right h).symm
    · exact (le_of_not_gt hp).trans (by positivity)
  have hsum : ∑ s, P s = ∑ _s : Bits n, ((2 : ℝ)^n)⁻¹ := by
    rw [show ∑ s, P s = 1 from sum_bornProbability _ _ (basis_resolution (F.orthonormal j))
      (basis_norm (F.orthonormal k) l)]
    rw [Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul]
    push_cast
    exact (mul_inv_cancel₀ (by positivity)).symm
  push_cast
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ _)

/-- Proposition S2.12. No distinguished basis, support count, dyadic
rationality, decoder, or phase congruence is part of the input. -/
theorem proposition_S2_12 (hn : 1 ≤ n)
    (F : StabilizerBases 2 n B (primeRoot 2)) (hF : F.IsCompleteMUB)
    (ψ : Bits n → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔ ∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ) := by
  refine ⟨binary_flat_of_stabilizer F hψ, fun hf => ?_⟩
  let P (j : B) (i : Bits n) := bornProbability (F.basis j i) ψ
  have hne : (Finset.univ : Finset B).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, hF.1]
    exact Nat.succ_pos _
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => (supportCount (P j)).factorization 2) hne
  obtain ⟨F', ψ', _, hs', hv, hψ', he, hback⟩ :=
    exists_vertical_frame hn F hF (binary_spread hn F hF) j₀ ψ hψ
  let D := decode F'.block F'.lagrangian hs' j₀ hv
  obtain ⟨e, he₀⟩ := vertical_born F' j₀ hv ψ'
  have hvp (i) : Complex.normSq (ψ' i) = P j₀ (e i) := (he₀ i).trans (he j₀ _)
  have hg (j : {j : B // j ≠ j₀}) :
      ∃ d : Equiv.Perm (Bits n), ∀ i,
        bornProbability (normalizedGraph (D.matrix j) i) ψ' = P j.val (d i) := by
    obtain ⟨d, hd⟩ := decoded_born F' hs' j₀ hv ψ' j
    exact ⟨d, fun i => (hd i).trans (he j.val _)⟩
  choose d hd using hg
  apply hback
  apply decoded_rigidity hn D ψ' hψ' (flat_perm e hvp (hf j₀))
    (fun j => flat_perm (d j) (hd j) (hf j.val))
  intro j
  rw [supportCount_perm (d j) (hd j), supportCount_perm e hvp]
  exact hmax j.val (Finset.mem_univ _)

/-- The same statement with just the partition condition on the given
Lagrangian blocks in place of operational mutual unbiasedness. -/
theorem proposition_S2_12_of_spread (hn : 1 ≤ n)
    (F : StabilizerBases 2 n B (primeRoot 2)) (hs : F.IsSpread)
    (ψ : Bits n → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔ ∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ) :=
  proposition_S2_12 hn F ((binary_complete_iff_spread hn F).mpr hs) ψ hψ

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.binary_complete_iff_spread
#print axioms StabilizerFlatness.Binary.proposition_S2_12
#print axioms StabilizerFlatness.Binary.proposition_S2_12_of_spread
