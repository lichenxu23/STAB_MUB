import StabilizerFlatness.TranslationFull

namespace StabilizerFlatness.Binary

open scoped ComplexConjugate
set_option autoImplicit false

variable {n : ℕ}

/-- Entry of a graph decoder with the output corrected by the conjugate
of the fitted graph phase. The shared normalization is the positive square
root of the dimension. -/
noncomputable def correctedDecoder (M N : BinMat n) (t y x : Bits n) : ℂ :=
  conj (GaussianInt.toComplex (graph N t y) * normalizedGraph M y x)

theorem correctedDecoder_orthonormal (M N : BinMat n) (t y j : Bits n) :
    (∑ x, correctedDecoder M N t y x * conj (correctedDecoder M N t j x)) =
      if y = j then 1 else 0 := by
  calc
    _ = (conj (GaussianInt.toComplex (graph N t y)) * GaussianInt.toComplex (graph N t j)) *
        ∑ x, conj (normalizedGraph M y x) * normalizedGraph M j x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [correctedDecoder, Complex.conj_conj, map_mul]
      ring
    _ = _ := by
      rw [normalizedGraph_orthonormal]
      split
      · subst j
        rw [mul_one, ← GaussianInt.toComplex_star, ← map_mul, graph_point_unit, map_one]
      · rw [mul_zero]

open Translation

/-- S2.10 as a row identity, valid on every computational input coordinate.
The actual translation on the outcome labels is y ↦ y + M a. -/
theorem translation_reality_entries (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (hw : residue (decG M z 0) = 1)
    (he : ∀ x, star (decG M z x) * decG M z x = star (decG M z 0) * decG M z 0)
    (N : BinMat n) (t : Bits n) (hd : ∀ x, (4 : G) ∣ decG M z x - graph N t x * decG M z 0)
    (a y : Bits n) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ x, correctedDecoder M N t y (x + a) =
      ε * correctedDecoder M N t (y + M.mulVec a) x := by
  have h := full_sign M hm hz ho hc N.diag
    (corrected_conjugation (decG_mem M hz) hw he N t hd) a
  let e := graph N t y * graph M y a * star (graph N t (y + M.mulVec a))
  have hs : e ^ 2 = 1 := by
    dsimp only [e]
    rw [mul_pow, mul_pow, graph_sq, graph_sq, graph_star_sq, walsh_mul]
    calc
      _ = walsh N.diag y ^ 2 * (walsh M.diag a * walsh N.diag (M.mulVec a)) := by ring
      _ = 1 := by rw [h, walsh_sq, one_mul]
  refine ⟨conj (GaussianInt.toComplex e), ?_, ?_⟩
  · apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, ← map_pow, hs, map_one, map_one, one_pow]
  intro x
  have hg : graph N t y * graph M y (x + a) =
      e * (graph N t (y + M.mulVec a) * graph M (y + M.mulVec a) x) := by
    rw [graph_add M hm y a x, show graph M (y + M.mulVec a) x =
      graph M y x * walsh (M.mulVec a) x by rw [graph, graph, walsh_add, mul_assoc]]
    symm
    dsimp only [e]
    calc
      _ = (star (graph N t (y + M.mulVec a)) * graph N t (y + M.mulVec a)) *
          (graph N t y * (graph M y a * graph M y x * walsh (M.mulVec a) x)) := by ring
      _ = _ := by rw [graph_point_unit, one_mul]
  unfold correctedDecoder normalizedGraph
  rw [← map_mul, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    ← map_mul, ← map_mul, ← map_mul, hg]

/-- S2.10 in complex coordinates. For each translation the conjugated
operator has exactly one nonzero entry in each row and column, equal
to either 1 or -1. The equivalence records its underlying permutation. -/
theorem translation_signed_permutation (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (hw : residue (decG M z 0) = 1)
    (he : ∀ x, star (decG M z x) * decG M z x = star (decG M z 0) * decG M z 0)
    (N : BinMat n) (t : Bits n) (hd : ∀ x, (4 : G) ∣ decG M z x - graph N t x * decG M z 0)
    (a : Bits n) :
    ∃ (e : Bits n ≃ Bits n) (σ : Bits n → ℂ), (∀ y, σ y = 1 ∨ σ y = -1) ∧
      ∀ y j, (∑ x, correctedDecoder M N t y (x + a) * conj (correctedDecoder M N t j x)) =
        if e y = j then σ y else 0 := by
  choose σ hσ hrow using translation_reality_entries M hm hz ho hc hw he N t hd a
  refine ⟨Equiv.addRight (M.mulVec a), σ, hσ, ?_⟩
  intro y j
  simp only [hrow y, mul_assoc, ← Finset.mul_sum, correctedDecoder_orthonormal,
    mul_ite, mul_one, mul_zero]
  rfl

/-- One and the same correction works for every translation. -/
theorem exists_signed_decoder (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (hw : residue (decG M z 0) = 1)
    (he : ∀ x, star (decG M z x) * decG M z x = star (decG M z 0) * decG M z 0) :
    ∃ (N : BinMat n) (t : Bits n), (∀ j k, N j k = N k j) ∧
      (∀ x, (4 : G) ∣ decG M z x - graph N t x * decG M z 0) ∧
      ∀ a, ∃ (e : Bits n ≃ Bits n) (σ : Bits n → ℂ), (∀ y, σ y = 1 ∨ σ y = -1) ∧
        ∀ y j, (∑ x, correctedDecoder M N t y (x + a) * conj (correctedDecoder M N t j x)) =
          if e y = j then σ y else 0 := by
  obtain ⟨N, hN, t, hd⟩ := canonicalize _ (decG_mem M hz) hw he
  exact ⟨N, t, hN, hd, translation_signed_permutation M hm hz ho hc hw he N t hd⟩

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.correctedDecoder_orthonormal
#print axioms StabilizerFlatness.Binary.translation_reality_entries
#print axioms StabilizerFlatness.Binary.translation_signed_permutation
#print axioms StabilizerFlatness.Binary.exists_signed_decoder
