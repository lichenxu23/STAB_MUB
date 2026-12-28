import StabilizerFlatness.Translation
import StabilizerFlatness.DecodedCases
import StabilizerFlatness.LatticeDescent

namespace StabilizerFlatness.Binary
set_option autoImplicit false

variable {n : ℕ} {B : Type*} [Fintype B]

/-- Translation descent (S2.11). In a canonical frame it holds for every
translation, so it also holds for each single-bit flip. The norm identity
on decoded coordinates is obtained from Born flatness in decoded_norm. -/
theorem lemma_S2_11 (hn : 1 ≤ n) (F : DecodedSpread n B) {z : Bits n → G}
    (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (k : B → ℕ) (hp : ∀ j, 0 < k j)
    (hk : ∀ j y, decG (F.matrix j) z y ≠ 0 →
      (k j : G) * (star (decG (F.matrix j) z y) * decG (F.matrix j) z y) =
      2^n * (star (z 0) * z 0)) :
    (∀ a : Bits n, ∃ v ∈ lattice n, ∀ x, z x - z (x+a) = η^2 * v x) ∧
    ∃ v ∈ lattice n, ∀ x, z x - 1 = η * v x := by
  have hQ : residue (star (z 0) * z 0) = 1 := by
    rw [map_mul, Translation.residue_star, ho, one_mul]
  have hd (a : Bits n) : ∃ v ∈ lattice n, ∀ x, z x - z (x+a) = η^2 * v x := by
    apply graph_descent hn F (xlate_sub_mem hz a)
    intro j y
    exact translation_trichotomy (F.matrix j) (F.symmetric j) hz ho hc
      (decoded_cases (decG_mem _ hz) hQ (hp j) (hk j)) a y
  exact ⟨hd, lattice_descent hz ho hd⟩

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.lemma_S2_11
