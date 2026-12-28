import StabilizerFlatness.TranslationFull
import StabilizerFlatness.TranslationHalf

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

/-- S2.11, coordinate step. A graph decoder sends every translation
difference to an entrywise even Gaussian array in all three support cases. -/
theorem translation_trichotomy (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (ht : (residue (decG M z 0) = 1 ∧ ∀ x, star (decG M z x) * decG M z x =
          star (decG M z 0) * decG M z 0) ∨
      ((∀ x, η ∣ decG M z x) ∧ ∀ x, decG M z x ≠ 0 → ¬ (2 : G) ∣ decG M z x) ∨
      (∀ x, (2 : G) ∣ decG M z x)) (a y : Bits n) :
    (2 : G) ∣ decG M (z - xlate a z) y := by
  rcases ht with ⟨hw, he⟩ | ⟨hη, he⟩ | he
  · exact translation_full M hm hz ho hc hw he a y
  · exact translation_half M hm hz ho hc hη he a y
  · exact translation_easy M hm hz he a y

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.translation_trichotomy
