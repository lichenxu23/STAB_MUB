import StabilizerFlatness.LemmaS27

namespace StabilizerFlatness.Binary

set_option autoImplicit false
variable {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]

/-- Keep the whole basis j₀ and just the outcome y j in every other basis j. -/
def chosenIndices (j₀ : B) (y : B → Bits n) : Finset (B × Bits n) :=
  (Finset.univ.image fun i => (j₀, i)) ∪
  ((Finset.univ.erase j₀).image fun j => (j, y j))

theorem mem_chosenIndices (j₀ j : B) (y : B → Bits n) (i : Bits n) :
    (j, i) ∈ chosenIndices j₀ y ↔ j = j₀ ∨ i = y j := by
  simp [chosenIndices, eq_comm]
  tauto

/-- Exactly 2q−1 selected indices suffice, where q is the binary block
dimension. This is a sufficient count, with no minimality claim. -/
theorem DecodedSpread.sparse_generation (F : DecodedSpread n B) (hn : 1 ≤ n)
    (j₀ : B) (y : B → Bits n) :
    (chosenIndices j₀ y).card = 2 * 2 ^ n - 1 ∧
    Submodule.span G (F.generators '' (chosenIndices j₀ y : Set (B × Bits n))) = lattice n := by
  constructor
  · have hd : Disjoint (Finset.univ.image fun i : Bits n => (j₀, i))
        ((Finset.univ.erase j₀).image fun j => (j, y j)) := by
      apply Finset.disjoint_left.mpr
      rintro _ h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h2
      exact (Finset.mem_erase.mp hj).1 (congrArg Prod.fst he)
    rw [chosenIndices, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),
      Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
      F.count hn, card_bits]
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega
  · rw [← F.one_basis_and_representatives hn j₀ y]
    congr 1
    ext f
    constructor
    · rintro ⟨⟨j, i⟩, hi, rfl⟩
      rcases (mem_chosenIndices j₀ j y i).mp hi with rfl | rfl
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨(j₀, i), (mem_chosenIndices _ _ _ _).mpr (Or.inl rfl), rfl⟩
      · exact ⟨(j, y j), (mem_chosenIndices _ _ _ _).mpr (Or.inr rfl), rfl⟩

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.DecodedSpread.sparse_generation
