import StabilizerFlatness.Decode
import StabilizerFlatness.GraphEigen
import StabilizerFlatness.Lifting
import StabilizerFlatness.MonomialBasis

namespace StabilizerFlatness.Binary

open scoped Pointwise
set_option autoImplicit false

variable {n : ℕ} {B : Type*}

namespace DecodedSpread

variable (F : DecodedSpread n B)

/-- One arbitrarily chosen graph vector per remaining class. -/
noncomputable def selected (y : B → Bits n) (j : B) : Bits n → G :=
  graph (F.matrix j) (y j)

/-- All unnormalized graph vectors, with no choice of representatives. -/
noncomputable def generators (a : B × Bits n) : Bits n → G :=
  graph (F.matrix a.1) a.2

theorem selected_mem (y : B → Bits n) (j : B) : F.selected y j ∈ lattice n :=
  graph_mem _ _

/-- The matrix formula holds for every choice of the outcomes. -/
theorem selected_reduction [DecidableEq B] (hn : 1 ≤ n) (y : B → Bits n) :
    (pairMatrix (F.selected y)).map residue = 1 + allOnes B := by
  apply reduce_pairMatrix hn (F.selected_mem y)
  · intro j
    rw [selected, graph_orthogonal, if_pos rfl]
  · intro j k hjk
    exact graph_overlap (F.matrix j) (F.matrix k) (F.symmetric j) (F.symmetric k)
      (F.disjoint j k hjk) (y j) (y k)

theorem selected_involution [Fintype B] [DecidableEq B] (hn : 1 ≤ n) (y : B → Bits n) :
    (pairMatrix (F.selected y)).map residue * (pairMatrix (F.selected y)).map residue = 1 := by
  rw [F.selected_reduction hn y]
  exact identity_add_allOnes_square hn (F.count hn)

theorem selected_independent [Fintype B] (hn : 1 ≤ n) (y : B → Bits n)
    (c : B → G) (he : ∑ j, c j • F.selected y j ∈ η • lattice n) : ∀ j, η ∣ c j := by
  classical
  exact independent_mod_eta (F.selected_mem y) (F.selected_involution hn y) c he

/-- Full image modulo η for the selected vectors alone. -/
theorem selected_span_mod_eta [Fintype B] (hn : 1 ≤ n) (y : B → Bits n) :
    lattice n = Submodule.span G (Set.range (F.selected y)) ⊔ η • lattice n := by
  classical
  apply span_mod_eta (F.count hn) (F.selected_mem y) (F.selected_involution hn y)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact F.selected_mem y j
  · intro j
    exact Submodule.subset_span ⟨j, rfl⟩

/-- Nonzero shifts identify the class indices with the bit strings. This
also supplies finiteness when no enumeration was given. -/
noncomputable def indexEquiv (hn : 1 ≤ n) : B ≃ Bits n := by
  let i : Fin n := ⟨0, hn⟩
  have hh : (Pi.single i 1 : Bits n) ≠ 0 := by
    intro he
    have hi := congrFun he i
    simp at hi
  exact Equiv.ofBijective _ (F.eval_bijective _ hh)

/-- One full graph basis and one vector of our choice from every other
basis already generate the common lattice. The representative from the
full basis is redundant in the union. -/
theorem one_basis_and_representatives (hn : 1 ≤ n) (j₀ : B) (y : B → Bits n) :
    Submodule.span G (Set.range (graph (F.matrix j₀)) ∪ Set.range (F.selected y)) =
      lattice n := by
  classical
  letI := Fintype.ofEquiv (Bits n) (F.indexEquiv hn).symm
  apply lift_from_one_basis _ (F.matrix j₀)
  · intro z
    exact Submodule.subset_span (Or.inl ⟨z, rfl⟩)
  · apply span_mod_eta (F.count hn) (F.selected_mem y) (F.selected_involution hn y)
    · apply Submodule.span_le.mpr
      rintro _ (⟨z, rfl⟩ | ⟨j, rfl⟩)
      · exact graph_mem _ _
      · exact F.selected_mem y j
    · intro j
      exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

/-- All remaining tested bases generate exactly R over the Gaussian integers. -/
theorem generation (hn : 1 ≤ n) :
    Submodule.span G (Set.range F.generators) = lattice n := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, y⟩, rfl⟩
    exact graph_mem _ _
  · let j₀ := (F.indexEquiv hn).symm 0
    rw [← F.one_basis_and_representatives hn j₀ (fun _ => 0)]
    apply Submodule.span_mono
    rintro _ (⟨y, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨(j₀, y), rfl⟩
    · exact ⟨(j, 0), rfl⟩

end DecodedSpread

/-- Lemma S2.7 (sm:binary-generation). Start with any binary symplectic
spread in coordinates where the specified member is computational.
No overlap, lattice, residue or lifting hypothesis is required. -/
theorem lemma_S2_7 (hn : 1 ≤ n)
    (L : B → Submodule (ZMod 2) (PhaseSpace (Fin n) 2))
    (hl : ∀ j, Lagrangian (L j))
    (hs : ∀ v : PhaseSpace (Fin n) 2, v ≠ 0 → ∃! j, v ∈ L j)
    (j₀ : B) (h0 : ∀ h z, (h, z) ∈ L j₀ ↔ h = 0) :
    Submodule.span G (Set.range (decode L hl hs j₀ h0).generators) = lattice n :=
  (decode L hl hs j₀ h0).generation hn

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.DecodedSpread.selected_reduction
#print axioms StabilizerFlatness.Binary.DecodedSpread.selected_involution
#print axioms StabilizerFlatness.Binary.DecodedSpread.selected_independent
#print axioms StabilizerFlatness.Binary.DecodedSpread.selected_span_mod_eta
#print axioms StabilizerFlatness.Binary.DecodedSpread.one_basis_and_representatives
#print axioms StabilizerFlatness.Binary.lemma_S2_7
