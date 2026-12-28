import StabilizerFlatness.QutritMatch
import StabilizerFlatness.QutritTable

/-! Single-qutrit classification, sm:qutrit-classification.
No divisibility hypothesis appears in the classification. -/
namespace StabilizerFlatness.Qutrit
open Binary (supportCount)
set_option autoImplicit false
variable {B C : Type} [Fintype B] [Fintype C]

/-- Transport exact probability tables, with no change of input state. -/
theorem match_table (F : Family B) (G : Family C) (hG : G.IsCompleteMUB)
    (ψ : X → ℂ) (j : B) :
    ∃ k : C, ∃ σ : X ≃ X, (fun i => bornProbability (F.basis j i) ψ) =
      fun i => bornProbability (G.basis k (σ i)) ψ := by
  obtain ⟨k,σ,h⟩ := match_basis F G hG j
  exact ⟨k,σ,funext fun i => (h i).born_left ψ⟩

theorem transfer_flat (F : Family B) (G : Family C) (hG : G.IsCompleteMUB)
    (ψ : X → ℂ) (hf : AllFlat G ψ) : AllFlat F ψ := by
  intro j
  obtain ⟨k,σ,h⟩ := match_table F G hG ψ j
  rw [h]
  exact (Ternary.flat_reindex σ (fun i => bornProbability (G.basis k i) ψ)).mpr (hf k)

theorem transfer_two (F : Family B) (G : Family C) (hG : G.IsCompleteMUB)
    (ψ : X → ℂ) (ht : TwoEach G ψ) : TwoEach F ψ := by
  intro j
  obtain ⟨k,σ,h⟩ := match_table F G hG ψ j
  rw [h]
  exact (Ternary.count_reindex σ (fun i => bornProbability (G.basis k i) ψ)).trans (ht k)

variable (F : Family B) (hF : F.IsCompleteMUB)
    (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)

include hF hψ in
/-- Even without an explicit flatness premise, two occupied outcomes in
every basis single out the nine Strange rays. -/
theorem two_each_iff :
    TwoEach F ψ ↔ ∃ u v, SameRay ψ (orbit u v) := by
  refine ⟨fun ht => of_two_each ψ hψ (transfer_two four F hF ψ ht), ?_⟩
  rintro ⟨u,v,hr⟩
  exact hr.twoEach F (transfer_two F four four_complete _ (orbit_two u v))

include hF hψ in
/-- The pure states with flat distributions in all four bases are exactly
the stabilizers and the Weyl translates of the Strange state. -/
theorem single_qutrit :
    (∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ)) ↔
      IsStabilizerState ψ ∨ ∃ u v, SameRay ψ (orbit u v) := by
  constructor
  · intro hf
    rcases support_cases F hF ψ hψ hf with ⟨j,hj⟩ | ht
    · obtain ⟨i,hr⟩ := singleton_basis F ψ hψ j hj
      exact Or.inl (hr.stabilizer hψ (basis_stabilizer F j i))
    · exact Or.inr ((two_each_iff F hF ψ hψ).mp ht)
  · rintro (hs | ⟨u,v,hr⟩)
    · exact fun j => (Prime.stabilizer_pass F hψ hs j).1
    · exact hr.allFlat F (transfer_flat F four four_complete _ (orbit_flat u v))

/-- In particular, the actual trace bases of the manuscript. -/
theorem standard_single_qutrit (φ : X → ℂ) (hn : ∑ x, Complex.normSq (φ x) = 1) :
    (∀ j, IsFlat (fun i => bornProbability (four.basis j i) φ)) ↔
      IsStabilizerState φ ∨ ∃ u v, SameRay φ (orbit u v) :=
  single_qutrit four four_complete φ hn

include hF hψ in
/-- Among flat pure inputs the support test excludes exactly one orbit. -/
theorem flat_magic_iff :
    (AllFlat F ψ ∧ ¬ IsStabilizerState ψ) ↔ ∃ u v, SameRay ψ (orbit u v) := by
  constructor
  · rintro ⟨hf,hs⟩
    exact ((single_qutrit F hF ψ hψ).mp hf).resolve_left hs
  · rintro ⟨u,v,hr⟩
    exact ⟨(single_qutrit F hF ψ hψ).mpr (Or.inr ⟨u,v,hr⟩),
      fun hs => orbit_magic u v (hr.symm.stabilizer (orbit_norm u v) hs)⟩

include hF hψ in
theorem support_test (hf : AllFlat F ψ) :
    (∀ j, supportCount (fun i => bornProbability (F.basis j i) ψ) ∣ 3) ↔
      IsStabilizerState ψ := by
  constructor
  · intro hd
    by_contra hs
    have ht := (two_each_iff F hF ψ hψ).mpr ((flat_magic_iff F hF ψ hψ).mp ⟨hf,hs⟩)
    have hp : 0 < Fintype.card B := by rw [hF.1]; decide
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hp
    exact (by decide : ¬ 2 ∣ 3) ((ht j) ▸ hd j)
  · intro hs j
    exact (Prime.stabilizer_pass F hψ hs j).2

end StabilizerFlatness.Qutrit

#print axioms StabilizerFlatness.Qutrit.single_qutrit
#print axioms StabilizerFlatness.Qutrit.standard_single_qutrit
#print axioms StabilizerFlatness.Qutrit.two_each_iff
#print axioms StabilizerFlatness.Qutrit.flat_magic_iff
