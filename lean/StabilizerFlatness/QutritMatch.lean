import StabilizerFlatness.QutritBasis

namespace StabilizerFlatness.Qutrit
set_option autoImplicit false

/-- A single stabilizer basis on one qutrit occurs, up to phases and
permutation, inside every complete stabilizer MUB. Once the individual rays
are located, orthogonality forces their basis labels to agree. -/
theorem match_basis {B C : Type} [Fintype B] [Fintype C] (F : Family B) (G : Family C)
    (hG : G.IsCompleteMUB) (j : B) :
    ∃ k : C, ∃ σ : X ≃ X, ∀ i, SameRay (F.basis j i) (G.basis k (σ i)) := by
  have hm (i : X) : ∃ k l, SameRay (F.basis j i) (G.basis k l) :=
    (stabilizer_iff_basis G hG _ (basis_norm (F.orthonormal j) i)).mp (basis_stabilizer F j i)
  choose k r hr using hm
  have off (i l : X) (hil : i ≠ l) : bornProbability (F.basis j i) (F.basis j l) = 0 := by
    rw [bornProbability, F.orthonormal j, if_neg hil, map_zero]
  have same (i : X) : k i = k 0 := by
    by_contra hne
    have hz := off i 0 (fun h => hne (congrArg k h))
    rw [(hr i).born_left, (hr 0).born_right, hG.2 _ _ hne] at hz
    norm_num at hz
  have align (i : X) : SameRay (F.basis j i) (G.basis (k 0) (r i)) := by
    simpa only [same i] using hr i
  have hinj : Function.Injective r := by
    intro i l he
    by_contra hne
    have hz := off i l hne
    rw [(align i).born_left, (align l).born_right, he, bornProbability,
      G.orthonormal, if_pos rfl, map_one] at hz
    exact one_ne_zero hz
  exact ⟨k 0, Equiv.ofBijective r (Finite.injective_iff_bijective.mp hinj), align⟩

end StabilizerFlatness.Qutrit

#print axioms StabilizerFlatness.Qutrit.match_basis
