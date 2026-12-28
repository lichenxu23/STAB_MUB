import StabilizerFlatness.QutritClassification

/-! Count normalized rays, not vector representatives or labels alone.
The classification is given by an explicit bijection onto the flat rays. -/
namespace StabilizerFlatness.Qutrit
set_option autoImplicit false
noncomputable section

def raysOf (P : (X → ℂ) → Prop) : Set Ray :=
  {r | ∃ (ψ : X → ℂ) (hn : ∑ x, Complex.normSq (ψ x) = 1), P ψ ∧ r = ray ψ hn}

def stabilizerRays : Set Ray := raysOf IsStabilizerState

def strangeRays : Set Ray := raysOf (fun ψ => ∃ u v, SameRay ψ (orbit u v))

variable {B : Type} (F : Family B)

def flatRays : Set Ray := raysOf (AllFlat F)

def basisRay (p : B × X) : Ray :=
  ray (F.basis p.1 p.2) (basis_norm (F.orthonormal p.1) p.2)

def strangeRay (p : ZMod 3 × ZMod 3) : Ray :=
  ray (orbit p.1 p.2) (orbit_norm p.1 p.2)

/-- The labels in the left summand are basis/outcome pairs.
The right summand records the computational and Fourier zeros. -/
abbrev Index (B : Type) := (B × X) ⊕ (ZMod 3 × ZMod 3)

def enumerate : Index B → Ray := Sum.elim (basisRay F) strangeRay

theorem strange_range : Set.range strangeRay = strangeRays := by
  ext r
  constructor
  · rintro ⟨⟨u,v⟩,rfl⟩
    exact ⟨_,orbit_norm u v,⟨u,v,SameRay.refl _⟩,rfl⟩
  · rintro ⟨ψ,hn,⟨u,v,hr⟩,rfl⟩
    exact ⟨(u,v),((ray_eq hn (orbit_norm u v)).mpr hr).symm⟩

theorem strange_injective : Function.Injective strangeRay := by
  rintro ⟨u,v⟩ ⟨s,t⟩ h
  obtain ⟨h₁,h₂⟩ := orbit_distinct ((ray_eq (orbit_norm u v) (orbit_norm s t)).mp h)
  exact Prod.ext h₁ h₂

theorem branches_disjoint : Disjoint stabilizerRays strangeRays := by
  rw [← strange_range]
  apply Set.disjoint_left.mpr
  rintro _ ⟨ψ,hn,hs,hr⟩ ⟨⟨u,v⟩,rfl⟩
  have he := (ray_eq (orbit_norm u v) hn).mp hr
  exact orbit_magic u v (he.stabilizer (orbit_norm u v) hs)

theorem strange_count : strangeRays.ncard = 9 := by
  rw [← strange_range, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofInjective strangeRay strange_injective),
    Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]

variable [Fintype B] (hF : F.IsCompleteMUB)
include hF

theorem basis_range : Set.range (basisRay F) = stabilizerRays := by
  ext r
  constructor
  · rintro ⟨⟨j,i⟩,rfl⟩
    exact ⟨_,basis_norm (F.orthonormal j) i,basis_stabilizer F j i,rfl⟩
  · rintro ⟨ψ,hn,hs,rfl⟩
    obtain ⟨j,i,hr⟩ := (stabilizer_iff_basis F hF ψ hn).mp hs
    exact ⟨(j,i),((ray_eq hn (basis_norm (F.orthonormal j) i)).mpr hr).symm⟩

theorem basis_injective : Function.Injective (basisRay F) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  have he := (ray_eq (basis_norm (F.orthonormal j) i) (basis_norm (F.orthonormal k) l)).mp h
  obtain ⟨h₁,h₂⟩ := basis_distinct F hF he
  exact Prod.ext h₁ h₂

theorem stabilizer_count : stabilizerRays.ncard = 12 := by
  rw [← basis_range F hF, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofInjective _ (basis_injective F hF)),
    Nat.card_eq_fintype_card, Fintype.card_prod, hF.1, Prime.card_labels]
  decide

theorem flat_partition : flatRays F = stabilizerRays ∪ strangeRays := by
  ext r
  constructor
  · rintro ⟨ψ,hn,hf,rfl⟩
    rcases (single_qutrit F hF ψ hn).mp hf with hs | ht
    · exact Or.inl ⟨ψ,hn,hs,rfl⟩
    · exact Or.inr ⟨ψ,hn,ht,rfl⟩
  · rintro (⟨ψ,hn,hs,rfl⟩ | ⟨ψ,hn,ht,rfl⟩)
    · exact ⟨ψ,hn,(single_qutrit F hF ψ hn).mpr (Or.inl hs),rfl⟩
    · exact ⟨ψ,hn,(single_qutrit F hF ψ hn).mpr (Or.inr ht),rfl⟩

theorem enumerate_range : Set.range (enumerate F) = flatRays F := by
  rw [enumerate, Set.Sum.elim_range, basis_range F hF, strange_range, flat_partition F hF]

theorem enumerate_injective : Function.Injective (enumerate F) := by
  apply (basis_injective F hF).sumElim strange_injective
  apply Set.disjoint_range_iff.mp
  rw [basis_range F hF, strange_range]
  exact branches_disjoint

def flat_equiv : Index B ≃ ↥(flatRays F) :=
  (Equiv.ofInjective (enumerate F) (enumerate_injective F hF)).trans
    (Equiv.setCongr (enumerate_range F hF))

theorem flat_count : (flatRays F).ncard = 21 := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (flat_equiv F hF),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Prime.card_labels, hF.1, ZMod.card]
  decide

/-- SM, Flat pure states of one qutrit. The sets consist of global-phase
classes of normalized vectors. The two disjoint parts exhaust all solutions. -/
theorem qutrit_classification :
    flatRays F = stabilizerRays ∪ strangeRays ∧
    Disjoint stabilizerRays strangeRays ∧
    stabilizerRays.ncard = 12 ∧ strangeRays.ncard = 9 ∧ (flatRays F).ncard = 21 ∧
    ∀ u v, ∀ j, Binary.supportCount (fun i => bornProbability (F.basis j i) (orbit u v)) = 2 :=
  ⟨flat_partition F hF, branches_disjoint, stabilizer_count F hF, strange_count,
    flat_count F hF, fun u v => transfer_two F four four_complete _ (orbit_two u v)⟩

end
end StabilizerFlatness.Qutrit

#print axioms StabilizerFlatness.Qutrit.qutrit_classification
#print axioms StabilizerFlatness.Qutrit.flat_equiv
