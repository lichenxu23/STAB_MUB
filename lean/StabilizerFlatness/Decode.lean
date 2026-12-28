import StabilizerFlatness.GraphSpread

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ} {B : Type*}

/-- With the computational block fixed, the full spread condition is
equivalent to the two partition conditions on the remaining blocks. -/
theorem spread_iff_nonvertical
    (L : B → Submodule (ZMod 2) (PhaseSpace (Fin n) 2))
    (j₀ : B) (h0 : ∀ h z, (h, z) ∈ L j₀ ↔ h = 0) :
    (∀ v : PhaseSpace (Fin n) 2, v ≠ 0 → ∃! j, v ∈ L j) ↔
      (∀ j : {j : B // j ≠ j₀}, ∀ z : Bits n, (0, z) ∈ L j.val → z = 0) ∧
      (∀ h z : Bits n, h ≠ 0 → ∃! j : {j : B // j ≠ j₀}, (h, z) ∈ L j.val) := by
  constructor
  · intro hs
    constructor
    · intro j z hz
      by_contra hn
      have hv : ((0, z) : PhaseSpace (Fin n) 2) ≠ 0 := fun he => hn (congrArg Prod.snd he)
      exact j.property ((hs _ hv).unique hz ((h0 _ _).mpr rfl))
    · intro h z hh
      have hv : ((h, z) : PhaseSpace (Fin n) 2) ≠ 0 := fun he => hh (congrArg Prod.fst he)
      obtain ⟨j, hj, hu⟩ := hs (h, z) hv
      have hne : j ≠ j₀ := fun he => hh ((h0 h z).mp (he ▸ hj))
      exact ⟨⟨j, hne⟩, hj, fun k hk => Subtype.ext (hu k.val hk)⟩
  · rintro ⟨ht, hp⟩ ⟨h, z⟩ hv
    by_cases hh : h = 0
    · subst h
      refine ⟨j₀, (h0 0 z).mpr rfl, ?_⟩
      intro k hk
      by_contra hne
      exact hv (Prod.ext rfl (ht ⟨k, hne⟩ z hk))
    · obtain ⟨j, hj, hu⟩ := hp h z hh
      refine ⟨j.val, hj, ?_⟩
      intro k hk
      have hne : k ≠ j₀ := fun he => hh ((h0 h z).mp (he ▸ hk))
      exact congrArg Subtype.val (hu ⟨k, hne⟩ hk)

/-- Delete the computational member without changing any other Lagrangian. -/
def decode (L : B → Submodule (ZMod 2) (PhaseSpace (Fin n) 2))
    (hl : ∀ j, Lagrangian (L j))
    (hs : ∀ v : PhaseSpace (Fin n) 2, v ≠ 0 → ∃! j, v ∈ L j)
    (j₀ : B) (h0 : ∀ h z, (h, z) ∈ L j₀ ↔ h = 0) :
    DecodedSpread n {j : B // j ≠ j₀} where
  block j := L j.val
  lagrangian j := hl j.val
  vertical := ((spread_iff_nonvertical L j₀ h0).mp hs).1
  partition := ((spread_iff_nonvertical L j₀ h0).mp hs).2

theorem decode_block (L : B → Submodule (ZMod 2) (PhaseSpace (Fin n) 2))
    (hl : ∀ j, Lagrangian (L j))
    (hs : ∀ v : PhaseSpace (Fin n) 2, v ≠ 0 → ∃! j, v ∈ L j)
    (j₀ : B) (h0 : ∀ h z, (h, z) ∈ L j₀ ↔ h = 0) (j : {j : B // j ≠ j₀}) :
    (decode L hl hs j₀ h0).block j = L j.val := rfl

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.spread_iff_nonvertical
#print axioms StabilizerFlatness.Binary.decode
#print axioms StabilizerFlatness.Binary.decode_block
