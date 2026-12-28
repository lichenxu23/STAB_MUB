import StabilizerFlatness.Basis
import StabilizerFlatness.Convention
import StabilizerFlatness.Overlap
import StabilizerFlatness.SpreadCount

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

/-- The ordinary real-valued Born probability of outcome u. -/
noncomputable def bornProbability {X : Type*} [Fintype X] (u ψ : X → ℂ) : ℝ :=
  Complex.normSq (∑ x, conj (u x) * ψ x)

theorem bornProbability_coe {X : Type*} [Fintype X] (u ψ : X → ℂ) :
    (bornProbability u ψ : ℂ) = bornWeight u ψ :=
  (Complex.mul_conj _).symm

theorem rational_born_iff {X : Type*} [Fintype X] (u ψ : X → ℂ) :
    (∃ q : ℚ, (q : ℝ) = bornProbability u ψ) ↔
      ∃ q : ℚ, algebraMap ℚ ℂ q = bornWeight u ψ := by
  apply exists_congr
  intro q
  rw [← bornProbability_coe, ← Complex.ofReal_inj, Complex.ofReal_ratCast, eq_ratCast]

/-- The inverse of two exists in the prime field in the range of S2.13. -/
theorem exists_half {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) : ∃ a : ZMod p, a + a = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hz : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
    exact (Nat.not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  exact ⟨(2 : ZMod p)⁻¹, by rw [← two_mul, mul_inv_cancel₀ h2]⟩

/-- Any family of stabilizer bases, before imposing unbiasedness or
completeness. Each outcome set uses the computational index type only for
its cardinality. No constraint relates the index to the eigenvalues. -/
structure StabilizerBases (p n : ℕ) [Fact p.Prime] (B : Type*) (ω : ℂ) where
  block : B → Submodule (ZMod p) (PhaseSpace (Fin n) p)
  lagrangian : ∀ j, Lagrangian (block j)
  basis : B → Labels (Fin n) p → Labels (Fin n) p → ℂ
  orthonormal : ∀ j i k, ∑ x, conj (basis j i x) * basis j k x = if i = k then 1 else 0
  joint : ∀ j i, ∀ v ∈ block j, ∃ c : ℂ, EigenAt ω 0 (basis j i) v c

namespace StabilizerBases

variable {p n : ℕ} [Fact p.Prime] {B : Type*} {ω : ℂ} {a : ZMod p}
  (F : StabilizerBases p n B ω)

/-- The geometric definition of a symplectic spread. -/
def IsSpread : Prop :=
  ∀ v : PhaseSpace (Fin n) p, v ≠ 0 → ∃! j, v ∈ F.block j

/-- The operational definition uses only the number of bases and their
pairwise transition probabilities. -/
def IsCompleteMUB [Fintype B] : Prop :=
  Fintype.card B = p ^ n + 1 ∧ ∀ j k, j ≠ k → ∀ i l,
    bornProbability (F.basis j i) (F.basis k l) = ((p ^ n : ℕ) : ℝ)⁻¹

theorem centered_joint (hω : IsPrimitiveRoot ω p) (a : ZMod p) (j : B)
    (i : Labels (Fin n) p) :
    ∀ v ∈ (F.block j).toAddSubgroup, ∃ c : ℂ, EigenAt ω a (F.basis j i) v c :=
  fun v hv => (eigen_exists_centered_iff hω a _ v).mpr (F.joint j i v hv)

theorem outcome_stabilizer (hω : IsPrimitiveRoot ω p) (a : ZMod p) (j : B)
    (i : Labels (Fin n) p) : IsStabilizer ω a (F.basis j i) :=
  ⟨(F.block j).toAddSubgroup, lagrangian_card (F.lagrangian j),
    (F.lagrangian j).2, F.centered_joint hω a j i⟩

theorem unbiased_iff (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (j k : B) (i l : Labels (Fin n) p) :
    bornProbability (F.basis j i) (F.basis k l) = ((p ^ n : ℕ) : ℝ)⁻¹ ↔
      ∀ v, v ∈ F.block j → v ∈ F.block k → v = 0 := by
  have hcard : Fintype.card (Labels (Fin n) p) = p ^ n := by
    unfold Labels
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h := overlap_iff_trivial_intersection hω ha
    (basis_norm (F.orthonormal j) i) (basis_norm (F.orthonormal k) l)
    (F.block j).toAddSubgroup (F.block k).toAddSubgroup
    (lagrangian_card (F.lagrangian j)) (lagrangian_card (F.lagrangian k))
    (F.centered_joint hω a j i) (F.centered_joint hω a k l)
  rw [hcard] at h
  rw [← Complex.ofReal_inj, bornProbability_coe, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact h

/-- In particular the operational hypothesis recovers the original blocks
as a spread. The argument does not replace any block or basis vector. -/
theorem complete_iff_spread [Fintype B] (hp : 5 ≤ p) (hn : 1 ≤ n)
    (hω : IsPrimitiveRoot ω p) : F.IsCompleteMUB ↔ F.IsSpread := by
  obtain ⟨a, ha⟩ := exists_half (p := p) hp
  constructor
  · rintro ⟨hc, hu⟩
    refine (spread_iff_count hn F.block F.lagrangian ?_).mpr hc
    intro j k v hv hj hk
    by_contra h
    exact hv ((F.unbiased_iff hω ha j k 0 0).mp (hu j k h 0 0) v hj hk)
  · intro hs
    have hd : ∀ j k v, v ≠ 0 → v ∈ F.block j → v ∈ F.block k → j = k :=
      fun _ _ v hv hj hk => (hs v hv).unique hj hk
    refine ⟨(spread_iff_count hn F.block F.lagrangian hd).mp hs, ?_⟩
    intro j k hjk i l
    apply (F.unbiased_iff hω ha j k i l).mpr
    intro v hj hk
    by_contra hv
    exact hjk (hd j k v hv hj hk)

/-- Zero is in every block. The positive number of coordinates ensures
there is a nonzero label, hence at least one block. -/
theorem covers (hn : 1 ≤ n) (hs : F.IsSpread) (v : PhaseSpace (Fin n) p) :
    ∃ j, v ∈ F.block j := by
  by_cases hv : v = 0
  · have hw : ((1, 0) : PhaseSpace (Fin n) p) ≠ 0 := by
      intro h
      have hx := congrArg (fun u : PhaseSpace (Fin n) p => u.1 ⟨0, hn⟩) h
      exact one_ne_zero (α := ZMod p) hx
    obtain ⟨j, _⟩ := (hs _ hw).exists
    exact ⟨j, hv.symm ▸ (F.block j).zero_mem⟩
  · exact (hs v hv).exists

/-- Supply the cover from orthonormal joint eigenbases. Resolution of the
identity, the root-of-unity exponents and their additivity are all proved. -/
noncomputable def toCover (hn : 1 ≤ n) (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (hs : F.IsSpread) : WeylEigenbasisCover (Fin n) (Labels (Fin n) p) B p ω a where
  block j := (F.block j).toAddSubgroup
  covers := F.covers hn hs
  basis := F.basis
  resolution j := basis_resolution (F.orthonormal j)
  exponent j i := (eigen_exponent hω ha (basis_norm (F.orthonormal j) i)
    (F.block j).toAddSubgroup (F.centered_joint hω a j i)).choose
  eigen j v i := (eigen_exponent hω ha (basis_norm (F.orthonormal j) i)
    (F.block j).toAddSubgroup (F.centered_joint hω a j i)).choose_spec v

theorem toCover_preserves_data (hn : 1 ≤ n) (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (hs : F.IsSpread) :
    (F.toCover hn hω ha hs).basis = F.basis ∧
    (F.toCover hn hω ha hs).block = fun j => (F.block j).toAddSubgroup :=
  ⟨rfl, rfl⟩

end StabilizerBases
end StabilizerFlatness

#print axioms StabilizerFlatness.StabilizerBases.complete_iff_spread
#print axioms StabilizerFlatness.StabilizerBases.toCover
#print axioms StabilizerFlatness.StabilizerBases.toCover_preserves_data
