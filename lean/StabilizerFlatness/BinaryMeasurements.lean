import StabilizerFlatness.BinaryOverlap
import StabilizerFlatness.BinaryLiftBasic
import StabilizerFlatness.Decode

namespace StabilizerFlatness.Binary
open scoped ComplexConjugate Classical
set_option autoImplicit false
variable {n : ℕ} {B : Type*}
local notation "V" => PhaseSpace (Fin n) 2
local notation "ω" => primeRoot 2

theorem supportCount_perm {X : Type*} [Fintype X] {P Q : X → ℝ}
    (e : Equiv.Perm X) (h : ∀ i, P i = Q (e i)) : supportCount P = supportCount Q := by
  unfold supportCount
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simpa [h] using hi
  · exact fun _ _ _ _ he => e.injective he
  · intro j hj
    exact ⟨e.symm j, by simpa [h] using hj, e.apply_symm_apply _⟩

theorem flat_perm {X : Type*} {P Q : X → ℝ}
    (e : Equiv.Perm X) (h : ∀ i, P i = Q (e i)) (hf : IsFlat Q) : IsFlat P := by
  intro i j
  rw [h i, h j]
  exact hf _ _

private def delta (i x : Bits n) : ℂ := if i = x then 1 else 0

theorem vertical_born (F : StabilizerBases 2 n B ω) (j₀ : B)
    (h0 : ∀ h z, (h,z) ∈ F.block j₀ ↔ h = 0) (ψ : Bits n → ℂ) :
    ∃ e : Equiv.Perm (Bits n), ∀ i,
      Complex.normSq (ψ i) = bornProbability (F.basis j₀ (e i)) ψ := by
  have hd (i j : Bits n) : ∑ x, conj (delta i x) * delta j x = if i = j then 1 else 0 := by
    simp [delta]
  have he (i : Bits n) (v : V) (hv : v ∈ F.block j₀) :
      ∃ c, EigenAt ω 0 (delta i) v c := by
    obtain ⟨h,z⟩ := v
    obtain rfl := (h0 h z).mp hv
    refine ⟨phaseValue ω (coordinateDot z i), ?_⟩
    intro x
    have hz : scaled (0 : ZMod 2) (0 : Bits n) = 0 := by funext j; exact zero_mul _
    by_cases hi : i = x <;> simp [hz, delta, hi]
  obtain ⟨e, he'⟩ := match_outcomes (F.lagrangian j₀) (F.orthonormal j₀) hd (F.joint j₀) he
  refine ⟨e, fun i => ?_⟩
  rw [← he' i ψ]
  simp [bornProbability, delta, ite_mul]

/-- In the vertical frame every original basis, with its own arbitrary
phases and labeling, gives the tested table up to a permutation. -/
theorem decoded_born (F : StabilizerBases 2 n B ω) (hs : F.IsSpread) (j₀ : B)
    (h0 : ∀ h z, (h,z) ∈ F.block j₀ ↔ h = 0) (ψ : Bits n → ℂ)
    (j : {j : B // j ≠ j₀}) :
    ∃ e : Equiv.Perm (Bits n), ∀ i,
      bornProbability
        (normalizedGraph ((decode F.block F.lagrangian hs j₀ h0).matrix j) i) ψ =
      bornProbability (F.basis j.val (e i)) ψ := by
  let D := decode F.block F.lagrangian hs j₀ h0
  obtain ⟨e, he⟩ := match_outcomes (D.lagrangian j) (F.orthonormal j.val)
    (normalizedGraph_orthonormal (D.matrix j)) (F.joint j.val)
    (fun i v hv => ⟨_, D.normalizedGraph_eigen (primeRoot_primitive 2) j i v hv⟩)
  exact ⟨e, fun i => he i ψ⟩

end StabilizerFlatness.Binary
#print axioms StabilizerFlatness.Binary.vertical_born
#print axioms StabilizerFlatness.Binary.decoded_born
