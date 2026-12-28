import StabilizerFlatness.TernaryFrameBases
import StabilizerFlatness.PrimeSupport
import StabilizerFlatness.TernaryTrace

namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate Classical
set_option autoImplicit false
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0) {n : ℕ} (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K)
local notation "X" => Labels (Fin n) 3

/-- Allow arbitrary finite-field coordinates on the elementary qutrits. -/
def Tests (F : StabilizerBases 3 n (Option K) (primeRoot 3)) (ψ : X → ℂ) : Prop :=
  ∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ) ∧
    Binary.supportCount (fun i => bornProbability (F.basis j i) ψ) ∣ 3^n

theorem count_reindex {I J : Type*} [Fintype I] [Fintype J] (d : I ≃ J) (P : J → ℝ) :
    Binary.supportCount (fun i => P (d i)) = Binary.supportCount P := by
  unfold Binary.supportCount
  apply Finset.card_bij (fun i _ => d i)
  · intro i hi
    simpa using hi
  · exact fun _ _ _ _ h => d.injective h
  · intro j hj
    exact ⟨d.symm j, by simpa using hj, d.apply_symm_apply _⟩

theorem flat_reindex {I J : Type*} (d : I ≃ J) (P : J → ℝ) :
    IsFlat (fun i => P (d i)) ↔ IsFlat P := by
  constructor
  · intro h i j
    simpa using h (d.symm i) (d.symm j)
  · exact fun h i j => h _ _

theorem pass_reindex (φ : K → ℂ) :
    (IsFlat (fun i => Complex.normSq (φ (e i))) ∧
      Binary.supportCount (fun i => Complex.normSq (φ (e i))) ∣ 3^n) ↔ Pass φ := by
  have h := count_reindex e.toEquiv (fun x => Complex.normSq (φ x))
  have hh := flat_reindex e.toEquiv (fun x => Complex.normSq (φ x))
  unfold Pass
  refine and_congr hh ?_
  rw [card_of_equiv e]
  exact iff_of_eq (congrArg (fun m => m ∣ 3^n) h)

theorem standard_born (ψ : K → ℂ) (a : K) (i : X) :
    bornProbability ((standardBases T ht e).basis (some a) i) (fun x => ψ (e x)) =
      Complex.normSq (decode T a ψ (e i)) := by
  apply congrArg Complex.normSq
  exact e.toEquiv.sum_comp (fun x => conj (ket T a (e i) x) * ψ x)

theorem vertical_born (ψ : K → ℂ) (i : X) :
    bornProbability ((standardBases T ht e).basis none i) (fun x => ψ (e x)) =
      Complex.normSq (ψ (e i)) := by
  change Complex.normSq (∑ x : X, conj (if i = x then (1:ℂ) else 0) * ψ (e x)) = _
  simp [ite_mul]

theorem good_iff (ψ : K → ℂ) :
    Good T ψ ↔ (∑ x : X, Complex.normSq (ψ (e x))) = 1 ∧
      Tests (standardBases T ht e) (fun x => ψ (e x)) := by
  have hn : ∑ x : X, Complex.normSq (ψ (e x)) = ∑ x, Complex.normSq (ψ x) :=
    e.toEquiv.sum_comp (fun x => Complex.normSq (ψ x))
  rw [hn]
  constructor
  · intro h
    refine ⟨h.norm, ?_⟩
    rintro (_|a)
    · simp only [vertical_born]
      exact (pass_reindex e ψ).mpr h.comp
    · simp only [standard_born]
      exact (pass_reindex e _).mpr (h.finite a)
  · rintro ⟨hn', h⟩
    refine ⟨hn', ?_, fun a => ?_⟩
    · apply (pass_reindex e ψ).mp
      simpa only [vertical_born] using h none
    · apply (pass_reindex e _).mp
      simpa only [standard_born] using h (some a)

include ht in
theorem good_of_stabilizer {ψ : K → ℂ} (hn : ∑ x, Complex.normSq (ψ (e x)) = 1)
    (hs : IsStabilizerState (fun x => ψ (e x))) : Good T ψ :=
  (good_iff T ht e ψ).mpr ⟨hn, Prime.stabilizer_pass _ hn hs⟩

include ht e in
theorem constant_good : Good T (ket T 0 0) := by
  let F := standardBases T ht e
  have he : F.basis (some 0) 0 = fun x => ket T 0 0 (e x) := by
    change (fun x => ket T 0 (e 0) (e x)) = _
    rw [map_zero]
  apply good_of_stabilizer T ht e
  · simpa only [he] using basis_norm (F.orthonormal (some 0)) 0
  · exact ⟨F.block (some 0), F.basis (some 0), F.lagrangian _, F.orthonormal _, F.joint _, 0, he⟩

theorem constant_ket (x : K) :
    ket T 0 0 x = 1 / (Real.sqrt (Fintype.card K : ℝ) : ℂ) := by
  simp [ket, chirp, C, phaseValue]

end StabilizerFlatness.Ternary
