import StabilizerFlatness.TernaryMeasurement
import StabilizerFlatness.Strange

/-! The support-size condition cannot be dropped even for the four standard
stabilizer bases of a single qutrit. -/

namespace StabilizerFlatness.Ternary
set_option autoImplicit false

local notation "X" => Labels (Fin 1) 3
local notation "S" => standardBases (Algebra.trace (ZMod 3) (ZMod 3)) (trace_ne_zero (ZMod 3))

variable (e : X ≃ₗ[ZMod 3] ZMod 3)

/-- Every standard Born table of the Strange state agrees with its
computational probability table, with the same field indexing. -/
theorem strange_standard_born (j : Option (ZMod 3)) (i : X) :
    bornProbability ((S e).basis j i) (fun x => strange (e x)) =
      Complex.normSq (strange (e i)) := by
  cases j with
  | none => exact vertical_born _ _ e strange i
  | some a =>
    rw [standard_born, Algebra.trace_self, strange_finite_probability, strange_comp_probability]

theorem strange_standard_table (j : Option (ZMod 3)) :
    let P := fun i => bornProbability ((S e).basis j i) (fun x => strange (e x))
    IsFlat P ∧ Binary.supportCount P = 2 ∧ ¬ Binary.supportCount P ∣ 3^1 := by
  simp only [strange_standard_born]
  have hf := (flat_reindex e.toEquiv (fun x => Complex.normSq (strange x))).mpr strange_comp_flat
  have hc : Binary.supportCount (fun i => Complex.normSq (strange (e i))) = 2 :=
    (count_reindex e.toEquiv (fun x => Complex.normSq (strange x))).trans strange_comp_count
  exact ⟨hf, hc, by rw [hc]; decide⟩

/-- Exact obstruction in dimension three. Every one of the four bases is
flat, but each support has cardinality two, which does not divide three. -/
theorem strange_regression :
    let ψ := fun x => strange (e x)
    (S e).IsCompleteMUB ∧
    (∑ x, Complex.normSq (ψ x)) = 1 ∧
    (∀ j, let P := fun i => bornProbability ((S e).basis j i) ψ
          IsFlat P ∧ Binary.supportCount P = 2 ∧ ¬ Binary.supportCount P ∣ 3^1) ∧
    ¬ Tests (S e) ψ ∧ ¬ IsStabilizerState ψ := by
  have hn : (∑ x, Complex.normSq (strange (e x))) = 1 :=
    (e.toEquiv.sum_comp (fun x => Complex.normSq (strange x))).trans strange_norm
  have ht : ¬ Tests (S e) (fun x => strange (e x)) :=
    fun h => (strange_standard_table e none).2.2 (h none).2
  exact ⟨standard_complete _ _ e, hn, strange_standard_table e, ht,
    fun hs => ht (Prime.stabilizer_pass (S e) hn hs)⟩

/-- Project the one-coordinate label onto its sole entry. -/
def strangeCoord : X ≃ₗ[ZMod 3] ZMod 3 where
  toFun x := x 0
  invFun z _ := z
  left_inv x := by funext i; exact congrArg x (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem strange_qutrit :
    let ψ : X → ℂ := fun x => strange (x 0)
    let F := S strangeCoord
    F.IsCompleteMUB ∧
    (∑ x, Complex.normSq (ψ x)) = 1 ∧
    (∀ j, let P := fun i => bornProbability (F.basis j i) ψ
          IsFlat P ∧ Binary.supportCount P = 2 ∧ ¬ Binary.supportCount P ∣ 3^1) ∧
    ¬ Tests F ψ ∧ ¬ IsStabilizerState ψ :=
  strange_regression strangeCoord

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.strange_regression
#print axioms StabilizerFlatness.Ternary.strange_qutrit
