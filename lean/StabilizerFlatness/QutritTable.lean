import StabilizerFlatness.QutritRay
import StabilizerFlatness.QutritOrbit
import StabilizerFlatness.QutritZeros
import StabilizerFlatness.StrangeRegression

/-! The exact outcome tables of the nine displacements and their converse. -/
namespace StabilizerFlatness.Qutrit
open Ternary
open Binary (supportCount)
set_option autoImplicit false
noncomputable section

abbrev Slope := Option (ZMod 3)

def four : Family Slope :=
  standardBases (Algebra.trace (ZMod 3) (ZMod 3)) (trace_ne_zero (ZMod 3)) strangeCoord

theorem four_complete : four.IsCompleteMUB :=
  standard_complete _ _ strangeCoord

/-- X^u Z^v applied to (|1⟩ − |−1⟩)/√2 in elementary coordinates. -/
def orbit (u v : ZMod 3) : X → ℂ :=
  displace (primeRoot 3) ((fun _ => u), (fun _ => v)) (fun x => strange (x 0))

theorem orbit_norm (u v : ZMod 3) : ∑ x, Complex.normSq (orbit u v x) = 1 := by
  rw [orbit, ← translated_eq_displace]
  exact (strangeCoord.toEquiv.sum_comp (fun x => Complex.normSq (translated u v x))).trans
    (translated_norm u v)

/-- Missing computational outcome u and missing finite outcome v − 2au.
In particular the missing Fourier outcome is v. -/
def gap (u v : ZMod 3) : Slope → ZMod 3
  | none => u
  | some a => v - 2*a*u

theorem orbit_born (u v : ZMod 3) (j : Slope) (i : X) :
    bornProbability (four.basis j i) (orbit u v) = if i 0 = gap u v j then 0 else 1/2 := by
  rw [orbit, ← translated_eq_displace]
  change bornProbability ((standardBases _ (trace_ne_zero (ZMod 3)) strangeCoord).basis j i)
    (fun x => translated u v (strangeCoord x)) = _
  cases j with
  | none => rw [vertical_born, translated_comp]; rfl
  | some a => rw [standard_born, Algebra.trace_self, translated_finite]; rfl

theorem orbit_flat (u v : ZMod 3) : AllFlat four (orbit u v) := by
  intro j i k hi hk
  simp only [orbit_born] at hi hk ⊢
  split_ifs at * <;> linarith

theorem orbit_two (u v : ZMod 3) : TwoEach four (orbit u v) := by
  classical
  intro j
  simp only [orbit_born]
  let P (i : ZMod 3) : ℝ := if i = gap u v j then 0 else 1/2
  refine (count_reindex strangeCoord.toEquiv P).trans ?_
  have hp : (fun i => 0 < P i) = (fun i => i ≠ gap u v j) := by
    funext i
    by_cases h : i = gap u v j <;> simp [P,h]
  unfold supportCount
  simp only [hp]
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]

theorem orbit_magic (u v : ZMod 3) : ¬ IsStabilizerState (orbit u v) := by
  intro hs
  have hd := (Prime.stabilizer_pass four (orbit_norm u v) hs none).2
  rw [orbit_two u v none] at hd
  exact absurd hd (by decide)

theorem orbit_distinct {u v s t : ZMod 3} (hr : SameRay (orbit u v) (orbit s t)) :
    u = s ∧ v = t := by
  have h (j : Slope) : gap u v j = gap s t j := by
    have p := hr.born_right (four.basis j (strangeCoord.symm (gap u v j)))
    rw [orbit_born, orbit_born] at p
    change (if strangeCoord (strangeCoord.symm (gap u v j)) = gap u v j then (0:ℝ) else 1/2) =
      (if strangeCoord (strangeCoord.symm (gap u v j)) = gap s t j then (0:ℝ) else 1/2) at p
    rw [strangeCoord.apply_symm_apply, if_pos rfl] at p
    by_contra hne
    rw [if_neg hne] at p
    norm_num at p
  exact ⟨h none, by simpa [gap] using h (some 0)⟩

/-- No flatness assumption is needed once these two zeros are located. -/
theorem from_gaps (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (i k : X) (hi : bornProbability (four.basis none i) ψ = 0)
    (hk : bornProbability (four.basis (some 0) k) ψ = 0) :
    SameRay ψ (orbit (i 0) (k 0)) := by
  let f (x : ZMod 3) := ψ (strangeCoord.symm x)
  have hf : ∑ x, Complex.normSq (f x) = 1 :=
    (strangeCoord.symm.toEquiv.sum_comp (fun x => Complex.normSq (ψ x))).trans hψ
  have he : (fun x => f (strangeCoord x)) = ψ := by funext x; simp [f]
  rw [← he, four, vertical_born] at hi
  rw [← he, four, standard_born, Algebra.trace_self] at hk
  have hg : translated (i 0) (k 0) (i 0) = 0 := by
    apply Complex.normSq_eq_zero.mp
    rw [translated_comp, if_pos rfl]
  have hg' : decode LinearMap.id 0 (translated (i 0) (k 0)) (k 0) = 0 := by
    apply Complex.normSq_eq_zero.mp
    simp [translated_finite]
  obtain ⟨c,hc,h⟩ := two_zeros (i 0) (k 0) f (translated (i 0) (k 0))
    hf (translated_norm _ _) (Complex.normSq_eq_zero.mp hi) hg
    (Complex.normSq_eq_zero.mp hk) hg'
  rw [orbit, ← translated_eq_displace, ← he]
  exact ⟨c,hc,fun x => h (strangeCoord x)⟩

theorem of_two_each (ψ : X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (ht : TwoEach four ψ) : ∃ u v, SameRay ψ (orbit u v) := by
  classical
  have hz (j : Slope) : ∃ i, bornProbability (four.basis j i) ψ = 0 := by
    by_contra! hh
    have hp (i : X) : 0 < bornProbability (four.basis j i) ψ :=
      lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (hh i))
    have h := ht j
    unfold supportCount at h
    simp only [hp, Finset.filter_true, Finset.card_univ, Prime.card_labels] at h
    norm_num at h
  obtain ⟨i,hi⟩ := hz none
  obtain ⟨k,hk⟩ := hz (some 0)
  exact ⟨_,_,from_gaps ψ hψ i k hi hk⟩

end
end StabilizerFlatness.Qutrit
