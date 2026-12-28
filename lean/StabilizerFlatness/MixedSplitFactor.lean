import StabilizerFlatness.Flatness

namespace StabilizerFlatness.Mixed

open scoped ComplexConjugate

set_option autoImplicit false

variable {X Y : Type*}

/-- Transpose only the first system in the computational product basis. -/
noncomputable def partialTranspose (ρ : X × Y → X × Y → ℂ) (i j : X × Y) : ℂ :=
  ρ (j.1, i.2) (i.1, j.2)

/-- Fixing the unused row and column indices at a nonzero amplitude
recovers every minor of the ket from a minor of its partial transpose. -/
theorem ket_minors {ψ : X × Y → ℂ} (h : VanishingMinors (partialTranspose (pureKernel ψ)))
    {x₀ : X} {y₀ : Y} (hp : ψ (x₀, y₀) ≠ 0) :
    VanishingMinors (fun x y => ψ (x,y)) := by
  intro x w y z
  have hc : conj (ψ (x₀,y₀)) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hp
  have ht := h (x₀,y) (x₀,z) (x,y₀) (w,y₀)
  simp only [partialTranspose, pureKernel] at ht
  apply mul_right_cancel₀ (mul_ne_zero hc hc)
  calc
    _ = ψ (x,y) * conj (ψ (x₀,y₀)) * (ψ (w,z) * conj (ψ (x₀,y₀))) := by ring
    _ = _ := by rw [ht]; ring

variable [Fintype X] [Fintype Y]

/-- A nonzero product decomposition of a unit vector can be rescaled
so that both factors have norm one, retaining the exact global phase. -/
theorem normalize_factors (ψ : X × Y → ℂ)
    (hn : ∑ x, Complex.normSq (ψ x) = 1) (f : X → ℂ) (g : Y → ℂ)
    (h : ∀ x y, ψ (x,y) = f x * g y) :
    ∃ (u : X → ℂ) (v : Y → ℂ), (∑ x, Complex.normSq (u x) = 1) ∧
      (∑ y, Complex.normSq (v y) = 1) ∧ ∀ x y, ψ (x,y) = u x * v y := by
  let a := ∑ x, Complex.normSq (f x)
  have hs : a * ∑ y, Complex.normSq (g y) = 1 := by
    rw [Fintype.sum_prod_type] at hn
    simpa only [h, Complex.normSq_mul, ← Finset.mul_sum, ← Finset.sum_mul] using hn
  have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have ha' : a ≠ 0 := left_ne_zero_of_mul (hs.trans_ne one_ne_zero)
  let r := (Real.sqrt a : ℂ)
  have hr : Complex.normSq r = a := (Complex.normSq_ofReal _).trans (Real.mul_self_sqrt ha)
  have hr' : r ≠ 0 := fun h0 => ha' (hr.symm.trans (by rw [h0, map_zero]))
  refine ⟨fun x => f x / r, fun y => r * g y, ?_, ?_, ?_⟩
  · simp only [Complex.normSq_div, hr]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ ha'
  · simp only [Complex.normSq_mul, hr, ← Finset.mul_sum]
    exact hs
  · intro x y
    rw [h, ← mul_assoc, div_mul_cancel₀ _ hr']

theorem factor_of_partialTranspose (ψ : X × Y → ℂ) (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (ht : VanishingMinors (partialTranspose (pureKernel ψ))) :
    ∃ (u : X → ℂ) (v : Y → ℂ), (∑ x, Complex.normSq (u x) = 1) ∧
      (∑ y, Complex.normSq (v y) = 1) ∧ ∀ x y, ψ (x,y) = u x * v y := by
  have hp : ∃ i, ψ i ≠ 0 := by
    by_contra! h
    simp [h] at hn
  obtain ⟨⟨x₀,y₀⟩,hc⟩ := hp
  obtain ⟨f,g,h⟩ := (ket_minors ht hc).factor (i₀ := x₀) (j₀ := y₀) hc
  exact normalize_factors ψ hn f g h

end StabilizerFlatness.Mixed

#print axioms StabilizerFlatness.Mixed.ket_minors
#print axioms StabilizerFlatness.Mixed.factor_of_partialTranspose
