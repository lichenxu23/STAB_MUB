import StabilizerFlatness.WeylBasic

namespace StabilizerFlatness

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime] {ω : ℂ}

/-- Centering changes the Weyl representative by a scalar independent of the
computational input x. The offset a = 0 gives the original representative. -/
theorem eigen_exists_centered_iff (hω : IsPrimitiveRoot ω p) (a : ZMod p)
    (ψ : Labels ι p → ℂ) (v : PhaseSpace ι p) :
    (∃ c, EigenAt ω a ψ v c) ↔ ∃ c, EigenAt ω 0 ψ v c := by
  let s := phaseValue ω (coordinateDot v.2 (scaled a v.1))
  have hs : s ≠ 0 := phaseValue_ne_zero hω _
  have hz : scaled 0 v.1 = 0 := by
    funext i
    exact zero_mul (v.1 i)
  have shift (x : Labels ι p) :
      phaseValue ω (coordinateDot v.2 (x + scaled a v.1)) =
        s * phaseValue ω (coordinateDot v.2 (x + scaled 0 v.1)) := by
    dsimp only [s]
    rw [hz, add_zero, ← phaseValue_add (Fact.out : p.Prime).pos hω, add_comm]
    simp only [coordinateDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  constructor
  · rintro ⟨c, he⟩
    refine ⟨s⁻¹ * c, ?_⟩
    intro x
    apply mul_left_cancel₀ hs
    rw [← mul_assoc, ← shift, he x, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  · rintro ⟨c, he⟩
    refine ⟨s * c, ?_⟩
    intro x
    rw [shift, mul_assoc, he x, mul_assoc]

/-- The very same isotropic subgroup witnesses the stabilizer property in
the centered and uncentered conventions. -/
theorem isStabilizer_centered_iff (hω : IsPrimitiveRoot ω p) (a : ZMod p)
    (ψ : Labels ι p → ℂ) : IsStabilizer ω a ψ ↔ IsStabilizer ω 0 ψ := by
  unfold IsStabilizer
  simp only [eigen_exists_centered_iff hω a ψ]

end StabilizerFlatness

#print axioms StabilizerFlatness.eigen_exists_centered_iff
#print axioms StabilizerFlatness.isStabilizer_centered_iff
