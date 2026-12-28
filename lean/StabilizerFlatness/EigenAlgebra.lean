import StabilizerFlatness.WeylBasic

namespace StabilizerFlatness

open scoped BigOperators

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {p : ℕ} {ω : ℂ} {a : ZMod p}
    {ψ : Labels ι p → ℂ} {v w : PhaseSpace ι p} {c d : ℂ}

/-- The zero label acts as the identity. -/
theorem eigen_zero (ω : ℂ) (a : ZMod p) (ψ : Labels ι p → ℂ) :
    EigenAt ω a ψ 0 1 := by
  intro x
  simp [coordinateDot, phaseValue]

private def weylExponent (a : ZMod p) (v : PhaseSpace ι p) (x : Labels ι p) : ZMod p :=
  coordinateDot v.2 (x + scaled a v.1)

private theorem ordered_exponent (ha : a + a = 1) (v w : PhaseSpace ι p)
    (x : Labels ι p) :
    weylExponent a v (x + w.1) + weylExponent a w x =
      weylExponent a (v + w) x + a * symp v w := by
  simp only [weylExponent, symp, coordinateDot, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    scaled, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (v.2 i + w.2 i) * (x i + a * (v.1 i + w.1 i)) +
        a * (v.2 i * w.1 i - w.2 i * v.1 i) + (1 - (a + a)) * (v.2 i * w.1 i) := by ring
    _ = _ := by rw [ha, sub_self, zero_mul, add_zero]

variable [Fact p.Prime]

/-- Compose the eigenvalue equations in the order first w, then v.
The displacement of the midpoint contributes the symplectic phase. -/
private theorem ordered_eigen (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (hv : EigenAt ω a ψ v c) (hw : EigenAt ω a ψ w d) (x : Labels ι p) :
    phaseValue ω (weylExponent a (v + w) x + a * symp v w) * ψ x =
      c * d * ψ (x + (v + w).1) := by
  rw [← ordered_exponent ha, phaseValue_add (Fact.out : p.Prime).pos hω, mul_assoc]
  unfold weylExponent
  rw [hw x, mul_left_comm, hv (x + w.1), mul_comm c d, mul_assoc d c, add_assoc,
    add_comm w.1 v.1]
  rfl

variable [DecidableEq ι]

private theorem exists_amplitude (hn : ∑ x, Complex.normSq (ψ x) = 1) :
    ∃ x, ψ x ≠ 0 := by
  by_contra! h
  simp [h] at hn

/-- A normalized vector has a unique eigenvalue at any fixed label. -/
theorem eigen_unique (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hv : EigenAt ω a ψ v c) (hw : EigenAt ω a ψ v d) : c = d := by
  obtain ⟨x, hx⟩ := exists_amplitude hn
  have he := (hv (x - v.1)).symm.trans (hw (x - v.1))
  rw [sub_add_cancel] at he
  exact mul_right_cancel₀ hx he

/-- Two Weyl labels with a common normalized eigenvector are symplectically orthogonal. -/
theorem eigen_isotropic (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hv : EigenAt ω a ψ v c) (hw : EigenAt ω a ψ w d) : symp v w = 0 := by
  obtain ⟨x, hx⟩ := exists_amplitude hn
  have h₁ := ordered_eigen hω ha hv hw x
  have h₂ := ordered_eigen hω ha hw hv x
  rw [add_comm w v, mul_comm d c] at h₂
  have hs := add_left_cancel (phaseValue_injective hω (mul_right_cancel₀ hx (h₁.trans h₂.symm)))
  have hswap : symp w v = -symp v w := by simp [symp]
  rw [hswap, mul_neg] at hs
  calc
    symp v w = (a + a) * symp v w := by rw [ha, one_mul]
    _ = 0 := by rw [add_mul]; exact eq_neg_iff_add_eq_zero.mp hs

/-- The eigenvalue on the sum of two simultaneous eigenlabels is their product. -/
theorem eigen_add (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hv : EigenAt ω a ψ v c) (hw : EigenAt ω a ψ w d) :
    EigenAt ω a ψ (v + w) (c * d) := by
  intro x
  have he := ordered_eigen hω ha hv hw x
  rw [eigen_isotropic hω ha hn hv hw, mul_zero, add_zero] at he
  exact he

end StabilizerFlatness

#print axioms StabilizerFlatness.eigen_zero
#print axioms StabilizerFlatness.eigen_unique
#print axioms StabilizerFlatness.eigen_isotropic
#print axioms StabilizerFlatness.eigen_add
