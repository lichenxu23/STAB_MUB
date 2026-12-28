import StabilizerFlatness.WeylBasic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate
set_option autoImplicit false

variable {X : Type*} [Fintype X] [DecidableEq X] {b : X → X → ℂ}

/-- A square table of orthonormal vectors resolves the identity. -/
theorem basis_resolution
    (hb : ∀ i j, ∑ x, conj (b i x) * b j x = if i = j then 1 else 0)
    (x y : X) : ∑ a, b a y * conj (b a x) = if y = x then 1 else 0 := by
  let A : Matrix X X ℂ := Matrix.of fun i z => conj (b i z)
  let B : Matrix X X ℂ := Matrix.of fun z j => b j z
  have hAB : A * B = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hb i j
  have hBA : B * A = 1 := Matrix.mul_eq_one_comm.mp hAB
  have h := congrArg (fun M : Matrix X X ℂ => M y x) hBA
  change (B * A) y x = (1 : Matrix X X ℂ) y x at h
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- Each row of an orthonormal table has unit squared norm. -/
theorem basis_norm
    (hb : ∀ i j, ∑ x, conj (b i x) * b j x = if i = j then 1 else 0)
    (i : X) : ∑ x, Complex.normSq (b i x) = 1 := by
  apply Complex.ofReal_injective
  change Complex.ofRealHom (∑ x, Complex.normSq (b i x)) = Complex.ofRealHom 1
  rw [map_sum, map_one]
  simp only [Complex.ofRealHom_eq_coe, Complex.normSq_eq_conj_mul_self, hb, if_true]

end StabilizerFlatness

#print axioms StabilizerFlatness.basis_resolution
#print axioms StabilizerFlatness.basis_norm
