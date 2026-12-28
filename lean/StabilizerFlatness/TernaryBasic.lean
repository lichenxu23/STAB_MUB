import StabilizerFlatness.BinaryLiftBasic
import Mathlib.FieldTheory.Finite.Basic

namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section

abbrev F₃ := ZMod 3
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]

def C (T : K →ₗ[ZMod 3] ZMod 3) (a b x : K) : ZMod 3 := T (a*x^2 + b*x)
def chirp (T : K →ₗ[ZMod 3] ZMod 3) (a b x : K) : ℂ :=
  phaseValue (primeRoot 3) (C T a b x)
def ket (T : K →ₗ[ZMod 3] ZMod 3) (a b x : K) : ℂ :=
  chirp T a b x / (Real.sqrt (Fintype.card K : ℝ) : ℂ)
def decode (T : K →ₗ[ZMod 3] ZMod 3) (a : K) (ψ : K → ℂ) (b : K) : ℂ :=
  ∑ x, conj (ket T a b x) * ψ x
def Full (ψ : K → ℂ) : Prop := ∀ x, ψ x ≠ 0
def Pass (ψ : K → ℂ) : Prop :=
  IsFlat (fun x => Complex.normSq (ψ x)) ∧
  Binary.supportCount (fun x => Complex.normSq (ψ x)) ∣ Fintype.card K
structure Good (T : K →ₗ[ZMod 3] ZMod 3) (ψ : K → ℂ) : Prop where
  norm : ∑ x, Complex.normSq (ψ x) = 1
  comp : Pass ψ
  finite : ∀ a, Pass (decode T a ψ)
def Quadratic (f : K → ZMod 3) : Prop :=
  ∀ a x y, f (x+y+a) - f (x+y) = (f (x+a) - f x) + (f (y+a) - f y) - (f a - f 0)
end
end StabilizerFlatness.Ternary
