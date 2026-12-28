import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace StabilizerFlatness.Binary

set_option autoImplicit false

abbrev G := GaussianInt
def η : G := ⟨1, 1⟩
def ii : G := ⟨0, 1⟩

theorem eta_ne_zero : η ≠ 0 := by decide
theorem star_eta_mul : star η * η = 2 := by decide
theorem eta_sq : η ^ 2 = ii * 2 := by decide
theorem ii_sq : ii ^ 2 = -1 := by decide
theorem ii_sub_one : ii - 1 = ii * η := by decide
theorem star_eta : star η = -ii * η := by decide
theorem star_ii : star ii = -ii := by decide

abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev BinMat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

variable {n : ℕ}

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  unfold Bits
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Use bit masks to index subsets of the n coordinates. -/
def bitMon (t x : ZMod 2) : G := if t = 0 then 1 else if x = 0 then 0 else η

def monomial (t x : Bits n) : G := ∏ j, bitMon (t j) (x j)

def lattice (n : ℕ) : Submodule G (Bits n → G) :=
  Submodule.span G (Set.range (monomial (n := n)))

def innerG (f g : Bits n → G) : G := ∑ x, star (f x) * g x

def diagPhase (b : ZMod 2) : G := if b = 0 then 1 else ii
def signBit (b : ZMod 2) : G := if b = 0 then 1 else -1

/-- The diagonal factors contribute i and the upper triangle contributes
a sign for each active cross term in the quadratic phase. -/
def chirp (M : BinMat n) (x : Bits n) : G :=
  (∏ j, diagPhase (M j j * x j)) *
    ∏ j, ∏ k, if j < k then signBit (M j k * x j * x k) else 1

def walsh (y x : Bits n) : G := ∏ j, signBit (y j * x j)

def graph (M : BinMat n) (y x : Bits n) : G := chirp M x * walsh y x

end StabilizerFlatness.Binary
