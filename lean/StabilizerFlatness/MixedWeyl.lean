import StabilizerFlatness.MixedCertified

namespace StabilizerFlatness.Mixed
set_option autoImplicit false

/-- The underlying label group and the monomial action on coordinates.
Commutation is recorded blockwise for elementary tensor Weyl operators. -/
structure System (X : Type) where
  V : Type
  [group : AddCommGroup V]
  [finite : Fintype V]
  comm : V → V → Prop
  shift : V → X → X
  phase : V → X → ℂ
  shift_zero : ∀ x, shift 0 x = x
  phase_zero : ∀ x, phase 0 x = 1

attribute [instance] System.group System.finite

namespace System
variable {X Y : Type} [Fintype X] [Fintype Y] (A : System X) (B : System Y)

def iso (L : AddSubgroup A.V) := ∀ v ∈ L, ∀ w ∈ L, A.comm v w
def eig (f : X → ℂ) (v : A.V) (c : ℂ) := ∀ x, A.phase v x * f x = c * f (A.shift v x)

def Joint (f : X → ℂ) : Prop :=
  ∃ L : AddSubgroup A.V, Nat.card L = Fintype.card X ∧ A.iso L ∧
    ∀ v ∈ L, ∃ c, A.eig f v c

structure Laws : Prop where
  bound : ∀ L : AddSubgroup A.V, A.iso L → Nat.card L ≤ Fintype.card X
  unique : ∀ L : AddSubgroup A.V, Nat.card L = Fintype.card X → A.iso L →
    ∀ f g : X → ℂ, (∀ v ∈ L, ∃ c, A.eig f v c ∧ A.eig g v c) →
      ∀ x y, f x * g y = f y * g x

noncomputable def tensor : System (X × Y) where
  V := A.V × B.V
  comm v w := A.comm v.1 w.1 ∧ B.comm v.2 w.2
  shift v x := (A.shift v.1 x.1, B.shift v.2 x.2)
  phase v x := A.phase v.1 x.1 * B.phase v.2 x.2
  shift_zero x := by simp [A.shift_zero, B.shift_zero]
  phase_zero x := by simp [A.phase_zero, B.phase_zero]

noncomputable def prime (p n : ℕ) [Fact p.Prime] : System (Labels (Fin n) p) where
  V := PhaseSpace (Fin n) p
  comm v w := symp v w = 0
  shift v x := x + v.1
  phase v x := phaseValue (primeRoot p) (coordinateDot v.2 x)
  shift_zero x := add_zero x
  phase_zero x := by simp [coordinateDot, phaseValue]

end System
end StabilizerFlatness.Mixed
