import StabilizerFlatness.TernaryBasic
import StabilizerFlatness.Eisenstein

namespace StabilizerFlatness.Ternary
set_option autoImplicit false
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]

noncomputable def W (T : K →ₗ[ZMod 3] ZMod 3) (u : K → E) (a b : K) : E :=
  ∑ x, u x * eps (C T a b x)
def Uniform (T : K →ₗ[ZMod 3] ZMod 3) (u : K → E) (N : ℕ) : Prop :=
  ∀ a b, π₃ ^ N ∣ W T u a b
def DiffBound (T : K →ₗ[ZMod 3] ZMod 3) (u : K → E) (N : ℕ) : Prop :=
  ∀ a b t, π₃ ^ (N+1) ∣ W T u a (b+t) - W T u a b

end StabilizerFlatness.Ternary
