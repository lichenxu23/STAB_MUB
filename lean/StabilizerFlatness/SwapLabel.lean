import StabilizerFlatness.BinaryBasic
import StabilizerFlatness.WeylBasic

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

local notation "V" => PhaseSpace (Fin n) 2

private def swapPair (j : Fin n) (v : V) : V :=
  (Function.update v.1 j (v.2 j), Function.update v.2 j (v.1 j))

private theorem swapPair_twice (j : Fin n) (v : V) :
    swapPair j (swapPair j v) = v := by
  simp [swapPair]

/-- Conjugation by a one-bit Hadamard exchanges the two label bits. -/
def swapLabel (j : Fin n) : V ≃ₗ[ZMod 2] V where
  toFun := swapPair j
  invFun := swapPair j
  left_inv := swapPair_twice j
  right_inv := swapPair_twice j
  map_add' v w := by
    apply Prod.ext <;> funext i <;> by_cases hi : i = j <;>
      simp [swapPair, hi]
  map_smul' c v := by
    apply Prod.ext <;> funext i <;> by_cases hi : i = j <;>
      simp [swapPair, hi]

theorem swapLabel_apply (j : Fin n) (h z : Bits n) :
    swapLabel j (h, z) = (Function.update h j (z j), Function.update z j (h j)) := rfl

theorem swapLabel_symm (j : Fin n) : (swapLabel j).symm = swapLabel j := rfl

end StabilizerFlatness.Binary
