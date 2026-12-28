import StabilizerFlatness.TernaryBasic
import Mathlib.FieldTheory.Finite.Trace

namespace StabilizerFlatness.Ternary

set_option autoImplicit false
noncomputable section

/-- Nondegeneracy of the trace pairing gives a nonzero functional
even when the extension degree is divisible by three. -/
theorem trace_ne_zero (K : Type) [Field K] [Fintype K] [Algebra (ZMod 3) K] :
    Algebra.trace (ZMod 3) K ≠ 0 := Algebra.trace_ne_zero (ZMod 3) K

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K] {n : ℕ}

theorem finrank_of_card (hq : Fintype.card K = 3 ^ n) :
    Module.finrank (ZMod 3) K = n := by
  rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
    Nat.pow_right_inj (by decide : 1 < 3)] at hq
  exact hq

/-- The trace used by the finite-field bases is the sum of the n
Frobenius conjugates in the specified field. -/
theorem trace_formula (hq : Fintype.card K = 3 ^ n) (x : K) :
    algebraMap (ZMod 3) K (Algebra.trace (ZMod 3) K x) =
      ∑ j ∈ Finset.range n, x ^ (3 ^ j) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, finrank_of_card hq]

theorem card_of_equiv (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K) :
    Fintype.card K = 3 ^ n := by
  rw [Fintype.card_congr e.symm.toEquiv]
  unfold Labels
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem equiv_of_card (hq : Fintype.card K = 3 ^ n) :
    Nonempty (Labels (Fin n) 3 ≃ₗ[ZMod 3] K) := by
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  unfold Labels
  rw [Module.finrank_pi, Fintype.card_fin, finrank_of_card hq]

/-- The splitting-field model is finite. Only the enumeration used for
finite sums is chosen here. -/
scoped instance standardFintype (n : ℕ) : Fintype (GaloisField 3 n) :=
  Fintype.ofFinite _

theorem standard_card (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (GaloisField 3 n) = 3 ^ n := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 3 n (Nat.ne_of_gt hn)]

/-- One identification of the computational labels with the standard
finite field, available in every positive number of ternary coordinates. -/
def standardEquiv (n : ℕ) (hn : 1 ≤ n) :
    Labels (Fin n) 3 ≃ₗ[ZMod 3] GaloisField 3 n :=
  Classical.choice (equiv_of_card (standard_card n hn))

end
end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.trace_ne_zero
#print axioms StabilizerFlatness.Ternary.trace_formula
#print axioms StabilizerFlatness.Ternary.standardEquiv
