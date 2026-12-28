import StabilizerFlatness.SwapLabel
import StabilizerFlatness.GateLattice
import StabilizerFlatness.Rationality
import Mathlib.Algebra.BigOperators.Fin

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

private theorem hprime_sum (j : Fin n) (ψ : Bits n → ℂ) (x : Bits n) :
    GateLattice.act (.H' j) ψ x =
      (∑ b : ZMod 2, phaseValue (primeRoot 2) (x j * b) * ψ (Function.update x j b)) /
        GaussianInt.toComplex η := by
  have hs (f : ZMod 2 → ℂ) : (∑ b, f b) = f 0 + f 1 := Fin.sum_univ_two f
  have hp (u : ZMod 2) : phaseValue (primeRoot 2) u = GaussianInt.toComplex (signBit u) := by
    rw [(primeRoot_primitive 2).eq_neg_one_of_two_right]
    rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) u with rfl | rfl <;>
      simp [signBit, phaseValue, show (1 : ZMod 2).val = 1 by decide]
  rw [GateLattice.act, hs, mul_zero, phaseValue_zero, one_mul, mul_one, hp]

/-- The unchanged coordinates contribute the same bilinear sum. The
swapped bit contributes the scalar phase from interchanging X and Z. -/
private theorem hprime_phase (j : Fin n) (h z x : Bits n) (b : ZMod 2) :
    coordinateDot (Function.update z j (h j)) x + x j * b =
      (h j * z j + (x + Function.update h j (z j)) j * (b + h j)) +
        coordinateDot z (Function.update x j b) := by
  have hs : (∑ i ∈ Finset.univ.erase j, Function.update z j (h j) i * x i) =
      ∑ i ∈ Finset.univ.erase j, z i * Function.update x j b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
      Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have bit : ∀ h z x b : ZMod 2, h * x + x * b =
      (h * z + (x + z) * (b + h)) + z * b := by decide
  unfold coordinateDot
  rw [← Finset.add_sum_erase Finset.univ
      (fun i => Function.update z j (h j) i * x i) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ
      (fun i => z i * Function.update x j b i) (Finset.mem_univ j),
    hs, Pi.add_apply, Function.update_self, Function.update_self, Function.update_self,
    add_right_comm, bit, add_assoc]

/-- A one-bit H′ exchanges the corresponding shift and modulation and
preserves the joint eigenvector condition. No normalization is needed. -/
theorem hadamard_eigen (j : Fin n) {ψ : Bits n → ℂ} {v : PhaseSpace (Fin n) 2} {c : ℂ}
    (he : EigenAt (primeRoot 2) 0 ψ v c) :
    ∃ d, EigenAt (primeRoot 2) 0 (GateLattice.act (.H' j) ψ) (swapLabel j v) d := by
  obtain ⟨h, z⟩ := v
  have hz (w : Bits n) : scaled 0 w = 0 := by funext i; exact zero_mul _
  refine ⟨phaseValue (primeRoot 2) (h j * z j) * c, ?_⟩
  rw [swapLabel_apply]
  intro x
  simp only [hz, add_zero, hprime_sum, ← mul_div_assoc]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (h j))
    (fun b => phaseValue (primeRoot 2) ((x + Function.update h j (z j)) j * b) *
      ψ (Function.update (x + Function.update h j (z j)) j b)),
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hu : Function.update (x + Function.update h j (z j)) j (b + h j) =
      Function.update x j b + h := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi]
  have hb := he (Function.update x j b)
  simp only [hz, add_zero] at hb
  rw [show (Equiv.addRight (h j)) b = b + h j from rfl, hu,
    ← mul_assoc, ← phaseValue_add (by decide) (primeRoot_primitive 2), hprime_phase,
    phaseValue_add (by decide) (primeRoot_primitive 2),
    phaseValue_add (by decide) (primeRoot_primitive 2), mul_assoc, hb]
  ac_rfl

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.hadamard_eigen
