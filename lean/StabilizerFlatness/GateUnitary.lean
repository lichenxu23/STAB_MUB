import StabilizerFlatness.GateLattice
import StabilizerFlatness.MUB

namespace StabilizerFlatness.Binary.GateLattice

open scoped ComplexConjugate
set_option autoImplicit false
variable {n : ℕ}

private def toggle (j : Fin n) (x : Bits n) := Function.update x j (x j + 1)

private theorem toggle_twice (j : Fin n) (x : Bits n) : toggle j (toggle j x) = x := by
  simp only [toggle, Function.update_self, Function.update_idem,
    show ∀ a : ZMod 2, a + 1 + 1 = a by decide, Function.update_eq_self]

private theorem hadamard_pair (j : Fin n) (ψ φ : Bits n → ℂ) (x : Bits n) :
    conj (act (.H' j) ψ x) * act (.H' j) φ x +
      conj (act (.H' j) ψ (toggle j x)) * act (.H' j) φ (toggle j x) =
    conj (ψ x) * φ x + conj (ψ (toggle j x)) * φ (toggle j x) := by
  have hη : conj (GaussianInt.toComplex η) * GaussianInt.toComplex η = 2 := by
    rw [← GaussianInt.toComplex_star, ← map_mul, star_eta_mul, map_ofNat]
  simp only [act, map_div₀, div_mul_div_comm, hη, toggle, Function.update_self,
    Function.update_idem]
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x j) with h | h
  · have hx : Function.update x j 0 = x := by rw [← h, Function.update_eq_self]
    simp only [h, hx, zero_add, show signBit 0 = 1 by decide, show signBit 1 = -1 by decide,
      map_add, map_neg, map_mul, map_one]
    ring
  · have hx : Function.update x j 1 = x := by rw [← h, Function.update_eq_self]
    simp only [h, hx, show (1 : ZMod 2) + 1 = 0 by decide,
      show signBit 0 = 1 by decide, show signBit 1 = -1 by decide, map_add, map_neg,
      map_mul, map_one]
    ring

/-- The fixed-phase Hadamard preserves the inner product on each pair
of words differing in one bit. Phase gates act by unit scalars and a
controlled bit flip permutes the words. -/
theorem act_inner (u : Gate n) (ψ φ : Bits n → ℂ) :
    (∑ x, conj (act u ψ x) * act u φ x) = ∑ x, conj (ψ x) * φ x := by
  cases u with
  | H' j =>
    have hsum (f : Bits n → ℂ) : (∑ x, (f x + f (toggle j x))) = 2 * ∑ x, f x := by
      let e : Bits n ≃ Bits n := ⟨toggle j, toggle j, toggle_twice j, toggle_twice j⟩
      rw [Finset.sum_add_distrib, two_mul]
      exact congrArg ((∑ x, f x) + ·) (Equiv.sum_comp e f)
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [← hsum (fun x => conj (act (.H' j) ψ x) * act (.H' j) φ x),
      ← hsum (fun x => conj (ψ x) * φ x)]
    exact Finset.sum_congr rfl fun x _ => hadamard_pair j ψ φ x
  | S j =>
    apply Finset.sum_congr rfl
    intro x _
    rw [act, act, map_mul, mul_mul_mul_comm, ← GaussianInt.toComplex_star, ← map_mul,
      show ∀ b : ZMod 2, star (diagPhase b) * diagPhase b = 1 by decide, map_one, one_mul]
  | CNOT j k h =>
    let e : Bits n ≃ Bits n := ⟨flip j k, flip j k, flip_twice h, flip_twice h⟩
    exact Equiv.sum_comp e (fun x => conj (ψ x) * φ x)

/-- A finite gate circuit preserves the full complex inner product. -/
theorem run_inner (us : List (Gate n)) (ψ φ : Bits n → ℂ) :
    (∑ x, conj (run us ψ x) * run us φ x) = ∑ x, conj (ψ x) * φ x := by
  induction us generalizing ψ φ with
  | nil => rfl
  | cons u us ih => exact (ih (act u ψ) (act u φ)).trans (act_inner u ψ φ)

/-- Applying the same gate circuit to a measurement vector and a ket
preserves the Born probability. -/
theorem run_born (us : List (Gate n)) (ψ φ : Bits n → ℂ) :
    bornProbability (run us ψ) (run us φ) = bornProbability ψ φ := by
  rw [bornProbability, bornProbability, run_inner]

end StabilizerFlatness.Binary.GateLattice

#print axioms StabilizerFlatness.Binary.GateLattice.act_inner
#print axioms StabilizerFlatness.Binary.GateLattice.run_inner
#print axioms StabilizerFlatness.Binary.GateLattice.run_born
