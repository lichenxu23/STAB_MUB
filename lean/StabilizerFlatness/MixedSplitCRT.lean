import StabilizerFlatness.CyclotomicTransfer
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.ModEq

namespace StabilizerFlatness.Mixed

open Polynomial
open scoped ComplexConjugate

set_option autoImplicit false

variable {m n : ℕ} {α β : ℂ}

private theorem root_pow_mod {r s : ℕ} (ha : IsPrimitiveRoot α m)
    (h : Nat.ModEq m r s) : α ^ r = α ^ s := by
  change r % m = s % m at h
  rw [ha.eq_orderOf] at h
  exact (pow_mod_orderOf α r).symm.trans
    ((congrArg (α ^ ·) h).trans (pow_mod_orderOf α s))

/-- Recover the two local roots as powers of their product. These exponents
depend only on the conductors and work unchanged after conjugating one root. -/
theorem crt_projections (hc : Nat.Coprime m n) :
    ∃ r s : ℕ, ∀ a b : ℂ, IsPrimitiveRoot a m → IsPrimitiveRoot b n →
      (a * b) ^ r = a ∧ (a * b) ^ s = b := by
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hc 1 0
  obtain ⟨s,hs,hs'⟩ := Nat.chineseRemainder hc 0 1
  refine ⟨r,s,?_⟩
  intro a b ha hb
  rw [mul_pow, mul_pow, root_pow_mod ha hr, root_pow_mod hb hr',
    root_pow_mod ha hs, root_pow_mod hb hs', pow_one, pow_zero, pow_one, pow_zero,
    mul_one, one_mul]
  exact ⟨rfl,rfl⟩

theorem primitive_product (hc : Nat.Coprime m n)
    (ha : IsPrimitiveRoot α m) (hb : IsPrimitiveRoot β n) :
    IsPrimitiveRoot (α * β) (m * n) := by
  obtain ⟨r,s,h⟩ := crt_projections hc
  obtain ⟨hr,hs⟩ := h α β ha hb
  constructor
  · rw [mul_pow, pow_mul, ha.pow_eq_one, one_pow, one_mul, Nat.mul_comm, pow_mul,
      hb.pow_eq_one, one_pow]
  · intro l hl
    apply hc.mul_dvd_of_dvd_of_dvd
    · apply ha.dvd_of_pow_eq_one
      rw [← hr, pow_right_comm, hl, one_pow]
    · apply hb.dvd_of_pow_eq_one
      rw [← hs, pow_right_comm, hl, one_pow]

theorem primitive_conjugate (ha : IsPrimitiveRoot α m) :
    IsPrimitiveRoot (conj α) m := by
  apply ha.map_of_injective (f := starRingEnd ℂ)
  exact (starRingEnd ℂ).injective

theorem eval_conjugate (a : ℂ) (P : Polynomial ℚ) :
    aeval (conj a) P = conj (aeval a P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, map_mul, map_pow, eq_ratCast, map_ratCast]

/-- The two embeddings of the common cyclotomic field agree on the
right conductor and act by complex conjugation on the left conductor. -/
theorem selective_polynomial (hc : Nat.Coprime m n)
    (ha : IsPrimitiveRoot α m) (hb : IsPrimitiveRoot β n) (P Q : Polynomial ℚ) :
    ∃ T : Polynomial ℚ, aeval (α * β) T = aeval α P * aeval β Q ∧
      aeval (conj α * β) T = conj (aeval α P) * aeval β Q := by
  obtain ⟨r,s,h⟩ := crt_projections hc
  obtain ⟨hr,hs⟩ := h α β ha hb
  obtain ⟨hr',hs'⟩ := h (conj α) β (primitive_conjugate ha) hb
  refine ⟨P.comp (X ^ r) * Q.comp (X ^ s), ?_, ?_⟩
  · rw [map_mul, aeval_comp, aeval_comp, aeval_X_pow, aeval_X_pow, hr, hs]
  · rw [map_mul, aeval_comp, aeval_comp, aeval_X_pow, aeval_X_pow, hr', hs',
      eval_conjugate]

end StabilizerFlatness.Mixed

#print axioms StabilizerFlatness.Mixed.primitive_product
#print axioms StabilizerFlatness.Mixed.selective_polynomial
