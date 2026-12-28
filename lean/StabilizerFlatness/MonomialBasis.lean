import StabilizerFlatness.Lattice
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace StabilizerFlatness.Binary

open scoped BigOperators
set_option autoImplicit false

variable {n : ℕ}

/-- The bit mask t indexes the subset of coordinates where it is nonzero.
The selected input bits are lifted to integers before multiplication. -/
theorem monomial_formula (t x : Bits n) :
    monomial t x = η ^ (Finset.univ.filter (fun j => t j ≠ 0)).card *
      ∏ j ∈ Finset.univ.filter (fun j => t j ≠ 0), ((x j).val : G) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  exact (show ∀ a b : ZMod 2, bitMon a b = if a ≠ 0 then η * (b.val : G) else 1
    by decide) (t j) (x j)

/-- Ordinary multilinear monomial on bits, without the power of η. -/
def rawMonomial (t x : Bits n) : G :=
  ∏ j ∈ Finset.univ.filter (fun j => t j ≠ 0), ((x j).val : G)

/-- At a single bit, extract the constant term by evaluation at zero
and the linear coefficient by subtracting the value at zero from that at one. -/
private def diffBit (t x : ZMod 2) : G :=
  if t = 0 then (if x = 0 then 1 else 0) else (if x = 0 then -1 else 1)

private def diffMask (t x : Bits n) : G := ∏ j, diffBit (t j) (x j)

/-- Finite differences in the selected coordinates recover the ordinary
multilinear coefficient indexed by t. -/
def multilinearCoeff (f : Bits n → G) (t : Bits n) : G :=
  ∑ x, f x * diffMask t x

private theorem raw_diff (s t : Bits n) :
    ∑ x, rawMonomial s x * diffMask t x = if s = t then 1 else 0 := by
  have h : ∀ a b : ZMod 2,
      (∑ u : ZMod 2, (if a ≠ 0 then (u.val : G) else 1) * diffBit b u) =
        if a = b then 1 else 0 := by decide
  simp only [rawMonomial, Finset.prod_filter, diffMask, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin n) (u : ZMod 2) =>
    (if s j ≠ 0 then (u.val : G) else 1) * diffBit (t j) u)]
  simp only [h]
  by_cases he : s = t
  · subst t
    simp
  · rw [if_neg he]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

private theorem diff_raw (x y : Bits n) :
    ∑ t, diffMask t x * rawMonomial t y = if x = y then 1 else 0 := by
  let A : Matrix (Bits n) (Bits n) G := Matrix.of rawMonomial
  let B : Matrix (Bits n) (Bits n) G := Matrix.of fun u t => diffMask t u
  have hAB : A * B = 1 := by
    apply Matrix.ext
    intro s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact raw_diff s t
  have hBA : B * A = 1 := Matrix.mul_eq_one_comm.mp hAB
  have h := congrArg (fun M : Matrix (Bits n) (Bits n) G => M x y) hBA
  change (B * A) x y = (1 : Matrix (Bits n) (Bits n) G) x y at h
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- Every function on the binary cube has an integral multilinear expansion. -/
theorem multilinear_expansion (f : Bits n → G) :
    ∑ t, multilinearCoeff f t • rawMonomial t = f := by
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multilinearCoeff,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, diff_raw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Coefficient recovery also proves uniqueness over the Gaussian integers. -/
theorem multilinear_coefficients (c : Bits n → G) (s : Bits n) :
    multilinearCoeff (∑ t, c t • rawMonomial t) s = c s := by
  simp only [multilinearCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, raw_diff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private theorem weighted_coefficients (c : Bits n → G) (s : Bits n) :
    multilinearCoeff (∑ t, c t • monomial t) s =
      η ^ (Finset.univ.filter (fun j => s j ≠ 0)).card * c s := by
  let d (t : Bits n) := η ^ (Finset.univ.filter (fun j => t j ≠ 0)).card * c t
  have h : (∑ t, c t • monomial t) = ∑ t, d t • rawMonomial t := by
    apply Finset.sum_congr rfl
    intro t _
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, monomial_formula, rawMonomial, d]
    rw [mul_assoc, mul_left_comm]
  rw [h]
  exact multilinear_coefficients d s

/-- The weighted monomials are independent, so their span is a direct sum. -/
theorem monomial_independent (n : ℕ) :
    LinearIndependent G (monomial (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have h := weighted_coefficients c s
  rw [hc] at h
  have hz : multilinearCoeff (0 : Bits n → G) s = 0 := by simp [multilinearCoeff]
  rw [hz] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ eta_ne_zero)

/-- Membership in the common lattice is equivalent to degree-dependent
divisibility of all ordinary multilinear coefficients. -/
theorem lattice_iff_coeff_dvd (f : Bits n → G) :
    f ∈ lattice n ↔ ∀ t, η ^ (Finset.univ.filter (fun j => t j ≠ 0)).card ∣
      multilinearCoeff f t := by
  rw [lattice, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩ t
    exact ⟨c t, weighted_coefficients c t⟩
  · intro hd
    choose c hc using hd
    refine ⟨c, ?_⟩
    conv_rhs => rw [← multilinear_expansion f]
    apply Finset.sum_congr rfl
    intro t _
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, monomial_formula, rawMonomial, hc]
    rw [mul_assoc, mul_left_comm]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.monomial_formula
#print axioms StabilizerFlatness.Binary.monomial_independent
#print axioms StabilizerFlatness.Binary.lattice_iff_coeff_dvd
