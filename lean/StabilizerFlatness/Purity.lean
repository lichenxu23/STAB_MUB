import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace StabilizerFlatness

open scoped BigOperators

set_option autoImplicit false

/-- The equality step of the purity comparison in the odd-prime proof.
The inputs already absorb the bijections on the two label sets. -/
theorem purity_product_eq {V : Type*} [Fintype V] (a b : V → ℝ)
    (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, b v ≤ 1)
    (hs : (∑ v, a v * b v) = ∑ v, a v) (v : V) (hv : a v ≠ 0) :
    b v = 1 := by
  classical
  have hnonneg : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ a x * (1 - b x) :=
    fun x _ => mul_nonneg (ha x) (sub_nonneg.mpr (hb x))
  have hsum : ∑ x, a x * (1 - b x) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs, sub_self]
  have hzero : a v * (1 - b v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum v (Finset.mem_univ v)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hv)).symm

/-- Squared Pauli expectations saturating the purity comparison must agree
pointwise and lie in `{0,1}`. This is a useful strengthening of the scalar step. -/
theorem purity_product_binary {V : Type*} [Fintype V] (a b : V → ℝ)
    (ha₀ : ∀ v, 0 ≤ a v) (ha₁ : ∀ v, a v ≤ 1)
    (hb₀ : ∀ v, 0 ≤ b v) (hb₁ : ∀ v, b v ≤ 1)
    (hs : (∑ v, a v * b v) = ∑ v, a v)
    (ht : (∑ v, a v) = ∑ v, b v)
    (v : V) : a v = b v ∧ (a v = 0 ∨ a v = 1) := by
  classical
  have hle (x : V) : a x ≤ b x := by
    by_cases hx : a x = 0
    · simpa only [hx] using hb₀ x
    · rw [purity_product_eq a b ha₀ hb₁ hs x hx]
      exact ha₁ x
  have hsum : ∑ x, (b x - a x) = 0 := by
    rw [Finset.sum_sub_distrib, ht, sub_self]
  have hzero : b v - a v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (hle x))).mp
      hsum v (Finset.mem_univ v)
  have he : a v = b v := (sub_eq_zero.mp hzero).symm
  refine ⟨he, ?_⟩
  by_cases hv : a v = 0
  · exact Or.inl hv
  · exact Or.inr (he.trans (purity_product_eq a b ha₀ hb₁ hs v hv))

end StabilizerFlatness

#print axioms StabilizerFlatness.purity_product_eq
#print axioms StabilizerFlatness.purity_product_binary
