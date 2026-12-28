import StabilizerFlatness.BinaryBasic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.BigOperators

namespace StabilizerFlatness.Binary

open scoped BigOperators

set_option autoImplicit false

/-- Every entry of the one-bit Gram matrix is a multiple of η. -/
theorem bitMon_pairing (s t : ZMod 2) :
    η ∣ ∑ x, star (bitMon s x) * bitMon t x := by
  have hs (f : ZMod 2 → G) : (∑ x, f x) = f 0 + f 1 := Fin.sum_univ_two f
  have htwo : η ∣ (2 : G) := by
    rw [← star_eta_mul]
    exact dvd_mul_left _ _
  have hstar : η ∣ star η := by
    rw [star_eta]
    exact dvd_mul_left _ _
  rw [hs]
  by_cases h : s = 0 <;> by_cases k : t = 0 <;>
    simp [bitMon, h, k, one_add_one_eq_two, htwo, hstar, star_eta_mul]

/-- The Gram matrix on monomials is the tensor power of the one-bit matrix. -/
theorem monomial_pairing {n : ℕ} (s t : Bits n) :
    innerG (monomial s) (monomial t) =
      ∏ j, ∑ x, star (bitMon (s j) x) * bitMon (t j) x := by
  rw [Fintype.prod_sum (κ := fun _ : Fin n => ZMod 2)
    (fun j x => star (bitMon (s j) x) * bitMon (t j) x)]
  simp only [innerG, monomial, star_prod, Finset.prod_mul_distrib]

/-- A product of n entries of the one-bit Gram matrix is divisible by η^n. -/
theorem monomial_integral {n : ℕ} (s t : Bits n) :
    η ^ n ∣ innerG (monomial s) (monomial t) := by
  rw [monomial_pairing]
  have hd := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ : Fin n => η)
    (fun j => ∑ x, star (bitMon (s j) x) * bitMon (t j) x)
    (fun j _ => bitMon_pairing (s j) (t j))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hd

/-- The Hermitian pairing divided by η^n is integral on the whole lattice. -/
theorem pairing_integral {n : ℕ} {f g : Bits n → G} (hf : f ∈ lattice n) (hg : g ∈ lattice n) :
    η ^ n ∣ innerG f g := by
  unfold lattice at hf hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨s, rfl⟩ := hf
    obtain ⟨t, rfl⟩ := hg
    exact monomial_integral s t
  | zero_left | zero_right => simp [innerG]
  | add_left f g h _ _ _ ih ik =>
    simp only [innerG, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]
    exact dvd_add ih ik
  | add_right f g h _ _ _ ih ik =>
    simp only [innerG, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact dvd_add ih ik
  | smul_left r f g _ _ ih =>
    simpa only [innerG, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum, mul_assoc,
      mul_left_comm (star r)] using dvd_mul_of_dvd_right ih (star r)
  | smul_right r f g _ _ ih =>
    simpa only [innerG, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm r]
      using dvd_mul_of_dvd_right ih r

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.pairing_integral
