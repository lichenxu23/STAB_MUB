import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import StabilizerFlatness.RankOne

namespace StabilizerFlatness

open Polynomial

set_option autoImplicit false

/-- In characteristic zero, rational polynomial relations transfer between
primitive roots of the same order. No ambient Galois group is required. -/
theorem primitive_root_transfer {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {z w : K}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n)
    {F : ℚ[X]} (h : aeval z F = 0) : aeval w F = 0 := by
  apply minpoly.dvd_iff.mp
  rw [← cyclotomic_eq_minpoly_rat hw hn, cyclotomic_eq_minpoly_rat hz hn]
  exact minpoly.dvd ℚ z h

/-- Polynomial version of the rank-one transport in the odd-prime proof.
Here the callers supply the polynomials reconstructed from the Born tables. -/
theorem primitive_root_minors {K I J : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {z w : K}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n)
    (F : I → J → ℚ[X]) (h : VanishingMinors (fun i j => aeval z (F i j))) :
    VanishingMinors (fun i j => aeval w (F i j)) := by
  intro i i' j j'
  have hf : aeval z (F i j * F i' j' - F i j' * F i' j) = 0 := by
    simp only [map_sub, map_mul, sub_eq_zero]
    exact h i i' j j'
  have ht := primitive_root_transfer hn hz hw hf
  simpa only [map_sub, map_mul, sub_eq_zero] using ht

/-- The precise power transfer used for the modulation doubling in S2.13. -/
theorem root_squaring_minors {K I J : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 0 < n) {z : K} (hz : IsPrimitiveRoot z n)
    (hodd : Nat.Coprime 2 n) (F : I → J → ℚ[X])
    (h : VanishingMinors (fun i j => aeval z (F i j))) :
    VanishingMinors (fun i j => aeval (z ^ 2) (F i j)) :=
  primitive_root_minors hn hz (hz.pow_of_coprime 2 hodd) F h

end StabilizerFlatness

#print axioms StabilizerFlatness.primitive_root_transfer
#print axioms StabilizerFlatness.root_squaring_minors
