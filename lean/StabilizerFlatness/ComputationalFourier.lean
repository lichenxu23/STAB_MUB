import StabilizerFlatness.BornPolynomials
import Mathlib.Algebra.Group.AddChar

namespace StabilizerFlatness

open scoped BigOperators

set_option autoImplicit false

/-- Computational vectors are indexed by functions to the prime residue field.
These Fourier identities only need a primitive root and do not need primality. -/
def coordinateDot {ι : Type*} [Fintype ι] {p : ℕ} (v w : ι → ZMod p) : ZMod p :=
  ∑ i, v i * w i

theorem phaseValue_add {K : Type*} [Field K] {p : ℕ}
    (hp : 0 < p) {ω : K} (hω : IsPrimitiveRoot ω p) (s t : ZMod p) :
    phaseValue ω (s + t) = phaseValue ω s * phaseValue ω t := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hmod := pow_mod_orderOf ω (s.val + t.val)
  rw [← hω.eq_orderOf] at hmod
  simp only [phaseValue, ZMod.val_add, hmod, pow_add]

noncomputable def coordinateCharacter {K ι : Type*} [Field K] [Fintype ι] {p : ℕ}
    (hp : 0 < p) {ω : K} (hω : IsPrimitiveRoot ω p) (u : ι → ZMod p) :
    AddChar (ι → ZMod p) K where
  toFun z := phaseValue ω (coordinateDot z u)
  map_zero_eq_one' := by simp [phaseValue, coordinateDot]
  map_add_eq_mul' z w := by
    have hadd : coordinateDot (z + w) u = coordinateDot z u + coordinateDot w u := by
      simp only [coordinateDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd, phaseValue_add hp hω]

theorem coordinateCharacter_eq_zero_iff {K ι : Type*} [Field K] [Fintype ι] {p : ℕ}
    (hp : 0 < p) {ω : K} (hω : IsPrimitiveRoot ω p) (u : ι → ZMod p) :
    coordinateCharacter hp hω u = 0 ↔ u = 0 := by
  classical
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  constructor
  · intro h
    ext i
    have htest := DFunLike.congr_fun h (Pi.single i (1 : ZMod p))
    change phaseValue ω (coordinateDot (Pi.single i 1) u) = 1 at htest
    have hdot : coordinateDot (Pi.single i 1) u = u i := by
      simp [coordinateDot, Pi.single_apply, Finset.sum_ite_eq']
    rw [hdot] at htest
    have hdiv := hω.dvd_of_pow_eq_one _ htest
    change u i = 0
    exact (ZMod.val_eq_zero _).mp
      (Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _))
  · rintro rfl
    ext z
    change phaseValue ω (coordinateDot z 0) = 1
    simp [phaseValue, coordinateDot]

/-- Exact character orthogonality on the additive computational label space. -/
theorem sum_coordinateCharacter {K ι : Type*} [Field K] [Fintype ι] {p : ℕ}
    (hp : 0 < p) {ω : K} (hω : IsPrimitiveRoot ω p) (u : ι → ZMod p)
    [Fintype (ι → ZMod p)] [Decidable (u = 0)] :
    ∑ z, phaseValue ω (coordinateDot z u) =
      if u = 0 then (Fintype.card (ι → ZMod p) : K) else 0 := by
  classical
  change ∑ z, coordinateCharacter hp hω u z = _
  rw [AddChar.sum_eq_ite]
  simp only [coordinateCharacter_eq_zero_iff]

/-- Unnormalized inverse of the finite Fourier transform; the factor on the
right is the size of the computational label space. -/
theorem coordinate_fourier_inversion {K ι : Type*}
    [Field K] [Fintype ι] {p : ℕ} (hp : 0 < p)
    {ω : K} (hω : IsPrimitiveRoot ω p) [Fintype (ι → ZMod p)]
    (f : (ι → ZMod p) → K) (u : ι → ZMod p) :
    (∑ z : ι → ZMod p,
      (∑ v : ι → ZMod p, f v * phaseValue ω (coordinateDot z v)) *
        phaseValue ω (coordinateDot z (-u))) =
      f u * (Fintype.card (ι → ZMod p) : K) := by
  classical
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, v]
    rw [← Finset.mul_sum]
  have hdot (z v : ι → ZMod p) :
      coordinateDot z v + coordinateDot z (-u) = coordinateDot z (v - u) := by
    simp only [sub_eq_add_neg, coordinateDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  simp only [← phaseValue_add hp hω, hdot, sum_coordinateCharacter hp hω, sub_eq_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end StabilizerFlatness

#print axioms StabilizerFlatness.sum_coordinateCharacter

#print axioms StabilizerFlatness.coordinate_fourier_inversion
