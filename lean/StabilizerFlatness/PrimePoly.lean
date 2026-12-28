import StabilizerFlatness.PrimeOverlap

/-! Entries of a single stabilizer projector, with the rational reconstruction
correction, are rational polynomials in a primitive root of conductor p
(or 4 for a qubit block). -/

namespace StabilizerFlatness.Prime

open scoped ComplexConjugate
open Polynomial
set_option autoImplicit false

/-- The conductor for a prime-power stabilizer block. -/
def conductor (p : ℕ) : ℕ := if p = 2 then 4 else p

theorem conductor_ne_zero (p : ℕ) [Fact p.Prime] : conductor p ≠ 0 := by
  unfold conductor
  split
  · decide
  · exact (Fact.out : p.Prime).ne_zero

variable {p n : ℕ} [Fact p.Prime] {B : Type*}
local notation "ω" => primeRoot p
local notation "V" => PhaseSpace (Fin n) p

private theorem phase_power (t : ZMod p) : phaseValue ω t ^ p = 1 := by
  rw [phaseValue, pow_right_comm, (primeRoot_primitive p).pow_eq_one, one_pow]

theorem phase_conductor (t : ZMod p) : phaseValue ω t ^ conductor p = 1 := by
  unfold conductor
  split
  · subst p
    rw [show 4 = 2 * 2 by decide, pow_mul, phase_power, one_pow]
  · exact phase_power _

private theorem qubit_fourth {ψ : Labels (Fin n) 2 → ℂ}
    (hn : ∑ x, Complex.normSq (ψ x) = 1) {v : PhaseSpace (Fin n) 2} {c : ℂ}
    (he : EigenAt (primeRoot 2) 0 ψ v c) : c ^ 4 = 1 := by
  obtain ⟨x,hx⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra! h
    simp [h] at hn
  have hs : x + v.1 + v.1 = x := by
    rw [add_assoc, ← two_nsmul, ZModModule.char_nsmul_eq_zero 2, add_zero]
  have hz : scaled 0 v.1 = 0 := by funext i; exact zero_mul _
  simp only [EigenAt, hz, add_zero] at he
  have hc : c^2 = phaseValue (primeRoot 2) (coordinateDot v.2 (x+v.1)) *
      phaseValue (primeRoot 2) (coordinateDot v.2 x) := by
    apply mul_right_cancel₀ hx
    have hv := he (x + v.1)
    rw [hs] at hv
    calc
      _ = c * (c * ψ x) := by ring
      _ = _ := by rw [← hv, mul_assoc (phaseValue _ _) _ _, he x]; ring
  rw [show 4 = 2 * 2 by decide, pow_mul, hc, mul_pow, phase_power, phase_power, one_mul]

/-- The chosen uncentered Weyl representative has eigenvalues among the
conductor-th roots. In odd characteristic the shift to the centered
representative contributes another p-th root. -/
theorem eigen_conductor {ψ : Labels (Fin n) p → ℂ}
    (hn : ∑ x, Complex.normSq (ψ x) = 1) {v : V} {c : ℂ}
    (he : EigenAt ω 0 ψ v c) : c ^ conductor p = 1 := by
  unfold conductor
  split
  · subst p
    exact qubit_fourth hn he
  next hp =>
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hz : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
      have hp2 := (Fact.out : p.Prime).two_le
      exact (Nat.not_le.mpr (show 2 < p by omega)) (Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
    let a : ZMod p := 2⁻¹
    have ha : a + a = 1 := by rw [← two_mul, mul_inv_cancel₀ h2]
    let s := phaseValue ω (coordinateDot v.2 (scaled a v.1))
    have hs : EigenAt ω a ψ v (s * c) := by
      intro x
      have hz : scaled 0 v.1 = 0 := by funext i; exact zero_mul _
      have hv := he x
      rw [hz, add_zero] at hv
      rw [mul_assoc, ← hv, ← mul_assoc]
      congr 1
      unfold s
      rw [← phaseValue_add (Fact.out : p.Prime).pos (primeRoot_primitive p), add_comm]
      simp [coordinateDot, mul_add, Finset.sum_add_distrib]
    obtain ⟨t,ht⟩ := eigen_phase (primeRoot_primitive p) ha hn hs
    have h := phase_power t
    rw [ht, mul_pow, show s ^ p = 1 from phase_power _, one_mul] at h
    exact h

private theorem summand_poly (F : StabilizerBases p n B ω)
    (z : ℂ) (hz : IsPrimitiveRoot z (conductor p))
    (j : B) (i : Labels (Fin n) p) (v : V) (t : ZMod p) :
    ∃ P : Polynomial ℚ, aeval z P = uncentered (F.basis j i) v * phaseValue ω t := by
  have hn := basis_norm (F.orthonormal j) i
  by_cases hv : v ∈ F.block j
  · obtain ⟨c,he⟩ := F.joint j i v hv
    rw [uncentered_eigen hn he]
    letI : NeZero (conductor p) := ⟨conductor_ne_zero p⟩
    have hpow : (c * phaseValue ω t) ^ conductor p = 1 := by
      rw [mul_pow, eigen_conductor hn he, phase_conductor, one_mul]
    obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one hpow
    exact ⟨X^k, by rw [aeval_X_pow, hk]⟩
  · rw [vanish_off hn (F.lagrangian j) (F.joint j i) v hv, zero_mul]
    exact ⟨0, map_zero _⟩

/-- Each corrected single-block projector entry belongs to the rational
polynomial image at *any* primitive root of the indicated conductor.
No unbiasedness or completeness hypothesis is needed here. -/
theorem projector_poly (F : StabilizerBases p n B ω)
    (z : ℂ) (hz : IsPrimitiveRoot z (conductor p)) (j : B) (i x y : Labels (Fin n) p) :
    ∃ P : Polynomial ℚ, aeval z P = F.basis j i x * conj (F.basis j i y) -
      (if x = y then 1 else 0) / ((p:ℂ)^n + 1) := by
  choose P hP using fun w => summand_poly F z hz j i (y-x,w) (coordinateDot w (-x))
  refine ⟨(∑ w, P w) * C (((p:ℚ)^n)⁻¹) -
    C ((if x = y then 1 else 0) / ((p:ℚ)^n + 1)), ?_⟩
  rw [map_sub, map_mul, map_sum, aeval_C, aeval_C]
  simp only [hP, ← projector]
  have hp : (p:ℂ)^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [map_inv₀, map_pow, map_natCast, mul_assoc, mul_inv_cancel₀ hp, mul_one,
    map_div₀, map_add, map_pow, map_natCast, map_one, apply_ite (algebraMap ℚ ℂ), map_one, map_zero]

end StabilizerFlatness.Prime
