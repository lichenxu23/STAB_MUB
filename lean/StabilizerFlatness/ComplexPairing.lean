import StabilizerFlatness.PairCriterion
import StabilizerFlatness.GateLattice

namespace StabilizerFlatness.Binary

open scoped ComplexConjugate
open GateLattice
set_option autoImplicit false

variable {n : ℕ}

/-- The scaled Hermitian pairing on arbitrary complex arrays. -/
noncomputable def complexPairing (f g : Bits n → ℂ) : ℂ :=
  (GaussianInt.toComplex η ^ n)⁻¹ * ∑ x, conj (f x) * g x

private theorem eta_pow_complex_ne_zero (m : ℕ) : GaussianInt.toComplex η ^ m ≠ 0 :=
  pow_ne_zero m (fun h => eta_ne_zero (GaussianInt.toComplex_injective
    (h.trans (map_zero _).symm)))

/-- Scaled point masses are tensor products of one-bit lattice vectors. -/
private theorem point_mem (s : Bits n) :
    (fun x => if s = x then η ^ n else 0) ∈ lattice n := by
  let b (t u : ZMod 2) := if t = u then η else 0
  have h : (fun x => if s = x then η ^ n else 0) =
      (fun x : Bits n => ∏ j, b (s j) (x j)) := by
    funext x
    by_cases he : s = x
    · subst x
      simp [b]
    · rw [if_neg he]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp he
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)).symm
  rw [h]
  exact bitTensor_mem b (fun t => if t = 0 then η else 0)
    (fun t => if t = 0 then -1 else 1) (by decide) s

/-- Testing against the conjugated scaled point mass returns the actual
coordinate. In particular, passing all pairing tests forces integrality
without any assumption on the coordinates of the input. -/
theorem complex_pairing_coordinate (g : Bits n → ℂ) (s : Bits n) :
    ∃ f ∈ complexLattice n, complexPairing f g = g s := by
  let v : Bits n → G := fun x => if s = x then η ^ n else 0
  refine ⟨fun x => GaussianInt.toComplex (star (v x)), ⟨star v,
    lattice_star (point_mem s), fun _ => rfl⟩, ?_⟩
  simp only [complexPairing, GaussianInt.toComplex_star, Complex.conj_conj, v,
    apply_ite GaussianInt.toComplex, map_pow, map_zero, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact inv_mul_cancel_left₀ (eta_pow_complex_ne_zero n) _

private theorem complex_pairing_embed (f z : Bits n → G) (a : ℕ) :
    (∃ c : G, complexPairing (fun x => GaussianInt.toComplex (f x))
      (fun x => GaussianInt.toComplex (z x)) =
        GaussianInt.toComplex η ^ a * GaussianInt.toComplex c) ↔
      η ^ (n + a) ∣ innerG f z := by
  have he : (∑ x, conj (GaussianInt.toComplex (f x)) * GaussianInt.toComplex (z x)) =
      GaussianInt.toComplex (innerG f z) := by
    simp only [innerG, map_sum, map_mul, GaussianInt.toComplex_star]
  rw [dvd_def]
  apply exists_congr
  intro c
  rw [complexPairing, he, ← GaussianInt.toComplex_injective.eq_iff
    (a := innerG f z) (b := η ^ (n + a) * c), map_mul, map_pow, pow_add, mul_assoc]
  constructor
  · intro h
    rw [← h, mul_inv_cancel_left₀ (eta_pow_complex_ne_zero n)]
  · intro h
    rw [h, inv_mul_cancel_left₀ (eta_pow_complex_ne_zero n)]

/-- S2.5 for every complex vector and every nonnegative exponent.
All test vectors and the witness on the right belong to the same embedded
Gaussian lattice. The test quotient is required to be a Gaussian integer. -/
theorem complex_pairing_criterion (g : Bits n → ℂ) (a : ℕ) :
    (∀ f ∈ complexLattice n, ∃ c : G,
      complexPairing f g = GaussianInt.toComplex η ^ a * GaussianInt.toComplex c) ↔
      ∃ v ∈ complexLattice n, ∀ x, g x = GaussianInt.toComplex η ^ a * v x := by
  constructor
  · intro h
    have hin (x : Bits n) : ∃ z : G, g x = GaussianInt.toComplex z := by
      obtain ⟨f, hf, hx⟩ := complex_pairing_coordinate g x
      obtain ⟨c, hc⟩ := h f hf
      exact ⟨η ^ a * c, by rw [map_mul, map_pow, ← hc, hx]⟩
    choose z hz using hin
    have hd (u : Bits n → G) (hu : u ∈ lattice n) : η ^ (n + a) ∣ innerG u z := by
      apply (complex_pairing_embed u z a).mp
      rw [← funext hz]
      exact h _ ⟨u, hu, fun _ => rfl⟩
    obtain ⟨v, hv, he⟩ := (pairing_criterion z a).mp hd
    refine ⟨fun x => GaussianInt.toComplex (v x), ⟨v, hv, fun _ => rfl⟩, ?_⟩
    intro x
    rw [hz, he, map_mul, map_pow]
  · rintro ⟨v, ⟨u, hu, hv⟩, hg⟩ f ⟨b, hb, hf⟩
    let z : Bits n → G := fun x => η ^ a * u x
    have he : g = fun x => GaussianInt.toComplex (z x) := by
      funext x
      rw [hg, hv, show z x = η ^ a * u x from rfl, map_mul, map_pow]
    rw [he, funext hf]
    exact (complex_pairing_embed b z a).mpr ((pairing_criterion z a).mpr ⟨u, hu, fun _ => rfl⟩ b hb)

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.complex_pairing_coordinate
#print axioms StabilizerFlatness.Binary.complex_pairing_criterion
