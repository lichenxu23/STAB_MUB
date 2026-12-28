import StabilizerFlatness.GatePhase
import StabilizerFlatness.ComplexPairing

namespace StabilizerFlatness.Binary.GateLattice

open scoped ComplexConjugate
set_option autoImplicit false

variable {n : ℕ}

private theorem act_scalar (u : Gate n) (c : ℂ) (ψ : Bits n → ℂ) :
    act u (c • ψ) = c • act u ψ := by
  funext x
  cases u <;> simp only [act, Pi.smul_apply, smul_eq_mul] <;> ring

theorem run_scalar (us : List (Gate n)) (c : ℂ) (ψ : Bits n → ℂ) :
    run us (c • ψ) = c • run us ψ := by
  induction us generalizing ψ with
  | nil => rfl
  | cons g gs ih => rw [run, run, act_scalar, ih]

private theorem nonzero_phase : GaussianInt.toComplex η ≠ 0 := fun h =>
  eta_ne_zero (GaussianInt.toComplex_injective (h.trans (map_zero _).symm))

/-- Each computational point mass scaled by η^n satisfies all lattice
pairing tests. -/
private theorem scaled_delta (y : Bits n) :
    (GaussianInt.toComplex η ^ n) • (fun t => if y = t then (1 : ℂ) else 0) ∈
      complexLattice n := by
  let g := (GaussianInt.toComplex η ^ n) • (fun t => if y = t then (1 : ℂ) else 0)
  have h : ∀ f ∈ complexLattice n, ∃ c : G,
      complexPairing f g = GaussianInt.toComplex η ^ 0 * GaussianInt.toComplex c := by
    rintro f ⟨v, _, hv⟩
    refine ⟨star (v y), ?_⟩
    simp only [g, complexPairing, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq, hv, GaussianInt.toComplex_star, pow_zero, one_mul]
    rw [mul_comm (conj _), inv_mul_cancel_left₀ (pow_ne_zero n nonzero_phase)]
  obtain ⟨v, hv, he⟩ := (complex_pairing_criterion g 0).mp h
  have he' : g = v := funext fun x => by simpa using he x
  change g ∈ complexLattice n
  rwa [he']

/-- All words on n bits have the same denominator η^n, independent
of the length of the word. -/
theorem run_eta_integral (us : List (Gate n)) (x y : Bits n) :
    ∃ a : G, GaussianInt.toComplex η ^ n *
      run us (fun t => if y = t then 1 else 0) x = GaussianInt.toComplex a := by
  have h := Set.mem_image_of_mem (run us) (scaled_delta y)
  rw [gate_word_lattice, run_scalar] at h
  obtain ⟨v, _, hv⟩ := h
  exact ⟨v x, hv x⟩

/-- Clearing 2^n gives Gaussian integer matrix entries for every word
in the three generators. -/
theorem run_dyadic (us : List (Gate n)) (x y : Bits n) :
    ∃ a : G, (2 : ℂ)^n * run us (fun t => if y = t then 1 else 0) x =
      GaussianInt.toComplex a := by
  obtain ⟨b, hb⟩ := run_eta_integral us x y
  refine ⟨star η ^ n * b, ?_⟩
  rw [map_mul, map_pow, ← hb, ← mul_assoc, ← mul_pow, ← map_mul, star_eta_mul, map_ofNat]

/-- The chosen phase convention gives the scalar −i after two H′ gates. -/
theorem hadamard_twice (j : Fin n) (ψ : Bits n → ℂ) :
    act (.H' j) (act (.H' j) ψ) = GaussianInt.toComplex (-ii) • ψ := by
  have hi : GaussianInt.toComplex η ^ 2 * GaussianInt.toComplex (-ii) = 2 := by
    rw [← map_pow, ← map_mul, show η ^ 2 * -ii = 2 by decide, map_ofNat]
  funext x
  apply mul_left_cancel₀ (pow_ne_zero 2 nonzero_phase)
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc _ (GaussianInt.toComplex (-ii)), hi]
  rw [sq, mul_assoc, act, mul_div_cancel₀ _ nonzero_phase, mul_add,
    mul_left_comm _ (GaussianInt.toComplex (signBit _)), act, act,
    mul_div_cancel₀ _ nonzero_phase, mul_div_cancel₀ _ nonzero_phase]
  simp only [Function.update_self, Function.update_idem, show signBit 0 = 1 by decide,
    show signBit 1 = -1 by decide, map_one, map_neg]
  rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) (x j) with hj | hj
  · have hx : Function.update x j 0 = x := by rw [← hj, Function.update_eq_self]
    rw [hx, hj, show signBit 0 = 1 by decide, map_one]
    ring
  · have hx : Function.update x j 1 = x := by rw [← hj, Function.update_eq_self]
    rw [hx, hj, show signBit 1 = -1 by decide, map_neg, map_one]
    ring

/-- Exact inverses, including global phase, by powers of each generator. -/
def inverseGate : Gate n → List (Gate n)
  | .H' j => [.H' j, .H' j, .H' j, .H' j, .H' j, .H' j, .H' j]
  | .S j => [.S j, .S j, .S j]
  | .CNOT j k h => [.CNOT j k h]

private theorem inverseGate_spec (u : Gate n) (ψ : Bits n → ℂ) :
    run (inverseGate u) (act u ψ) = ψ ∧ act u (run (inverseGate u) ψ) = ψ := by
  cases u with
  | H' j =>
    have h : act (.H' j) (act (.H' j) (act (.H' j) (act (.H' j)
        (act (.H' j) (act (.H' j) (act (.H' j) (act (.H' j) ψ))))))) = ψ := by
      rw [hadamard_twice, hadamard_twice, hadamard_twice, hadamard_twice,
        smul_smul, smul_smul, smul_smul, ← map_mul, ← map_mul, ← map_mul,
        show -ii * -ii * -ii * -ii = 1 by decide, map_one, one_smul]
    exact ⟨h, h⟩
  | S j =>
    have h : act (.S j) (act (.S j) (act (.S j) (act (.S j) ψ))) = ψ := by
      funext x
      have he : ∀ a : ZMod 2, diagPhase a * diagPhase a * diagPhase a * diagPhase a = 1 :=
        by decide
      simp only [act, ← mul_assoc, ← map_mul, he, map_one, one_mul]
    exact ⟨h, h⟩
  | CNOT j k hjk =>
    have h : act (.CNOT j k hjk) (act (.CNOT j k hjk) ψ) = ψ :=
      funext fun x => congrArg ψ (flip_twice hjk x)
    exact ⟨h, h⟩

/-- A two-sided inverse of every gate list is itself a word in the same generators. -/
theorem run_inverse (us : List (Gate n)) :
    ∃ vs : List (Gate n), (∀ ψ, run vs (run us ψ) = ψ) ∧
      (∀ ψ, run us (run vs ψ) = ψ) := by
  induction us with
  | nil => exact ⟨[], fun _ => rfl, fun _ => rfl⟩
  | cons u us ih =>
    obtain ⟨vs, hv, hv'⟩ := ih
    refine ⟨vs ++ inverseGate u, ?_, ?_⟩
    · intro ψ
      rw [run_append, run, hv, (inverseGate_spec _ _).1]
    · intro ψ
      rw [run_append, run, (inverseGate_spec _ _).2, hv']

end StabilizerFlatness.Binary.GateLattice

#print axioms StabilizerFlatness.Binary.GateLattice.run_eta_integral
#print axioms StabilizerFlatness.Binary.GateLattice.run_dyadic
#print axioms StabilizerFlatness.Binary.GateLattice.run_inverse
