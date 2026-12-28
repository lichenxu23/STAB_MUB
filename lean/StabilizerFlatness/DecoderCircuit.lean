import StabilizerFlatness.GatePhase
import StabilizerFlatness.TranslationComplex

namespace StabilizerFlatness.Binary.GateLattice

open scoped ComplexConjugate

set_option autoImplicit false

variable {n : ℕ}

/-- Leaving a bit untransformed contributes an identity kernel. -/
private def partialWalsh (s : Finset (Fin n)) (y x : Bits n) : G :=
  ∏ j, if j ∈ s then signBit (y j * x j) else if y j = x j then 1 else 0

private theorem partial_empty (y x : Bits n) :
    partialWalsh ∅ y x = if y = x then 1 else 0 := by
  simp only [partialWalsh, Finset.notMem_empty, if_false]
  by_cases h : y = x
  · subst x
    simp
  rw [if_neg h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- The two input entries mixed by the gate differ at just one position.
Every other bit contributes the same product in the two terms. -/
private theorem partial_step {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s)
    (y x : Bits n) :
    partialWalsh (insert j s) y x = partialWalsh s (Function.update y j 0) x +
      signBit (y j) * partialWalsh s (Function.update y j 1) x := by
  let f (s : Finset (Fin n)) (y : Bits n) (k : Fin n) : G :=
    if k ∈ s then signBit (y k * x k) else if y k = x k then 1 else 0
  let r := ∏ k ∈ Finset.univ.erase j, f s y k
  have h₁ : partialWalsh (insert j s) y x = signBit (y j * x j) * r := by
    rw [show partialWalsh (insert j s) y x = ∏ k, f (insert j s) y k by rfl,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply congrArg₂ (· * ·)
    · simp [f]
    · exact Finset.prod_congr rfl fun k hk => by simp [f, (Finset.mem_erase.mp hk).1]
  have h₂ (b : ZMod 2) : partialWalsh s (Function.update y j b) x =
      (if b = x j then 1 else 0) * r := by
    rw [show partialWalsh s (Function.update y j b) x =
      ∏ k, f s (Function.update y j b) k by rfl,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply congrArg₂ (· * ·)
    · simp [f, hj]
    · exact Finset.prod_congr rfl fun k hk => by
        simp [f, Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [h₁, h₂, h₂, ← mul_assoc, ← add_mul]
  exact congrArg (· * r) ((show ∀ b c : ZMod 2, signBit (b * c) =
    (if 0 = c then 1 else 0) + signBit b * (if 1 = c then 1 else 0) by decide) _ _)

private theorem nonzero_eta : GaussianInt.toComplex η ≠ 0 :=
  fun h => eta_ne_zero (GaussianInt.toComplex_injective (h.trans (map_zero _).symm))

private theorem partial_transform (l : List (Fin n)) (hl : l.Nodup)
    (ψ : Bits n → ℂ) (y : Bits n) :
    GaussianInt.toComplex η ^ l.length * run (l.reverse.map Gate.H') ψ y =
      ∑ x, GaussianInt.toComplex (partialWalsh l.toFinset y x) * ψ x := by
  induction l generalizing y with
  | nil =>
    simp [run, partial_empty, apply_ite GaussianInt.toComplex]
  | cons j l ih =>
    obtain ⟨hj,hnd⟩ := List.nodup_cons.mp hl
    have hnot : j ∉ l.toFinset := by simpa using hj
    rw [List.reverse_cons, List.map_append, run_append, List.map_singleton,
      run, run, act, List.length_cons, pow_succ, mul_assoc, mul_div_cancel₀ _ nonzero_eta,
      mul_add, mul_left_comm _ (GaussianInt.toComplex (signBit _)), ih hnd, ih hnd,
      List.toFinset_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [partial_step hnot, map_add, map_mul, add_mul, mul_assoc]

/-- One H′ gate on each bit. -/
def walshWord (n : ℕ) : List (Gate n) := (List.finRange n).reverse.map Gate.H'

theorem run_walshWord (ψ : Bits n → ℂ) (y : Bits n) :
    GaussianInt.toComplex η ^ n * run (walshWord n) ψ y =
      ∑ x, GaussianInt.toComplex (walsh y x) * ψ x := by
  simpa [walshWord, partialWalsh, walsh] using
    partial_transform (List.finRange n) (List.nodup_finRange n) ψ y

/-- The global phase from using η⁻¹ at each Hadamard step. -/
noncomputable def decoderPhase (n : ℕ) : ℂ :=
  (Real.sqrt ((2 : ℝ)^n) : ℂ) / GaussianInt.toComplex η ^ n

theorem decoderPhase_unit (n : ℕ) : conj (decoderPhase n) * decoderPhase n = 1 := by
  rw [decoderPhase, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), Complex.ofReal_pow, Complex.ofReal_ofNat, map_pow,
    ← mul_pow, ← GaussianInt.toComplex_star, ← map_mul, star_eta_mul, map_ofNat]
  exact div_self (pow_ne_zero _ two_ne_zero)

/-- Remove the input chirp, apply H′ on every coordinate and correct
the output with a second graph phase. -/
def decoderWord (M N : BinMat n) (t : Bits n) : List (Gate n) :=
  (graphPhaseWord M 0 ++ walshWord n) ++ graphPhaseWord N t

/-- Exact kernel of the gate word, with the common denominator cleared. -/
theorem run_decoderWord_scale (M N : BinMat n) (t : Bits n) (ψ : Bits n → ℂ)
    (y : Bits n) :
    GaussianInt.toComplex η ^ n * run (decoderWord M N t) ψ y =
      GaussianInt.toComplex (star (graph N t y)) *
        ∑ x, GaussianInt.toComplex (star (graph M y x)) * ψ x := by
  rw [decoderWord, run_append, run_graphPhaseWord, run_append,
    mul_left_comm, run_walshWord]
  apply congrArg
  apply Finset.sum_congr rfl
  intro x _
  rw [run_graphPhaseWord, graph, walsh_zero, mul_one, graph, star_mul, walsh_star,
    map_mul, mul_assoc]

/-- The entire complex matrix, on an arbitrary input, agrees with the
corrected decoder up to the same phase on every output row. -/
theorem run_decoderWord (M N : BinMat n) (t : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    run (decoderWord M N t) ψ y =
      decoderPhase n * ∑ x, correctedDecoder M N t y x * ψ x := by
  have hs : (Real.sqrt ((2 : ℝ)^n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  apply mul_left_cancel₀ (pow_ne_zero n nonzero_eta)
  rw [run_decoderWord_scale, ← mul_assoc, decoderPhase,
    mul_div_cancel₀ _ (pow_ne_zero n nonzero_eta), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [correctedDecoder, normalizedGraph, map_mul, map_div₀, Complex.conj_ofReal,
    GaussianInt.toComplex_star, GaussianInt.toComplex_star, ← mul_assoc (Real.sqrt ((2 : ℝ)^n) : ℂ),
    mul_left_comm (Real.sqrt ((2 : ℝ)^n) : ℂ), mul_div_cancel₀ _ hs]
  ring

/-- On a lattice vector the word implements precisely the integral
graph decoder and the output correction, with no phase left over. -/
theorem run_decoderWord_integral (M N : BinMat n) (t : Bits n) {z : Bits n → G}
    (hz : z ∈ lattice n) (y : Bits n) :
    run (decoderWord M N t) (fun x => GaussianInt.toComplex (z x)) y =
      GaussianInt.toComplex (star (graph N t y) * decG M z y) := by
  apply mul_left_cancel₀ (pow_ne_zero n nonzero_eta)
  rw [run_decoderWord_scale, map_mul, mul_left_comm (GaussianInt.toComplex η ^ n),
    ← map_pow, ← map_mul, decG_spec M hz, innerG, map_sum]
  simp only [map_mul]

/-- Computational input ket labelled by x. -/
noncomputable def inputKet (x j : Bits n) : ℂ := if j = x then 1 else 0

theorem run_decoderWord_input (M N : BinMat n) (t x y : Bits n) :
    run (decoderWord M N t) (inputKet x) y =
      decoderPhase n * correctedDecoder M N t y x := by
  simp [run_decoderWord, inputKet]

/-- The global phase cancels when a translation is conjugated by the word. -/
theorem decoderWord_conjugation (M N : BinMat n) (t a y j : Bits n) :
    (∑ x, run (decoderWord M N t) (inputKet (x + a)) y *
      conj (run (decoderWord M N t) (inputKet x) j)) =
      ∑ x, correctedDecoder M N t y (x + a) * conj (correctedDecoder M N t j x) := by
  apply Finset.sum_congr rfl
  intro x _
  rw [run_decoderWord_input, run_decoderWord_input, map_mul]
  calc
    _ = (conj (decoderPhase n) * decoderPhase n) *
        (correctedDecoder M N t y (x + a) * conj (correctedDecoder M N t j x)) := by ring
    _ = _ := by rw [decoderPhase_unit, one_mul]

end StabilizerFlatness.Binary.GateLattice

namespace StabilizerFlatness.Binary

open GateLattice
open scoped ComplexConjugate

set_option autoImplicit false

/-- S2.10. A single circuit of the specified gates decodes the full-support
graph basis and corrects its phase. In this circuit every translation
conjugates to a real signed permutation, expressed on computational kets. -/
theorem lemma_S2_10 {n : ℕ} (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (hw : residue (decG M z 0) = 1)
    (he : ∀ x, star (decG M z x) * decG M z x = star (decG M z 0) * decG M z 0) :
    ∃ (N : BinMat n) (t : Bits n) (us : List (Gate n)), (∀ j k, N j k = N k j) ∧
      us = decoderWord M N t ∧
      (∀ x, (4 : G) ∣ decG M z x - graph N t x * decG M z 0) ∧
      (∀ ψ y, run us ψ y = decoderPhase n * ∑ x, correctedDecoder M N t y x * ψ x) ∧
      ∀ a, ∃ (e : Bits n ≃ Bits n) (σ : Bits n → ℂ), (∀ y, σ y = 1 ∨ σ y = -1) ∧
        ∀ y j, (∑ x, run us (inputKet (x + a)) y * conj (run us (inputKet x) j)) =
          if e y = j then σ y else 0 := by
  obtain ⟨N,t,hN,hd,hs⟩ := exists_signed_decoder M hm hz ho hc hw he
  refine ⟨N,t,decoderWord M N t,hN,rfl,hd,run_decoderWord M N t,?_⟩
  intro a
  obtain ⟨e,σ,hσ,heq⟩ := hs a
  refine ⟨e,σ,hσ,?_⟩
  intro y j
  rw [decoderWord_conjugation, heq]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.GateLattice.run_walshWord
#print axioms StabilizerFlatness.Binary.GateLattice.decoderPhase_unit
#print axioms StabilizerFlatness.Binary.GateLattice.run_decoderWord
#print axioms StabilizerFlatness.Binary.GateLattice.run_decoderWord_integral
#print axioms StabilizerFlatness.Binary.lemma_S2_10
