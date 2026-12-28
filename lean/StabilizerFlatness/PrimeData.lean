import StabilizerFlatness.PrimePoly
import StabilizerFlatness.PrimeSupport
import StabilizerFlatness.PrimeReconstruction
import StabilizerFlatness.MixedCertified
import StabilizerFlatness.PropositionS212

namespace StabilizerFlatness.Mixed

open scoped ComplexConjugate
set_option autoImplicit false
variable {p n : ℕ} [Fact p.Prime] {B : Type} [Fintype B]

/-- Package the original complete stabilizer MUB as a single block of a
product measurement. The dual uses the diagonal reconstruction correction. -/
noncomputable def oneBlock (hn : 1 ≤ n) (F : StabilizerBases p n B (primeRoot p))
    (hF : F.IsCompleteMUB) : Data (Labels (Fin n) p) B where
  basis := F.basis
  orth := F.orthonormal
  dual j i x y := F.basis j i x * conj (F.basis j i y) -
    (if x = y then 1 else 0) / ((p:ℂ)^n + 1)
  recon := Prime.recon hn F hF
  herm := by
    intro j i x y
    rw [map_sub, map_mul, Complex.conj_conj, map_div₀, map_add, map_pow,
      map_natCast, map_one, mul_comm]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  N := Prime.conductor p
  pos := Nat.pos_of_ne_zero (Prime.conductor_ne_zero p)
  poly := Prime.projector_poly F

theorem oneBlock_basis (hn : 1 ≤ n) (F : StabilizerBases p n B (primeRoot p))
    (hF : F.IsCompleteMUB) : (oneBlock hn F hF).basis = F.basis := rfl

theorem oneBlock_sound (hn : 1 ≤ n) (F : StabilizerBases p n B (primeRoot p))
    (hF : F.IsCompleteMUB) (ψ : Labels (Fin n) p → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) (hs : IsStabilizerState ψ) :
    Flat (oneBlock hn F hF) ψ ∧ Divides (oneBlock hn F hF) ψ ∧
      ∃ j, count (oneBlock hn F hF) ψ j = Fintype.card (Labels (Fin n) p) := by
  refine ⟨fun j => (Prime.stabilizer_pass F hψ hs j).1, ?_, ?_⟩
  · intro j
    rw [Prime.card_labels]
    exact (Prime.stabilizer_pass F hψ hs j).2
  · rw [Prime.card_labels]
    exact Prime.stabilizer_full F hF hψ hs

/-- No support test is used in the nonternary rigidity direction. -/
theorem oneBlock_certified (hp : p ≠ 3) (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB) :
    Certified (oneBlock hn F hF) IsStabilizerState where
  sound := oneBlock_sound hn F hF
  rigid := by
    intro ψ hψ hf _
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl|ho
    · exact (Binary.proposition_S2_12 hn F hF ψ hψ).mpr hf
    · have h2 := (Fact.out : p.Prime).two_le
      exact (flatness_iff_stabilizer (by omega) hn F hF ψ hψ).mp hf

/-- A block's cyclotomic conductor and Hilbert dimension have the same
prime divisors. This includes the conductor four of a binary block. -/
theorem oneBlock_coprime (hn : 1 ≤ n) (F : StabilizerBases p n B (primeRoot p))
    (hF : F.IsCompleteMUB) (m : ℕ) :
    Nat.Coprime (oneBlock hn F hF).N m ↔ Nat.Coprime (Fintype.card (Labels (Fin n) p)) m := by
  rw [Prime.card_labels, Nat.coprime_pow_left_iff hn]
  change Nat.Coprime (Prime.conductor p) m ↔ Nat.Coprime p m
  unfold Prime.conductor
  split
  · subst p
    exact Nat.coprime_pow_left_iff (by decide : 0 < 2) 2 m
  · rfl

end StabilizerFlatness.Mixed
