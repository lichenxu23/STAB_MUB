import StabilizerFlatness.Structure
import StabilizerFlatness.Parseval
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate Classical
set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  {ω : ℂ} {a : ZMod p}

/-- Two characters extended by zero have cross sum equal to the size
of the intersection when their restrictions agree, and zero otherwise. -/
private theorem character_overlap {V : Type*} [AddCommGroup V] [Fintype V]
    (hω : IsPrimitiveRoot ω p) (f g : V → ℂ) (L M : AddSubgroup V)
    (e : L →+ ZMod p) (d : M →+ ZMod p)
    (he : ∀ v : L, f v.val = phaseValue ω (e v)) (hf : ∀ v ∉ L, f v = 0)
    (hd : ∀ v : M, g v.val = phaseValue ω (d v)) (hg : ∀ v ∉ M, g v = 0) :
    ∃ χ : AddChar ↥(L ⊓ M) ℂ, (∑ v, conj (f v) * g v) =
      if χ = 0 then (Nat.card ↥(L ⊓ M) : ℂ) else 0 := by
  let S := L ⊓ M
  let c : S →+ ZMod p :=
    d.comp (AddSubgroup.inclusion inf_le_right) - e.comp (AddSubgroup.inclusion inf_le_left)
  let χ : AddChar S ℂ :=
    { toFun := fun u => phaseValue ω (c u)
      map_zero_eq_one' := by simp [phaseValue]
      map_add_eq_mul' := by
        intro x y
        rw [map_add, phaseValue_add (Fact.out : p.Prime).pos hω] }
  have hs : (∑ v, conj (f v) * g v) = ∑ u : S, χ u := by
    apply Finset.sum_congr_set (S : Set V) (fun v => conj (f v) * g v) (fun u => χ u)
    · intro v hv
      change v ∈ L ∧ v ∈ M at hv
      have h1 : f v = phaseValue ω (e ⟨v, hv.1⟩) := he ⟨v, hv.1⟩
      have h2 : g v = phaseValue ω (d ⟨v, hv.2⟩) := hd ⟨v, hv.2⟩
      change conj (f v) * g v = phaseValue ω (d ⟨v, hv.2⟩ - e ⟨v, hv.1⟩)
      rw [h1, h2, phaseValue_conj hω, sub_eq_add_neg,
        phaseValue_add (Fact.out : p.Prime).pos hω, mul_comm]
    · intro v hv
      by_cases h : v ∈ L
      · rw [hg v (fun k => hv ⟨h, k⟩), mul_zero]
      · rw [hf v h, map_zero, zero_mul]
  refine ⟨χ, ?_⟩
  rw [hs, AddChar.sum_eq_ite, Nat.card_eq_fintype_card]

/-- The overlap formula for two fixed maximal joint eigenlabel subgroups.
Its numerator is determined by a character of the intersection. -/
theorem overlap_character (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {φ ψ : Labels ι p → ℂ} (hf : ∑ x, Complex.normSq (φ x) = 1)
    (hg : ∑ x, Complex.normSq (ψ x) = 1) (L M : AddSubgroup (PhaseSpace ι p))
    (hcL : Nat.card L = Nat.card (Labels ι p)) (hcM : Nat.card M = Nat.card (Labels ι p))
    (heL : ∀ v ∈ L, ∃ c : ℂ, EigenAt ω a φ v c)
    (heM : ∀ v ∈ M, ∃ c : ℂ, EigenAt ω a ψ v c) :
    ∃ χ : AddChar ↥(L ⊓ M) ℂ, (Fintype.card (Labels ι p) : ℂ) * bornWeight φ ψ =
      if χ = 0 then (Nat.card ↥(L ⊓ M) : ℂ) else 0 := by
  obtain ⟨e, he, hL⟩ := spectrum_on_block hω ha hf L hcL heL
  obtain ⟨d, hd, hM⟩ := spectrum_on_block hω ha hg M hcM heM
  rw [← centered_cross hω ha φ ψ]
  exact character_overlap hω (expectation ω a φ) (expectation ω a ψ) L M e d he hL hd hM

/-- A pair of normalized joint eigenvectors has the mutually unbiased
overlap exactly when its two maximal subgroups intersect trivially. -/
theorem overlap_iff_trivial_intersection (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {φ ψ : Labels ι p → ℂ} (hf : ∑ x, Complex.normSq (φ x) = 1)
    (hg : ∑ x, Complex.normSq (ψ x) = 1) (L M : AddSubgroup (PhaseSpace ι p))
    (hcL : Nat.card L = Nat.card (Labels ι p)) (hcM : Nat.card M = Nat.card (Labels ι p))
    (heL : ∀ v ∈ L, ∃ c : ℂ, EigenAt ω a φ v c)
    (heM : ∀ v ∈ M, ∃ c : ℂ, EigenAt ω a ψ v c) :
    bornWeight φ ψ = (Fintype.card (Labels ι p) : ℂ)⁻¹ ↔
      ∀ v, v ∈ L → v ∈ M → v = 0 := by
  have hn : (Fintype.card (Labels ι p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨χ, hχ⟩ := overlap_character hω ha hf hg L M hcL hcM heL heM
  constructor
  · intro h v hvL hvM
    rw [h, mul_inv_cancel₀ hn] at hχ
    have hcard : Nat.card ↥(L ⊓ M) = 1 := by
      split at hχ
      · exact Nat.cast_injective (R := ℂ) (hχ.symm.trans Nat.cast_one.symm)
      · exact (one_ne_zero hχ).elim
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact congrArg Subtype.val (hsub.elim (⟨v, hvL, hvM⟩ : ↥(L ⊓ M)) 0)
  · intro h
    have hu (u : ↥(L ⊓ M)) : u = 0 := Subtype.ext (h u.val u.property.1 u.property.2)
    have hc : Nat.card ↥(L ⊓ M) = 1 := Nat.card_eq_one_iff_exists.mpr ⟨0, hu⟩
    have ht : χ = 0 := by
      ext u
      rw [hu u]
      simp
    apply mul_left_cancel₀ hn
    rw [hχ, if_pos ht, hc, Nat.cast_one, mul_inv_cancel₀ hn]

/-- Every positive stabilizer overlap is a prime power divided by the
dimension, with exponent equal to the dimension of the intersection. -/
theorem stabilizer_overlap_value (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {φ ψ : Labels ι p → ℂ} (hf : ∑ x, Complex.normSq (φ x) = 1)
    (hg : ∑ x, Complex.normSq (ψ x) = 1)
    (sf : IsStabilizer ω a φ) (sg : IsStabilizer ω a ψ) :
    bornWeight φ ψ = 0 ∨ ∃ r : ℕ,
      bornWeight φ ψ = (p : ℂ) ^ r / (Fintype.card (Labels ι p) : ℂ) := by
  obtain ⟨L, hcL, _, heL⟩ := sf
  obtain ⟨M, hcM, _, heM⟩ := sg
  obtain ⟨χ, hχ⟩ := overlap_character hω ha hf hg L M hcL hcM heL heM
  have hn : (Fintype.card (Labels ι p) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split at hχ
  · let S := AddSubgroup.toZModSubmodule p (L ⊓ M)
    have hs : Nat.card ↥(L ⊓ M) = p ^ Module.finrank (ZMod p) S := by
      change Nat.card S = _
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := S), Nat.card_eq_fintype_card,
        ZMod.card]
    refine Or.inr ⟨Module.finrank (ZMod p) S, ?_⟩
    rw [eq_div_iff hn, mul_comm, hχ, hs, Nat.cast_pow]
  · exact Or.inl ((mul_eq_zero.mp hχ).resolve_left hn)

/-- The Born probability for any two normalized stabilizer vectors is
rational. The subgroups need not come from the same spread. -/
theorem stabilizer_overlap (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {φ ψ : Labels ι p → ℂ} (hf : ∑ x, Complex.normSq (φ x) = 1)
    (hg : ∑ x, Complex.normSq (ψ x) = 1)
    (sf : IsStabilizer ω a φ) (sg : IsStabilizer ω a ψ) :
    ∃ q : ℚ, algebraMap ℚ ℂ q = bornWeight φ ψ := by
  rcases stabilizer_overlap_value hω ha hf hg sf sg with hz | ⟨r, hr⟩
  · exact ⟨0, (map_zero _).trans hz.symm⟩
  · refine ⟨(p : ℚ) ^ r / (Fintype.card (Labels ι p) : ℚ), ?_⟩
    rw [hr, map_div₀, map_pow, map_natCast, map_natCast]

end StabilizerFlatness

#print axioms StabilizerFlatness.overlap_character
#print axioms StabilizerFlatness.overlap_iff_trivial_intersection
#print axioms StabilizerFlatness.stabilizer_overlap_value
#print axioms StabilizerFlatness.stabilizer_overlap
