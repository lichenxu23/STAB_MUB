import StabilizerFlatness.EigenAlgebra

namespace StabilizerFlatness

open scoped BigOperators

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {ω : ℂ} {a : ZMod p} {ψ : Labels ι p → ℂ}

/-- Every eigenvalue of a centered Weyl operator on a normalized ket is a
power of the chosen primitive root. The label has additive order dividing p. -/
theorem eigen_phase (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (hn : ∑ x, Complex.normSq (ψ x) = 1) {v : PhaseSpace ι p} {c : ℂ}
    (hv : EigenAt ω a ψ v c) : ∃ t : ZMod p, phaseValue ω t = c := by
  have hpow (m : ℕ) : EigenAt ω a ψ (m • v) (c ^ m) := by
    induction m with
    | zero =>
      rw [zero_smul, pow_zero]
      exact eigen_zero ω a ψ
    | succ m ih =>
      rw [succ_nsmul, pow_succ]
      exact eigen_add hω ha hn ih hv
  have hp := hpow p
  rw [ZModModule.char_nsmul_eq_zero p v] at hp
  have hc : c ^ p = 1 := eigen_unique hn hp (eigen_zero ω a ψ)
  obtain ⟨k, hk, hk'⟩ := hω.eq_pow_of_pow_eq_one hc
  exact ⟨(k : ZMod p), by rw [phaseValue, ZMod.val_natCast_of_lt hk, hk']⟩

/-- Simultaneous eigenvectors on any additive block have additive phase
exponents. The block need not be part of a specified spread. -/
theorem eigen_exponent (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (hn : ∑ x, Complex.normSq (ψ x) = 1) (L : AddSubgroup (PhaseSpace ι p))
    (he : ∀ v ∈ L, ∃ c : ℂ, EigenAt ω a ψ v c) :
    ∃ e : L →+ ZMod p, ∀ v : L, EigenAt ω a ψ v.val (phaseValue ω (e v)) := by
  have hex (v : L) : ∃ t : ZMod p, EigenAt ω a ψ v.val (phaseValue ω t) := by
    obtain ⟨c, hc⟩ := he v.val v.property
    obtain ⟨t, ht⟩ := eigen_phase hω ha hn hc
    exact ⟨t, ht.symm ▸ hc⟩
  let e (v : L) := (hex v).choose
  have he' (v : L) : EigenAt ω a ψ v.val (phaseValue ω (e v)) := (hex v).choose_spec
  refine ⟨{ toFun := e, map_zero' := ?_, map_add' := ?_ }, he'⟩
  · apply phaseValue_injective hω
    rw [phaseValue_zero]
    exact eigen_unique hn (he' 0) (eigen_zero ω a ψ)
  · intro v w
    apply phaseValue_injective hω
    rw [phaseValue_add (Fact.out : p.Prime).pos hω]
    exact eigen_unique hn (he' (v + w)) (eigen_add hω ha hn (he' v) (he' w))

end StabilizerFlatness

#print axioms StabilizerFlatness.eigen_exponent
