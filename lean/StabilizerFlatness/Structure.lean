import StabilizerFlatness.Parseval
import StabilizerFlatness.Bound
import StabilizerFlatness.Exponent

namespace StabilizerFlatness

open scoped BigOperators
set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  {ω : ℂ} {a : ZMod p}

/-- A full commuting subgroup of eigenlabels exhausts the Parseval sum. -/
theorem spectrum_on_block (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {ψ : Labels ι p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (L : AddSubgroup (PhaseSpace ι p)) (hc : Nat.card L = Nat.card (Labels ι p))
    (hL : ∀ v ∈ L, ∃ c : ℂ, EigenAt ω a ψ v c) :
    ∃ e : L →+ ZMod p,
      (∀ v : L, expectation ω a ψ v.val = phaseValue ω (e v)) ∧
      (∀ v ∉ L, expectation ω a ψ v = 0) := by
  classical
  obtain ⟨e, he⟩ := eigen_exponent hω ha hn L hL
  have hon (v : L) : expectation ω a ψ v.val = phaseValue ω (e v) :=
    expectation_of_eigen ha hn (he v)
  refine ⟨e, hon, ?_⟩
  let f (v : PhaseSpace ι p) := Complex.normSq (expectation ω a ψ v)
  have hall : (∑ v, f v) = (Fintype.card (Labels ι p) : ℝ) := by
    simp only [f, centered_parseval hω ha, hn, one_pow, mul_one]
  have hin : (∑ v : L, f v.val) = (Fintype.card (Labels ι p) : ℝ) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    simp [f, hon, phaseValue_normSq hω, hc]
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ L) f
  have hout : (∑ v : {v // v ∉ L}, f v.val) = 0 := by
    rw [hall, ← hin] at hsum
    exact add_left_cancel (hsum.trans (add_zero _).symm)
  intro v hv
  apply Complex.normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hout
    ⟨v, hv⟩ (Finset.mem_univ _)

/-- A stabilizer has a character on its joint eigenlabel subgroup. Its
squared moduli already exhaust Parseval on that subgroup. -/
theorem stabilizer_spectrum (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {ψ : Labels ι p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hs : IsStabilizer ω a ψ) :
    ∃ (L : AddSubgroup (PhaseSpace ι p)) (e : L →+ ZMod p),
      (∀ v : L, expectation ω a ψ v.val = phaseValue ω (e v)) ∧
      (∀ v ∉ L, expectation ω a ψ v = 0) := by
  classical
  obtain ⟨L, hc, _, hL⟩ := hs
  exact ⟨L, spectrum_on_block hω ha hn L hc hL⟩

/-- Joint eigenlabels form an additive subgroup. Negative labels are obtained
by adding a label to itself p-1 times. -/
def eigenLabels (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {ψ : Labels ι p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1) :
    AddSubgroup (PhaseSpace ι p) where
  carrier := {v | ∃ c, EigenAt ω a ψ v c}
  zero_mem' := ⟨1, eigen_zero ω a ψ⟩
  add_mem' := by
    rintro v w ⟨c, hv⟩ ⟨d, hw⟩
    exact ⟨c * d, eigen_add hω ha hn hv hw⟩
  neg_mem' := by
    rintro v ⟨c, hv⟩
    have hmul (k : ℕ) : EigenAt ω a ψ (k • v) (c ^ k) := by
      induction k with
      | zero => rw [zero_smul, pow_zero]; exact eigen_zero ω a ψ
      | succ k ih => rw [succ_nsmul, pow_succ]; exact eigen_add hω ha hn ih hv
    have heq : (p - 1) • v = -v := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← succ_nsmul, Nat.sub_add_cancel (Fact.out : p.Prime).pos,
        ZModModule.char_nsmul_eq_zero p v]
    exact ⟨c ^ (p - 1), heq ▸ hmul (p - 1)⟩

/-- Binary squared Weyl expectations force exactly the right number of
simultaneous eigenlabels. Pairwise commutation gives isotropy. -/
theorem stabilizer_of_binary (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    {ψ : Labels ι p → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hb : ∀ v, Complex.normSq (expectation ω a ψ v) = 0 ∨
                Complex.normSq (expectation ω a ψ v) = 1) :
    IsStabilizer ω a ψ := by
  classical
  let L := eigenLabels hω ha hn
  have he (v) (hv : v ∈ L) : ∃ c, EigenAt ω a ψ v c := hv
  refine ⟨L, ?_, ?_, he⟩
  · let f (v : PhaseSpace ι p) := Complex.normSq (expectation ω a ψ v)
    have hon (v : L) : f v.val = 1 := by
      obtain ⟨c, hc⟩ := he v.val v.property
      obtain ⟨t, ht⟩ := eigen_phase hω ha hn hc
      dsimp only [f]
      rw [expectation_of_eigen ha hn hc, ← ht, phaseValue_normSq hω]
    have hoff (v : {v // v ∉ L}) : f v.val = 0 := by
      exact (hb v.val).resolve_right (fun hu =>
        v.property ⟨_, eigen_of_unit hω ha hn v.val hu⟩)
    have hs : (∑ v : L, f v.val) + (∑ v : {v // v ∉ L}, f v.val) = ∑ v, f v :=
      Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ L) f
    have htotal : (∑ v, f v) = (Fintype.card (Labels ι p) : ℝ) := by
      simp only [f, centered_parseval hω ha, hn, one_pow, mul_one]
    rw [htotal] at hs
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply (Nat.cast_inj (R := ℝ)).mp
    simpa [hon, hoff] using hs
  · intro v hv w hw
    obtain ⟨_, hv'⟩ := he v hv
    obtain ⟨_, hw'⟩ := he w hw
    exact eigen_isotropic hω ha hn hv' hw'

end StabilizerFlatness

#print axioms StabilizerFlatness.stabilizer_spectrum
#print axioms StabilizerFlatness.stabilizer_of_binary
