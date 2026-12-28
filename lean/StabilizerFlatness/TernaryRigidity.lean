import StabilizerFlatness.TernarySigns

namespace StabilizerFlatness.Ternary
set_option autoImplicit false
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K) {φ : K → ℂ}

include ht hn e in
/-- All hypotheses on a full chart are statements about its measured probabilities. -/
theorem full_quadratic (h : Good T φ) (hf : Full φ) :
    ∃ f : K → ZMod 3, Quadratic f ∧ ∀ x, φ x = φ 0 * phaseValue (primeRoot 3) (f x) := by
  letI : CharP K 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) K).injective 3
  have hq := card_of_equiv e
  obtain ⟨f, he⟩ := full_phase T ht hn hq h hf
  have hu : Uniform T (fun x => eps (f x)) n := (measured_dvd T ht hq h hf he).1
  have hd := measured_difference T ht hn hq h hf (z := fun x => eps (f x)) he
  obtain ⟨h₀,d₀⟩ := constant_bounds T ht hn hq
  obtain ⟨v,hv,h₁,d₁,h₂⟩ := phase_bounds hn f h₀ d₀ hu hd
  refine ⟨f, phase_quadratic hn hq f ?_ ?_, he⟩
  · rintro j (hj|⟨hj,ho⟩)
    · simpa only [hv] using uniform_moment ht h₁ hj
    · simpa only [hv] using enhanced_moment ht h₁ d₁ hj ho
  · intro j hj
    simpa only [map_pow, hv] using uniform_moment ht h₂ hj

include ht hn in
theorem full_stabilizer (h : Good T φ) (hf : Full φ) :
    IsStabilizerState (fun x => φ (e x)) := by
  obtain ⟨f,hf',he⟩ := full_quadratic T ht hn e h hf
  exact quadratic_stabilizer e h.norm f hf' (φ 0) he

include ht hn in
theorem good_stabilizer (h : Good T φ) : IsStabilizerState (fun x => φ (e x)) := by
  rcases full_chart T ht (card_of_equiv e) h with hf|⟨a,hf⟩
  · exact full_stabilizer T ht hn e h hf
  · exact decode_back T ht e a φ (full_stabilizer T ht hn e (decode_good T ht h a) hf)

noncomputable def fieldBases : StabilizerBases 3 n (Option K) (primeRoot 3) :=
  standardBases (Algebra.trace (ZMod 3) K) (trace_ne_zero K) e

theorem field_complete : (fieldBases e).IsCompleteMUB :=
  standard_complete _ (trace_ne_zero K) e

include hn in
/-- Section S3 for the standard finite-field family in any linear coordinates.
No choice of full-support chart or relative phases is supplied as input. -/
theorem ternary_rigidity (ψ : Labels (Fin n) 3 → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔
      ∀ j, IsFlat (fun i => bornProbability ((fieldBases e).basis j i) ψ) ∧
        Binary.supportCount (fun i => bornProbability ((fieldBases e).basis j i) ψ) ∣ 3^n := by
  refine ⟨Prime.stabilizer_pass _ hψ, fun h => ?_⟩
  let φ : K → ℂ := fun x => ψ (e.symm x)
  have he : (fun x => φ (e x)) = ψ := by ext x; simp [φ]
  have hg := good_iff _ (trace_ne_zero K) e φ
  rw [he] at hg
  have hnφ : ∑ x, Complex.normSq (φ (e x)) = 1 := by simpa [φ] using hψ
  have hs := good_stabilizer _ (trace_ne_zero K) hn e (hg.mpr ⟨hnφ,h⟩)
  rwa [he] at hs

/-- A canonical finite-field model exists for every positive number of qutrits. -/
theorem standard_ternary_rigidity (ψ : Labels (Fin n) 3 → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔ Tests (fieldBases (standardEquiv n hn)) ψ :=
  ternary_rigidity hn _ ψ hψ

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.ternary_rigidity
#print axioms StabilizerFlatness.Ternary.standard_ternary_rigidity
