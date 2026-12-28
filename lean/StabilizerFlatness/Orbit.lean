import StabilizerFlatness.Bound

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {p : ℕ} {ω : ℂ}

/-- Uncentered Weyl displacement, evaluated at the output coordinate. -/
noncomputable def displace (ω : ℂ) (v : PhaseSpace ι p) (ψ : Labels ι p → ℂ)
    (x : Labels ι p) : ℂ :=
  phaseValue ω (coordinateDot v.2 (x - v.1)) * ψ (x - v.1)

theorem displace_zero (ω : ℂ) (ψ : Labels ι p → ℂ) : displace ω 0 ψ = ψ := by
  funext x
  simp [displace, coordinateDot, phaseValue]

variable [Fact p.Prime]

/-- Displacement leaves each eigenlabel fixed and shifts the eigenvalue
by the symplectic commutation phase. -/
theorem displace_eigen (hω : IsPrimitiveRoot ω p) {ψ : Labels ι p → ℂ}
    {u : PhaseSpace ι p} {c : ℂ} (he : EigenAt ω 0 ψ u c) (v : PhaseSpace ι p) :
    ∃ d, EigenAt ω 0 (displace ω v ψ) u d := by
  have h0 : scaled 0 u.1 = 0 := by funext i; simp [scaled]
  refine ⟨phaseValue ω (symp u v) * c, ?_⟩
  intro x
  have hc : coordinateDot u.2 x + coordinateDot v.2 (x - v.1) =
      symp u v + coordinateDot v.2 (x + u.1 - v.1) + coordinateDot u.2 (x - v.1) := by
    simp only [symp, coordinateDot, Pi.add_apply, Pi.sub_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hx := he (x - v.1)
  rw [h0, add_zero, show x - v.1 + u.1 = x + u.1 - v.1 by abel] at hx
  unfold displace
  rw [h0, add_zero, ← mul_assoc, ← phaseValue_add (Fact.out : p.Prime).pos hω, hc,
    phaseValue_add (Fact.out : p.Prime).pos hω, mul_assoc, hx,
    phaseValue_add (Fact.out : p.Prime).pos hω]
  ring

variable [DecidableEq ι]

/-- The overlap of displaced kets is the centered expectation of the
difference label, up to a global phase. -/
theorem displace_overlap (hω : IsPrimitiveRoot ω p) {a : ZMod p} (ha : a + a = 1)
    (ψ : Labels ι p → ℂ) (v w : PhaseSpace ι p) :
    (∑ x, conj (displace ω v ψ x) * displace ω w ψ x) =
      phaseValue ω (-coordinateDot v.2 (w - v).1 -
        coordinateDot (w - v).2 (scaled a (w - v).1)) * expectation ω a ψ (w - v) := by
  rw [← Equiv.sum_comp (Equiv.addRight w.1)
    (fun x => conj (displace ω v ψ x) * displace ω w ψ x),
    expectation_as_sum ω ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  let k := -coordinateDot v.2 (w - v).1 - coordinateDot (w - v).2 (scaled a (w - v).1)
  have hc : -coordinateDot v.2 (x + (w - v).1) + coordinateDot w.2 x =
      k + coordinateDot (w - v).2 (x + scaled a (w - v).1) := by
    simp only [k, coordinateDot, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp := congrArg (phaseValue ω) hc
  rw [phaseValue_add (Fact.out : p.Prime).pos hω, phaseValue_add (Fact.out : p.Prime).pos hω] at hp
  change conj (displace ω v ψ (x + w.1)) * displace ω w ψ (x + w.1) = _
  unfold displace
  rw [add_sub_cancel_right, add_sub_assoc, map_mul, phaseValue_conj hω]
  calc
    _ = (phaseValue ω (-coordinateDot v.2 (x + (w - v).1)) * phaseValue ω (coordinateDot w.2 x)) *
          ψ x * conj (ψ (x + (w - v).1)) := by simp only [Prod.fst_sub]; ring
    _ = _ := by rw [hp]; unfold k; ring

theorem displace_ortho (hω : IsPrimitiveRoot ω p) {a : ZMod p} (ha : a + a = 1)
    (ψ : Labels ι p → ℂ) (v w : PhaseSpace ι p) (hz : expectation ω a ψ (w - v) = 0) :
    ∑ x, conj (displace ω v ψ x) * displace ω w ψ x = 0 := by
  rw [displace_overlap hω ha, hz, mul_zero]

theorem displace_norm (hω : IsPrimitiveRoot ω p) {ψ : Labels ι p → ℂ}
    (hn : ∑ x, Complex.normSq (ψ x) = 1) (v : PhaseSpace ι p) :
    ∑ x, conj (displace ω v ψ x) * displace ω v ψ x = 1 := by
  have hn' : ∑ x, Complex.normSq (displace ω v ψ x) = 1 := by
    simp only [displace, Complex.normSq_mul, phaseValue_normSq hω, one_mul]
    exact (Equiv.sum_comp (Equiv.subRight v.1) (fun x => Complex.normSq (ψ x))).trans hn
  simp only [mul_comm (conj _), Complex.mul_conj]
  change (∑ x, Complex.ofRealHom (Complex.normSq (displace ω v ψ x))) = 1
  rw [← map_sum, hn', map_one]

end StabilizerFlatness

#print axioms StabilizerFlatness.displace_zero
#print axioms StabilizerFlatness.displace_eigen
#print axioms StabilizerFlatness.displace_ortho
#print axioms StabilizerFlatness.displace_norm
