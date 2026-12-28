import StabilizerFlatness.ReshuffleNorm

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate
set_option autoImplicit false

abbrev PhaseSpace (ι : Type*) (p : ℕ) := Labels ι p × Labels ι p

variable {ι : Type*} [Fintype ι] {p : ℕ}

def symp (v w : PhaseSpace ι p) : ZMod p :=
  coordinateDot v.2 w.1 - coordinateDot w.2 v.1

/-- Eigenvector equation at the output coordinate x + v.1. -/
def EigenAt (ω : ℂ) (a : ZMod p) (ψ : Labels ι p → ℂ)
    (v : PhaseSpace ι p) (c : ℂ) : Prop :=
  ∀ x, phaseValue ω (coordinateDot v.2 (x + scaled a v.1)) * ψ x = c * ψ (x + v.1)

/-- For a normalized input, a joint eigenvector of a Lagrangian subgroup.
Over the prime field every additive subgroup is a linear subspace. -/
def IsStabilizer (ω : ℂ) (a : ZMod p) (ψ : Labels ι p → ℂ) : Prop :=
  ∃ L : AddSubgroup (PhaseSpace ι p),
    Nat.card L = Nat.card (Labels ι p) ∧
    (∀ v ∈ L, ∀ w ∈ L, symp v w = 0) ∧
    ∀ v ∈ L, ∃ c : ℂ, EigenAt ω a ψ v c

variable [DecidableEq ι] [Fact p.Prime]

noncomputable def expectation (ω : ℂ) (a : ZMod p) (ψ : Labels ι p → ℂ)
    (v : PhaseSpace ι p) : ℂ :=
  centeredSpectrum ω a (pureKernel ψ) v.1 v.2

variable {ω : ℂ}

omit [Fact p.Prime] in
theorem phaseValue_zero (ω : ℂ) : phaseValue ω (0 : ZMod p) = 1 := by
  simp [phaseValue]

theorem phaseValue_ne_zero (hω : IsPrimitiveRoot ω p) (t : ZMod p) : phaseValue ω t ≠ 0 :=
  pow_ne_zero _ (hω.ne_zero (Fact.out : p.Prime).pos.ne')

theorem phaseValue_injective (hω : IsPrimitiveRoot ω p) :
    Function.Injective (phaseValue (p := p) ω) := by
  intro s t he
  have hd : phaseValue ω (s - t) = 1 := by
    apply mul_right_cancel₀ (phaseValue_ne_zero hω t)
    rw [← phaseValue_add (Fact.out : p.Prime).pos hω, sub_add_cancel, he, one_mul]
  have hdiv := hω.dvd_of_pow_eq_one _ hd
  exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _)))

theorem phaseValue_normSq (hω : IsPrimitiveRoot ω p) (t : ZMod p) :
    Complex.normSq (phaseValue ω t) = 1 := by
  apply (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one (Fact.out : p.Prime).ne_zero).mp
  rw [← map_pow, phaseValue, pow_right_comm, hω.pow_eq_one, one_pow, map_one, one_pow]

theorem phaseValue_conj (hω : IsPrimitiveRoot ω p) (t : ZMod p) :
    conj (phaseValue ω t) = phaseValue ω (-t) := by
  apply mul_left_cancel₀ (phaseValue_ne_zero hω t)
  rw [Complex.mul_conj, phaseValue_normSq hω, Complex.ofReal_one,
    ← phaseValue_add (Fact.out : p.Prime).pos hω, add_neg_cancel, phaseValue_zero]

end StabilizerFlatness
