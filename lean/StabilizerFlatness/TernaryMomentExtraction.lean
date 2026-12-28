import StabilizerFlatness.TernarySums

namespace StabilizerFlatness.Ternary

set_option autoImplicit false
noncomputable section

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
  {T : K →ₗ[ZMod 3] ZMod 3} {u : K → E} {N : ℕ}

/-- Multiply the amplitude by the exact quotient (1−ω^C)/π.
Its reduction is multiplication by the chosen phase function C. -/
def insertPhase (T : K →ₗ[ZMod 3] ZMod 3) (u : K → E) (c d x : K) : E :=
  u x * (phase_quotient (C T c d x)).choose

omit [Fintype K] in
theorem red_insert (c d x : K) :
    red (insertPhase T u c d x) = red (u x) * C T c d x := by
  rw [insertPhase, map_mul, (phase_quotient _).choose_spec.2]

theorem W_insert (T : K →ₗ[ZMod 3] ZMod 3) (u : K → E) (c d a b : K) :
    π₃ * W T (insertPhase T u c d) a b = W T u a b - W T u (a+c) (b+d) := by
  rw [W, W, W, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have h : C T (a+c) (b+d) x = C T a b x + C T c d x := by
    rw [C, C, C, ← map_add]
    congr 1
    ring
  rw [h, eps_add, insertPhase, ← mul_assoc, mul_left_comm π₃, ← (phase_quotient _).choose_spec.1]
  ring

/-- Spending one power of π permits one arbitrary phase factor. -/
theorem uniform_insert (hu : Uniform T u (N+1)) (c d : K) :
    Uniform T (insertPhase T u c d) N := by
  intro a b
  rw [← mul_dvd_mul_iff_left pi_ne_zero, ← pow_succ', W_insert]
  exact dvd_sub (hu a b) (hu _ _)

/-- Taking an arbitrary phase factor commutes with differencing a linear slope. -/
theorem diff_insert (hd : DiffBound T u (N+1)) (c d : K) :
    DiffBound T (insertPhase T u c d) N := by
  intro a b t
  rw [← mul_dvd_mul_iff_left pi_ne_zero, ← pow_succ' π₃ (N+1), mul_sub,
    W_insert, W_insert, add_right_comm b t d, sub_sub_sub_comm]
  exact dvd_sub (hd a b t) (hd (a+c) (b+d) t)

/-- In a linear direction the stronger difference bound pays the extra
power of π, leaving the full original budget of factors. -/
theorem uniform_linear_insert (hd : DiffBound T u N) (t : K) :
    Uniform T (insertPhase T u 0 t) N := by
  intro a b
  rw [← mul_dvd_mul_iff_left pi_ne_zero, ← pow_succ', W_insert, add_zero, ← neg_sub]
  exact dvd_neg.mpr (hd a b t)

theorem uniform_empty (hu : Uniform T u (N+1)) : ∑ x, red (u x) = 0 := by
  rw [← map_sum, red_zero_iff]
  have h := dvd_trans (dvd_pow_self π₃ (Nat.succ_ne_zero N)) (hu 0 0)
  simpa [W, C] using h

/-- Moment extraction for arbitrary finite families of phase functions,
including the empty family. -/
theorem moment_extraction {I : Type*} (hu : Uniform T u N)
    (s : Finset I) (a b : I → K) (hs : s.card < N) :
    (∑ x, red (u x) * ∏ i ∈ s, C T (a i) (b i) x) = 0 := by
  classical
  induction s using Finset.induction_on generalizing u N with
  | empty =>
    cases N with
    | zero => omega
    | succ N => simpa using uniform_empty hu
  | @insert i s hi ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [Finset.card_insert_of_notMem hi] at hs
      simpa only [Finset.prod_insert hi, red_insert, mul_assoc] using
        ih (uniform_insert hu (a i) (b i)) (by omega)

/-- At the endpoint one factor must be linear, and the difference bound
is sufficient even without a separate uniformity premise. -/
theorem moment_extraction_linear {I : Type*} (hd : DiffBound T u N)
    (s : Finset I) (a b : I → K) (hs : s.card = N) {i : I} (hi : i ∈ s) (ha : a i = 0) :
    (∑ x, red (u x) * ∏ j ∈ s, C T (a j) (b j) x) = 0 := by
  classical
  have he := moment_extraction (uniform_linear_insert hd (b i)) (s.erase i) a b
    (by rw [← hs]; exact Finset.card_erase_lt_of_mem hi)
  simpa only [← Finset.mul_prod_erase s _ hi, ha, red_insert, mul_assoc] using he

end
end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.moment_extraction
#print axioms StabilizerFlatness.Ternary.moment_extraction_linear
