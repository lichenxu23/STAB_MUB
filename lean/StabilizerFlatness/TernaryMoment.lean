import StabilizerFlatness.TernaryMomentExtraction
import StabilizerFlatness.TernaryDigits
import StabilizerFlatness.TernaryFrameFourier

namespace StabilizerFlatness.Ternary

set_option autoImplicit false
noncomputable section

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
  {T : K →ₗ[ZMod 3] ZMod 3} {u : K → E} {N j : ℕ}

local notation "ι" => algebraMap (ZMod 3) K

/-- The trace pairing identifies K with its dual over the prime field.
Only nontriviality of the linear functional T is required. -/
theorem trace_represents (ht : T ≠ 0) (L : K →ₗ[ZMod 3] ZMod 3) :
    ∃ b : K, ∀ x, T (b*x) = L x := by
  let P : K →ₗ[ZMod 3] Module.Dual (ZMod 3) K :=
    (T.compRight (ZMod 3)).comp (LinearMap.mul (ZMod 3) K)
  have hinj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    apply trace_nondegenerate T ht
    intro x
    exact DFunLike.congr_fun hb x
  have hsurj : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨b, hb⟩ := hsurj L
  exact ⟨b, fun x => DFunLike.congr_fun hb x⟩

/-- Test a K-valued factor by testing each of its coordinates over F₃. -/
theorem trace_factor (ht : T ≠ 0) (f g : K → K)
    (h : ∀ b : K, (∑ x, f x * ι (T (b * g x))) = 0) :
    (∑ x, f x * g x) = 0 := by
  let B := Module.finBasis (ZMod 3) K
  choose b hb using fun i => trace_represents ht (B.coord i)
  have he (x : K) : g x = ∑ i, ι (T (b i * g x)) * B i := by
    simp only [hb, Module.Basis.coord_apply, ← Algebra.smul_def, B.sum_repr]
  conv_lhs => enter [2, x]; rw [he x]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h, zero_mul, Finset.sum_const_zero]

variable [CharP K 3]

/-- Frobenius fixes reduced coefficients and triples the exponent. -/
private theorem moment_cube
    (h : (∑ x, ι (red (u x)) * x^j) = 0) :
    (∑ x, ι (red (u x)) * x^(j*3)) = 0 := by
  have he := congrArg (frobenius K 3) h
  rw [map_sum, map_zero] at he
  simp only [frobenius_def, mul_pow, ← map_pow ι, ZMod.pow_card] at he
  simpa only [pow_mul] using he

/-- Read the least significant ternary digit first. The higher digits
contribute a cube. A nonzero low digit requires one insertion, linear for
one and quadratic for two. In the endpoint case a linear insertion uses
the stronger difference estimate. -/
theorem digit_moment (ht : T ≠ 0) (hu : Uniform T u N)
    (hj : nu j < N ∨ (nu j = N ∧ hasOne j ∧ DiffBound T u N)) :
    (∑ x, ι (red (u x)) * x ^ j) = 0 := by
  induction j using Nat.strong_induction_on generalizing N u with
  | h j ih =>
    by_cases hz : j = 0
    · subst j
      simp only [nu_zero, not_hasOne_zero, false_and, and_false, or_false] at hj
      cases N with
      | zero => omega
      | succ N =>
        simpa only [pow_zero, mul_one, map_sum, map_zero] using congrArg ι (uniform_empty hu)
    have hlt : j / 3 < j := by omega
    rw [nu_step, hasOne_step] at hj
    by_cases h0 : j%3 = 0
    · simp only [h0, if_true, add_zero, zero_ne_one, false_or] at hj
      have h := moment_cube (ih _ hlt hu hj)
      rwa [show j / 3 * 3 = j by omega] at h
    rw [if_neg h0] at hj
    cases N with
    | zero => omega
    | succ N =>
      have he : (∑ x, (ι (red (u x)) * x ^ (j/3*3)) * x ^ (j%3)) = 0 := by
        apply trace_factor ht
        intro b
        by_cases h1 : j%3 = 1
        · have he' : (∑ x, ι (red (insertPhase T u 0 b x)) * x ^ (j/3)) = 0 := by
            rcases hj with h | ⟨h, _, hd⟩
            · exact ih _ hlt (uniform_insert hu 0 b) (Or.inl (by omega))
            · exact ih _ hlt (uniform_linear_insert hd b) (Or.inl (by omega))
          simpa only [h1, pow_one, red_insert, map_mul, C, zero_mul, zero_add, mul_right_comm
            (ι (red (u _))) _ (_ ^ (j/3*3))] using moment_cube he'
        · have h2 : j%3 = 2 := by omega
          have he' : (∑ x, ι (red (insertPhase T u b 0 x)) * x ^ (j/3)) = 0 := by
            apply ih _ hlt (uniform_insert hu b 0)
            rcases hj with h | ⟨h, ho, hd⟩
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, ho.resolve_left h1, diff_insert hd b 0⟩
          simpa only [h2, red_insert, map_mul, C, zero_mul, add_zero, mul_right_comm
            (ι (red (u _))) _ (_ ^ (j/3*3))] using moment_cube he'
      simpa only [mul_assoc, ← pow_add, show j/3*3+j%3 = j by omega] using he

theorem uniform_moment (ht : T ≠ 0) (hu : Uniform T u N) (hj : nu j < N) :
    (∑ x, ι (red (u x)) * x ^ j) = 0 :=
  digit_moment ht hu (Or.inl hj)

theorem enhanced_moment (ht : T ≠ 0) (hu : Uniform T u N) (hd : DiffBound T u N)
    (hj : nu j = N) (ho : hasOne j) :
    (∑ x, ι (red (u x)) * x ^ j) = 0 :=
  digit_moment ht hu (Or.inr ⟨hj, ho, hd⟩)

end
end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.uniform_moment
#print axioms StabilizerFlatness.Ternary.enhanced_moment
