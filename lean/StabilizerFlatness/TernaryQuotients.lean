import StabilizerFlatness.TernarySums

/-! The bounds on Fourier sums descend to the quotient (1−ω^f)/(1−ω)
and its square, whose residues are f and f². -/

namespace StabilizerFlatness.Ternary
set_option autoImplicit false
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
variable {T : K →ₗ[ZMod 3] ZMod 3} {n : ℕ}

theorem Uniform.conjugate {u : K → E} (hu : Uniform T u n) :
    Uniform T (fun x => star (u x)) n := by
  intro a b
  have he : W T (fun x => star (u x)) a b = star (W T u (-a) (-b)) := by
    rw [W, W, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc : C T (-a) (-b) x = -C T a b x := by
      rw [C, C, neg_mul, neg_mul, ← neg_add, map_neg]
    rw [star_mul, eps_star, hc, neg_neg, mul_comm]
  rw [he, pi_pow_dvd_iff, star_star, mul_comm]
  exact (pi_pow_dvd_iff _ _).mp (hu (-a) (-b))

private theorem drop_pow {r : ℕ} {z : E} (h : π₃^n ∣ π₃^r * z) :
    π₃^(n-r) ∣ z := by
  by_cases hr : r ≤ n
  · apply (mul_dvd_mul_iff_left (pow_ne_zero r pi_ne_zero)).mp
    rw [← pow_add, Nat.add_sub_of_le hr]
    exact h
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hr), pow_zero]
    exact one_dvd _

private theorem eps_sq_star (t : ZMod 3) : eps t ^ 2 = star (eps t) := by
  rw [sq, ← eps_add, eps_star, show t + t = -t by revert t; decide]

/-- Bounds after division by one and two powers of the ramified prime.
For n=1 the bound on the square reduces to divisibility by one. -/
theorem phase_bounds (hn : 1 ≤ n) (f : K → ZMod 3)
    (h0 : Uniform T 1 n) (hd0 : DiffBound T 1 n)
    (hu : Uniform T (fun x => eps (f x)) n) (hd : DiffBound T (fun x => eps (f x)) n) :
    ∃ v : K → E, (∀ x, red (v x) = f x) ∧ Uniform T v (n-1) ∧
      DiffBound T v (n-1) ∧ Uniform T (fun x => (v x)^2) (n-2) := by
  choose v hv hr using fun x => phase_quotient (f x)
  have hdiv (a b : K) :
      π₃ * W T v a b = W T 1 a b - W T (fun x => eps (f x)) a b := by
    rw [W, W, W, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, ← hv, Pi.one_apply, sub_mul]
  refine ⟨v, hr, ?_, ?_, ?_⟩
  · intro a b
    apply drop_pow
    rw [pow_one, hdiv]
    exact dvd_sub (h0 a b) (hu a b)
  · intro a b t
    rw [show n - 1 + 1 = n + 1 - 1 by omega]
    apply drop_pow
    rw [pow_one, mul_sub, hdiv, hdiv, sub_sub_sub_comm]
    exact dvd_sub (hd0 a b t) (hd a b t)
  · intro a b
    apply drop_pow
    have he : π₃ ^ 2 * W T (fun x => (v x)^2) a b =
        W T 1 a b - 2 * W T (fun x => eps (f x)) a b +
        W T (fun x => star (eps (f x))) a b := by
      unfold W
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only
      rw [← mul_assoc, ← mul_pow, ← hv, ← eps_sq_star, Pi.one_apply]
      ring
    rw [he]
    exact dvd_add (dvd_sub (h0 a b) (dvd_mul_of_dvd_right (hu a b) 2)) (hu.conjugate a b)

end StabilizerFlatness.Ternary
