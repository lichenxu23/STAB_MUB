import StabilizerFlatness.WeylBasic

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate
set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
  {ω : ℂ} {a : ZMod p}

/-- Inversion gives the cross identity along a single displacement. -/
private theorem fourier_cross (hω : IsPrimitiveRoot ω p)
    (f g : Labels ι p → ℂ) :
    (∑ z : Labels ι p, conj (∑ u, f u * phaseValue ω (coordinateDot z u)) *
      (∑ u, g u * phaseValue ω (coordinateDot z u))) =
    (Fintype.card (Labels ι p) : ℂ) * ∑ u, conj (f u) * g u := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hneg (z u : Labels ι p) : -coordinateDot z u = coordinateDot z (-u) := by
    simp [coordinateDot, Finset.sum_neg_distrib]
  let G (z : Labels ι p) := ∑ u, g u * phaseValue ω (coordinateDot z u)
  change (∑ z, conj (∑ u, f u * phaseValue ω (coordinateDot z u)) * G z) = _
  simp only [map_sum, map_mul, phaseValue_conj hω, hneg, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = conj (f u) * ∑ z, G z * phaseValue ω (coordinateDot z (-u)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      dsimp only [G]
      rw [coordinate_fourier_inversion hp hω g u]
      ring

/-- A midpoint and a displacement enumerate each pair of endpoints once. -/
private theorem sum_centered_pairs (ha : a + a = 1) (F : Labels ι p → Labels ι p → ℂ) :
    (∑ h : Labels ι p, ∑ u, F (u - scaled a h) (u + scaled a h)) = ∑ x, ∑ y, F x y := by
  calc
    _ = ∑ h : Labels ι p, ∑ x, F x (x + h) := by
      apply Finset.sum_congr rfl
      intro h _
      have hhalf : scaled a h + scaled a h = h := by
        funext i
        change a * h i + a * h i = h i
        rw [← add_mul, ha, one_mul]
      rw [← Equiv.sum_comp (Equiv.addRight (scaled a h))
        (fun u => F (u - scaled a h) (u + scaled a h))]
      change (∑ x, F (x + scaled a h - scaled a h) (x + scaled a h + scaled a h)) = _
      simp only [add_sub_cancel_right, add_assoc, hhalf]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Equiv.sum_comp (Equiv.addLeft x) (F x))

/-- Cross Parseval for centered Weyl expectations identifies the sum with the
dimension times the Born weight. Neither vector requires normalization. -/
theorem centered_cross (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (φ ψ : Labels ι p → ℂ) :
    (∑ v, conj (expectation ω a φ v) * expectation ω a ψ v) =
      (Fintype.card (Labels ι p) : ℂ) * bornWeight φ ψ := by
  let F (x y : Labels ι p) := conj (pureKernel φ x y) * pureKernel ψ x y
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ h : Labels ι p, (Fintype.card (Labels ι p) : ℂ) *
        ∑ u, F (u - scaled a h) (u + scaled a h) := by
      apply Finset.sum_congr rfl
      intro h _
      exact fourier_cross hω (fun u => pureKernel φ (u - scaled a h) (u + scaled a h))
        (fun u => pureKernel ψ (u - scaled a h) (u + scaled a h))
    _ = _ := by
      rw [← Finset.mul_sum, sum_centered_pairs ha F]
      congr 1
      unfold bornWeight
      simp only [map_sum, map_mul, Complex.conj_conj]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [F, pureKernel, map_mul, Complex.conj_conj]
      ring

private theorem ofReal_finite_sum {X : Type*} [Fintype X] (f : X → ℝ) :
    ((∑ x, f x : ℝ) : ℂ) = ∑ x, (f x : ℂ) :=
  map_sum Complex.ofRealHom _ _

/-- Weyl Parseval in real squared moduli, including the norm factor for a
possibly unnormalized vector. -/
theorem centered_parseval (hω : IsPrimitiveRoot ω p) (ha : a + a = 1)
    (ψ : Labels ι p → ℂ) :
    (∑ v, Complex.normSq (expectation ω a ψ v)) =
      (Fintype.card (Labels ι p) : ℝ) * (∑ x, Complex.normSq (ψ x)) ^ 2 := by
  apply Complex.ofReal_injective
  have hs : (∑ x, conj (ψ x) * ψ x) = ((∑ x, Complex.normSq (ψ x) : ℝ) : ℂ) := by
    simp only [ofReal_finite_sum, Complex.normSq_eq_conj_mul_self]
  rw [ofReal_finite_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  simp only [Complex.normSq_eq_conj_mul_self, centered_cross hω ha, bornWeight, hs,
    Complex.conj_ofReal, sq]

end StabilizerFlatness

#print axioms StabilizerFlatness.centered_cross
#print axioms StabilizerFlatness.centered_parseval
