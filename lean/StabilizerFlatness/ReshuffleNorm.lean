import StabilizerFlatness.BornSpectrum

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

private theorem scaled_half_double {ι : Type*} {p : ℕ}
    (a : ZMod p) (ha : a + a = 1) (w : Labels ι p) :
    scaled a (w + w) = w := by
  funext i
  change a * (w i + w i) = w i
  rw [mul_add, ← add_mul, ha, one_mul]

/-- The centered index reshuffling is a permutation of basis pairs. -/
def reshuffleEquiv {ι : Type*} {p : ℕ}
    (a : ZMod p) (ha : a + a = 1) : (Labels ι p × Labels ι p) ≃ (Labels ι p × Labels ι p) where
  toFun xy := (xy.1 - scaled a (xy.2 - xy.1), xy.2 + scaled a (xy.2 - xy.1))
  invFun xy := (xy.1 + scaled a (scaled a (xy.2 - xy.1)),
    xy.2 - scaled a (scaled a (xy.2 - xy.1)))
  left_inv xy := by
    have h (w : Labels ι p) : scaled a w + scaled a w = w := by
      funext i
      change a * w i + a * w i = w i
      rw [← add_mul, ha, one_mul]
    dsimp only
    have hd : xy.2 + scaled a (xy.2 - xy.1) -
        (xy.1 - scaled a (xy.2 - xy.1)) = (xy.2 - xy.1) + (xy.2 - xy.1) := by
      calc
        _ = (xy.2 - xy.1) + (scaled a (xy.2 - xy.1) + scaled a (xy.2 - xy.1)) := by abel
        _ = _ := by rw [h]
    rw [hd, scaled_half_double a ha]
    simp
  right_inv xy := by
    have h (w : Labels ι p) : scaled a w + scaled a w = w := by
      funext i
      change a * w i + a * w i = w i
      rw [← add_mul, ha, one_mul]
    dsimp only
    have hd : xy.2 - scaled a (scaled a (xy.2 - xy.1)) -
        (xy.1 + scaled a (scaled a (xy.2 - xy.1))) = scaled a (xy.2 - xy.1) := by
      calc
        _ = (xy.2 - xy.1) -
          (scaled a (scaled a (xy.2 - xy.1)) + scaled a (scaled a (xy.2 - xy.1))) := by abel
        _ = (xy.2 - xy.1) - scaled a (xy.2 - xy.1) := by rw [h]
        _ = scaled a (xy.2 - xy.1) := by
          have hw := h (xy.2 - xy.1)
          exact (sub_eq_iff_eq_add).2 hw.symm
    rw [hd]
    simp

/-- For a normalized ket, the reshuffled pure kernel is itself a normalized ket. -/
theorem reshuffle_normSq {ι : Type*} {p : ℕ} [Fintype (Labels ι p)]
    (a : ZMod p) (ha : a + a = 1) (ψ : Labels ι p → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (∑ xy : Labels ι p × Labels ι p,
      Complex.normSq (pureKernel ψ (xy.1 - scaled a (xy.2 - xy.1))
        (xy.2 + scaled a (xy.2 - xy.1)))) = 1 := by
  let f (q : Labels ι p × Labels ι p) := Complex.normSq (pureKernel ψ q.1 q.2)
  change (∑ xy, f (reshuffleEquiv a ha xy)) = 1
  calc
    _ = ∑ xy, f xy := Equiv.sum_comp (reshuffleEquiv a ha) f
    _ = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [f, pureKernel, Complex.normSq_mul, Complex.normSq_conj, ← Finset.mul_sum,
        hψ, mul_one]

end StabilizerFlatness

#print axioms StabilizerFlatness.reshuffleEquiv
#print axioms StabilizerFlatness.reshuffle_normSq
