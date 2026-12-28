import StabilizerFlatness.PairMatrix
import StabilizerFlatness.Lattice

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

/-- Tensoring one-bit lattice vectors preserves lattice membership.
Here c and d give the coefficients of 1 and the weighted coordinate. -/
theorem bitTensor_mem (b : ZMod 2 → ZMod 2 → G) (c d : ZMod 2 → G)
    (h : ∀ s x, b s x = c s + d s * bitMon 1 x) (s : Bits n) :
    (fun x : Bits n => ∏ j, b (s j) (x j)) ∈ lattice n := by
  refine lattice_prod (fun j x => b (s j) (x j)) ?_
  intro j
  have he : (fun x : Bits n => b (s j) (x j)) =
      c (s j) • (1 : Bits n → G) + d (s j) • monomial (Pi.single j 1) := by
    funext x
    rw [h]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, monomial]
    rw [Finset.prod_eq_single j]
    · rw [Pi.single_eq_same]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk, bitMon]
    · simp
  change (fun x : Bits n => b (s j) (x j)) ∈ lattice n
  rw [he]
  exact (lattice n).add_mem ((lattice n).smul_mem _ (lattice_one n))
    ((lattice n).smul_mem _ (lattice_monomial _))

/-- The columns of the one-bit dual synthesis matrix. -/
private def dualBit (s x : ZMod 2) : G :=
  if s = 0 then η - bitMon 1 x else η * bitMon 1 x - ii

private def dualMonomial (s x : Bits n) : G := ∏ j, dualBit (s j) (x j)

private theorem dual_mem (s : Bits n) : dualMonomial s ∈ lattice n :=
  bitTensor_mem dualBit (fun t => if t = 0 then η else -ii)
    (fun t => if t = 0 then -1 else η) (by decide) s

private theorem dual_kernel (x y : Bits n) :
    ∑ s, star (monomial s x) * dualMonomial s y = if x = y then η ^ n else 0 := by
  have h : ∀ a b : ZMod 2,
      (∑ u : ZMod 2, star (bitMon u a) * dualBit u b) = if a = b then η else 0 := by decide
  simp only [monomial, dualMonomial, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin n) (u : ZMod 2) =>
    star (bitMon u (x j)) * dualBit u (y j))]
  simp only [h]
  by_cases he : x = y
  · subst y
    simp
  · rw [if_neg he]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- The dual kernel reconstructs an arbitrary Gaussian array, before any
division or lattice membership assumption. -/
private theorem dual_expansion (g : Bits n → G) (y : Bits n) :
    ∑ s, innerG (monomial s) g * dualMonomial s y = η ^ n * g y := by
  simp only [innerG, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x, (∑ s, star (monomial s x) * dualMonomial s y) * g x := by
      simp only [Finset.sum_mul, mul_right_comm (star _) (g _)]
    _ = _ := by simp only [dual_kernel, ite_mul, zero_mul, Fintype.sum_ite_eq']

/-- S2.5 on Gaussian arrays. Divisibility of the unscaled pairings by
η^(n+a) is equivalent to membership in η^a times the lattice. -/
theorem pairing_criterion (g : Bits n → G) (a : ℕ) :
    (∀ f ∈ lattice n, η ^ (n + a) ∣ innerG f g) ↔
      ∃ v ∈ lattice n, ∀ x, g x = η ^ a * v x := by
  constructor
  · intro hd
    choose c hc using fun t : Bits n => hd _ (lattice_monomial t)
    refine ⟨∑ t, c t • dualMonomial t, (lattice n).sum_mem
      (fun t _ => (lattice n).smul_mem _ (dual_mem t)), ?_⟩
    intro x
    apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
    rw [← dual_expansion, ← mul_assoc, ← pow_add]
    simp only [hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · rintro ⟨v, hv, he⟩ f hf
    obtain ⟨c, hc⟩ := pairing_integral hf hv
    refine ⟨c, ?_⟩
    rw [pow_add, mul_right_comm, ← hc]
    simp only [innerG, he, Finset.sum_mul, mul_assoc, mul_comm (η ^ a)]

theorem mem_lattice_iff_pairing (g : Bits n → G) :
    g ∈ lattice n ↔ ∀ f ∈ lattice n, η ^ n ∣ innerG f g := by
  refine ⟨fun hg _ hf => pairing_integral hf hg, fun h => ?_⟩
  obtain ⟨v, hv, he⟩ := (pairing_criterion g 0).mp h
  have eq : g = v := funext (fun x => by simpa using he x)
  exact eq.symm ▸ hv

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.pairing_criterion
#print axioms StabilizerFlatness.Binary.mem_lattice_iff_pairing
