import StabilizerFlatness.PairCriterion
import StabilizerFlatness.Walsh

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

/-- Graph-basis decoder, using the phase convention with denominator η^n.
All applications of Gaussian division on the lattice are exact. -/
noncomputable def decG (M : BinMat n) (g : Bits n → G) (y : Bits n) : G :=
  pairing (graph M y) g

/-- The inverse uses the same scaled Walsh transform and the phase i^n. -/
noncomputable def decInvG (M : BinMat n) (g : Bits n → G) (x : Bits n) : G :=
  chirp M x * (ii ^ n * decG 0 g x)

theorem decG_spec (M : BinMat n) {g : Bits n → G} (hg : g ∈ lattice n) (y : Bits n) :
    η ^ n * decG M g y = innerG (graph M y) g :=
  pairing_spec (graph_mem _ _) hg

theorem decG_add (M : BinMat n) {f g : Bits n → G} (hf : f ∈ lattice n) (hg : g ∈ lattice n) :
    decG M (f + g) = decG M f + decG M g := by
  funext y
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  rw [decG_spec M ((lattice n).add_mem hf hg), Pi.add_apply, mul_add,
    decG_spec M hf, decG_spec M hg]
  simp only [innerG, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem decG_smul (M : BinMat n) {g : Bits n → G} (hg : g ∈ lattice n) (c : G) :
    decG M (c • g) = c • decG M g := by
  funext y
  exact pairing_smul (graph_mem M y) hg c

theorem decG_zero (M : BinMat n) : decG M 0 = 0 := by
  simpa using decG_smul M ((lattice n).zero_mem) 0

private theorem graph_zero (y x : Bits n) : graph 0 y x = walsh y x := by
  simp [graph, chirp, diagPhase, signBit]

/-- Multiplying by the conjugate chirp reduces decoding to a Walsh transform. -/
theorem decG_chirp (M : BinMat n) (g : Bits n → G) :
    decG M g = decG 0 (star (chirp M) * g) := by
  funext y
  simp only [decG, pairing, innerG, graph_zero, Pi.mul_apply, Pi.star_apply]
  simp only [graph, star_mul, mul_assoc]

private def walshBit (s y : ZMod 2) : G :=
  if s = 0 then (if y = 0 then star η else 0) else signBit y

/-- The scaled Walsh transform factors on each weighted monomial. -/
private theorem decG_monomial (s : Bits n) :
    decG 0 (monomial s) = fun y => ∏ j, walshBit (s j) (y j) := by
  have h : ∀ a b : ZMod 2,
      (∑ t : ZMod 2, signBit (b * t) * bitMon a t) = η * walshBit a b := by decide
  funext y
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  rw [decG_spec _ (lattice_monomial s)]
  simp only [innerG, graph_zero, walsh_star]
  simp only [walsh, monomial, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin n) (t : ZMod 2) =>
    signBit (y j * t) * bitMon (s j) t)]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem decG_walsh_mem {g : Bits n → G} (hg : g ∈ lattice n) :
    decG 0 g ∈ lattice n := by
  unfold lattice at hg
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, rfl⟩ := hf
    rw [decG_monomial]
    exact bitTensor_mem walshBit (fun t => if t = 0 then star η else 1)
      (fun t => if t = 0 then ii else -star η) (by decide) s
  | zero => rw [decG_zero]; exact (lattice n).zero_mem
  | add x y hx hy ih ik => rw [decG_add _ hx hy]; exact (lattice n).add_mem ih ik
  | smul c x hx ih => rw [decG_smul _ hx]; exact (lattice n).smul_mem _ ih

theorem decG_mem (M : BinMat n) {g : Bits n → G} (hg : g ∈ lattice n) :
    decG M g ∈ lattice n := by
  rw [decG_chirp]
  exact decG_walsh_mem (lattice_mul (lattice_star (chirp_mem M)) hg)

theorem decInvG_mem (M : BinMat n) {g : Bits n → G} (hg : g ∈ lattice n) :
    decInvG M g ∈ lattice n :=
  lattice_mul (chirp_mem M) ((lattice n).smul_mem (ii ^ n) (decG_walsh_mem hg))

/-- The inverse decoder synthesizes the graph vectors with denominator
η^n and numerator phase i^n, since η^2 = 2i. -/
theorem decInvG_spec (M : BinMat n) {g : Bits n → G} (hg : g ∈ lattice n) (x : Bits n) :
    η ^ n * decInvG M g x = ii ^ n * ∑ y, g y * graph M y x := by
  rw [decInvG, mul_left_comm, mul_left_comm (η ^ n), decG_spec _ hg]
  simp only [innerG, graph_zero, walsh_star, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [graph, walsh_comm y x]
  ring

theorem decInvG_decG (M : BinMat n) {g : Bits n → G} (hg : g ∈ lattice n) :
    decInvG M (decG M g) = g := by
  funext x
  have hr := congrFun (graph_reconstruction M g) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  rw [decInvG_spec M (decG_mem M hg), mul_left_comm (η ^ n) (ii ^ n), Finset.mul_sum]
  simp only [← mul_assoc, decG_spec M hg]
  rw [hr, ← mul_assoc, ← mul_pow, ← eta_sq, pow_right_comm, sq]

theorem decG_injective (M : BinMat n) {f g : Bits n → G} (hf : f ∈ lattice n)
    (hg : g ∈ lattice n) (he : decG M f = decG M g) : f = g := by
  rw [← decInvG_decG M hf, he, decInvG_decG M hg]

theorem decG_decInvG (M : BinMat n) {g : Bits n → G} (hg : g ∈ lattice n) :
    decG M (decInvG M g) = g := by
  have hi' : ii ≠ 0 := by decide
  apply decG_injective 0 (decG_mem M (decInvG_mem M hg)) hg
  funext x
  have he := congrFun (decInvG_decG M (decInvG_mem M hg)) x
  have hχ : chirp M x ≠ 0 := left_ne_zero_of_mul (show chirp M x * star (chirp M x) ≠ 0 by
    rw [mul_comm, chirp_unit]; exact one_ne_zero)
  exact mul_left_cancel₀ (pow_ne_zero n hi') (mul_left_cancel₀ hχ he)

/-- The inverse is the Hermitian adjoint on lattice vectors. -/
theorem decG_adjoint (M : BinMat n) {f g : Bits n → G}
    (hf : f ∈ lattice n) (hg : g ∈ lattice n) :
    innerG (decG M f) g = innerG f (decInvG M g) := by
  have hi : ii * star η = η := by decide
  have hscale (y : Bits n) : η ^ n * star (decG M f y) =
      ii ^ n * star (innerG (graph M y) f) := by
    rw [← decG_spec M hf, star_mul, mul_left_comm, star_pow, ← mul_pow, hi, mul_comm]
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  unfold innerG
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    _ = ∑ y, ii ^ n * star (innerG (graph M y) f) * g y := by
      simp only [← mul_assoc, hscale]
    _ = ∑ x, star (f x) * (ii ^ n * ∑ y, g y * graph M y x) := by
      simp only [innerG, star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by simp only [← decInvG_spec M hg, mul_left_comm (η ^ n)]

theorem decG_inner (M : BinMat n) {f g : Bits n → G}
    (hf : f ∈ lattice n) (hg : g ∈ lattice n) :
    innerG (decG M f) (decG M g) = innerG f g := by
  rw [decG_adjoint M hf (decG_mem M hg), decInvG_decG M hg]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.decG_mem
#print axioms StabilizerFlatness.Binary.decInvG_mem
#print axioms StabilizerFlatness.Binary.decInvG_decG
#print axioms StabilizerFlatness.Binary.decG_decInvG
#print axioms StabilizerFlatness.Binary.decG_inner
