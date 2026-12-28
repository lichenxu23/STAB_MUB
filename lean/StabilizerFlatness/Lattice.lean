import StabilizerFlatness.BinaryBasic

namespace StabilizerFlatness.Binary

open scoped BigOperators
set_option autoImplicit false

variable {n : ℕ}

theorem lattice_monomial (t : Bits n) : monomial t ∈ lattice n :=
  Submodule.subset_span ⟨t, rfl⟩

theorem lattice_one (n : ℕ) : (1 : Bits n → G) ∈ lattice n := by
  have h : monomial (0 : Bits n) = 1 := by
    funext x
    simp [monomial, bitMon]
  exact h ▸ lattice_monomial 0

/-- At every coordinate the union keeps one copy of the bit factor.
When both monomials use that bit, the duplicated factor gives a scalar η. -/
private theorem monomial_mul_mem (s t : Bits n) :
    monomial s * monomial t ∈ lattice n := by
  let u : Bits n := fun j => if s j = 0 then t j else s j
  let c : Fin n → G := fun j => if s j = 0 ∨ t j = 0 then 1 else η
  have h : monomial s * monomial t = (∏ j, c j) • monomial u := by
    funext x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, monomial, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hs : s j = 0
    · simp [c, u, bitMon, hs]
    by_cases ht : t j = 0
    · simp [c, u, bitMon, hs, ht]
    by_cases hx : x j = 0 <;> simp [c, u, bitMon, hs, ht, hx]
  rw [h]
  exact (lattice n).smul_mem _ (lattice_monomial u)

private theorem mul_lattice_of_monomial {f g : Bits n → G}
    (h : ∀ s, f * monomial s ∈ lattice n) (hg : g ∈ lattice n) :
    f * g ∈ lattice n := by
  unfold lattice at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact h s
  | zero => rw [mul_zero]; exact (lattice n).zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact (lattice n).add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact (lattice n).smul_mem c hx

/-- The common lattice is closed under pointwise multiplication. -/
theorem lattice_mul {f g : Bits n → G} (hf : f ∈ lattice n) (hg : g ∈ lattice n) :
    f * g ∈ lattice n := by
  refine mul_lattice_of_monomial ?_ hg
  intro t
  rw [mul_comm]
  exact mul_lattice_of_monomial (monomial_mul_mem t) hf

private theorem ii_eta_eta : ii * (η * η) = -2 := by
  rw [← sq, eta_sq, ← mul_assoc, ← sq, ii_sq, neg_one_mul]

private theorem star_monomial_mem (t : Bits n) : star (monomial t) ∈ lattice n := by
  let c : Fin n → G := fun j => if t j = 0 then 1 else -ii
  have h : star (monomial t) = (∏ j, c j) • monomial t := by
    funext x
    have hprod (f : Fin n → G) : star (∏ j, f j) = ∏ j, star (f j) :=
      map_prod (starMulAut : G ≃* G) _ _
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, monomial, hprod,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases ht : t j = 0
    · simp [c, bitMon, ht]
    by_cases hx : x j = 0 <;> simp [c, bitMon, ht, hx, star_eta]
  rw [h]
  exact (lattice n).smul_mem _ (lattice_monomial t)

/-- Pointwise Gaussian conjugation preserves the lattice. -/
theorem lattice_star {f : Bits n → G} (hf : f ∈ lattice n) : star f ∈ lattice n := by
  unfold lattice at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact star_monomial_mem s
  | zero =>
    have hz : star (0 : Bits n → G) = 0 := funext fun _ => star_zero _
    rw [hz]
    exact (lattice n).zero_mem
  | add x y _ _ hx hy =>
    have he : star (x + y) = star x + star y := funext fun i => star_add (x i) (y i)
    rw [he]
    exact (lattice n).add_mem hx hy
  | smul c x _ hx =>
    have he : star (c • x) = star c • star x := by
      funext i
      change star (c * x i) = star c * star (x i)
      rw [star_mul, mul_comm]
    rw [he]
    exact (lattice n).smul_mem _ hx

/-- All values of a lattice vector have the same residue modulo η. -/
theorem lattice_congr {f : Bits n → G} (hf : f ∈ lattice n) (x : Bits n) :
    η ∣ f x - f 0 := by
  unfold lattice at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨t, rfl⟩ := hg
    by_cases ht : t = 0
    · simp [ht, monomial, bitMon]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ht
    change t j ≠ 0 at hj
    have hd (y : Bits n) : η ∣ monomial t y := by
      apply dvd_trans _ (Finset.dvd_prod_of_mem (fun k => bitMon (t k) (y k)) (Finset.mem_univ j))
      by_cases h : y j = 0 <;> simp [bitMon, hj, h]
    exact dvd_sub (hd x) (hd 0)
  | zero => simp
  | add g h _ _ hg hh =>
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact dvd_add hg hh
  | smul c g _ hg =>
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right hg c

/-- Pointwise products of a finite collection of lattice vectors. -/
theorem lattice_prod {I : Type*} [Fintype I] (f : I → Bits n → G)
    (hf : ∀ i, f i ∈ lattice n) : (fun x => ∏ i, f i x) ∈ lattice n := by
  classical
  suffices h : ∀ s : Finset I, (fun x => ∏ i ∈ s, f i x) ∈ lattice n from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact lattice_one n
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact lattice_mul (hf i) ih

private def coordMon (j : Fin n) : Bits n → G := monomial (Pi.single j 1)

private theorem coordMon_apply (j : Fin n) (x : Bits n) :
    coordMon j x = if x j = 0 then 0 else η := by
  unfold coordMon monomial
  rw [Finset.prod_eq_single j]
  · simp [bitMon]
  · intro k _ h
    simp [Pi.single_eq_of_ne h, bitMon]
  · simp

private theorem diag_mem (j : Fin n) (b : ZMod 2) :
    (fun x : Bits n => diagPhase (b * x j)) ∈ lattice n := by
  by_cases hb : b = 0
  · simp only [hb, zero_mul, diagPhase, if_true]
    exact lattice_one n
  have he : (fun x : Bits n => diagPhase (b * x j)) = 1 + ii • coordMon j := by
    funext x
    by_cases hx : x j = 0
    · simp [hx, diagPhase, coordMon_apply]
    simp only [diagPhase, if_neg (mul_ne_zero hb hx), Pi.add_apply, Pi.one_apply,
      Pi.smul_apply, smul_eq_mul, coordMon_apply, if_neg hx, ← ii_sub_one]
    ring
  rw [he]
  exact (lattice n).add_mem (lattice_one n) ((lattice n).smul_mem ii (lattice_monomial _))

private theorem sign_pair_mem (j k : Fin n) (b : ZMod 2) :
    (fun x : Bits n => signBit (b * x j * x k)) ∈ lattice n := by
  by_cases hb : b = 0
  · simp only [hb, zero_mul, signBit, if_true]
    exact lattice_one n
  have he : (fun x : Bits n => signBit (b * x j * x k)) =
      1 + ii • (coordMon j * coordMon k) := by
    funext x
    by_cases hj : x j = 0
    · simp [hj, signBit, coordMon_apply]
    by_cases hk : x k = 0
    · simp [hk, signBit, coordMon_apply]
    simp only [signBit, if_neg (mul_ne_zero (mul_ne_zero hb hj) hk), Pi.add_apply,
      Pi.one_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, coordMon_apply,
      if_neg hj, if_neg hk, ii_eta_eta]
    ring
  rw [he]
  exact (lattice n).add_mem (lattice_one n) ((lattice n).smul_mem ii
    (lattice_mul (lattice_monomial _) (lattice_monomial _)))

private theorem sign_mem (j : Fin n) (b : ZMod 2) :
    (fun x : Bits n => signBit (b * x j)) ∈ lattice n := by
  have he : (fun x : Bits n => signBit (b * x j)) =
      (fun x : Bits n => signBit (b * x j * x j)) := by
    funext x
    rw [mul_assoc, show x j * x j = x j from (show ∀ t : ZMod 2, t * t = t by decide) _]
  rw [he]
  exact sign_pair_mem j j b

theorem chirp_mem (M : BinMat n) : chirp M ∈ lattice n := by
  refine lattice_mul (lattice_prod (fun j x => diagPhase (M j j * x j))
    (fun j => diag_mem j (M j j))) ?_
  refine lattice_prod (fun j x =>
    ∏ k, if j < k then signBit (M j k * x j * x k) else 1) ?_
  intro j
  refine lattice_prod (fun k x => if j < k then signBit (M j k * x j * x k) else 1) ?_
  intro k
  by_cases h : j < k
  · simp only [if_pos h]
    exact sign_pair_mem j k (M j k)
  · simp only [if_neg h]
    exact lattice_one n

theorem walsh_mem (y : Bits n) : walsh y ∈ lattice n :=
  lattice_prod (fun j x => signBit (y j * x j)) (fun j => sign_mem j (y j))

/-- Every unnormalized graph vector belongs to the common lattice.
This divisibility step works even without symmetry of the matrix. -/
theorem graph_mem (M : BinMat n) (y : Bits n) : graph M y ∈ lattice n :=
  lattice_mul (chirp_mem M) (walsh_mem y)

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.lattice_mul
#print axioms StabilizerFlatness.Binary.lattice_star
#print axioms StabilizerFlatness.Binary.lattice_congr
#print axioms StabilizerFlatness.Binary.graph_mem
