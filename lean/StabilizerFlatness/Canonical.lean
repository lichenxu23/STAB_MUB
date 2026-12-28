import StabilizerFlatness.GraphOverlap
import StabilizerFlatness.GaussianResidue
import StabilizerFlatness.MonomialBasis
import StabilizerFlatness.ComputationalFourier

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

private def supp (x : Bits n) := Finset.univ.filter fun j => x j ≠ 0
private def axis (j : Fin n) : Bits n := Pi.single j 1

private theorem supp_inj : Function.Injective (supp (n := n)) := by
  intro x y h
  funext j
  have he : x j ≠ 0 ↔ y j ≠ 0 := by
    simpa [supp] using (show j ∈ supp x ↔ j ∈ supp y by rw [h])
  exact (show ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b by decide) _ _ he

private theorem small_mask (x : Bits n) (hx : (supp x).card ≤ 2) :
    x = 0 ∨ (∃ i, x = axis i) ∨
      ((supp x).card = 2 ∧ ∃ i j, i < j ∧ x = axis i + axis j) := by
  by_cases hz : (supp x).card = 0
  · left
    apply supp_inj
    rw [Finset.card_eq_zero.mp hz]
    simp [supp]
  by_cases ho : (supp x).card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ho
    refine Or.inr (Or.inl ⟨i, supp_inj ?_⟩)
    rw [hi]
    ext j
    by_cases hj : j = i <;> simp [supp, axis, hj, Pi.single_apply]
  have ht : (supp x).card = 2 := by omega
  refine Or.inr (Or.inr ⟨ht, ?_⟩)
  obtain ⟨i,j,hij,h⟩ := Finset.card_eq_two.mp ht
  have he : x = axis i + axis j := by
    apply supp_inj
    rw [h]
    ext k
    by_cases hk : k = i
    · subst k
      simp [supp, axis, Pi.single_apply, hij]
    by_cases hk' : k = j
    · subst k
      simp [supp, axis, Pi.single_apply, hij.symm]
    simp [supp, axis, Pi.single_apply, hk, hk']
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact ⟨i, j, hl, he⟩
  · exact ⟨j, i, hl, he.trans (add_comm _ _)⟩

private theorem raw_self (s : Bits n) : rawMonomial s s = 1 := by
  apply Finset.prod_eq_one
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  rw [(show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ h]
  decide

private theorem raw_vanish {s t : Bits n} (hs : ¬ supp s ⊆ supp t) :
    rawMonomial s t = 0 := by
  obtain ⟨i, hi, ht⟩ := Finset.not_subset.mp hs
  have h : t i = 0 := by simpa [supp] using ht
  exact Finset.prod_eq_zero hi (by simp [h])

/-- At precision η^k, the values on masks of weight below k determine
a lattice vector everywhere. This is triangular interpolation on subsets. -/
private theorem interpolate (k : ℕ) {f : Bits n → G} (hf : f ∈ lattice n)
    (h : ∀ x, (supp x).card < k → η ^ k ∣ f x) (x : Bits n) : η ^ k ∣ f x := by
  have hex (y : Bits n) : f y = ∑ t, multilinearCoeff f t * rawMonomial t y := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun (multilinear_expansion f).symm y
  have hd (s : Bits n) : η ^ k ∣ multilinearCoeff f s := by
    induction s using (measure (fun u : Bits n => (supp u).card)).wf.induction with
    | h s ih =>
      by_cases hs : (supp s).card < k
      · have hh := h s hs
        rw [hex, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), raw_self, mul_one] at hh
        refine (dvd_add_left ?_).mp hh
        apply Finset.dvd_sum
        intro t ht
        by_cases ht' : supp t ⊆ supp s
        · exact dvd_mul_of_dvd_left (ih t (Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨ht',
              fun he => (Finset.mem_erase.mp ht).1 (supp_inj he)⟩))) _
        · rw [raw_vanish ht', mul_zero]
          exact dvd_zero _
      · exact dvd_trans (pow_dvd_pow η (le_of_not_gt hs)) ((lattice_iff_coeff_dvd f).mp hf s)
  rw [hex]
  exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_left (hd t) _

private theorem interpolate_two {f : Bits n → G} (hf : f ∈ lattice n) (h0 : f 0 = 0)
    (h1 : ∀ i, η ^ 2 ∣ f (axis i)) (x : Bits n) : η ^ 2 ∣ f x := by
  apply interpolate 2 hf _ x
  intro t ht
  rcases small_mask t (le_of_lt ht) with rfl | ⟨i, rfl⟩ | ⟨h2, _⟩
  · rw [h0]; exact dvd_zero _
  · exact h1 i
  · omega

private theorem two_dvd_eta_sq : (2 : G) ∣ η ^ 2 := ⟨ii, by decide⟩

private theorem diag_lift {a c : G} (hc : residue c = 1) (h : η ∣ a - c) :
    ∃ d : ZMod 2, η ^ 2 ∣ a - diagPhase d * c := by
  obtain ⟨t, ht⟩ := h
  by_cases hr : residue t = 0
  · refine ⟨0, ?_⟩
    simp only [diagPhase, if_true, one_mul, ht, sq]
    exact mul_dvd_mul_left _ ((residue_eq_zero_iff _).mp hr)
  refine ⟨1, ?_⟩
  have ht' : η ∣ t - ii * c := by
    rw [← residue_eq_zero_iff, map_sub, map_mul, hc, show residue ii = 1 by decide,
      (show ∀ b : ZMod 2, b ≠ 0 → b = 1 by decide) _ hr, mul_one, sub_self]
  have he : a - ii * c = η * (t - ii * c) := by
    rw [mul_sub, ← ht, ← mul_assoc, mul_comm η, ← ii_sub_one]
    ring
  rw [show diagPhase 1 = ii by decide, he, sq]
  exact mul_dvd_mul_left _ ht'

private theorem sign_lift {a b : G} (hb : residue b = 1) (h : η ^ 2 ∣ a - b) :
    ∃ d : ZMod 2, η ^ 3 ∣ a - signBit d * b := by
  obtain ⟨t, ht⟩ := h
  by_cases hr : residue t = 0
  · refine ⟨0, ?_⟩
    rw [show signBit 0 = 1 by decide, one_mul, ht, pow_succ]
    exact mul_dvd_mul_left _ ((residue_eq_zero_iff _).mp hr)
  refine ⟨1, ?_⟩
  have ht' : η ∣ t - ii * b := by
    rw [← residue_eq_zero_iff, map_sub, map_mul, hb, show residue ii = 1 by decide,
      (show ∀ b : ZMod 2, b ≠ 0 → b = 1 by decide) _ hr, mul_one, sub_self]
  have he : a - -1 * b = η ^ 2 * (t - ii * b) := by
    rw [mul_sub, ← ht, ← mul_assoc, show η ^ 2 * ii = -2 by decide]
    ring
  rw [show signBit 1 = -1 by decide, he, pow_succ]
  exact mul_dvd_mul_left _ ht'

/-- On an odd norm shell, matching to precision η³ automatically gives
precision 4. The norm equality forces the third-order quotient to be even
in the Gaussian sense. -/
theorem upgrade_four {a b : G} (hb : residue b = 1)
    (he : star a * a = star b * b) (h : η ^ 3 ∣ a - b) : (4 : G) ∣ a - b := by
  obtain ⟨t, ht⟩ := h
  have ht' : a = b + η ^ 3 * t := by rw [← ht]; ring
  have hr : (star a * a).re - (star b * b).re =
      4 * (2 * (star t * t).re - ((star b * t).re + (star b * t).im)) := by
    rw [ht']
    simp [η, pow_succ]
    ring
  rw [he] at hr
  have hz : residue (star b * t) = 0 := by
    rw [residue_apply, ZMod.intCast_eq_zero_iff_even]
    exact ⟨(star t * t).re, by omega⟩
  have hs : residue (star b) = residue b := by
    simp [residue_apply, show ∀ a : ZMod 2, -a = a by decide]
  rw [map_mul, hs, hb, one_mul] at hz
  obtain ⟨d, hd⟩ := (residue_eq_zero_iff t).mp hz
  rw [ht, hd, ← mul_assoc, show η ^ 3 * η = -4 by decide]
  exact ⟨-d, by ring⟩

private theorem axis_walsh (y : Bits n) (i : Fin n) : walsh y (axis i) = signBit (y i) := by
  unfold walsh axis
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, mul_one]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk, signBit]

private theorem axis_graph (M : BinMat n) (y : Bits n) (i : Fin n) :
    graph M y (axis i) = diagPhase (M i i) * signBit (y i) := by
  rw [graph, axis_walsh, chirp]
  have hp (j k : Fin n) : (if j < k then signBit (M j k * axis i j * axis i k)
      else 1) = 1 := by
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · simp [hk]
      · simp [axis, Pi.single_eq_of_ne hk, signBit]
    · simp [axis, Pi.single_eq_of_ne hj, signBit]
  simp only [hp, Finset.prod_const_one, mul_one]
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [axis]
  · intro k _ hk
    simp [axis, Pi.single_eq_of_ne hk, diagPhase]

private theorem axis_pair (M : BinMat n) (hs : ∀ i j, M i j = M j i)
    (y : Bits n) (i j : Fin n) :
    graph M y (axis i + axis j) = graph M y (axis j) * graph M y (axis i) * signBit (M i j) := by
  rw [graph_add M hs, axis_walsh]
  have hm : M.mulVec (axis j) = M.col j := Matrix.mulVec_single_one _ _
  rw [hm]
  rfl

private theorem graph_at_zero (M : BinMat n) (y : Bits n) : graph M y 0 = 1 := by
  simp [graph, chirp, walsh, diagPhase, signBit]

private theorem fit_axis {a c : G} (hc : residue c = 1) (h : η ∣ a - c) :
    ∃ d y : ZMod 2, η ^ 3 ∣ a - diagPhase d * signBit y * c := by
  obtain ⟨d, hd⟩ := diag_lift hc h
  have hr : residue (diagPhase d * c) = 1 := by
    rw [map_mul, hc, mul_one]
    exact (show ∀ d, residue (diagPhase d) = 1 by decide) d
  obtain ⟨y, hy⟩ := sign_lift hr hd
  exact ⟨d, y, by rw [mul_comm (diagPhase d), mul_assoc]; exact hy⟩

private def assemble (d : Bits n) (r : Fin n → Fin n → ZMod 2) : BinMat n :=
  Matrix.of fun i j => if i = j then d i else r (min i j) (max i j)

private theorem assemble_symm (d : Bits n) (r : Fin n → Fin n → ZMod 2) :
    ∀ i j, assemble d r i j = assemble d r j i := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  simp only [assemble, Matrix.of_apply, if_neg h, if_neg (Ne.symm h), min_comm j i, max_comm j i]

private theorem assemble_axis (d y : Bits n) (r : Fin n → Fin n → ZMod 2) (i : Fin n) :
    graph (assemble d r) y (axis i) = diagPhase (d i) * signBit (y i) := by
  simp [axis_graph, assemble]

private theorem difference_mem {w : Bits n → G} (hw : w ∈ lattice n) (M : BinMat n)
    (y : Bits n) : (fun x => w x - graph M y x * w 0) ∈ lattice n := by
  have he : (fun x => w x - graph M y x * w 0) = w - w 0 • graph M y := by
    funext x
    exact congrArg (w x - ·) (mul_comm _ _)
  rw [he]
  exact (lattice n).sub_mem hw ((lattice n).smul_mem _ (graph_mem M y))

/-- Interpolate the diagonal and linear phases on singleton masks. The
remaining discrepancy is a sign on each pair of coordinates. The weight-two
interpolation then determines the discrepancy on the entire cube. -/
theorem canonicalize (w : Bits n → G) (hw : w ∈ lattice n) (ho : residue (w 0) = 1)
    (he : ∀ x, star (w x) * w x = star (w 0) * w 0) :
    ∃ M : BinMat n, (∀ j k, M j k = M k j) ∧
      ∃ y : Bits n, ∀ x, (4 : G) ∣ w x - graph M y x * w 0 := by
  choose d y hy using fun i : Fin n => fit_axis ho (lattice_congr hw (axis i))
  let D := assemble d (fun _ _ => 0)
  have hres (M : BinMat n) (x : Bits n) : residue (graph M y x * w 0) = 1 := by
    rw [map_mul, norm_one_residue (graph_point_unit _ _ _), ho, one_mul]
  have hall (x : Bits n) : η ^ 2 ∣ w x - graph D y x * w 0 := by
    refine interpolate_two (difference_mem hw D y) ?_ ?_ x
    · rw [graph_at_zero, one_mul, sub_self]
    · intro i
      rw [assemble_axis]
      exact dvd_trans (pow_dvd_pow η (by decide : 2 ≤ 3)) (hy i)
  choose r hr using fun i j : Fin n =>
    sign_lift (hres D (axis i + axis j)) (hall (axis i + axis j))
  let M := assemble d r
  have hs : ∀ i j, M i j = M j i := assemble_symm _ _
  refine ⟨M, hs, y, ?_⟩
  intro x
  apply upgrade_four (hres M x)
  · rw [he, star_mul, mul_assoc, ← mul_assoc (star (graph M y x)),
      graph_point_unit, one_mul]
  refine interpolate 3 (difference_mem hw M y) ?_ x
  intro u hu
  rcases small_mask u (by omega) with rfl | ⟨i, rfl⟩ | ⟨_, i, j, hij, rfl⟩
  · rw [graph_at_zero, one_mul, sub_self]
    exact dvd_zero _
  · rw [assemble_axis]
    exact hy i
  · have hp : graph M y (axis i + axis j) = signBit (r i j) * graph D y (axis i + axis j) := by
      rw [axis_pair M hs, axis_pair D (assemble_symm _ _)]
      simp only [M, D, assemble_axis]
      have hm : assemble d r i j = r i j := by
        simp [assemble, hij.ne, min_eq_left hij.le, max_eq_right hij.le]
      have hd : assemble d (fun _ _ => 0) i j = 0 := by simp [assemble, hij.ne]
      rw [hm, hd, show signBit 0 = 1 by decide, mul_one, mul_comm _ (signBit _)]
    rw [hp, mul_assoc]
    exact hr i j

private theorem axis_monomial (i : Fin n) (x : Bits n) :
    monomial (axis i) x = η * ((x i).val : G) := by
  unfold monomial axis
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
    exact (show ∀ a : ZMod 2, bitMon 1 a = η * (a.val : G) by decide) (x i)
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk, bitMon]

/-- The first-order residue of any lattice function is affine over the
two-element field. No constant-norm condition is needed here. -/
theorem affine_mod_two (w : Bits n → G) (hw : w ∈ lattice n) :
    ∃ β : Bits n, ∀ x, (2 : G) ∣ w x - w 0 - η * ((coordinateDot β x).val : G) := by
  choose c hc using fun i : Fin n => lattice_congr hw (axis i)
  let β : Bits n := fun i => residue (c i)
  let v : Bits n → G := ∑ j, c j • monomial (axis j)
  have hv : v ∈ lattice n :=
    (lattice n).sum_mem (fun j _ => (lattice n).smul_mem (c j) (lattice_monomial _))
  have hvx (x : Bits n) : v x = η * ∑ j, c j * ((x j).val : G) := by
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, axis_monomial, Finset.mul_sum,
      mul_left_comm η]
  have h0 : v 0 = 0 := by simp [hvx]
  have hi (i : Fin n) : v (axis i) = η * c i := by
    rw [hvx, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [axis, show (1 : ZMod 2).val = 1 by decide]
    · intro k _ hk
      simp [axis, Pi.single_eq_of_ne hk]
  have hm : (fun x => w x - w 0 - v x) ∈ lattice n :=
    (lattice n).sub_mem ((lattice n).sub_mem hw
      (show (fun _ => w 0) ∈ lattice n from by
        simpa only [Pi.smul_def, Pi.one_apply, smul_eq_mul, mul_one]
          using (lattice n).smul_mem (w 0) (lattice_one n))) hv
  refine ⟨β, ?_⟩
  intro x
  have h1 : η ^ 2 ∣ w x - w 0 - v x := by
    refine interpolate_two hm ?_ ?_ x
    · rw [h0, sub_self, sub_self]
    intro i
    rw [hi, hc, sub_self]
    exact dvd_zero _
  have h2 : η ^ 2 ∣ v x - η * ((coordinateDot β x).val : G) := by
    rw [hvx, ← mul_sub, sq]
    apply mul_dvd_mul_left
    rw [← residue_eq_zero_iff, map_sub, map_sum]
    simp only [map_mul, map_natCast, ZMod.natCast_zmod_val, coordinateDot, β, sub_self]
  have hs := dvd_add h1 h2
  rw [sub_add_sub_cancel] at hs
  exact dvd_trans two_dvd_eta_sq hs

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.upgrade_four
#print axioms StabilizerFlatness.Binary.canonicalize
#print axioms StabilizerFlatness.Binary.affine_mod_two
