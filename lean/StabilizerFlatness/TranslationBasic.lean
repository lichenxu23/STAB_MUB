import StabilizerFlatness.GraphEigen
import StabilizerFlatness.Lattice
import StabilizerFlatness.GaussianResidue

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

/-- Translation of a Gaussian array on the bit cube. -/
def xlate (a : Bits n) (z : Bits n → G) (x : Bits n) := z (x + a)

theorem xlate_mem {z : Bits n → G} (hz : z ∈ lattice n) (a : Bits n) :
    xlate a z ∈ lattice n := by
  have h (j : Fin n) : (fun x : Bits n => bitMon 1 (x j)) ∈ lattice n := by
    have e : (fun x : Bits n => bitMon 1 (x j)) = monomial (Pi.single j 1) := by
      funext x
      unfold monomial
      rw [Finset.prod_eq_single j]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk, bitMon]
      · simp
    rw [e]
    exact lattice_monomial _
  unfold lattice at hz
  induction hz using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    apply lattice_prod (fun j x => bitMon (t j) (x j + a j))
    intro j
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit (t j) with ht | ht
    · simp only [ht, bitMon, if_true]
      exact lattice_one n
    rw [ht]
    rcases bit (a j) with ha | ha
    · simp only [ha, add_zero]; exact h j
    · have e : (fun x : Bits n => bitMon 1 (x j + a j)) =
          η • (1 : Bits n → G) - (fun x => bitMon 1 (x j)) := by
        funext x
        rw [ha]
        exact (show ∀ b : ZMod 2, bitMon 1 (b + 1) = η * 1 - bitMon 1 b by decide) (x j)
      rw [e]
      exact (lattice n).sub_mem ((lattice n).smul_mem _ (lattice_one n)) (h j)
  | zero => exact (lattice n).zero_mem
  | add f g _ _ hf hg => exact (lattice n).add_mem hf hg
  | smul c f _ hf => exact (lattice n).smul_mem c hf

theorem xlate_sub_mem {z : Bits n → G} (hz : z ∈ lattice n) (a : Bits n) :
    z - xlate a z ∈ lattice n := (lattice n).sub_mem hz (xlate_mem hz a)

namespace Translation

theorem twice (x : Bits n) : x + x = 0 := by
  funext j
  exact (show ∀ b : ZMod 2, b + b = 0 by decide) (x j)

theorem walsh_mul (b x y : Bits n) : walsh b (x + y) = walsh b x * walsh b y := by
  rw [walsh_comm, walsh_add, walsh_comm x, walsh_comm y]

theorem walsh_sq (b x : Bits n) : walsh b x ^ 2 = 1 := by
  rw [sq, ← walsh_add, twice, walsh_zero]

theorem walsh_sign (b x : Bits n) : walsh b x = 1 ∨ walsh b x = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((walsh_sq b x).trans (one_pow _).symm)

theorem walsh_dot (b x : Bits n) : walsh b x = signBit (coordinateDot b x) := by
  unfold coordinateDot walsh
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, signBit_add, ih]

theorem chirp_zero (M : BinMat n) : chirp M 0 = 1 := by
  simp [chirp, diagPhase, signBit]

theorem chirp_sq (M : BinMat n) (x : Bits n) :
    chirp M x ^ 2 = walsh M.diag x := by
  have hh : ∀ b : ZMod 2, diagPhase b ^ 2 = signBit b := by decide
  have ht : ∀ b : ZMod 2, signBit b ^ 2 = 1 := by decide
  simp only [chirp, mul_pow, ← Finset.prod_pow, ite_pow, hh, ht, one_pow, ite_self,
    Finset.prod_const_one, mul_one, walsh, Matrix.diag_apply]

theorem graph_sq (M : BinMat n) (y x : Bits n) :
    graph M y x ^ 2 = walsh M.diag x := by
  rw [graph, mul_pow, chirp_sq, walsh_sq, mul_one]

theorem graph_star_sq (M : BinMat n) (y x : Bits n) :
    star (graph M y x) ^ 2 = walsh M.diag x := by
  rw [← star_pow, graph_sq, walsh_star]

theorem residue_star (z : G) : residue (star z) = residue z := by
  rw [residue_apply, residue_apply, Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_add,
    Int.cast_neg, Int.cast_add]
  rw [show ∀ a : ZMod 2, -a = a by decide]

theorem canonical_residue {z : Bits n → G} (ho : residue (z 0) = 1)
    (hc : ∀ x, (4 : G) ∣ z x - z 0) (x : Bits n) : residue (z x) = 1 := by
  obtain ⟨q,hq⟩ := hc x
  rw [← sub_add_cancel (z x) (z 0), hq, map_add, map_mul, map_ofNat, ho]
  rw [show (4 : ZMod 2) = 0 by decide, zero_mul, zero_add]

/-- If two canonical input coordinates are related modulo twice the lattice
by a signed shift, the sign cannot change between any point and the origin. -/
theorem canonical_sign {z d f : Bits n → G} {γ s : G} (a b : Bits n)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (hd : ∀ x, (4 : G) ∣ d x - d 0) (ho : residue (d 0) = 1)
    (hγ : residue γ = 1) (hs : s = 1 ∨ s = -1)
    (hf : f ∈ lattice n)
    (h1 : z a + γ * s * d (a + b) = 2 * f a)
    (h0 : z 0 + γ * d b = 2 * f 0) : s = 1 := by
  rcases hs with hs | rfl
  · exact hs
  obtain ⟨X,hX⟩ := hc a
  obtain ⟨Y,hY⟩ := show (4 : G) ∣ d (a + b) - d b from by
    simpa using dvd_sub (hd (a + b)) (hd b)
  have he : f a - f 0 = 2 * X - 2 * γ * Y - γ * d b := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : G) ≠ 0)
    rw [mul_sub, ← h1, ← h0, sub_eq_iff_eq_add.mp hX, sub_eq_iff_eq_add.mp hY]
    ring
  have hres := (residue_eq_zero_iff _).mpr (lattice_congr hf a)
  rw [he, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_ofNat,
    show (2 : ZMod 2) = 0 by decide, hγ, canonical_residue ho hd b, zero_mul,
    zero_mul, zero_mul, one_mul, sub_zero, zero_sub, neg_eq_zero] at hres
  exact (one_ne_zero hres).elim

end Translation

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.xlate_mem
#print axioms StabilizerFlatness.Binary.Translation.canonical_sign
