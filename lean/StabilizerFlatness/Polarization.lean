import StabilizerFlatness.Walsh

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

/-- Split the complete product into its diagonal and two entries per
unordered pair of distinct coordinates. -/
private theorem pair_product (E : Fin n → Fin n → G) :
    (∏ j, ∏ k, E j k) =
      (∏ j, E j j) * ∏ j, ∏ k, if j < k then E j k * E k j else 1 := by
  let A (j k : Fin n) := if j < k then E j k else 1
  let B (j k : Fin n) := if j < k then E k j else 1
  have splitEntry (j k : Fin n) :
      E j k = (if j = k then E j k else 1) * (A j k * B k j) := by
    rcases lt_trichotomy j k with h | h | h
    · simp [A, B, h, h.ne, h.not_gt]
    · subst k
      simp [A, B]
    · simp [A, B, h, h.ne', h.not_gt]
  have splitPair (j k : Fin n) :
      (if j < k then E j k * E k j else 1) =
        A j k * B j k := by
    by_cases h : j < k <;> simp [A, B, h]
  calc
    _ = ∏ j, ∏ k, (if j = k then E j k else 1) * (A j k * B k j) := by
      apply Finset.prod_congr rfl
      intro j _
      exact Finset.prod_congr rfl (fun k _ => splitEntry j k)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq, splitPair]
      rw [Finset.prod_comm (f := fun j k => B k j)]

private theorem sign_sum (s : Finset (Fin n)) (f : Fin n → ZMod 2) :
    signBit (∑ k ∈ s, f k) = ∏ k ∈ s, signBit (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, signBit_add, ih]

private theorem walsh_matrix (M : BinMat n) (h x : Bits n) :
    walsh (M.mulVec h) x =
      (∏ j, signBit (M j j * h j * x j)) *
      ∏ j, ∏ k, if j < k then
        signBit (M j k * h k * x j) * signBit (M k j * h j * x k) else 1 := by
  unfold walsh Matrix.mulVec dotProduct
  simp only [Finset.sum_mul, sign_sum]
  exact pair_product (fun j k => signBit (M j k * h k * x j))

private theorem diag_add :
    ∀ m b c : ZMod 2, diagPhase (m * (c + b)) =
      diagPhase (m * b) * diagPhase (m * c) * signBit (m * b * c) := by
  decide

private theorem offdiag_add (M : BinMat n) (hs : ∀ j k, M j k = M k j)
    (h x : Bits n) (j k : Fin n) :
    (if j < k then signBit (M j k * (x j + h j) * (x k + h k)) else 1) =
      (if j < k then signBit (M j k * h j * h k) else 1) *
      (if j < k then signBit (M j k * x j * x k) else 1) *
      (if j < k then signBit (M j k * h k * x j) * signBit (M k j * h j * x k) else 1) := by
  by_cases hjk : j < k
  · simp only [if_pos hjk, hs k j, ← signBit_add]
    congr 1
    ring
  · simp [hjk]

/-- Polarization of the binary quadratic phase. A diagonal bit gives the
extra sign from addition modulo two. Each off-diagonal pair gives the two
mixed terms of the symmetric bilinear form. -/
theorem chirp_add (M : BinMat n) (hs : ∀ j k, M j k = M k j) (h x : Bits n) :
    chirp M (x + h) = chirp M h * chirp M x * walsh (M.mulVec h) x := by
  simp only [chirp, Pi.add_apply, diag_add, offdiag_add M hs h x,
    Finset.prod_mul_distrib, walsh_matrix]
  ac_rfl

/-- Adding a linear Walsh phase leaves the polarization unchanged. -/
theorem graph_add (M : BinMat n) (hs : ∀ j k, M j k = M k j) (y h x : Bits n) :
    graph M y (x + h) = graph M y h * graph M y x * walsh (M.mulVec h) x := by
  have hw : walsh y (x + h) = walsh y x * walsh y h := by
    simp only [walsh, Pi.add_apply, mul_add, signBit_add, Finset.prod_mul_distrib]
  unfold graph
  rw [chirp_add M hs, hw]
  ac_rfl

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.chirp_add
#print axioms StabilizerFlatness.Binary.graph_add
