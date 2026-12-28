import StabilizerFlatness.GraphDecoder
import StabilizerFlatness.LemmaS27

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ} {B : Type*}

/-- Divisibility of all decoded entries in the nonvertical classes lifts
to divisibility by η² within the lattice, by S2.7 and the pairing criterion. -/
theorem graph_descent (hn : 1 ≤ n) (F : DecodedSpread n B) [Fintype B]
    {g : Bits n → G} (hg : g ∈ lattice n)
    (hd : ∀ j y, (2 : G) ∣ decG (F.matrix j) g y) :
    ∃ v ∈ lattice n, ∀ x, g x = η ^ 2 * v x := by
  apply (pairing_criterion g 2).mp
  intro f hf
  rw [← F.generation hn, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  have he : innerG (∑ a, c a • F.generators a) g =
      ∑ a, star (c a) * innerG (F.generators a) g := by
    simp only [innerG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [he, pow_add]
  refine Finset.dvd_sum fun ⟨j,y⟩ _ => dvd_mul_of_dvd_right ?_ _
  change η ^ n * η ^ 2 ∣ innerG (graph (F.matrix j) y) g
  rw [← decG_spec _ hg]
  exact mul_dvd_mul (dvd_refl _) (dvd_trans (show η ^ 2 ∣ (2 : G) from ⟨-ii, by decide⟩) (hd j y))

private def reset (s : Finset (Fin n)) (x : Bits n) : Bits n :=
  fun k => if k ∈ s then 0 else x k

private theorem weighted_bit_mem (j : Fin n) :
    (fun x : Bits n => bitMon 1 (x j)) ∈ lattice n := by
  have he : (fun x : Bits n => bitMon 1 (x j)) = monomial (Pi.single j 1) := by
    funext x
    unfold monomial
    rw [Finset.prod_eq_single j]
    · rw [Pi.single_eq_same]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk, bitMon]
    · simp
  rw [he]
  exact lattice_monomial _

/-- Restriction to any coordinate face through zero preserves the lattice. -/
private theorem reset_mem {v : Bits n → G} (hv : v ∈ lattice n) (s : Finset (Fin n)) :
    (fun x => v (reset s x)) ∈ lattice n := by
  unfold lattice at hv
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    refine lattice_prod (fun j x => bitMon (t j) (reset s x j)) ?_
    intro j
    by_cases ht : t j = 0
    · simp only [ht, bitMon, if_true]
      exact lattice_one n
    by_cases hj : j ∈ s
    · simp only [reset, if_pos hj, bitMon, if_neg ht, if_true]
      exact (lattice n).zero_mem
    · have ht' : t j = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ ht
      simp only [reset, if_neg hj, ht']
      exact weighted_bit_mem j
  | zero => exact (lattice n).zero_mem
  | add _ _ _ _ ih ik => exact (lattice n).add_mem ih ik
  | smul c _ _ ih => exact (lattice n).smul_mem c ih

/-- On the slice where bit j is one, flipping that bit sets it to zero.
Multiplying the difference quotient by the weighted bit selects this slice. -/
private theorem reset_step (z : Bits n → G) (j : Fin n)
    (hd : ∃ v ∈ lattice n, ∀ x, z x - z (x + Pi.single j 1) = η ^ 2 * v x) :
    ∃ w ∈ lattice n, ∀ x, z x - z (reset {j} x) = η * w x := by
  obtain ⟨v, hv, he⟩ := hd
  refine ⟨_, lattice_mul (weighted_bit_mem j) hv, ?_⟩
  intro x
  rw [Pi.mul_apply]
  by_cases hj : x j = 0
  · have hr : reset {j} x = x := by
      funext k
      by_cases hk : k = j <;> simp [reset, hk, hj]
    simp [hr, bitMon, hj]
  · have hr : reset {j} x = x + Pi.single j 1 := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [reset, Finset.mem_singleton, if_true, Pi.add_apply, Pi.single_eq_same]
        exact (show ∀ a : ZMod 2, a ≠ 0 → 0 = a + 1 by decide) _ hj
      · simp [reset, hk]
    simp [hr, he x, bitMon, hj, sq, mul_assoc]

/-- Translation descent for single-bit flips. Successive restrictions to
coordinate faces telescope to evaluation at zero. -/
theorem lattice_descent_single {z : Bits n → G} (ho : residue (z 0) = 1)
    (hd : ∀ j : Fin n, ∃ v ∈ lattice n, ∀ x, z x - z (x + Pi.single j 1) = η ^ 2 * v x) :
    ∃ v ∈ lattice n, ∀ x, z x - 1 = η * v x := by
  have hr (s : Finset (Fin n)) : ∃ v ∈ lattice n, ∀ x, z x - z (reset s x) = η * v x := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, (lattice n).zero_mem, ?_⟩
      intro x
      have h0 : reset ∅ x = x := by funext k; simp [reset]
      simp [h0]
    | @insert j s _ ih =>
      obtain ⟨v, hv, he⟩ := ih
      obtain ⟨w, hw, hw'⟩ := reset_step z j (hd j)
      refine ⟨_, (lattice n).add_mem hv (reset_mem hw s), ?_⟩
      intro x
      have hs : reset (insert j s) x = reset {j} (reset s x) := by
        funext k
        by_cases hk : k = j <;> simp [reset, hk]
      rw [hs, Pi.add_apply, mul_add, ← he, ← hw']
      ring
  obtain ⟨v, hv, he⟩ := hr Finset.univ
  have hc : η ∣ z 0 - 1 := (residue_eq_zero_iff _).mp (by rw [map_sub, ho, map_one, sub_self])
  obtain ⟨c, hc⟩ := hc
  refine ⟨v + c • (1 : Bits n → G), (lattice n).add_mem hv
    ((lattice n).smul_mem c (lattice_one n)), ?_⟩
  intro x
  have h0 : reset Finset.univ x = 0 := by funext k; simp [reset]
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, mul_add, ← he, ← hc, h0]
  ring

theorem lattice_descent {z : Bits n → G} (_hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hd : ∀ a : Bits n, ∃ v ∈ lattice n, ∀ x, z x - z (x + a) = η ^ 2 * v x) :
    ∃ v ∈ lattice n, ∀ x, z x - 1 = η * v x :=
  lattice_descent_single ho (fun j => hd (Pi.single j 1))

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.graph_descent
#print axioms StabilizerFlatness.Binary.lattice_descent_single
#print axioms StabilizerFlatness.Binary.lattice_descent
