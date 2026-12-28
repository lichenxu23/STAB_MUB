import StabilizerFlatness.Lattice

namespace StabilizerFlatness.Binary

set_option autoImplicit false
variable {n : ℕ}

private theorem coord_selector (j : Fin n) (b : ZMod 2) :
    (fun x : Bits n => if x j = b then η else 0) ∈ lattice n := by
  let t : Bits n := Pi.single j 1
  have he (x : Bits n) : monomial t x = if x j = 0 then 0 else η := by
    unfold monomial
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [bitMon, t]
    · intro i _ hi
      simp [t, Pi.single_eq_of_ne hi, bitMon]
  by_cases hb : b = 0
  · subst b
    have h : (fun x : Bits n => if x j = 0 then η else 0) =
        η • (1 : Bits n → G) - monomial t := by
      funext x
      by_cases hx : x j = 0 <;> simp [he, hx]
    rw [h]
    exact (lattice n).sub_mem ((lattice n).smul_mem η (lattice_one n)) (lattice_monomial t)
  · have h : (fun x : Bits n => if x j = b then η else 0) = monomial t := by
      funext x
      rw [he]
      exact (show ∀ u v : ZMod 2, v ≠ 0 →
        (if u = v then η else 0) = (if u = 0 then 0 else η) by decide) _ _ hb
    rw [h]
    exact lattice_monomial t

/-- In characteristic two, closure under sums of three points is the
affine closure condition for a nonempty set. -/
def AffineBits (s : Finset (Bits n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + y + z ∈ s

/-- A nonconstant coordinate bisects an affine bit set. Translation by
the difference of two points on opposite sides swaps the two halves. -/
private theorem coord_bisect {s : Finset (Bits n)} (hs : AffineBits s)
    {u v : Bits n} (hu : u ∈ s) (hv : v ∈ s) (j : Fin n) (hj : v j ≠ u j) :
    s.card = (s.filter (fun x => x j = u j)).card * 2 := by
  have hi (x : Bits n) : x + u + v + u + v = x := by
    funext i
    exact (show ∀ a b c : ZMod 2, a + b + c + b + c = a by decide) _ _ _
  have h : (s.filter (fun x => x j = u j)).card =
      (s.filter (fun x => ¬ x j = u j)).card := by
    apply Finset.card_bij' (fun x _ => x + u + v) (fun x _ => x + u + v)
    · intro x hx
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hs x hx u hu v hv, ?_⟩
      exact (show ∀ a b c : ZMod 2, c ≠ b → a = b → a + b + c ≠ b by decide) _ _ _ hj he
    · intro x hx
      obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hs x hx u hu v hv, ?_⟩
      exact (show ∀ a b c : ZMod 2, c ≠ b → a ≠ b → a + b + c = b by decide) _ _ _ hj he
    · exact fun x _ => hi x
    · exact fun x _ => hi x
  rw [mul_two]
  exact (Finset.filter_card_add_filter_neg_card_eq_card (s := s) (fun x : Bits n => x j = u j)).symm.trans
    (congrArg (_ + ·) h.symm)

/-- Repeatedly bisecting the support counts it and constructs a lattice
test vector at the same time. Its only contribution on the support is
the prescribed point multiplied by η to the power of the dimension. -/
theorem affine_selector (s : Finset (Bits n)) (hs : AffineBits s) {u : Bits n} (hu : u ∈ s) :
    ∃ (r : ℕ) (t : Bits n → G), s.card = 2 ^ r ∧ t ∈ lattice n ∧
      t u = η ^ r ∧ (∀ x ∈ s, x ≠ u → t x = 0) ∧ (∀ x, t x = 0 ∨ t x = η ^ r) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ x ∈ s, x = u
    · have he : s = {u} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨h x, fun hx => hx.symm ▸ hu⟩
      refine ⟨0, 1, by rw [he, Finset.card_singleton, pow_zero], lattice_one n, ?_, ?_, ?_⟩
      · simp
      · exact fun x hx hne => (hne (h x hx)).elim
      · simp
    push Not at h
    obtain ⟨v, hv, hne⟩ := h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    let S := s.filter (fun x => x j = u j)
    have hsub : S ⊂ s := Finset.filter_ssubset.mpr ⟨v, hv, hj⟩
    have hA : AffineBits S := by
      intro x hx y hy z hz
      obtain ⟨hx, h1⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, h2⟩ := Finset.mem_filter.mp hy
      obtain ⟨hz, h3⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hs x hx y hy z hz, ?_⟩
      simp only [Pi.add_apply, h1, h2, h3]
      exact (show ∀ a : ZMod 2, a + a + a = a by decide) _
    obtain ⟨r, t, hcard, ht, htu, ht0, htval⟩ :=
      ih S hsub hA (Finset.mem_filter.mpr ⟨hu, rfl⟩)
    refine ⟨r + 1, t * (fun x => if x j = u j then η else 0), ?_,
      lattice_mul ht (coord_selector j (u j)), ?_, ?_, ?_⟩
    · rw [coord_bisect hs hu hv j hj, pow_succ, ← hcard]
    · simp [htu, pow_succ]
    · intro x hx hne'
      by_cases hxu : x j = u j
      · rw [Pi.mul_apply, ht0 x (Finset.mem_filter.mpr ⟨hx, hxu⟩) hne', zero_mul]
      · simp [hxu]
    · intro x
      rcases htval x with he | he <;> by_cases hxu : x j = u j <;> simp [he, hxu, pow_succ]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.affine_selector
