import StabilizerFlatness.Canonical

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

private theorem raw_idem (t x : Bits n) : rawMonomial t x * rawMonomial t x = rawMonomial t x := by
  unfold rawMonomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (show ∀ b : ZMod 2, (b.val : G) * b.val = b.val by decide) _

/-- If all coordinates of a lattice vector are even, its square lies in
twice the lattice. Every ordinary multilinear coefficient is even by finite
differences. The square of each individual term is that coefficient times
the term, and all cross terms have a factor of two. -/
theorem square_even_lattice (f : Bits n → G) (hf : f ∈ lattice n)
    (h : ∀ x, (2 : G) ∣ f x) :
    ∃ u ∈ lattice n, ∀ x, f x ^ 2 = 2 * u x := by
  let a (t : Bits n) := multilinearCoeff f t • rawMonomial t
  have ha (t : Bits n) : a t ∈ lattice n := by
    obtain ⟨b, hb⟩ := (lattice_iff_coeff_dvd f).mp hf t
    have he : a t = b • monomial t := by
      funext x
      simp only [a, Pi.smul_apply, smul_eq_mul, hb, rawMonomial, monomial_formula]
      ring
    rw [he]
    exact (lattice n).smul_mem _ (lattice_monomial _)
  have hd (t : Bits n) : (2 : G) ∣ multilinearCoeff f t := by
    unfold multilinearCoeff
    exact Finset.dvd_sum (fun x _ => dvd_mul_of_dvd_left (h x) _)
  have ht (t : Bits n) (x : Bits n) : (a t x) ^ 2 = multilinearCoeff f t * a t x := by
    simp only [a, Pi.smul_apply, smul_eq_mul, sq]
    rw [mul_mul_mul_comm, raw_idem, mul_assoc]
  have hs (s : Finset (Bits n)) : ∃ u ∈ lattice n, ∀ x, ((∑ t ∈ s, a t) x) ^ 2 = 2 * u x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, (lattice n).zero_mem, by simp⟩
    | @insert t s hts ih =>
      obtain ⟨u, hu, he⟩ := ih
      obtain ⟨d, hd'⟩ := hd t
      let g := ∑ j ∈ s, a j
      have hg : g ∈ lattice n := (lattice n).sum_mem (fun j _ => ha j)
      refine ⟨d • a t + a t * g + u,
        (lattice n).add_mem ((lattice n).add_mem ((lattice n).smul_mem d (ha t))
          (lattice_mul (ha t) hg)) hu, ?_⟩
      intro x
      rw [Finset.sum_insert hts]
      change (a t x + g x) ^ 2 = 2 * (d * a t x + a t x * g x + u x)
      have he' : g x ^ 2 = 2 * u x := he x
      rw [add_sq, ht, hd', he']
      ring
  have hf' : ∑ t, a t = f := multilinear_expansion f
  rw [← hf']
  exact hs Finset.univ

private theorem star_sub_even (z : G) : ∃ a : G, star z - z = 2 * a := by
  refine ⟨⟨0, -z.im⟩, ?_⟩
  ext <;> simp
  ring

/-- An odd Gaussian integer has odd squared norm. -/
theorem norm_odd (z : G) (ho : residue z = 1) :
    ∃ r : G, star z * z = 1 + 2 * r := by
  obtain ⟨a, ha⟩ := star_sub_even z
  have hd : η ∣ z - 1 := by rw [← residue_eq_zero_iff, map_sub, ho, map_one, sub_self]
  obtain ⟨b, hb⟩ := hd
  refine ⟨a * z + η * b + ii * b ^ 2, ?_⟩
  have he : star z = 2 * a + z := sub_eq_iff_eq_add.mp ha
  have hz : z = η * b + 1 := sub_eq_iff_eq_add.mp hb
  rw [he]
  calc
    _ = 2 * a * z + 1 + 2 * (η * b) + η ^ 2 * b ^ 2 := by rw [hz]; ring
    _ = _ := by rw [eta_sq]; ring

/-- Common coordinate residue modulo two suffices to show that the real
part is in the lattice. The odd norm is cancelled inside the lattice by
subtracting a suitable multiple of the original conjugate sum. -/
theorem real_lattice_of_mod_two (w : Bits n → G) (hw : w ∈ lattice n) (ho : residue (w 0) = 1)
    (he : ∀ x, star (w x) * w x = star (w 0) * w 0)
    (hc : ∀ x, (2 : G) ∣ w x - w 0) :
    ∃ f ∈ lattice n, ∀ x, w x + star (w x) = 2 * f x := by
  let c := w 0
  let d := fun x => w x - c
  have hd : d ∈ lattice n := by
    have hconst : (fun _ : Bits n => c) ∈ lattice n := by
      simpa only [Pi.smul_def, Pi.one_apply, smul_eq_mul, mul_one]
        using (lattice n).smul_mem c (lattice_one n)
    exact (lattice n).sub_mem hw hconst
  obtain ⟨u, hu, hs⟩ := square_even_lattice d hd hc
  obtain ⟨a, ha⟩ := star_sub_even c
  obtain ⟨r, hr⟩ := norm_odd c ho
  let v := u + c • w + (a * c) • (1 : Bits n → G)
  have hv : v ∈ lattice n :=
    (lattice n).add_mem ((lattice n).add_mem hu ((lattice n).smul_mem c hw))
      ((lattice n).smul_mem _ (lattice_one n))
  have hvx (x : Bits n) : 2 * v x = w x * (w x + star (w x)) := by
    change 2 * (u x + c * w x + a * c * 1) = _
    have hs' : (w x - c) ^ 2 = 2 * u x := hs x
    calc
      _ = (w x - c) ^ 2 + 2 * c * w x + (star c - c) * c := by rw [hs', ha]; ring
      _ = w x ^ 2 + star c * c := by ring
      _ = _ := by rw [show star c * c = star (w x) * w x from (he x).symm]; ring
  have hw' := lattice_star hw
  refine ⟨v * star w - r • (w + star w), (lattice n).sub_mem (lattice_mul hv hw')
    ((lattice n).smul_mem _ ((lattice n).add_mem hw hw')), ?_⟩
  intro x
  change _ = 2 * (v x * star (w x) - r * (w x + star (w x)))
  have hq : star (w x) * w x = 1 + 2 * r := (he x).trans hr
  symm
  calc
    _ = (2 * v x) * star (w x) - 2 * r * (w x + star (w x)) := by ring
    _ = (star (w x) * w x - 2 * r) * (w x + star (w x)) := by rw [hvx]; ring
    _ = _ := by rw [hq, add_sub_cancel_right, one_mul]

theorem real_lattice (w : Bits n → G) (hw : w ∈ lattice n) (ho : residue (w 0) = 1)
    (he : ∀ x, star (w x) * w x = star (w 0) * w 0)
    (hc : ∀ x, (4 : G) ∣ w x - w 0) :
    ∃ f ∈ lattice n, ∀ x, w x + star (w x) = 2 * f x :=
  real_lattice_of_mod_two w hw ho he (fun x => dvd_trans ⟨2, by decide⟩ (hc x))

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.square_even_lattice
#print axioms StabilizerFlatness.Binary.real_lattice_of_mod_two
#print axioms StabilizerFlatness.Binary.real_lattice
