import StabilizerFlatness.Lattice

namespace StabilizerFlatness.Binary

set_option autoImplicit false

namespace GateLattice

variable {n : ℕ}

private theorem coord_mem (j : Fin n) :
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

private theorem bit_mem (j : Fin n) (b : ZMod 2 → G) (c d : G)
    (h : ∀ u, b u = c + d * bitMon 1 u) : (fun x : Bits n => b (x j)) ∈ lattice n := by
  have he : (fun x : Bits n => b (x j)) =
      c • (1 : Bits n → G) + d • (fun x => bitMon 1 (x j)) := by
    funext x
    simp only [h, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.one_apply, mul_one]
  rw [he]
  exact (lattice n).add_mem ((lattice n).smul_mem c (lattice_one n))
    ((lattice n).smul_mem d (coord_mem j))

/-- Factor off a single bit and leave a monomial independent of that bit. -/
private theorem split_monomial (j : Fin n) (t x : Bits n) (b : ZMod 2) :
    monomial t (Function.update x j b) =
      bitMon (t j) b * monomial (Function.update t j 0) x := by
  unfold monomial
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => bitMon (t i) (Function.update x j b i)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun i => bitMon (Function.update t j 0 i) (x i)) (Finset.mem_univ j),
    Function.update_self, Function.update_self, show bitMon 0 (x j) = 1 by simp [bitMon], one_mul]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
      Function.update_of_ne (Finset.mem_erase.mp hi).1])

private def hBit (s b : ZMod 2) : G :=
  if s = 0 then (if b = 0 then star η else 0) else signBit b

private theorem hBit_mem (j : Fin n) (s : ZMod 2) :
    (fun x : Bits n => hBit s (x j)) ∈ lattice n :=
  bit_mem j (hBit s) (if s = 0 then star η else 1) (if s = 0 then ii else -star η)
    ((show ∀ t b : ZMod 2, hBit t b = (if t = 0 then star η else 1) +
      (if t = 0 then ii else -star η) * bitMon 1 b by decide) s)

/-- Exact H′ on a single bit, with the denominator cleared in the Gaussian ring. -/
theorem hadamard_integral (j : Fin n) {f : Bits n → G} (hf : f ∈ lattice n) :
    ∃ g ∈ lattice n, ∀ x, η * g x = f (Function.update x j 0) +
      signBit (x j) * f (Function.update x j 1) := by
  unfold lattice at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    refine ⟨_, lattice_mul (hBit_mem j (t j)) (lattice_monomial (Function.update t j 0)), ?_⟩
    intro x
    have he : ∀ s b : ZMod 2,
        η * hBit s b = bitMon s 0 + signBit b * bitMon s 1 := by decide
    rw [Pi.mul_apply, ← mul_assoc, he, split_monomial, split_monomial, add_mul, mul_assoc]
  | zero => exact ⟨_, (lattice n).zero_mem, by simp⟩
  | add f g _ _ ih ik =>
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨v, hv, hk⟩ := ik
    refine ⟨u + v, (lattice n).add_mem hu hv, ?_⟩
    intro x
    simp only [Pi.add_apply, mul_add, he, hk]
    ring
  | smul c f _ ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨c • u, (lattice n).smul_mem c hu, ?_⟩
    intro x
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm η c, he]
    ring

/-- Bit substitution for a CNOT with control j and target k. -/
def flip (j k : Fin n) (x : Bits n) : Bits n :=
  fun i => if i = k then x k + x j else x i

theorem flip_twice {j k : Fin n} (hjk : j ≠ k) (x : Bits n) : flip j k (flip j k x) = x := by
  funext i
  by_cases hi : i = k
  · subst i
    simp only [flip, if_true, if_neg hjk, add_assoc,
      show ∀ u : ZMod 2, u + u = 0 by decide, add_zero]
  · simp [flip, hi]

/-- The lifted exclusive-or polynomial has integral weighted coefficients. -/
private theorem xor_mem (j k : Fin n) :
    (fun x : Bits n => bitMon 1 (x k + x j)) ∈ lattice n := by
  let a (i : Fin n) (x : Bits n) := bitMon 1 (x i)
  have he : (fun x : Bits n => bitMon 1 (x k + x j)) =
      a k + a j - star η • (a k * a j) := by
    funext x
    exact (show ∀ u v : ZMod 2, bitMon 1 (u + v) =
      bitMon 1 u + bitMon 1 v - star η * (bitMon 1 u * bitMon 1 v) by decide) (x k) (x j)
  rw [he]
  exact (lattice n).sub_mem ((lattice n).add_mem (coord_mem k) (coord_mem j))
    ((lattice n).smul_mem _ (lattice_mul (coord_mem k) (coord_mem j)))

theorem flip_mem (j k : Fin n) {f : Bits n → G} (hf : f ∈ lattice n) :
    (fun x => f (flip j k x)) ∈ lattice n := by
  unfold lattice at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    refine lattice_prod (fun i x => bitMon (t i) (flip j k x i)) ?_
    intro i
    rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) (t i) with ht | ht
    · simp only [ht, bitMon, if_true]
      exact lattice_one n
    · by_cases hi : i = k
      · simp only [ht, flip, if_pos hi]
        exact xor_mem j k
      · simp only [ht, flip, if_neg hi]
        exact coord_mem i
  | zero => exact (lattice n).zero_mem
  | add _ _ _ _ ih ik => exact (lattice n).add_mem ih ik
  | smul c _ _ ih => exact (lattice n).smul_mem c ih

/-- The preimage under H′ is obtained by applying H′ again and multiplying
by i. Both the postimage and the preimage have integral lattice coordinates. -/
theorem hadamard_preimage (j : Fin n) {f : Bits n → G} (hf : f ∈ lattice n) :
    ∃ g ∈ lattice n, ∀ x, η * f x = g (Function.update x j 0) +
      signBit (x j) * g (Function.update x j 1) := by
  obtain ⟨g, hg, he⟩ := hadamard_integral j hf
  refine ⟨ii • g, (lattice n).smul_mem ii hg, ?_⟩
  intro x
  apply mul_left_cancel₀ eta_ne_zero
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, eta_sq, mul_add, mul_left_comm η ii, he,
    mul_left_comm η (signBit _), mul_left_comm η ii, he]
  simp only [Function.update_self, Function.update_idem, show signBit 0 = 1 by decide,
    show signBit 1 = -1 by decide]
  rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) (x j) with hj | hj
  · have hx : Function.update x j 0 = x := by rw [← hj, Function.update_eq_self]
    rw [hx, hj, show signBit 0 = 1 by decide]
    ring
  · have hx : Function.update x j 1 = x := by rw [← hj, Function.update_eq_self]
    rw [hx, hj, show signBit 1 = -1 by decide]
    ring

private theorem phase_mem (j : Fin n) :
    (fun x : Bits n => diagPhase (x j)) ∈ lattice n :=
  bit_mem j diagPhase 1 ii (by decide)

/-- The Gaussian lattice as a set of complex amplitudes. -/
def complexLattice (n : ℕ) : Set (Bits n → ℂ) :=
  {ψ | ∃ f ∈ lattice n, ∀ x, ψ x = GaussianInt.toComplex (f x)}

/-- The two indices of CNOT are its control and target, respectively. -/
inductive Gate (n : ℕ)
  | H' (j : Fin n)
  | S (j : Fin n)
  | CNOT (j k : Fin n) (distinct : j ≠ k)

/-- Exact complex actions, on arbitrary ket amplitudes. -/
noncomputable def act : Gate n → (Bits n → ℂ) → Bits n → ℂ
  | .H' j, ψ, x =>
    (ψ (Function.update x j 0) + GaussianInt.toComplex (signBit (x j)) *
      ψ (Function.update x j 1)) / GaussianInt.toComplex η
  | .S j, ψ, x => GaussianInt.toComplex (diagPhase (x j)) * ψ x
  | .CNOT j k _, ψ, x => ψ (flip j k x)

private theorem hadamard_embed (j : Fin n) {f g : Bits n → G}
    (he : ∀ x, η * g x = f (Function.update x j 0) +
      signBit (x j) * f (Function.update x j 1)) (x : Bits n) :
    act (.H' j) (fun y => GaussianInt.toComplex (f y)) x = GaussianInt.toComplex (g x) := by
  have hη : GaussianInt.toComplex η ≠ 0 := fun h =>
    eta_ne_zero (GaussianInt.toComplex_injective (h.trans (map_zero _).symm))
  rw [act, div_eq_iff_mul_eq hη, mul_comm, ← map_mul, he, map_add, map_mul]

/-- Each of the three generators maps the embedded lattice onto itself. -/
theorem gate_image (u : Gate n) : act u '' complexLattice n = complexLattice n := by
  ext ψ
  constructor
  · rintro ⟨φ, ⟨f, hf, he⟩, rfl⟩
    have hφ : φ = fun y => GaussianInt.toComplex (f y) := funext he
    rw [hφ]
    cases u with
    | H' j =>
      obtain ⟨g, hg, hg'⟩ := hadamard_integral j hf
      exact ⟨g, hg, hadamard_embed j hg'⟩
    | S j =>
      refine ⟨_, lattice_mul (phase_mem j) hf, ?_⟩
      intro x
      rw [act, Pi.mul_apply, map_mul]
    | CNOT j k _ => exact ⟨_, flip_mem j k hf, fun _ => rfl⟩
  · rintro ⟨f, hf, he⟩
    cases u with
    | H' j =>
      obtain ⟨g, hg, hg'⟩ := hadamard_preimage j hf
      exact ⟨_, ⟨g, hg, fun _ => rfl⟩, funext fun x => (hadamard_embed j hg' x).trans (he x).symm⟩
    | S j =>
      refine ⟨_, ⟨_, lattice_mul (lattice_star (phase_mem j)) hf, fun _ => rfl⟩, ?_⟩
      funext x
      rw [act, he, Pi.mul_apply, Pi.star_apply, ← map_mul, ← mul_assoc,
        show ∀ b : ZMod 2, diagPhase b * star (diagPhase b) = 1 by decide, one_mul]
    | CNOT j k hjk =>
      refine ⟨_, ⟨_, flip_mem j k hf, fun _ => rfl⟩, ?_⟩
      funext x
      rw [act, he, flip_twice hjk]

/-- Gates in a list are applied in their listed order. -/
noncomputable def run : List (Gate n) → (Bits n → ℂ) → Bits n → ℂ
  | [], ψ => ψ
  | u :: us, ψ => run us (act u ψ)

/-- Clifford invariance of the common lattice for every finite word in
the specified generators, including their fixed global phase conventions. -/
theorem gate_word_lattice (us : List (Gate n)) :
    run us '' complexLattice n = complexLattice n := by
  induction us with
  | nil => exact Set.image_id _
  | cons u us ih =>
    change (fun ψ => run us (act u ψ)) '' complexLattice n = _
    rw [← Set.image_image, gate_image, ih]

end GateLattice

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.GateLattice.hadamard_integral
#print axioms StabilizerFlatness.Binary.GateLattice.gate_image
#print axioms StabilizerFlatness.Binary.GateLattice.gate_word_lattice
