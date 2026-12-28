import StabilizerFlatness.PrimeOverlap

namespace StabilizerFlatness.Prime
open scoped ComplexConjugate Classical
set_option autoImplicit false

variable {p n : ℕ} [Fact p.Prime]

local notation "X" => Labels (Fin n) p
local notation "V" => PhaseSpace (Fin n) p
local notation "ω" => primeRoot p

private theorem uncentered_overlap (ψ : X → ℂ) (v w : V) :
    (∑ x, conj (displace ω v ψ x) * displace ω w ψ x) =
      phaseValue ω (-coordinateDot v.2 (w-v).1) * uncentered ψ (w-v) := by
  have hω := primeRoot_primitive p
  rw [← Equiv.sum_comp (Equiv.addRight w.1)
    (fun x => conj (displace ω v ψ x) * displace ω w ψ x),
    uncentered, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hc : -coordinateDot v.2 (x + (w-v).1) + coordinateDot w.2 x =
      -coordinateDot v.2 (w-v).1 + coordinateDot (w-v).2 x := by
    simp only [coordinateDot, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp := congrArg (phaseValue ω) hc
  rw [phaseValue_add (Fact.out : p.Prime).pos hω, phaseValue_add (Fact.out : p.Prime).pos hω] at hp
  change conj (displace ω v ψ (x+w.1)) * displace ω w ψ (x+w.1) = _
  unfold displace pureKernel
  rw [add_sub_cancel_right, add_sub_assoc, map_mul, phaseValue_conj hω]
  calc
    _ = (phaseValue ω (-coordinateDot v.2 (x + (w-v).1)) * phaseValue ω (coordinateDot w.2 x)) *
          ψ x * conj (ψ (x + (w-v).1)) := by simp only [Prod.fst_sub]; ring
    _ = _ := by rw [hp]; ring

/-- A unit joint eigenvector belongs to an orthonormal joint basis.
Uncentered Weyl operators work uniformly, including characteristic two. -/
theorem stabilizerState_iff_joint_all {ψ : X → ℂ} (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔ IsStabilizer ω 0 ψ := by
  constructor
  · rintro ⟨L,b,hl,_,hj,i,hi⟩
    rw [← hi]
    exact (isStabilizer_iff_lagrangian _ _ _).mpr ⟨L,hl,hj i⟩
  · intro hs
    obtain ⟨L,hl,he⟩ := (isStabilizer_iff_lagrangian _ _ _).mp hs
    have hω := primeRoot_primitive p
    obtain ⟨r,hr0,hr⟩ := exists_representatives L.toAddSubgroup (lagrangian_card hl)
    refine ⟨L,fun i => displace ω (r i) ψ,hl,?_,?_,0,?_⟩
    · intro i k
      by_cases hik : i = k
      · subst k
        rw [if_pos rfl]
        exact displace_norm hω hψ (r i)
      · rw [if_neg hik, uncentered_overlap, vanish_off hψ hl he _ (hr i k (Ne.symm hik)), mul_zero]
    · intro i v hv
      obtain ⟨_,hc⟩ := he v hv
      exact displace_eigen hω hc (r i)
    · change displace ω (r 0) ψ = ψ
      rw [hr0, displace_zero]

/-- The pure modulations in the given block. -/
private def vertical (L : AddSubgroup V) : AddSubgroup X where
  carrier := {z | (0,z) ∈ L}
  zero_mem' := L.zero_mem
  add_mem' := by
    intro z t hz ht
    change (0,z+t) ∈ L
    simpa using L.add_mem (show (0,z) ∈ L from hz) (show (0,t) ∈ L from ht)
  neg_mem' := by
    intro z hz
    change (0,-z) ∈ L
    simpa using L.neg_mem (show (0,z) ∈ L from hz)

private def perp (K : AddSubgroup X) : Set X :=
  {x | ∀ z ∈ K, coordinateDot z x = 0}

/-- Orthogonality of the coordinate characters counts the annihilator. -/
private theorem card_perp (K : AddSubgroup X) :
    Fintype.card (↥(perp K) × ↥K) = Fintype.card X := by
  have hp := (Fact.out : p.Prime).pos
  have hω := primeRoot_primitive p
  have hsum (x : X) : (∑ z : K, phaseValue ω (coordinateDot z.val x)) =
      if x ∈ perp K then (Fintype.card K : ℂ) else 0 := by
    let χ := (coordinateCharacter hp hω x).compAddMonoidHom K.subtype
    have ht : χ = 0 ↔ x ∈ perp K := by
      constructor
      · intro h z hz
        apply phaseValue_injective hω
        rw [phaseValue_zero]
        exact DFunLike.congr_fun h ⟨z,hz⟩
      · intro h
        ext z
        change phaseValue ω (coordinateDot z.val x) = 1
        rw [h z z.property, phaseValue_zero]
    change ∑ z, χ z = _
    rw [AddChar.sum_eq_ite]
    simp only [ht]
  have hcomm (z x : X) : coordinateDot z x = coordinateDot x z := by
    simp [coordinateDot, mul_comm]
  have hsum' (z : K) : (∑ x : X, phaseValue ω (coordinateDot z.val x)) =
      if z = 0 then (Fintype.card X : ℂ) else 0 := by
    simp_rw [hcomm z.val]
    rw [sum_coordinateCharacter hp hω]
    simp
  apply Nat.cast_injective (R := ℂ)
  calc
    _ = ∑ _x : perp K, (Fintype.card K : ℂ) := by simp [Fintype.card_prod]
    _ = ∑ x : X, ∑ z : K, phaseValue ω (coordinateDot z.val x) := by
      symm
      apply Finset.sum_congr_set (perp K)
      · intro x hx; rw [hsum, if_pos hx]
      · intro x hx; rw [hsum, if_neg hx]
    _ = _ := by rw [Finset.sum_comm]; simp [hsum']

/-- The position component lies in the annihilator, and the difference
between two momentum components over a fixed position is vertical. -/
private theorem block_embedding (L : AddSubgroup V)
    (h : ∀ v ∈ L, ∀ w ∈ L, symp v w = 0) :
    ∃ e : L → ↥(perp (vertical L)) × ↥(vertical L), Function.Injective e ∧
      ∀ v : L, (e v).1.val = v.val.1 := by
  have hr (x : X) : ∃ t : X, ∀ y, (x,y) ∈ L → (x,t) ∈ L := by
    by_cases hx : ∃ y, (x,y) ∈ L
    · obtain ⟨t,ht⟩ := hx
      exact ⟨t,fun _ _ => ht⟩
    · exact ⟨0,fun y hy => (hx ⟨y,hy⟩).elim⟩
  choose r hr' using hr
  have hs (v : L) : v.val.1 ∈ perp (vertical L) := by
    intro z hz
    simpa [symp, coordinateDot] using h (0,z) hz v v.property
  have ht (v : L) : v.val.2 - r v.val.1 ∈ vertical L := by
    change (0,v.val.2 - r v.val.1) ∈ L
    have he : (0,v.val.2 - r v.val.1) = v.val - (v.val.1,r v.val.1) :=
      Prod.ext (sub_self _).symm rfl
    rw [he]
    exact L.sub_mem v.property (hr' _ v.val.2 v.property)
  refine ⟨fun v => (⟨_,hs v⟩,⟨_,ht v⟩),?_,fun _ => rfl⟩
  intro v w he
  have hx : v.val.1 = w.val.1 := congrArg (fun u => u.1.val) he
  have hz : v.val.2 - r v.val.1 = w.val.2 - r w.val.1 := congrArg (fun u => u.2.val) he
  rw [hx] at hz
  exact Subtype.ext (Prod.ext hx (by simpa using congrArg (· + r w.val.1) hz))

theorem isotropic_bound (L : AddSubgroup V) (h : ∀ v ∈ L, ∀ w ∈ L, symp v w = 0) :
    Nat.card L ≤ Fintype.card X := by
  obtain ⟨e,hi,_⟩ := block_embedding L h
  rw [Nat.card_eq_fintype_card, ← card_perp (vertical L)]
  exact Fintype.card_le_of_injective e hi

/-- A full isotropic block has one-dimensional joint eigenspaces. No
normalization or nonzero assumption is required for the two vectors. -/
theorem joint_unique (L : AddSubgroup V) (hc : Nat.card L = Fintype.card X)
    (h : ∀ v ∈ L, ∀ w ∈ L, symp v w = 0)
    (f g : X → ℂ) (he : ∀ v ∈ L, ∃ c : ℂ, EigenAt ω 0 f v c ∧ EigenAt ω 0 g v c) :
    ∀ x y, f x * g y = f y * g x := by
  obtain ⟨e,hi,hr⟩ := block_embedding L h
  rw [Nat.card_eq_fintype_card, ← card_perp (vertical L)] at hc
  have hs := ((Fintype.bijective_iff_injective_and_card e).mpr ⟨hi,hc⟩).surjective
  have hω := primeRoot_primitive p
  have hpos (x y : X) (hn : f x * g y ≠ 0) : f x * g y = f y * g x := by
    have hk : y - x ∈ perp (vertical L) := by
      intro z hz
      obtain ⟨c,hf,hg⟩ := he (0,z) hz
      have hf' := hf x
      have hg' := hg y
      have h0 : scaled 0 (0 : X) = 0 := by funext i; exact zero_mul _
      simp only [h0,add_zero] at hf' hg'
      have hx := mul_right_cancel₀ (left_ne_zero_of_mul hn) hf'
      have hy := mul_right_cancel₀ (right_ne_zero_of_mul hn) hg'
      have hd := phaseValue_injective hω (hy.trans hx.symm)
      simpa only [coordinateDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        using sub_eq_zero.mpr hd
    obtain ⟨v,hv⟩ := hs (⟨_,hk⟩,0)
    have hv' : v.val.1 = y - x := (hr v).symm.trans (congrArg (fun u => u.1.val) hv)
    obtain ⟨c,hf,hg⟩ := he v v.property
    have hf' := hf x
    have hg' := hg x
    rw [show x + v.val.1 = y by rw [hv']; abel] at hf' hg'
    apply mul_left_cancel₀ (phaseValue_ne_zero hω (coordinateDot v.val.2 (x + scaled 0 v.val.1)))
    rw [← mul_assoc, hf', mul_left_comm _ (f y), hg']
    ring
  intro x y
  by_cases hx : f x * g y = 0
  · by_cases hy : f y * g x = 0
    · exact hx.trans hy.symm
    · exact (hpos y x hy).symm
  · exact hpos x y hx

end StabilizerFlatness.Prime

#print axioms StabilizerFlatness.Prime.stabilizerState_iff_joint_all
#print axioms StabilizerFlatness.Prime.isotropic_bound
#print axioms StabilizerFlatness.Prime.joint_unique
