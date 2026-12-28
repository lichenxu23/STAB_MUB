import StabilizerFlatness.TernaryFrameBases

namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0)

local notation "ω" => primeRoot 3

variable {n : ℕ} (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K)

local notation "X" => Labels (Fin n) 3
local notation "V" => PhaseSpace (Fin n) 3

/-- One distinct eigenlabel for each coordinate suffices. The subgroup of all
eigenlabels is isotropic, and Parseval bounds its cardinality. -/
theorem stabilizer_of_many_eigen {I : Type} [Finite I] (m : I → V)
    (hinj : Function.Injective m) (hcard : Nat.card I = Nat.card X)
    {ψ : X → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (he : ∀ i, ∃ c, EigenAt ω 0 ψ (m i) c) : IsStabilizerState ψ := by
  classical
  have hω := primeRoot_primitive 3
  have ha : (2 : ZMod 3) + 2 = 1 := by decide
  apply (stabilizerState_iff_joint_half ha hn).mpr
  apply (isStabilizer_centered_iff hω 2 ψ).mp
  let L := eigenLabels hω ha hn
  have hL (v) (hv : v ∈ L) : ∃ c, EigenAt ω 2 ψ v c := hv
  refine ⟨L, ?_, ?_, hL⟩
  · apply le_antisymm
    · let g (v : V) := Complex.normSq (expectation ω 2 ψ v)
      have hon (v : L) : g v.val = 1 := by
        obtain ⟨c, hc⟩ := hL v.val v.property
        obtain ⟨t, ht⟩ := eigen_phase hω ha hn hc
        dsimp only [g]
        rw [expectation_of_eigen ha hn hc, ← ht, phaseValue_normSq hω]
      have hsum := Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ L) g
      have hall : (∑ v, g v) = (Fintype.card X : ℝ) := by
        simp only [g, centered_parseval hω ha, hn, one_pow, mul_one]
      have hle : (∑ v : L, g v.val) ≤ ∑ v, g v := by
        rw [← hsum]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      apply (Nat.cast_le (α := ℝ)).mp
      simpa [hall, hon] using hle
    · rw [← hcard]
      let g : I → L := fun i => ⟨m i, (eigen_exists_centered_iff hω 2 ψ _).mpr (he i)⟩
      exact Nat.card_le_card_of_injective g (fun _ _ h => hinj (congrArg Subtype.val h))
  · intro v hv w hw
    obtain ⟨_, hv'⟩ := hL v hv
    obtain ⟨_, hw'⟩ := hL w hw
    exact eigen_isotropic hω ha hn hv' hw'

omit [Fintype K] in
private def differential (f : K → ZMod 3) (hf : Quadratic f) (u : X) :
    X →ₗ[ZMod 3] ZMod 3 := by
  let g : X →+ ZMod 3 :=
    { toFun x := f (e x + e u) - f (e x) - (f (e u) - f 0)
      map_zero' := by simp
      map_add' x y := by rw [map_add, hf]; ring }
  refine { toFun := g, map_add' := map_add g, map_smul' := ?_ }
  intro r x
  change g (r • x) = r • g x
  rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

theorem quadratic_stabilizer {ψ : K → ℂ} (hnorm : ∑ x, Complex.normSq (ψ x) = 1)
    (f : K → ZMod 3) (hf : Quadratic f) (c : ℂ)
    (he : ∀ x, ψ x = c * phaseValue ω (f x)) :
    IsStabilizerState (fun x => ψ (e x)) := by
  let m : X → V := fun u => (u, fun i => differential e f hf u (Pi.single i 1))
  apply stabilizer_of_many_eigen m (fun _ _ h => congrArg Prod.fst h) rfl
  · exact (e.toEquiv.sum_comp (fun x => Complex.normSq (ψ x))).trans hnorm
  intro u
  refine ⟨phaseValue ω (-(f (e u) - f 0)), ?_⟩
  intro x
  have hz : scaled 0 u = 0 := by funext i; exact zero_mul _
  have hdot : coordinateDot (m u).2 x =
      f (e x + e u) - f (e x) - (f (e u) - f 0) := linear_pair (differential e f hf u) x
  change phaseValue ω (coordinateDot (m u).2 (x + scaled 0 u)) * ψ (e x) =
      _ * ψ (e (x + u))
  rw [hz, add_zero, hdot, map_add, he, he, mul_left_comm, mul_left_comm _ c]
  rw [← phaseValue_add (by decide) (primeRoot_primitive 3),
      ← phaseValue_add (by decide) (primeRoot_primitive 3)]
  congr 2
  ring

include ht in
theorem decode_inv (a : K) (ψ : K → ℂ) (x : K) :
    (∑ b, ket T a b x * decode T a ψ b) = ψ x := by
  classical
  have hr := basis_resolution (ket_orthonormal T ht a)
  simp only [decode, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hr, ite_mul]

private theorem ket_shift (a u t b x : K) :
    phaseValue ω (T (-(a*(-t)^2+u*(-t)))) * ket T a (b+u) (x+ -t) *
      phaseValue ω (T (t*b)) = phaseValue ω (T ((u - 2*a*t)*x)) * ket T a b x := by
  simp only [ket, chirp, C, ← mul_div_assoc, div_mul_eq_mul_div]
  simp only [← phaseValue_add (by decide) (primeRoot_primitive 3), ← map_add]
  congr 3
  ring

/-- Pull a displacement back through the inverse Fourier transform and the chirp. -/
noncomputable def pull (a : K) (v : V) : V :=
  let t := (dual T ht e).symm v.2
  (e.symm (-t), dual T ht e (e v.1 - 2*a*t))

theorem pull_injective (a : K) : Function.Injective (pull T ht e a) := by
  intro v w h
  have h1 := e.symm.injective (congrArg Prod.fst h)
  have h2 := (dual T ht e).injective (congrArg Prod.snd h)
  have h3 := (dual T ht e).symm.injective (neg_injective h1)
  apply Prod.ext _ h3
  change e v.1 - 2*a*(dual T ht e).symm v.2 =
      e w.1 - 2*a*(dual T ht e).symm w.2 at h2
  rw [h3] at h2
  exact e.injective (sub_left_inj.mp h2)

theorem pull_joint (a : K) (ψ : K → ℂ) {v : V} {c : ℂ}
    (h : EigenAt ω 0 (fun x => decode T a ψ (e x)) v c) :
    ∃ d, EigenAt ω 0 (fun x => ψ (e x)) (pull T ht e a v) d := by
  let u := e v.1
  let t := (dual T ht e).symm v.2
  let d := phaseValue ω (T (-(a*(-t)^2+u*(-t))))
  have hz (z : X) : scaled 0 z = 0 := by funext i; exact zero_mul _
  have hd (b : K) : phaseValue ω (T (t*b)) * decode T a ψ b =
      c * decode T a ψ (b+u) := by
    have h0 : coordinateDot v.2 (e.symm b) = T (t*b) := by
      simpa [t] using dual_dot T ht e t (e.symm b)
    simpa only [hz, add_zero, h0, map_add, LinearEquiv.apply_symm_apply] using h (e.symm b)
  refine ⟨d*c, ?_⟩
  intro x
  simp only [pull, hz, add_zero, dual_dot, map_add, LinearEquiv.apply_symm_apply]
  rw [← decode_inv T ht a ψ, ← decode_inv T ht a ψ (e x + -t)]
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun b => ket T a b (e x + -t) * decode T a ψ b)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change phaseValue ω (T ((u - 2*a*t)*e x)) * (ket T a b (e x) * decode T a ψ b) =
    d*c * (ket T a (b+u) (e x + -t) * decode T a ψ (b+u))
  rw [← mul_assoc, ← ket_shift, mul_assoc, hd]
  dsimp only [d]
  ring

include ht in
theorem decode_back (a : K) (ψ : K → ℂ) :
    IsStabilizerState (fun x => decode T a ψ (e x)) → IsStabilizerState (fun x => ψ (e x)) := by
  rintro ⟨L, b, hl, hb, hj, i, hi⟩
  have hn : ∑ x, Complex.normSq (ψ (e x)) = 1 := by
    have h := basis_norm hb i
    rw [hi] at h
    refine (e.toEquiv.sum_comp (fun x => Complex.normSq (ψ x))).trans ?_
    rw [← decode_norm T ht a ψ,
        ← e.toEquiv.sum_comp (fun x => Complex.normSq (decode T a ψ x))]
    exact h
  refine stabilizer_of_many_eigen (fun v : L => pull T ht e a v.val)
    (fun _ _ h => Subtype.ext (pull_injective T ht e a h)) (lagrangian_card hl) hn ?_
  intro v
  obtain ⟨c,h⟩ := hj i v v.property
  rw [hi] at h
  exact pull_joint T ht e a ψ h

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.quadratic_stabilizer
#print axioms StabilizerFlatness.Ternary.decode_back
