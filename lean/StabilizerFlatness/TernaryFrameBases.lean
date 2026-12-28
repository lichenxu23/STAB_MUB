import StabilizerFlatness.TernaryFrameFourier
import StabilizerFlatness.OddBridge

namespace StabilizerFlatness.Ternary
open scoped ComplexConjugate
set_option autoImplicit false

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
    (T : K →ₗ[ZMod 3] ZMod 3) (ht : T ≠ 0)

local notation "ω" => primeRoot 3

variable {n : ℕ} (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K)

local notation "X" => Labels (Fin n) 3
local notation "V" => PhaseSpace (Fin n) 3

theorem linear_pair (l : X →ₗ[ZMod 3] ZMod 3) (x : X) :
    coordinateDot (fun i => l (Pi.single i 1)) x = l x := by
  have hx : ∑ i, x i • (Pi.single i 1 : X) = x := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hx]
  simp [coordinateDot, map_sum, mul_comm]

omit [Fintype K] in
def tracePair : K →ₗ[ZMod 3] X where
  toFun b i := T (b * e (Pi.single i 1))
  map_add' b c := by funext i; simp [add_mul]
  map_smul' r b := by funext i; simp

omit [Fintype K] in
theorem tracePair_dot (b : K) (x : X) :
    coordinateDot (tracePair T e b) x = T (b * e x) := by
  let l : X →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun y => T (b * e y)
      map_add' := by simp [mul_add]
      map_smul' := by simp }
  exact linear_pair l x

/-- The nonzero trace functional gives coordinates dual to the chosen field basis. -/
noncomputable def dual : K ≃ₗ[ZMod 3] X :=
  LinearEquiv.ofBijective (tracePair T e) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, Fintype.card_congr e.symm.toEquiv⟩
    intro b c h
    apply sub_eq_zero.mp
    apply trace_nondegenerate T ht
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← tracePair_dot, map_sub, h, sub_self]
    simp [coordinateDot])

theorem dual_dot (b : K) (x : X) :
    coordinateDot (dual T ht e b) x = T (b * e x) := tracePair_dot T e b x

omit [Fintype K] in
theorem field_two_ne : (2 : K) ≠ 0 := by
  simpa only [map_ofNat] using (map_ne_zero (algebraMap (ZMod 3) K)).mpr (show (2 : ZMod 3) ≠ 0 by decide)

/-- A field line of slope twice the quadratic coefficient. -/
noncomputable def slopeBlock (a : K) : Submodule (ZMod 3) V where
  carrier := {v | v.2 = dual T ht e (2*a*e v.1)}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change v.2 + w.2 = dual T ht e (2*a*e (v.1+w.1))
    rw [show v.2 = _ from hv, show w.2 = _ from hw]
    simp [mul_add]
  smul_mem' := by
    intro r v hv
    change r • v.2 = dual T ht e (2*a*e (r • v.1))
    rw [show v.2 = _ from hv]
    simp

def verticalBlock (n : ℕ) : Submodule (ZMod 3) (PhaseSpace (Fin n) 3) where
  carrier := {v | v.1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro v w hv hw
    exact (congrArg₂ (· + ·) hv hw).trans (add_zero _)
  smul_mem' := by
    intro r v hv
    exact (congrArg (r • ·) hv).trans (smul_zero _)

theorem slope_lagrangian (a : K) : Lagrangian (slopeBlock T ht e a) := by
  constructor
  · apply (lagrangian_dimension_iff_card _).mpr
    let g : (slopeBlock T ht e a) ≃ X :=
      { toFun := fun v => v.val.1
        invFun := fun h => ⟨(h, dual T ht e (2*a*e h)), rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext rfl (Eq.symm v.property))
        right_inv := fun _ => rfl }
    exact Nat.card_congr g
  · intro v hv w hw
    change v.2 = dual T ht e (2*a*e v.1) at hv
    change w.2 = dual T ht e (2*a*e w.1) at hw
    rw [symp, hv, hw, dual_dot, dual_dot]
    apply sub_eq_zero.mpr
    congr 1
    ring

theorem vertical_lagrangian (n : ℕ) : Lagrangian (verticalBlock n) := by
  constructor
  · apply (lagrangian_dimension_iff_card _).mpr
    let g : (verticalBlock n) ≃ Labels (Fin n) 3 :=
      { toFun := fun v => v.val.2
        invFun := fun z => ⟨(0,z), rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext (Eq.symm v.property) rfl)
        right_inv := fun _ => rfl }
    exact Nat.card_congr g
  · intro v hv w hw
    simp [symp, show v.1 = 0 from hv, show w.1 = 0 from hw, coordinateDot]

private theorem scaled_zero (h : X) : scaled 0 h = 0 := by funext i; exact zero_mul _

theorem ket_joint (a b : K) {v : V} (hv : v ∈ slopeBlock T ht e a) :
    EigenAt ω 0 (fun x => ket T a b (e x)) v (phaseValue ω (-C T a b (e v.1))) := by
  intro x
  change v.2 = dual T ht e (2*a*e v.1) at hv
  simp only [scaled_zero, add_zero, hv, dual_dot, map_add]
  simp only [ket, chirp, C, ← mul_div_assoc]
  rw [← phaseValue_add (by decide) (primeRoot_primitive 3),
      ← phaseValue_add (by decide) (primeRoot_primitive 3), ← map_add, ← map_neg, ← map_add]
  congr 3
  ring

/-- Standard finite-field stabilizer bases, indexed by the projective line. -/
noncomputable def standardBases : StabilizerBases 3 n (Option K) ω where
  block
    | none => verticalBlock n
    | some a => slopeBlock T ht e a
  lagrangian
    | none => vertical_lagrangian n
    | some a => slope_lagrangian T ht e a
  basis
    | none, i, x => if i = x then 1 else 0
    | some a, i, x => ket T a (e i) (e x)
  orthonormal := by
    classical
    rintro (_|a) i k
    · simp
    · have h := ket_orthonormal T ht a (e i) (e k)
      rw [← e.toEquiv.sum_comp] at h
      simpa using h
  joint := by
    rintro (_|a) i v hv
    · refine ⟨phaseValue ω (coordinateDot v.2 i), ?_⟩
      intro x
      rw [scaled_zero, add_zero, show v.1 = 0 from hv, add_zero]
      by_cases h : i = x <;> simp [h]
    · exact ⟨_, ket_joint T ht e a (e i) hv⟩

theorem standard_spread : (standardBases T ht e).IsSpread := by
  intro v hv
  by_cases h : v.1 = 0
  · refine ⟨none, h, ?_⟩
    rintro (_|a) ha
    · rfl
    · change v.2 = dual T ht e (2*a*e v.1) at ha
      simp [h] at ha
      exact (hv (Prod.ext h ha)).elim
  · have h2 : 2 * e v.1 ≠ 0 := mul_ne_zero field_two_ne (by simpa using h)
    have he (a : K) : v ∈ (standardBases T ht e).block (some a) ↔
        a = (dual T ht e).symm v.2 / (2 * e v.1) := by
      change v.2 = dual T ht e (2*a*e v.1) ↔ _
      rw [eq_div_iff h2, ← (dual T ht e).injective.eq_iff (a := a*(2*e v.1)),
        LinearEquiv.apply_symm_apply, eq_comm]
      ring_nf
    exact ⟨some _, (he _).mpr rfl, by
      rintro (_|a) ha
      · exact (h ha).elim
      · exact congrArg some ((he a).mp ha)⟩

theorem standard_complete : (standardBases T ht e).IsCompleteMUB := by
  constructor
  · have hc := Fintype.card_congr e.symm.toEquiv
    rw [Fintype.card_option, hc]
    simp [Labels]
  · intro j k hjk i l
    apply ((standardBases T ht e).unbiased_iff (primeRoot_primitive 3)
      (show (2 : ZMod 3) + 2 = 1 by decide) j k i l).mpr
    intro v hj hk
    by_contra hv
    exact hjk ((standard_spread T ht e v hv).unique hj hk)

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.standard_spread
#print axioms StabilizerFlatness.Ternary.standard_complete
