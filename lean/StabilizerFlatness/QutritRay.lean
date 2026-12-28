import StabilizerFlatness.PrimeJoint
import StabilizerFlatness.PrimeSupport

/-! Global phase and normalized rays for one qutrit. -/
namespace StabilizerFlatness.Qutrit
open scoped ComplexConjugate
set_option autoImplicit false

abbrev X := Labels (Fin 1) 3
abbrev Family (B : Type) := StabilizerBases 3 1 B (primeRoot 3)

def SameRay (f g : X → ℂ) : Prop :=
  ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ x, f x = c * g x

variable {f g h : X → ℂ}

@[refl] theorem SameRay.refl (f : X → ℂ) : SameRay f f :=
  ⟨1, map_one _, fun _ => (one_mul _).symm⟩

@[symm] theorem SameRay.symm (hfg : SameRay f g) : SameRay g f := by
  obtain ⟨c,hc,he⟩ := hfg
  refine ⟨conj c, (Complex.normSq_conj c).trans hc, fun x => ?_⟩
  rw [he, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, hc, Complex.ofReal_one, one_mul]

theorem SameRay.trans (hfg : SameRay f g) (hgh : SameRay g h) : SameRay f h := by
  obtain ⟨c,hc,he⟩ := hfg
  obtain ⟨d,hd,he'⟩ := hgh
  refine ⟨c*d, by rw [map_mul, hc, hd, one_mul], fun x => ?_⟩
  rw [he, he', mul_assoc]

theorem SameRay.born_left (hfg : SameRay f g) (ψ : X → ℂ) :
    bornProbability f ψ = bornProbability g ψ := by
  obtain ⟨c,hc,he⟩ := hfg
  unfold bornProbability
  simp only [he, map_mul, mul_assoc, ← Finset.mul_sum, Complex.normSq_conj, hc, one_mul]

theorem SameRay.born_right (hfg : SameRay f g) (ψ : X → ℂ) :
    bornProbability ψ f = bornProbability ψ g := by
  obtain ⟨c,hc,he⟩ := hfg
  have hs : (∑ x, conj (ψ x) * f x) = c * (∑ x, conj (ψ x) * g x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [he, mul_left_comm]
  rw [bornProbability, bornProbability, hs, map_mul, hc, one_mul]

theorem SameRay.stabilizer (hfg : SameRay f g) (hf : ∑ x, Complex.normSq (f x) = 1)
    (hg : IsStabilizerState g) : IsStabilizerState f := by
  obtain ⟨c,_,he⟩ := hfg
  obtain ⟨L,b,hL,_,hb,i,rfl⟩ := hg
  apply (Prime.stabilizerState_iff_joint_all hf).mpr
  apply (isStabilizer_iff_lagrangian _ _ _).mpr
  refine ⟨L,hL,fun v hv => ?_⟩
  obtain ⟨d,hd⟩ := hb i v hv
  refine ⟨d,fun x => ?_⟩
  rw [he, he, mul_left_comm, hd x, mul_left_comm c]

/-- The quotient is taken only after restricting to unit vectors. -/
abbrev UnitKet := {ψ : X → ℂ // ∑ x, Complex.normSq (ψ x) = 1}

def phaseSetoid : Setoid UnitKet where
  r f g := SameRay f.val g.val
  iseqv := ⟨fun f => SameRay.refl f.val,fun h => h.symm,fun a b => a.trans b⟩

abbrev Ray := Quotient phaseSetoid
def ray (f : X → ℂ) (hf : ∑ x, Complex.normSq (f x) = 1) : Ray :=
  Quotient.mk phaseSetoid ⟨f,hf⟩

theorem ray_eq (hf : ∑ x, Complex.normSq (f x) = 1) (hg : ∑ x, Complex.normSq (g x) = 1) :
    ray f hf = ray g hg ↔ SameRay f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

variable {B : Type}

def AllFlat (F : Family B) (ψ : X → ℂ) : Prop :=
  ∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ)

def TwoEach (F : Family B) (ψ : X → ℂ) : Prop :=
  ∀ j, Binary.supportCount (fun i => bornProbability (F.basis j i) ψ) = 2

theorem SameRay.allFlat (hfg : SameRay f g) (F : Family B) (hg : AllFlat F g) :
    AllFlat F f := by
  intro j
  simp only [hfg.born_right]
  exact hg j

theorem SameRay.twoEach (hfg : SameRay f g) (F : Family B) (hg : TwoEach F g) :
    TwoEach F f := by
  intro j
  simp only [hfg.born_right]
  exact hg j

end StabilizerFlatness.Qutrit
