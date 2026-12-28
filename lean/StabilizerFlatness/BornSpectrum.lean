import StabilizerFlatness.CenteredKernel
import Mathlib.Data.Complex.Basic

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate

set_option autoImplicit false

noncomputable def pureKernel {X : Type*} (ψ : X → ℂ) (x y : X) : ℂ :=
  ψ x * conj (ψ y)

/-- The Born probability in complex coordinates: the amplitude times its conjugate. -/
noncomputable def bornWeight {X : Type*} [Fintype X] (u ψ : X → ℂ) : ℂ :=
  let c := ∑ x, conj (u x) * ψ x
  c * conj c

/-- Spectral decomposition of a weighted permutation from a complete eigenbasis.
The eigencondition gives the output amplitude at the destination `s x`. -/
theorem weightedPermutation_born {X A : Type*} [Fintype X] [Fintype A]
    (s : X ≃ X) (b : A → X → ℂ) (ψ w : X → ℂ) (ev : A → ℂ)
    [DecidableEq X] (complete : ∀ x y, ∑ a, b a y * conj (b a x) = if y = x then 1 else 0)
    (eigen : ∀ a x, w x * b a x = ev a * b a (s x)) :
    (∑ x, pureKernel ψ x (s x) * w x) = ∑ a, bornWeight (b a) ψ * ev a := by
  classical
  have hspec (x y : X) :
      (∑ a, ev a * b a (s x) * conj (b a y)) = if x = y then w x else 0 := by
    simp only [← eigen, mul_assoc, ← Finset.mul_sum, complete, mul_ite, mul_one, mul_zero]
  symm
  calc
    (∑ a, bornWeight (b a) ψ * ev a) =
        ∑ a, ∑ x, ∑ y, (ψ x * conj (ψ (s y))) *
          (ev a * b a (s y) * conj (b a x)) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold bornWeight
      simp only [map_sum, map_mul, Complex.conj_conj]
      rw [← s.sum_comp (fun z => b a z * conj (ψ z))]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hspec, mul_ite, mul_zero]
      simp [pureKernel]

theorem pureKernel_minors {X : Type*} (ψ : X → ℂ) : VanishingMinors (pureKernel ψ) := by
  intro i j k l
  unfold pureKernel
  ring

theorem centeredSpectrum_pureKernel {ι A : Type*} [Fintype ι] [Fintype A] {p : ℕ}
    [Fintype (Labels ι p)] [DecidableEq (Labels ι p)]
    (ω : ℂ) (half : ZMod p) (hh : half + half = 1)
    (h z : Labels ι p) (ψ : Labels ι p → ℂ)
    (b : A → Labels ι p → ℂ) (ev : A → ℂ)
    (complete : ∀ x y, ∑ a, b a y * conj (b a x) = if y = x then 1 else 0)
    (eigen : ∀ a x, phaseValue ω (coordinateDot z (x + scaled half h)) * b a x =
      ev a * b a (x + h)) :
    centeredSpectrum ω half (pureKernel ψ) h z = ∑ a, bornWeight (b a) ψ * ev a := by
  have hh' : scaled half h + scaled half h = h := by
    funext i
    change half * h i + half * h i = h i
    rw [← add_mul, hh, one_mul]
  have ht (x : Labels ι p) : x + scaled half h + scaled half h = x + h := by
    rw [add_assoc, hh']
  unfold centeredSpectrum
  rw [← Equiv.sum_comp (Equiv.addRight (scaled half h)) (fun u =>
    pureKernel ψ (u - scaled half h) (u + scaled half h) * phaseValue ω (coordinateDot z u))]
  change (∑ x, pureKernel ψ (x + scaled half h - scaled half h)
    (x + scaled half h + scaled half h) * phaseValue ω (coordinateDot z (x + scaled half h))) = _
  simp only [add_sub_cancel_right, ht]
  exact weightedPermutation_born (Equiv.addRight h) b ψ
    (fun x => phaseValue ω (coordinateDot z (x + scaled half h))) ev complete eigen

/-- A family of complete joint eigenbases for additive blocks of centered Weyl labels.
An application to a symplectic spread supplies isotropic blocks and the
common eigenbasis with its additive characters. The theorem below only needs
the covering and the additive-character eigenbasis data. -/
structure WeylEigenbasisCover (ι A B : Type*) [Fintype ι] [Fintype A] (p : ℕ)
    [DecidableEq (Labels ι p)] (ω : ℂ) (half : ZMod p) where
  block : B → AddSubgroup (Labels ι p × Labels ι p)
  covers : ∀ v, ∃ j, v ∈ block j
  basis : B → A → Labels ι p → ℂ
  resolution : ∀ j x y, ∑ a, basis j a y * conj (basis j a x) = if y = x then 1 else 0
  exponent : ∀ j, A → (block j →+ ZMod p)
  eigen : ∀ j (v : block j) a x,
    phaseValue ω (coordinateDot v.val.2 (x + scaled half v.val.1)) * basis j a x =
      phaseValue ω (exponent j a v) * basis j a (x + v.val.1)

/-- The rational Born tables in the Weyl eigenbasis cover supply both
spectral identities: one additive block covers a label and its double. -/
theorem reshuffle_minors_of_rational_born {ι A B : Type*} [Fintype ι] [Fintype A]
    {p : ℕ} [Fintype (Labels ι p)] [DecidableEq (Labels ι p)]
    (hp : 0 < p) (hodd : Nat.Coprime 2 p) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (half : ZMod p) (hh : half + half = 1)
    (C : WeylEigenbasisCover ι A B p ω half) (ψ : Labels ι p → ℂ)
    (q : B → A → ℚ) (hq : ∀ j a, algebraMap ℚ ℂ (q j a) = bornWeight (C.basis j a) ψ) :
    VanishingMinors (fun x y : Labels ι p =>
      pureKernel ψ (x - scaled half (y - x)) (y + scaled half (y - x))) := by
  classical
  let j (h z : Labels ι p) : B := (C.covers (h, z)).choose
  let v (h z : Labels ι p) : C.block (j h z) :=
    ⟨(h, z), (C.covers (h, z)).choose_spec⟩
  refine centeredKernel_minors_of_rational_spectra hp hodd hω half hh (pureKernel ψ)
    (fun h z => q (j h z)) (fun h z a => C.exponent (j h z) a (v h z)) ?_ ?_
    (pureKernel_minors ψ)
  · intro h z
    simp only [hq]
    exact centeredSpectrum_pureKernel ω half hh h z ψ _ _ (C.resolution (j h z))
      (C.eigen (j h z) (v h z))
  · intro h z
    simp only [hq, ← map_add]
    exact centeredSpectrum_pureKernel ω half hh (h + h) (z + z) ψ _ _
      (C.resolution (j h z)) (C.eigen (j h z) (v h z + v h z))

/-- For any nonzero input ket, rational Born tables imply an actual product
factorization of the reshuffled ket; the unchanged diagonal supplies the pivot. -/
theorem reshuffle_factors_of_rational_born {ι A B : Type*} [Fintype ι] [Fintype A]
    {p : ℕ} [Fintype (Labels ι p)] [DecidableEq (Labels ι p)]
    (hp : 0 < p) (hodd : Nat.Coprime 2 p) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (half : ZMod p) (hh : half + half = 1)
    (C : WeylEigenbasisCover ι A B p ω half) (ψ : Labels ι p → ℂ)
    (q : B → A → ℚ) (hq : ∀ j a, algebraMap ℚ ℂ (q j a) = bornWeight (C.basis j a) ψ)
    {x₀ : Labels ι p} (hψ : ψ x₀ ≠ 0) :
    ∃ f g : Labels ι p → ℂ, ∀ x y,
      pureKernel ψ (x - scaled half (y - x)) (y + scaled half (y - x)) = f x * g y := by
  apply (reshuffle_minors_of_rational_born hp hodd hω half hh C ψ q hq).factor
    (i₀ := x₀) (j₀ := x₀)
  have hzero : scaled half (0 : Labels ι p) = 0 := by
    funext i
    change half * 0 = 0
    exact mul_zero half
  simp [hzero, pureKernel, hψ]

end StabilizerFlatness

#print axioms StabilizerFlatness.weightedPermutation_born
#print axioms StabilizerFlatness.centeredSpectrum_pureKernel
#print axioms StabilizerFlatness.reshuffle_minors_of_rational_born

#print axioms StabilizerFlatness.reshuffle_factors_of_rational_born
