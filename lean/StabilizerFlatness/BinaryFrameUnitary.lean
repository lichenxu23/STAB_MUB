import StabilizerFlatness.BinaryFrameOrbit
import StabilizerFlatness.Basis
import StabilizerFlatness.MUB

namespace StabilizerFlatness.Binary.Frame.Adapted
open scoped ComplexConjugate

set_option autoImplicit false

variable {n : ℕ} {ω : ℂ} {e : V n ≃ₗ[K] V n} (R : Adapted ω e)

noncomputable def coords : Ket n ≃ Ket n where
  toFun f x := ip (R.r x) f
  invFun g t := ∑ x, R.r x t * g x
  left_inv f := by
    funext t
    change ∑ x, R.r x t * (∑ s, conj (R.r x s) * f s) = f t
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have h := basis_resolution (b := R.r) R.ortho
    simp [← Finset.sum_mul, h]
  right_inv g := by
    funext x
    change ∑ s, conj (R.r x s) * (∑ y, R.r y s * g y) = g x
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have h := R.ortho
    unfold ip at h
    simp [← Finset.sum_mul, h]

theorem coords_smul (a : ℂ) (f : Ket n) : R.coords (a • f) = a • R.coords f := by
  funext x
  change ip (R.r x) (a • f) = a * ip (R.r x) f
  simpa using ip_smul (R.r x) f 1 a

theorem coords_ip (f g : Ket n) : ip (R.coords f) (R.coords g) = ip f g := by
  have h : R.coords.symm (R.coords f) = f := R.coords.symm_apply_apply f
  calc
    _ = ip (R.coords.symm (R.coords f)) g := by
      change ∑ x, conj (R.coords f x) * (∑ s, conj (R.r x s) * g s) =
        ∑ s, conj (∑ x, R.r x s * R.coords f x) * g s
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [h]

theorem coords_born (f g : Ket n) :
    bornProbability (R.coords f) (R.coords g) = bornProbability f g :=
  congrArg Complex.normSq (R.coords_ip f g)

theorem coords_norm (f : Ket n) :
    (∑ x, Complex.normSq (R.coords f x)) = ∑ x, Complex.normSq (f x) := by
  apply Complex.ofReal_injective
  rw [← ip_self, ← ip_self, R.coords_ip]

/-- In these coordinates every displacement is a computational displacement
times one scalar independent of the input ket. -/
theorem covariance (hω : IsPrimitiveRoot ω 2) (v : V n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f, R.coords (displace ω (e v) f) =
      c • displace ω v (R.coords f) := by
  obtain ⟨c, hc, he⟩ := R.action v
  refine ⟨c, hc, ?_⟩
  intro f
  funext y
  let x := y - v.1
  have hxy : x + v.1 = y := sub_add_cancel _ _
  let d := c * phaseValue ω (coordinateDot v.2 x)
  have hd : displace ω (e v) (R.r x) = d • R.r y := hxy ▸ he x
  have hh := ip_disp hω (e v) (R.r x) (R.r x)
  rw [hd, ip_smul, R.ortho, R.ortho, if_pos rfl, if_pos rfl, mul_one] at hh
  have h := ip_disp hω (e v) (R.r x) f
  have h' := ip_smul (R.r y) (displace ω (e v) f) d 1
  rw [one_smul, mul_one] at h'
  rw [hd, h'] at h
  change ip (R.r y) (displace ω (e v) f) =
    c * (phaseValue ω (coordinateDot v.2 x) * ip (R.r x) f)
  rw [← mul_assoc, ← h, ← mul_assoc, mul_comm d, hh, one_mul]

theorem coords_eigen_iff (hω : IsPrimitiveRoot ω 2) (v : V n) (f : Ket n) :
    (∃ c, EigenAt ω 0 (R.coords f) v c) ↔ ∃ c, EigenAt ω 0 f (e v) c := by
  obtain ⟨c, hc, he⟩ := R.covariance hω v
  simp only [eigen_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨c * a, R.coords.injective ?_⟩
    rw [he, ha, R.coords_smul, smul_smul]
  · rintro ⟨a, ha⟩
    refine ⟨c⁻¹ * a, ?_⟩
    have h := he f
    rw [ha, R.coords_smul] at h
    rw [← smul_smul, h, inv_smul_smul₀ hc]

end StabilizerFlatness.Binary.Frame.Adapted
#print axioms StabilizerFlatness.Binary.Frame.Adapted.covariance
#print axioms StabilizerFlatness.Binary.Frame.Adapted.coords_eigen_iff
