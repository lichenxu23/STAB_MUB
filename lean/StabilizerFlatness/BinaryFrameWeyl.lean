import StabilizerFlatness.BinaryFrameGeometry
import StabilizerFlatness.Orbit

namespace StabilizerFlatness.Binary.Frame
open scoped ComplexConjugate
set_option autoImplicit false

abbrev Ket (n : ℕ) := Bits n → ℂ
variable {n : ℕ} {ω : ℂ}

noncomputable def ip (f g : Ket n) : ℂ := ∑ x, conj (f x) * g x

theorem ip_smul (f g : Ket n) (a b : ℂ) :
    ip (a • f) (b • g) = (conj a * b) * ip f g := by
  rw [ip, ip, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem ip_self (f : Ket n) :
    ip f f = ((∑ x, Complex.normSq (f x) : ℝ) : ℂ) := by
  unfold ip
  change _ = Complex.ofRealHom _
  rw [map_sum]
  simp only [Complex.ofRealHom_eq_coe, Complex.normSq_eq_conj_mul_self]

theorem eigen_iff (v : V n) (f : Ket n) (c : ℂ) :
    EigenAt ω 0 f v c ↔ displace ω v f = c • f := by
  have hz : scaled 0 v.1 = 0 := by funext i; exact zero_mul _
  constructor
  · intro he
    funext x
    have h := he (x - v.1)
    rw [hz, add_zero, sub_add_cancel] at h
    exact h
  · intro he x
    have h := congrFun he (x + v.1)
    rw [displace, add_sub_cancel_right] at h
    rw [hz, add_zero]
    exact h

theorem disp_smul (v : V n) (a : ℂ) (u : Ket n) :
    displace ω v (a • u) = a • displace ω v u := by
  funext x
  simp only [displace, Pi.smul_apply, smul_eq_mul]
  ring

theorem disp_mul (hω : IsPrimitiveRoot ω 2) (v w : V n) (u : Ket n) :
    displace ω v (displace ω w u) =
      phaseValue ω (coordinateDot v.2 w.1) • displace ω (v + w) u := by
  funext x
  have hc : coordinateDot v.2 (x - v.1) + coordinateDot w.2 (x - v.1 - w.1) =
      coordinateDot v.2 w.1 + coordinateDot (v.2 + w.2) (x - v.1 - w.1) := by
    simp only [coordinateDot, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  simp only [displace, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add,
    ← sub_sub, ← mul_assoc, ← phaseValue_add (by decide) hω, hc]

theorem disp_comm (hω : IsPrimitiveRoot ω 2) (v w : V n) (u : Ket n) :
    displace ω v (displace ω w u) =
      phaseValue ω (symp v w) • displace ω w (displace ω v u) := by
  rw [disp_mul hω v w, disp_mul hω w v, smul_smul, ← phaseValue_add (by decide) hω,
    symp, sub_add_cancel, add_comm w v]

theorem ip_disp (hω : IsPrimitiveRoot ω 2) (v : V n) (f g : Ket n) :
    ip (displace ω v f) (displace ω v g) = ip f g := by
  unfold ip
  rw [← (Equiv.subRight v.1).sum_comp (fun x => conj (f x) * g x)]
  apply Finset.sum_congr rfl
  intro x _
  let a := phaseValue ω (coordinateDot v.2 (x - v.1))
  have ha : conj a * a = 1 := by
    rw [mul_comm, Complex.mul_conj, phaseValue_normSq hω, Complex.ofReal_one]
  change conj (a * f (x - v.1)) * (a * g (x - v.1)) = _
  rw [map_mul, mul_mul_mul_comm, ha, one_mul]
  rfl

theorem eig_unit (hω : IsPrimitiveRoot ω 2) {v : V n} {f : Ket n} {a : ℂ}
    (hf : ip f f = 1) (he : displace ω v f = a • f) : conj a * a = 1 := by
  have h := ip_disp hω v f f
  rw [he, ip_smul, hf, mul_one] at h
  exact h

theorem eig_unique {f : Ket n} (hf : ip f f = 1) {a b : ℂ} (he : a • f = b • f) :
    a = b := by
  have h := congrArg (ip ((1 : ℂ) • f)) he
  rw [ip_smul, ip_smul, hf, map_one, one_mul, one_mul, mul_one, mul_one] at h
  exact h

/-- Two eigenvectors of the same unitary with distinct unit eigenvalues
are orthogonal. -/
theorem ip_zero (hω : IsPrimitiveRoot ω 2) {v : V n} {f g : Ket n} {a b : ℂ}
    (hf : ip f f = 1) (ha : displace ω v f = a • f)
    (hb : displace ω v g = b • g) (hne : a ≠ b) : ip f g = 0 := by
  have h := ip_disp hω v f g
  rw [ha, hb, ip_smul] at h
  have hu := eig_unit hω hf ha
  by_contra hc
  have he : conj a * b = 1 := mul_right_cancel₀ hc (h.trans (one_mul _).symm)
  exact hne (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hu) (hu.trans he.symm))

end StabilizerFlatness.Binary.Frame
