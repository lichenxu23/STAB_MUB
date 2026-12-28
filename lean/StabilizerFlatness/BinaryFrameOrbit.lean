import StabilizerFlatness.BinaryFrameWeyl

namespace StabilizerFlatness.Binary.Frame
open scoped ComplexConjugate
set_option autoImplicit false

variable {n : ℕ} {ω : ℂ}

/-- A ket basis transforming under displacement by the usual computational
permutation and phase, up to a scalar depending only on the label. -/
structure Adapted (ω : ℂ) (e : V n ≃ₗ[K] V n) where
  r : Bits n → Ket n
  ortho : ∀ x y, ip (r x) (r y) = if x = y then 1 else 0
  action : ∀ v, ∃ c : ℂ, c ≠ 0 ∧ ∀ x,
    displace ω (e v) (r x) =
      (c * phaseValue ω (coordinateDot v.2 x)) • r (x + v.1)

/-- Translate a vector from the chosen block along a transverse block.
The eigenvalues of a vector in the transverse basis fix the phases of
the translates, cancelling the projective factors in the shift action. -/
theorem adapted_exists {T L : Submodule K (V n)} (C : Chart T L)
    (hω : IsPrimitiveRoot ω 2) (u w : Ket n)
    (hu : ip u u = 1) (hw : ip w w = 1)
    (eu : ∀ v ∈ L, ∃ c, EigenAt ω 0 u v c)
    (ew : ∀ v ∈ T, ∃ c, EigenAt ω 0 w v c) : Nonempty (Adapted ω C.e) := by
  let H := fun x : Bits n => C.e (x, 0)
  let Z := fun z : Bits n => C.e (0, z)
  choose a ha using fun x => ew (H x) (C.horizontal x)
  choose b hb using fun z => eu (Z z) (C.vertical z)
  have eh (x) : displace ω (H x) w = a x • w := (eigen_iff _ _ _).mp (ha x)
  have ez (z) : displace ω (Z z) u = b z • u := (eigen_iff _ _ _).mp (hb z)
  have na (x) : a x ≠ 0 := right_ne_zero_of_mul_eq_one (eig_unit hω hw (eh x))
  have nb (z) : b z ≠ 0 := right_ne_zero_of_mul_eq_one (eig_unit hω hu (ez z))
  have hadd (h x) : H h + H x = H (x + h) := by
    unfold H
    rw [← map_add, Prod.mk_add_mk, add_comm h x, add_zero]
  have ha_mul (h x) :
      a x * a h = phaseValue ω (coordinateDot (H h).2 (H x).1) * a (x + h) := by
    have he := disp_mul hω (H h) (H x) w
    rw [eh, disp_smul, eh, hadd, eh, smul_smul, smul_smul] at he
    exact eig_unique hw he
  let r := fun x => (a x)⁻¹ • displace ω (H x) u
  have nr (x) : ip (r x) (r x) = 1 := by
    unfold r
    rw [ip_smul, ip_disp hω, hu, mul_one, map_inv₀, ← mul_inv, eig_unit hω hw (eh x), inv_one]
  have shift (h x) : displace ω (H h) (r x) = a h • r (x + h) := by
    unfold r
    rw [disp_smul, disp_mul hω, hadd, smul_smul, smul_smul]
    have he : (a x)⁻¹ * phaseValue ω (coordinateDot (H h).2 (H x).1) =
        a h * (a (x + h))⁻¹ := by
      apply mul_left_cancel₀ (na x)
      rw [← mul_assoc, mul_inv_cancel₀ (na x), one_mul, ← mul_assoc,
        ha_mul, mul_assoc, mul_inv_cancel₀ (na _), mul_one]
    rw [he]
  have modulate (z x) : displace ω (Z z) (r x) =
      (b z * phaseValue ω (coordinateDot z x)) • r x := by
    have sp : symp (Z z) (H x) = coordinateDot z x := by
      unfold Z H
      rw [C.pairing]
      simp [symp, coordinateDot]
    unfold r
    rw [disp_smul, disp_comm hω, sp, ez, disp_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨r, ?_, ?_⟩
  · intro x y
    by_cases hxy : x = y
    · subst y; exact (nr x).trans (if_pos rfl).symm
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      let z := (Pi.single i 1 : Bits n)
      refine ip_zero hω (nr x) (modulate z x) (modulate z y) ?_
      intro hc
      have hd := phaseValue_injective hω (mul_left_cancel₀ (nb z) hc)
      exact hi (by simpa [coordinateDot, z, Pi.single_apply] using hd)
  · rintro ⟨h, z⟩
    let p := phaseValue ω (coordinateDot (H h).2 (Z z).1)
    have hp : p ≠ 0 := phaseValue_ne_zero hω _
    refine ⟨p⁻¹ * b z * a h, mul_ne_zero (mul_ne_zero (inv_ne_zero hp) (nb _)) (na _), ?_⟩
    intro x
    have hv : H h + Z z = C.e (h, z) := by unfold H Z; rw [← map_add]; simp
    have he := disp_mul hω (H h) (Z z) (r x)
    rw [modulate, disp_smul, shift, hv, smul_smul] at he
    change displace ω (C.e (h, z)) (r x) =
      (p⁻¹ * b z * a h * phaseValue ω (coordinateDot z x)) • r (x + h)
    calc
      _ = p⁻¹ • (p • displace ω (C.e (h, z)) (r x)) := (inv_smul_smul₀ hp _).symm
      _ = _ := by
        rw [← he, smul_smul]
        congr 1
        ring

end StabilizerFlatness.Binary.Frame

#print axioms StabilizerFlatness.Binary.Frame.adapted_exists
