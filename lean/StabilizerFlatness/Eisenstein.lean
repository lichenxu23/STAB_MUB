import StabilizerFlatness.Rationality

/-! Eisenstein integers and the prime over three, in the complex embedding
used to define the ternary Weyl operators. -/

noncomputable section
namespace StabilizerFlatness.Ternary

open scoped ComplexConjugate
set_option autoImplicit false

local notation "ω" => primeRoot 3

private theorem root_sq : ω ^ 2 = -1 - ω := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr ((primeRoot_primitive 3).ne_one (by decide)))
  linear_combination (primeRoot_primitive 3).pow_eq_one

private theorem root_conj : conj ω = -1 - ω := by
  have h := phaseValue_conj (primeRoot_primitive 3) 1
  rw [phaseValue, phaseValue, show (1 : ZMod 3).val = 1 by decide,
    show (-1 : ZMod 3).val = 2 by decide, pow_one, root_sq] at h
  exact h

/-- The complex numbers of the form A+Bω for integers A,B. -/
def eisenstein : StarSubalgebra ℤ ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * ω}
  algebraMap_mem' a := ⟨a, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d,a*d+b*c-b*d,?_⟩
    push_cast
    linear_combination (b:ℂ)*d * root_sq
  star_mem' := by
    rintro _ ⟨a,b,rfl⟩
    refine ⟨a-b,-b,?_⟩
    rw [Complex.star_def, map_add, map_mul, map_intCast, map_intCast, root_conj]
    push_cast
    ring

abbrev E := ↥eisenstein

def emb : E →+* ℂ := eisenstein.toSubalgebra.val.toRingHom

theorem emb_injective : Function.Injective emb := fun _ _ => Subtype.ext

@[simp] theorem emb_star (z : E) : emb (star z) = conj (emb z) := rfl

/-- The phase with exponent in the prime field. -/
def eps (t : ZMod 3) : E :=
  ⟨phaseValue ω t, eisenstein.pow_mem (show ω ∈ eisenstein from ⟨0,1,by simp⟩) t.val⟩

@[simp] theorem emb_eps (t : ZMod 3) : emb (eps t) = phaseValue ω t := rfl

theorem eps_add (s t : ZMod 3) : eps (s + t) = eps s * eps t := by
  apply emb_injective
  rw [map_mul, emb_eps, emb_eps, emb_eps, phaseValue_add (by decide) (primeRoot_primitive 3)]

@[simp] theorem eps_zero : eps 0 = 1 := by
  apply emb_injective
  rw [emb_eps, phaseValue_zero, map_one]

@[simp] theorem eps_star (t : ZMod 3) : star (eps t) = eps (-t) := by
  apply emb_injective
  rw [emb_star, emb_eps, emb_eps, phaseValue_conj (primeRoot_primitive 3)]

@[simp] theorem eps_unit (t : ZMod 3) : star (eps t) * eps t = 1 := by
  rw [eps_star, ← eps_add, neg_add_cancel, eps_zero]

@[simp] theorem eps_cube (t : ZMod 3) : eps t ^ 3 = 1 := by
  rw [pow_succ, sq, ← eps_add, ← eps_add, show t+t+t = 0 by revert t; decide, eps_zero]

theorem eps_injective : Function.Injective eps := by
  intro s t h
  exact phaseValue_injective (primeRoot_primitive 3) (congrArg emb h)

theorem eps_one_sq : eps 1 ^ 2 = -1 - eps 1 := by
  apply emb_injective
  rw [map_pow, map_sub, map_neg, map_one, emb_eps, phaseValue,
    show (1 : ZMod 3).val = 1 by decide, pow_one, root_sq]

theorem eps_two : eps 2 = -1 - eps 1 := by
  rw [show (2 : ZMod 3) = 1 + 1 by decide, eps_add, ← sq, eps_one_sq]

theorem eps_one_star : star (eps 1) = -1 - eps 1 := by
  rw [eps_star, show (-1 : ZMod 3) = 2 by decide, eps_two]

def π₃ : E := 1 - eps 1

theorem pi_ne_zero : π₃ ≠ 0 := by
  exact sub_ne_zero.mpr (eps_zero ▸ eps_injective.ne (by decide : (0 : ZMod 3) ≠ 1))

theorem star_pi_mul : star π₃ * π₃ = 3 := by
  rw [π₃, star_sub, star_one, eps_one_star]
  linear_combination -eps_one_sq

theorem pi_sq : π₃ ^ 2 = -eps 1 * 3 := by
  rw [π₃]
  linear_combination eps_one_sq

theorem pi_double_pow_dvd_iff (z : E) (m : ℕ) : π₃ ^ (2*m) ∣ z ↔ (3:E)^m ∣ z := by
  rw [pow_mul, pi_sq, mul_pow]
  have h : IsUnit (-eps 1) :=
    isUnit_iff_exists_inv.mpr ⟨-star (eps 1), by rw [neg_mul_neg, mul_comm, eps_unit]⟩
  constructor
  · exact dvd_trans (dvd_mul_left _ _)
  · apply dvd_trans
    simpa using mul_dvd_mul ((h.pow m).dvd : (-eps 1)^m ∣ 1) (dvd_refl ((3:E)^m))

theorem pi_sq_dvd_iff (z : E) : π₃ ^ 2 ∣ z ↔ (3:E) ∣ z := by
  simpa using pi_double_pow_dvd_iff z 1


theorem exists_coeff (z : E) : ∃ a b : ℤ, z = a + b * eps 1 := by
  obtain ⟨a,b,h⟩ : ∃ a b : ℤ, emb z = a + b * ω := z.property
  refine ⟨a,b,emb_injective ?_⟩
  rw [map_add, map_mul, map_intCast, map_intCast, emb_eps, phaseValue,
    show (1 : ZMod 3).val = 1 by decide, pow_one, h]

private noncomputable def res (z : E) : ZMod 3 :=
  ((exists_coeff z).choose : ZMod 3) + ((exists_coeff z).choose_spec.choose : ZMod 3)

private theorem res_of_coeff {z : E} (a b : ℤ) (h : z = a + b * eps 1) :
    res z = a + (b : ZMod 3) := by
  generalize hc : (exists_coeff z).choose = c at *
  let d := (exists_coeff z).choose_spec.choose
  have he : (c:E) + d * eps 1 = a + b * eps 1 := by
    rw [← hc, ← h]
    exact (exists_coeff z).choose_spec.choose_spec.symm
  have hs := congrArg star he
  rw [star_add, star_add, star_mul, star_mul, star_intCast, star_intCast, star_intCast,
    star_intCast] at hs
  have hne : eps 1 ≠ star (eps 1) := by
    rw [eps_star]
    exact eps_injective.ne (by decide)
  have hd : d = b := by
    apply Int.cast_injective (α := E)
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination he - hs
  rw [hd] at he
  have ha : c = a := Int.cast_injective (α := E) (add_right_cancel he)
  unfold res
  rw [show (exists_coeff z).choose_spec.choose = b from hd, hc.trans ha]

/-- Reduction modulo the prime 1−ω sends ω to 1. -/
def red : E →+* ZMod 3 where
  toFun := res
  map_one' := by simpa using res_of_coeff (z := 1) 1 0 (by simp)
  map_zero' := by simpa using res_of_coeff (z := 0) 0 0 (by simp)
  map_add' z w := by
    obtain ⟨a,b,h⟩ := exists_coeff z
    obtain ⟨c,d,k⟩ := exists_coeff w
    rw [res_of_coeff a b h, res_of_coeff c d k, res_of_coeff (z := z+w) (a+c) (b+d)
      (by rw [h,k]; push_cast; ring)]
    push_cast
    ring
  map_mul' z w := by
    obtain ⟨a,b,h⟩ := exists_coeff z
    obtain ⟨c,d,k⟩ := exists_coeff w
    rw [res_of_coeff a b h, res_of_coeff c d k,
      res_of_coeff (z := z*w) (a*c-b*d) (a*d+b*c-b*d)
        (by rw [h,k]; push_cast; linear_combination (b:E)*d * eps_one_sq)]
    push_cast
    have h3 : (3:ZMod 3) = 0 := by decide
    linear_combination -(b:ZMod 3)*d * h3

@[simp] theorem red_eps (t : ZMod 3) : red (eps t) = 1 := by
  have h : red (eps 1) = 1 := by
    change res (eps 1) = 1
    simpa using res_of_coeff (z := eps 1) 0 1 (by simp)
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by revert t; decide) with rfl|rfl|rfl
  · rw [eps_zero, map_one]
  · exact h
  · rw [show (2:ZMod 3) = 1+1 by decide, eps_add, map_mul, h, one_mul]

@[simp] theorem red_pi : red π₃ = 0 := by rw [π₃,map_sub,map_one,red_eps,sub_self]

@[simp] theorem red_star (z : E) : red (star z) = red z := by
  obtain ⟨a,b,rfl⟩ := exists_coeff z
  rw [star_add, star_mul, star_intCast, star_intCast, eps_star, map_add, map_add, map_mul,
    map_mul, red_eps, red_eps, mul_one, one_mul]

theorem red_zero_iff (z : E) : red z = 0 ↔ π₃ ∣ z := by
  constructor
  · obtain ⟨a,b,rfl⟩ := exists_coeff z
    rw [map_add, map_mul, map_intCast, map_intCast, red_eps, mul_one, ← Int.cast_add,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨c,hc⟩
    have he := congrArg (Int.cast (R := E)) hc
    norm_num at he
    refine ⟨star π₃ * c - b, ?_⟩
    calc
      _ = ((a:E) + b) - (1 - eps 1) * b := by ring
      _ = _ := by rw [he, ← star_pi_mul]; unfold π₃; ring
  · rintro ⟨w,rfl⟩
    rw [map_mul, red_pi, zero_mul]

theorem phase_quotient (t : ZMod 3) :
    ∃ v : E, 1 - eps t = π₃ * v ∧ red v = t := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by revert t; decide) with rfl|rfl|rfl
  · exact ⟨0, by rw [eps_zero, sub_self, mul_zero], map_zero _⟩
  · exact ⟨1, by rw [mul_one]; rfl, map_one _⟩
  · refine ⟨1 + eps 1, ?_, ?_⟩
    · rw [show (2:ZMod 3) = 1+1 by decide, eps_add, π₃]; ring
    · rw [map_add, map_one, red_eps]; decide


theorem pi_prime : Prime π₃ := by
  refine ⟨pi_ne_zero, ?_, ?_⟩
  · intro h
    exact (h.map red).ne_zero red_pi
  · intro a b h
    rw [← red_zero_iff, map_mul, mul_eq_zero] at h
    rwa [← red_zero_iff, ← red_zero_iff]

private theorem norm_pi_mul (w : E) :
    star (π₃ * w) * (π₃ * w) = 3 * (star w * w) := by
  rw [star_mul, ← star_pi_mul]
  ring

/-- Conjugation preserves the valuation at 1−ω. The formulation in
terms of divisibility works also for z=0. -/
theorem pi_pow_dvd_iff (z : E) (m : ℕ) :
    π₃ ^ m ∣ z ↔ (3:E)^m ∣ star z * z := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨star w * w, ?_⟩
    rw [star_mul, star_pow, ← star_pi_mul, mul_pow]
    ring
  · induction m generalizing z with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ']
      intro h
      have hz : π₃ ∣ z := by
        rw [← red_zero_iff]
        obtain ⟨c,hc⟩ := dvd_trans (dvd_mul_right (3:E) ((3:E)^m)) h
        have hr := congrArg red hc
        rw [map_mul, map_mul, red_star, ← star_pi_mul, map_mul, red_pi, mul_zero,
          zero_mul, mul_eq_zero] at hr
        exact hr.elim id id
      obtain ⟨w,rfl⟩ := hz
      rw [norm_pi_mul, mul_dvd_mul_iff_left (by norm_num : (3:E) ≠ 0)] at h
      exact mul_dvd_mul_left _ (ih w h)

theorem norm_coeff (a b : ℤ) :
    star ((a:E) + b * eps 1) * (a + b * eps 1) =
    ((a^2 - a*b + b^2 : ℤ) : E) := by
  rw [star_add, star_mul, star_intCast, star_intCast, eps_one_star]
  push_cast
  linear_combination -(b:E)^2 * eps_one_sq

/-- The norm-one elements are precisely the signed cubic roots. -/
theorem six_units {z : E} (h : star z * z = 1) : ∃ t, z = eps t ∨ z = -eps t := by
  obtain ⟨a,b,rfl⟩ := exists_coeff z
  rw [norm_coeff, ← Int.cast_one (R := E)] at h
  have he : a^2 - a*b + b^2 = 1 := Int.cast_injective (α := E) h
  have ha : a^2 ≤ 1 := by
    have : 3*a^2 ≤ 4 := by nlinarith [sq_nonneg (a - 2*b)]
    omega
  have hb : b^2 ≤ 1 := by
    have : 3*b^2 ≤ 4 := by nlinarith [sq_nonneg (b - 2*a)]
    omega
  have cases (c : ℤ) (hc : c^2 ≤ 1) : c = -1 ∨ c = 0 ∨ c = 1 := by
    have : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith
    omega
  rcases cases a ha with rfl | rfl | rfl <;> rcases cases b hb with rfl | rfl | rfl <;>
    norm_num at he <;> norm_num
  · exact ⟨2, Or.inl (by rw [eps_two]; ring)⟩
  · exact ⟨0, Or.inr (by rw [eps_zero])⟩
  · exact ⟨1, Or.inr rfl⟩
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨0, Or.inl eps_zero.symm⟩
  · exact ⟨2, Or.inr (by rw [eps_two]; ring)⟩

end StabilizerFlatness.Ternary
