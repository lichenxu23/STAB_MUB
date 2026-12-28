import Mathlib.Data.Nat.Basic

namespace StabilizerFlatness.Ternary

set_option autoImplicit false

/-- Number of nonzero ternary digits. A digit two costs one factor. -/
def nu (r : ℕ) : ℕ :=
  if h : r = 0 then 0 else nu (r / 3) + (if r % 3 = 0 then 0 else 1)
termination_by r
decreasing_by omega

/-- Sum of ternary digits. A digit two costs two linear factors. -/
def weight (r : ℕ) : ℕ :=
  if h : r = 0 then 0 else weight (r / 3) + r % 3
termination_by r
decreasing_by omega

/-- At least one ternary digit equals one. -/
def hasOne (r : ℕ) : Prop :=
  if h : r = 0 then False else r % 3 = 1 ∨ hasOne (r / 3)
termination_by r
decreasing_by omega

@[simp] theorem nu_zero : nu 0 = 0 := by rw [nu]; simp
@[simp] theorem weight_zero : weight 0 = 0 := by rw [weight]; simp
@[simp] theorem not_hasOne_zero : ¬hasOne 0 := by rw [hasOne]; simp

theorem nu_step (r : ℕ) :
    nu r = nu (r / 3) + (if r % 3 = 0 then 0 else 1) := by
  by_cases h : r = 0
  · simp [h]
  · rw [nu, dif_neg h]

theorem weight_step (r : ℕ) : weight r = weight (r / 3) + r % 3 := by
  by_cases h : r = 0
  · simp [h]
  · rw [weight, dif_neg h]

theorem hasOne_step (r : ℕ) : hasOne r ↔ r % 3 = 1 ∨ hasOne (r / 3) := by
  by_cases h : r = 0
  · simp [h]
  · rw [hasOne, dif_neg h]

variable {n r s t : ℕ}

private theorem div_bound (hr : r < 3 ^ (n + 1)) : r / 3 < 3 ^ n := by
  rw [Nat.pow_succ] at hr
  omega

theorem nu_le (hr : r < 3^n) : nu r ≤ n := by
  induction n generalizing r with
  | zero => simp [show r = 0 by simpa using hr]
  | succ n ih =>
    have h := ih (div_bound hr)
    rw [nu_step]
    split <;> omega

private theorem complement_bound (hr : r < 3^n) : 3^n - 1 - r < 3^n := by omega

private theorem complement_nu (hr : r < 3^(n+1)) :
    nu (3^(n+1)-1-r) = nu (3^n-1-r/3) + if r%3 = 2 then 0 else 1 := by
  rw [nu_step, Nat.pow_succ]
  rw [Nat.pow_succ] at hr
  rw [show (3^n*3-1-r)/3 = 3^n-1-r/3 by omega]
  split <;> split <;> omega

private theorem complement_one (hr : r < 3^(n+1)) :
    hasOne (3^(n+1)-1-r) ↔ r%3 = 1 ∨ hasOne (3^n-1-r/3) := by
  rw [hasOne_step, Nat.pow_succ]
  rw [Nat.pow_succ] at hr
  rw [show (3^n*3-1-r)/3 = 3^n-1-r/3 by omega]
  rw [show (3^n*3-1-r)%3 = 2-r%3 by omega, show 2-r%3=1 ↔ r%3=1 by omega]

private theorem full_step (hr : r < 3^(n+1)) (hf : nu (3^(n+1)-1-r) = n+1) :
    r%3 ≤ 1 ∧ nu (3^n-1-r/3) = n := by
  have h := nu_le (complement_bound (div_bound hr))
  rw [complement_nu hr] at hf
  split at hf <;> omega

/-- The complement has no zero digit precisely when the exponent uses
only zeros and ones. In particular twice the exponent fits in n digits. -/
theorem nu_full (hr : r < 3^n) (hf : nu (3^n-1-r) = n) : 2*r < 3^n := by
  induction n generalizing r with
  | zero => simp only [Nat.pow_zero] at *; omega
  | succ n ih =>
    obtain ⟨hd, hh⟩ := full_step hr hf
    have h := ih (div_bound hr) hh
    rw [Nat.pow_succ]
    omega

private theorem full_no_one (hr : r < 3^n) (hf : nu (3^n-1-r) = n)
    (ho : ¬ hasOne (3^n-1-r)) : r = 0 := by
  induction n generalizing r with
  | zero => simpa using hr
  | succ n ih =>
    obtain ⟨hd, hh⟩ := full_step hr hf
    rw [complement_one hr, not_or] at ho
    have h := ih (div_bound hr) hh ho.2
    omega

/-- The additional moment with a linear factor leaves just the exponents
without a two and the isolated exponents twice a power of three. -/
theorem nu_split (hr : r < 3^n) (h : n-1 ≤ nu (3^n-1-r))
    (ho : hasOne (3^n-1-r) → n ≤ nu (3^n-1-r)) :
    nu (3^n-1-r) = n ∨ ∃ i < n, r = 2 * 3^i := by
  induction n generalizing r with
  | zero => exact Or.inl (Nat.eq_zero_of_le_zero (nu_le (complement_bound hr)))
  | succ n ih =>
    have hb := nu_le (complement_bound hr)
    by_cases hf : nu (3^(n+1)-1-r) = n+1
    · exact Or.inl hf
    have hno : ¬hasOne (3^(n+1)-1-r) := fun e => hf (le_antisymm hb (ho e))
    rw [complement_one hr, not_or] at hno
    have hn : nu (3^(n+1)-1-r) = n := by omega
    rw [complement_nu hr] at hn
    split at hn
    · have h0 := full_no_one (div_bound hr) hn hno.2
      exact Or.inr ⟨0, Nat.succ_pos _, by rw [Nat.pow_zero]; omega⟩
    · rcases ih (div_bound hr) (by omega) (fun e => (hno.2 e).elim) with hh | ⟨i, hi, he⟩
      · omega
      · refine Or.inr ⟨i+1, Nat.succ_lt_succ hi, ?_⟩
        rw [Nat.pow_succ]
        omega

/-- Doubling an exponent without twos is carry free. -/
theorem nu_double (hr : r < 3^n) (hf : nu (3^n-1-r) = n) :
    nu (3^n-1-2*r) + weight r = n ∧ weight (2*r) = 2 * weight r := by
  induction n generalizing r with
  | zero => simp [show r = 0 by simpa using hr]
  | succ n ih =>
    obtain ⟨hd, hh⟩ := full_step hr hf
    obtain ⟨hu, hw⟩ := ih (div_bound hr) hh
    rw [complement_nu (nu_full hr hf), weight_step r, weight_step (2*r),
      show 2*r/3 = 2*(r/3) by omega]
    have hd2 : (2*r)/3 = 2*(r/3) := by omega
    split <;> omega

/-- An even digit-wise sum of two zero-one strings forces equality
at every digit. -/
theorem nu_unique (hr : r < 3^n) (hs : s < 3^n) (ht : t < 3^n)
    (hfr : nu (3^n-1-r)=n) (hfs : nu (3^n-1-s)=n) (hft : nu (3^n-1-t)=n)
    (he : s+t = 2*r) : s = r ∧ t = r := by
  induction n generalizing r s t with
  | zero => simp only [Nat.pow_zero] at *; omega
  | succ n ih =>
    obtain ⟨dr, fr⟩ := full_step hr hfr
    obtain ⟨ds, fs⟩ := full_step hs hfs
    obtain ⟨dt, ft⟩ := full_step ht hft
    have h := ih (div_bound hr) (div_bound hs) (div_bound ht) fr fs ft (by omega)
    omega

theorem weight_succ (r : ℕ) : weight (r+1) ≤ weight r + 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [weight_step (r+1), weight_step r]
    by_cases hd : r%3 = 2
    · rw [show (r+1)/3 = r/3+1 by omega]
      have h := ih (r/3) (by omega)
      omega
    · rw [show (r+1)/3 = r/3 by omega]
      omega

/-- Adding exponents cannot increase the total digit sum. -/
theorem weight_add (s t : ℕ) : weight (s+t) ≤ weight s + weight t := by
  induction s using Nat.strong_induction_on generalizing t with
  | h s ih =>
    by_cases hs : s = 0
    · simp [hs]
    have h := ih (s/3) (by omega) (t/3)
    rw [weight_step (s+t), weight_step s, weight_step t]
    by_cases hd : s%3 + t%3 < 3
    · rw [show (s+t)/3 = s/3 + t/3 by omega]
      omega
    · rw [show (s+t)/3 = s/3 + t/3 + 1 by omega]
      have hw := weight_succ (s/3+t/3)
      omega

theorem weight_two_pow (i : ℕ) : weight (2 * 3^i) = 2 := by
  induction i with
  | zero => rw [Nat.pow_zero, Nat.mul_one, weight_step]; simp
  | succ i ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, weight_step, Nat.mul_div_cancel _ (by decide : 0 < 3),
      Nat.mul_mod_left, ih]

private theorem weight_high (hr : r < 3^n) : weight (3^n+r) = weight r+1 := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    rw [Nat.pow_zero, Nat.add_zero, weight_step]
  | succ n ih =>
    have h := ih (div_bound hr)
    rw [Nat.pow_succ, weight_step (3^n*3+r), weight_step r,
      show (3^n*3+r)/3 = 3^n+r/3 by omega, h]
    omega

/-- The degree folded back by q-1 has no greater weight. -/
theorem weight_wrap (hr : r < 3^n) : weight r ≤ weight (r+(3^n-1)) := by
  cases r with
  | zero => simp
  | succ r =>
    rw [show r+1+(3^n-1) = 3^n+r by omega, weight_high (by omega : r < 3^n)]
    exact weight_succ r

private theorem weight_pos (hr : 0 < r) : 0 < weight r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rw [weight_step]
    by_cases hd : r%3 = 0
    · have h := ih (r/3) (by omega) (by omega)
      omega
    · omega

private theorem weight_one (hr : r < 3^n) (h : weight r ≤ 1) :
    r = 0 ∨ ∃ i < n, r = 3^i := by
  induction n generalizing r with
  | zero => exact Or.inl (by simpa using hr)
  | succ n ih =>
    rw [weight_step] at h
    by_cases h0 : r/3 = 0
    · by_cases hz : r = 0
      · exact Or.inl hz
      · exact Or.inr ⟨0, Nat.succ_pos _, by rw [Nat.pow_zero]; omega⟩
    · have hp := weight_pos (by omega : 0 < r/3)
      obtain ⟨i, hi, he⟩ := (ih (div_bound hr) (by omega)).resolve_left h0
      exact Or.inr ⟨i+1, Nat.succ_lt_succ hi, by rw [Nat.pow_succ]; omega⟩

/-- Weight at most two means a constant, a Frobenius power or the
product of two Frobenius powers, allowing repeated indices. -/
theorem weight_small (hr : r < 3^n) (h : weight r ≤ 2) :
    r = 0 ∨ (∃ i < n, r = 3^i) ∨ (∃ i < n, ∃ j < n, r = 3^i + 3^j) := by
  induction n generalizing r with
  | zero => exact Or.inl (by simpa using hr)
  | succ n ih =>
    rw [weight_step] at h
    by_cases hd : r%3 = 0
    · rcases ih (div_bound hr) (by omega) with hz | ⟨i, hi, he⟩ | ⟨i, hi, j, hj, he⟩
      · left; omega
      · exact Or.inr (Or.inl ⟨i+1, Nat.succ_lt_succ hi, by rw [Nat.pow_succ]; omega⟩)
      · right; right
        exact ⟨i+1, Nat.succ_lt_succ hi, j+1, Nat.succ_lt_succ hj, by
          rw [Nat.pow_succ, Nat.pow_succ]; omega⟩
    · rcases weight_one (div_bound hr) (by omega) with hz | ⟨i, hi, he⟩
      · by_cases h1 : r = 1
        · exact Or.inr (Or.inl ⟨0, Nat.succ_pos _, h1⟩)
        · exact Or.inr (Or.inr ⟨0, Nat.succ_pos _, 0, Nat.succ_pos _, by
            rw [Nat.pow_zero]; omega⟩)
      · have hp0 : 0 < 3^i := Nat.pow_pos (by decide)
        have hp := weight_pos (by omega : 0 < r/3)
        exact Or.inr (Or.inr ⟨0, Nat.succ_pos _, i+1, Nat.succ_lt_succ hi, by
          rw [Nat.pow_zero, Nat.pow_succ]; omega⟩)

end StabilizerFlatness.Ternary

#print axioms StabilizerFlatness.Ternary.nu_split
#print axioms StabilizerFlatness.Ternary.nu_unique
#print axioms StabilizerFlatness.Ternary.weight_add
#print axioms StabilizerFlatness.Ternary.weight_small
