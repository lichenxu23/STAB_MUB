import StabilizerFlatness.SupportCompareUniform
import StabilizerFlatness.TranslationBasic

namespace StabilizerFlatness.Binary

set_option autoImplicit false

/-- Splitting off a factor of η from an entry removes a factor of two
from its norm. This only needs the multiplier on the left to be odd. -/
private theorem eta_dvd_of_norm {k : ℕ} (hk : ¬ 2 ∣ k) (m : ℕ) {c Q : G}
    (he : (k : G) * (star c * c) = 2 ^ m * Q) : η ^ m ∣ c := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    have hc : η ∣ c := by
      rw [← residue_eq_zero_iff]
      have he' := congrArg residue he
      rw [map_mul, map_natCast, map_mul, Translation.residue_star, map_mul, map_pow, map_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_pow (Nat.succ_ne_zero _), zero_mul] at he'
      have hn : (k : ZMod 2) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k 2).mp hk
      exact or_self_iff.mp (mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hn))
    obtain ⟨d, rfl⟩ := hc
    have hd : (k : G) * (star d * d) = 2 ^ m * Q := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : G) ≠ 0)
      calc
        _ = (k : G) * (star (η * d) * (η * d)) := by
          rw [← star_eta_mul, star_mul]
          ac_rfl
        _ = _ := by rw [he, pow_succ', mul_assoc]
    rw [pow_succ']
    exact mul_dvd_mul_left η (ih hd)

/-- A summand that survives division by ηⁿ and reduction modulo η
forces the comparison power of two to divide the support size. -/
private theorem compare_dvd {n r k : ℕ} {c Q : G} (hc : ¬ η ^ (n + 1) ∣ c)
    (he : (k : G) * (star c * c) = 2 ^ (n + r) * Q) : 2 ^ r ∣ k := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have hk : 2 ∣ k := by
      by_contra hn
      exact hc (dvd_trans (pow_dvd_pow η (show n + 1 ≤ n + (r + 1) by omega))
        (eta_dvd_of_norm hn (n + (r + 1)) he))
    obtain ⟨j, rfl⟩ := hk
    have hj : (j : G) * (star c * c) = 2 ^ (n + r) * Q := by
      apply mul_left_cancel₀ (two_ne_zero : (2 : G) ≠ 0)
      simpa only [Nat.cast_mul, Nat.cast_ofNat, ← Nat.add_assoc, pow_succ' (2 : G) (n + r),
        mul_assoc] using he
    rw [pow_succ']
    exact mul_dvd_mul_left 2 (ih hj)

variable {n : ℕ}

/-- The selected point contributes a unit after scaling the pairing.
A perturbation in η times the lattice cannot cancel that contribution. -/
private theorem survives_perturbation {t u v : Bits n → G} (ht : t ∈ lattice n)
    (hv : v ∈ lattice n) (hn : star (innerG t u) * innerG t u = 2 ^ n) :
    ¬ η ^ (n + 1) ∣ innerG t (u + η • v) := by
  have hd : η ^ (n + 1) ∣ η * innerG t v := by
    rw [pow_succ']
    exact mul_dvd_mul_left η (pairing_integral ht hv)
  have ha : innerG t (u + η • v) = innerG t u + η * innerG t v := by
    simp only [innerG, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm η]
  rw [ha, dvd_add_left hd]
  rintro ⟨b, hb⟩
  rw [hb, pow_succ, mul_assoc] at hn
  have hr := offdiag_residue (n := n) hn
  rw [map_mul, residue_eta, zero_mul] at hr
  exact zero_ne_one hr

/-- Compare a constant vector with a perturbation in η times the lattice.
The flatness equation alone suffices here, independently of the parity
of the common input norm. -/
theorem support_compare_core (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (hc : ∃ v ∈ lattice n, ∀ x, z x - 1 = η * v x)
    {k : ℕ} {Q : G}
    (hf : ∀ y, decG M z y ≠ 0 →
      (k : G) * (star (decG M z y) * decG M z y) = 2^n * Q) :
    ∃ r : ℕ, (Finset.univ.filter (fun y => decG M 1 y ≠ 0)).card = 2^r ∧
      2^r ∣ k ∧ ∀ y, decG M 1 y ≠ 0 →
        (2 : G)^r * (star (decG M 1 y) * decG M 1 y) = 2^n := by
  have hex : ∃ y, decG M 1 y ≠ 0 := by
    by_contra! h
    have he := decG_inner M (lattice_one n) (lattice_one n)
    simp only [innerG, h, mul_zero, Finset.sum_const_zero, Pi.one_apply, star_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_bits,
      Nat.cast_pow, Nat.cast_ofNat] at he
    exact pow_ne_zero n (two_ne_zero : (2 : G) ≠ 0) he.symm
  obtain ⟨u, hu⟩ := hex
  let S := Finset.univ.filter (fun y => decG M 1 y ≠ 0)
  obtain ⟨r, t, hcard, ht, htu, ht0, htval⟩ :=
    affine_selector S (uniform_affine M hm) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
  have hnorm (y : Bits n) (hy : decG M 1 y ≠ 0) :
      (2 : G)^r * (star (decG M 1 y) * decG M 1 y) = 2^n := by
    have h := uniform_flat M hm y hy
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  refine ⟨r, hcard, ?_, hnorm⟩
  have htest : innerG t (decG M 1) = star (η ^ r) * decG M 1 u := by
    rw [innerG, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · rw [htu]
    · intro x _ hxu
      by_cases hx : decG M 1 x = 0
      · rw [hx, mul_zero]
      · rw [ht0 x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) hxu, star_zero, zero_mul]
  have hmul (b : G) : star (star (η ^ r) * b) * (star (η ^ r) * b) =
      (2 : G)^r * (star b * b) := by
    rw [star_mul, star_star, ← star_eta_mul, mul_pow, star_pow]
    ac_rfl
  have hn : star (innerG t (decG M 1)) * innerG t (decG M 1) = 2 ^ n := by
    rw [htest, hmul, hnorm u hu]
  obtain ⟨v, hv, hvz⟩ := hc
  have hdec : decG M z = decG M 1 + η • decG M v := by
    have hz : z = 1 + η • v := by
      funext x
      rw [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, add_comm, ← hvz, sub_add_cancel]
    rw [hz, decG_add M (lattice_one n) ((lattice n).smul_mem η hv), decG_smul M hv]
  have hsurv : ¬ η ^ (n + 1) ∣ innerG t (decG M z) := by
    rw [hdec]
    exact survives_perturbation ht (decG_mem M hv) hn
  by_contra hbad
  apply hsurv
  apply Finset.dvd_sum
  intro x _
  rcases htval x with he | he
  · rw [he, star_zero, zero_mul]
    exact dvd_zero _
  rw [he]
  by_cases hx : decG M z x = 0
  · rw [hx, mul_zero]
    exact dvd_zero _
  by_contra hterm
  apply hbad
  apply compare_dvd (Q := Q) hterm
  rw [hmul, mul_left_comm, hf x hx, pow_add]
  ac_rfl

/-- Step 1 of binary rigidity in the hypotheses used for the canonical vector. -/
theorem support_compare (M : BinMat n) (hm : ∀ j k, M j k = M k j)
    {z : Bits n → G} (_hz : z ∈ lattice n) (hc : ∃ v ∈ lattice n, ∀ x, z x - 1 = η * v x)
    {k : ℕ} {Q : G} (_hk : 0 < k) (_hq : residue Q = 1)
    (hf : ∀ y, decG M z y ≠ 0 →
      (k : G) * (star (decG M z y) * decG M z y) = 2^n * Q) :
    ∃ r : ℕ, (Finset.univ.filter (fun y => decG M 1 y ≠ 0)).card = 2^r ∧
      2^r ∣ k ∧ ∀ y, decG M 1 y ≠ 0 →
        (2 : G)^r * (star (decG M 1 y) * decG M 1 y) = 2^n :=
  support_compare_core M hm hc hf

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.support_compare_core
#print axioms StabilizerFlatness.Binary.support_compare
