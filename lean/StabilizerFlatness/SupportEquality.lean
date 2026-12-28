import StabilizerFlatness.SupportCompare
import StabilizerFlatness.BinaryCollision

namespace StabilizerFlatness.Binary

set_option autoImplicit false
variable {n : ℕ} {B : Type*} [Fintype B]

/-- Each decoded support size is at least the corresponding size for
the constant vector. Equality of the two reciprocal sums makes every
comparison an equality, so each size is a power of two dividing 2^n. -/
theorem support_eq (F : DecodedSpread n B) {z : Bits n → G} (hz : z ∈ lattice n)
    (hc : ∃ v ∈ lattice n, ∀ x, z x - 1 = η * v x)
    {Q : G} (hQ : Q ≠ 0) (hu : ∀ x, star (z x) * z x = Q)
    (k : B → ℕ) (hp : ∀ j, 0 < k j)
    (hk : ∀ j y, decG (F.matrix j) z y ≠ 0 →
      (k j : G) * (star (decG (F.matrix j) z y) * decG (F.matrix j) z y) = 2^n * Q)
    (j : B) :
    k j = (Finset.univ.filter (fun y => decG (F.matrix j) 1 y ≠ 0)).card ∧ k j ∣ 2 ^ n := by
  choose r hr hd hn using fun i => support_compare_core (F.matrix i) (F.symmetric i) hc (hk i)
  let ℓ (i : B) := 2 ^ r i
  have hl (i : B) : 0 < ℓ i := pow_pos (by decide) _
  have hcmp (i : B) (_hi : i ∈ Finset.univ) : (k i : ℝ)⁻¹ ≤ (ℓ i : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (hl i)) (Nat.cast_le.mpr (Nat.le_of_dvd (hp i) (hd i)))
  have hsum : (∑ i, (k i : ℝ)⁻¹) = ∑ i, (ℓ i : ℝ)⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0))
    rw [collision_sum F hz hQ hu k hp hk]
    symm
    apply collision_sum F (lattice_one n) (Q := 1) one_ne_zero (fun x => by simp) ℓ hl
    intro i y hy
    rw [mul_one, show ℓ i = 2 ^ r i from rfl, Nat.cast_pow, Nat.cast_ofNat]
    exact hn i y hy
  have hkj : k j = 2 ^ r j := Nat.cast_inj (R := ℝ) |>.mp <| inv_injective
    ((Finset.sum_eq_sum_iff_of_le hcmp).mp hsum j (Finset.mem_univ _))
  refine ⟨hkj.trans (hr j).symm, ?_⟩
  have hle : 2 ^ r j ≤ 2 ^ n := by
    rw [← hr j, ← card_bits n, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rw [hkj]
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hle)

/-- Step 2 of binary rigidity in the hypotheses of a canonical input. -/
theorem support_dvd (F : DecodedSpread n B) {z : Bits n → G} (hz : z ∈ lattice n)
    {Q : G} (hQ : residue Q = 1) (hu : ∀ x, star (z x) * z x = Q)
    (hc : ∃ v ∈ lattice n, ∀ x, z x - 1 = η * v x)
    (k : B → ℕ) (hp : ∀ j, 0 < k j)
    (hk : ∀ j y, decG (F.matrix j) z y ≠ 0 →
      (k j : G) * (star (decG (F.matrix j) z y) * decG (F.matrix j) z y) = 2^n * Q) :
    ∀ j, k j ∣ 2 ^ n := by
  have hQ' : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact zero_ne_one hQ
  exact fun j => (support_eq F hz hc hQ' hu k hp hk j).2

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.support_eq
#print axioms StabilizerFlatness.Binary.support_dvd

