import StabilizerFlatness.MixedBasic
import StabilizerFlatness.BinaryLiftBasic

namespace StabilizerFlatness.Mixed

open scoped ComplexConjugate

set_option autoImplicit false

variable {X B Y D : Type} [Fintype X] [DecidableEq X] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype D]

/-- Every tested table is flat on its own positive support. -/
def Flat (F : Data X B) (ψ : X → ℂ) : Prop :=
  ∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ)

noncomputable def count (F : Data X B) (ψ : X → ℂ) (j : B) : ℕ :=
  Binary.supportCount (fun i => bornProbability (F.basis j i) ψ)

/-- Each tested support size divides the dimension of the whole system. -/
def Divides (F : Data X B) (ψ : X → ℂ) : Prop :=
  ∀ j, count F ψ j ∣ Fintype.card X

theorem born_prod (F : Data X B) (G : Data Y D)
    {ψ : X × Y → ℂ} {f : X → ℂ} {g : Y → ℂ}
    (he : ∀ x y, ψ (x,y) = f x * g y) (j : B) (k : D) (i : X) (l : Y) :
    bornProbability ((prod F G).basis (j,k) (i,l)) ψ =
      bornProbability (F.basis j i) f * bornProbability (G.basis k l) g := by
  unfold bornProbability
  rw [← Complex.normSq_mul, Finset.sum_mul_sum, Fintype.sum_prod_type]
  apply congrArg
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change conj (F.basis j i x * G.basis k l y) * ψ (x,y) = _
  rw [he, map_mul, mul_mul_mul_comm]

private theorem positive_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    have hn := h.ne'
    exact ⟨lt_of_le_of_ne ha (left_ne_zero_of_mul hn).symm,
      lt_of_le_of_ne hb (right_ne_zero_of_mul hn).symm⟩
  · exact fun ⟨h,k⟩ => mul_pos h k

theorem positive_entry (F : Data X B) {f : X → ℂ}
    (hf : ∑ x, Complex.normSq (f x) = 1) (j : B) :
    ∃ i, 0 < bornProbability (F.basis j i) f := by
  have hs := sum_bornProbability _ f (basis_resolution (F.orth j)) hf
  by_contra! h
  have he (i : X) : bornProbability (F.basis j i) f = 0 :=
    le_antisymm (h i) (Complex.normSq_nonneg _)
  simp [he] at hs

/-- Local positive entries can be compared by fixing a single positive
entry in the other factor. No full-support measurement is used here. -/
theorem flat_prod_iff (F : Data X B) (G : Data Y D) [Nonempty B] [Nonempty D]
    {ψ : X × Y → ℂ} {f : X → ℂ} {g : Y → ℂ}
    (hf : ∑ x, Complex.normSq (f x) = 1) (hg : ∑ y, Complex.normSq (g y) = 1)
    (he : ∀ x y, ψ (x,y) = f x * g y) :
    Flat (prod F G) ψ ↔ Flat F f ∧ Flat G g := by
  constructor
  · intro h
    constructor
    · intro j i l hi hl
      let k := Classical.arbitrary D
      obtain ⟨b,hb⟩ := positive_entry G hg k
      apply mul_right_cancel₀ hb.ne'
      rw [← born_prod F G he, ← born_prod F G he]
      apply h (j,k)
      · simp only [born_prod F G he]; exact mul_pos hi hb
      · simp only [born_prod F G he]; exact mul_pos hl hb
    · intro k i l hi hl
      let j := Classical.arbitrary B
      obtain ⟨b,hb⟩ := positive_entry F hf j
      apply mul_left_cancel₀ hb.ne'
      rw [← born_prod F G he, ← born_prod F G he]
      apply h (j,k)
      · simp only [born_prod F G he]; exact mul_pos hb hi
      · simp only [born_prod F G he]; exact mul_pos hb hl
  · rintro ⟨h,k⟩ ⟨j,b⟩ ⟨i,l⟩ ⟨r,s⟩ hi hr
    simp only [born_prod F G he] at hi hr ⊢
    obtain ⟨hi',hl'⟩ := (positive_pair (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).mp hi
    obtain ⟨hr',hs'⟩ := (positive_pair (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).mp hr
    exact congrArg₂ (· * ·) (h j i r hi' hr') (k b l s hl' hs')

/-- The positive support of the joint table is a Cartesian product. -/
theorem count_prod (F : Data X B) (G : Data Y D)
    {ψ : X × Y → ℂ} {f : X → ℂ} {g : Y → ℂ}
    (he : ∀ x y, ψ (x,y) = f x * g y) (j : B) (k : D) :
    count (prod F G) ψ (j,k) = count F f j * count G g k := by
  classical
  unfold count Binary.supportCount
  rw [← Finset.card_product]
  apply congrArg Finset.card
  ext ⟨i,l⟩
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    born_prod F G he]
  exact positive_pair (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem divides_prod (F : Data X B) (G : Data Y D)
    {ψ : X × Y → ℂ} {f : X → ℂ} {g : Y → ℂ}
    (he : ∀ x y, ψ (x,y) = f x * g y)
    (hl : Divides F f) (hr : Divides G g) : Divides (prod F G) ψ := by
  rintro ⟨j,k⟩
  rw [count_prod F G he, Fintype.card_prod]
  exact mul_dvd_mul (hl j) (hr k)

/-- A full-support basis on the left lets one cancel its entire dimension
from the global support test. The right factor may have no such basis. -/
theorem divides_right (F : Data X B) (G : Data Y D) [Nonempty X]
    {ψ : X × Y → ℂ} {f : X → ℂ} {g : Y → ℂ}
    (he : ∀ x y, ψ (x,y) = f x * g y)
    (hs : ∃ j, count F f j = Fintype.card X) (hd : Divides (prod F G) ψ) :
    Divides G g := by
  obtain ⟨j,hj⟩ := hs
  intro k
  have h := hd (j,k)
  rw [count_prod F G he, hj, Fintype.card_prod] at h
  exact (Nat.mul_dvd_mul_iff_left Fintype.card_pos).mp h

end StabilizerFlatness.Mixed

#print axioms StabilizerFlatness.Mixed.flat_prod_iff
#print axioms StabilizerFlatness.Mixed.count_prod
#print axioms StabilizerFlatness.Mixed.divides_prod
#print axioms StabilizerFlatness.Mixed.divides_right
