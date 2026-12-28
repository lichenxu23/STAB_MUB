import StabilizerFlatness.MixedRigidity

namespace StabilizerFlatness.Mixed
set_option autoImplicit false
variable {A D : Setup}

theorem norm_tensor {f : A.X → ℂ} {g : D.X → ℂ} {ψ : A.X × D.X → ℂ}
    (hf : ∑ x, Complex.normSq (f x) = 1) (hg : ∑ y, Complex.normSq (g y) = 1)
    (he : ∀ x y, ψ (x,y) = f x * g y) : ∑ x, Complex.normSq (ψ x) = 1 := by
  simp only [Fintype.sum_prod_type, he, map_mul, ← Finset.mul_sum, hg, mul_one, hf]

private theorem basis_prime {p n : ℕ} [Fact p.Prime] {B : Type} [Fintype B]
    (hn : 1 ≤ n) (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB)
    (j : B) (i : Labels (Fin n) p) :
    (block hn F hF).weyl.Joint (F.basis j i) :=
  (System.prime_joint _ (basis_norm (F.orthonormal j) i)).mpr
    ⟨F.block j,F.basis j,F.lagrangian j,F.orthonormal j,F.joint j,i,rfl⟩

/-- Measured kets are genuine global stabilizers. -/
theorem Allowed.basis_joint (h : Allowed A) (j : A.B) (i : A.X) :
    A.weyl.Joint (A.data.basis j i) := by
  induction h with
  | other _ hn F hF => exact basis_prime hn F hF j i
  | three hn e => exact basis_prime hn (Ternary.fieldBases e) (Ternary.field_complete e) j i
  | @product A D hA hD hc ha hd =>
    obtain ⟨j,k⟩ := j
    obtain ⟨i,l⟩ := i
    apply (System.tensor_joint _ _ hA.laws hD.laws _
      (basis_norm ((join A D).data.orth (j,k)) (i,l))).mpr
    exact ⟨_,_,basis_norm (A.data.orth j) i,basis_norm (D.data.orth k) l,
      fun _ _ => rfl,ha j i,hd k l⟩

theorem Allowed.full_example (h : Allowed A) :
    ∃ f : A.X → ℂ, (∑ x, Complex.normSq (f x) = 1) ∧ Flat A.data f ∧
      ∃ j, count A.data f j = Fintype.card A.X := by
  obtain ⟨j⟩ := A.nb
  obtain ⟨i⟩ := A.nx
  have hn := basis_norm (A.data.orth j) i
  obtain ⟨hf,_,hfull⟩ := h.certified.sound _ hn (h.basis_joint j i)
  exact ⟨_, hn, hf, hfull⟩

/-- A flat table with some tested support exactly two thirds of the
dimension, the support obstruction produced by the Strange state. -/
def Witness (A : Setup) : Prop :=
  ∃ f : A.X → ℂ, (∑ x, Complex.normSq (f x) = 1) ∧ Flat A.data f ∧
    ∃ j, 3 * count A.data f j = 2 * Fintype.card A.X

theorem Witness.left (w : Witness A) (h : Allowed D) : Witness (join A D) := by
  obtain ⟨f,hf,ff,j,hj⟩ := w
  obtain ⟨g,hg,fg,k,hk⟩ := h.full_example
  let ψ : A.X × D.X → ℂ := fun x => f x.1 * g x.2
  have he (x y) : ψ (x,y) = f x * g y := rfl
  refine ⟨ψ,norm_tensor hf hg he,(flat_prod_iff A.data D.data hf hg he).mpr ⟨ff,fg⟩,(j,k),?_⟩
  change 3 * count (prod A.data D.data) ψ (j,k) = 2 * Fintype.card (A.X × D.X)
  rw [count_prod _ _ he, Fintype.card_prod, hk, ← mul_assoc, hj, mul_assoc]

theorem Witness.right (w : Witness D) (h : Allowed A) : Witness (join A D) := by
  obtain ⟨g,hg,fg,k,hk⟩ := w
  obtain ⟨f,hf,ff,j,hj⟩ := h.full_example
  let ψ : A.X × D.X → ℂ := fun x => f x.1 * g x.2
  have he (x y) : ψ (x,y) = f x * g y := rfl
  refine ⟨ψ,norm_tensor hf hg he,(flat_prod_iff A.data D.data hf hg he).mpr ⟨ff,fg⟩,(j,k),?_⟩
  change 3 * count (prod A.data D.data) ψ (j,k) = 2 * Fintype.card (A.X × D.X)
  rw [count_prod _ _ he, Fintype.card_prod, hj, mul_left_comm, hk, mul_left_comm]

theorem two_thirds_not_dvd {k d : ℕ} (hd : 0 < d) (h : 3*k = 2*d) : ¬ k ∣ d := by
  have hk : 0 < k := by omega
  rintro ⟨m,hm⟩
  have ht : 3 = 2*m := by
    apply Nat.eq_of_mul_eq_mul_right hk
    rw [h,hm,mul_assoc,mul_comm m k]
  omega

end StabilizerFlatness.Mixed
