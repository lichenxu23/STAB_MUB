import StabilizerFlatness.Flatness

namespace StabilizerFlatness.Mixed
open scoped ComplexConjugate
set_option autoImplicit false
noncomputable section
structure Data (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] where
  basis : B → X → X → ℂ
  orth : ∀ j i k, ∑ x, conj (basis j i x) * basis j k x = if i=k then 1 else 0
  dual : B → X → X → X → ℂ
  recon : ∀ x y s t, (∑ j, ∑ i, dual j i x y * (conj (basis j i s) * basis j i t)) =
    if x=s ∧ y=t then 1 else 0
  herm : ∀ j i x y, conj (dual j i x y) = dual j i y x
  N : ℕ
  pos : 0 < N
  poly : ∀ (z : ℂ), IsPrimitiveRoot z N → ∀ j i x y, ∃ P : Polynomial ℚ,
    Polynomial.aeval z P = dual j i x y

variable {X B Y D : Type} [Fintype X] [DecidableEq X] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype D]

def prod (F : Data X B) (G : Data Y D) : Data (X × Y) (B × D) where
  basis j i x := F.basis j.1 i.1 x.1 * G.basis j.2 i.2 x.2
  orth := by
    rintro ⟨j,k⟩ ⟨i,l⟩ ⟨a,b⟩
    simp only [Fintype.sum_prod_type, map_mul, Prod.mk.injEq]
    conv_lhs =>
      arg 2; ext x; arg 2; ext y
      rw [mul_mul_mul_comm]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, F.orth, G.orth]
    split_ifs <;> simp_all
  dual j i x y := F.dual j.1 i.1 x.1 y.1 * G.dual j.2 i.2 x.2 y.2
  recon := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨s,t⟩ ⟨s',t'⟩
    simp only [Fintype.sum_prod_type, map_mul, Prod.mk.injEq]
    have h := congrArg₂ (· * ·) (F.recon x x' s s') (G.recon y y' t t')
    dsimp only at h
    refine Eq.trans ?_ (h.trans ?_)
    · rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    · split_ifs <;> simp_all
  herm := by intros; rw [map_mul, F.herm, G.herm]
  N := F.N * G.N
  pos := Nat.mul_pos F.pos G.pos
  poly := by
    intro z hz j i x y
    have hn := Nat.mul_pos F.pos G.pos
    obtain ⟨P, hP⟩ := F.poly _ (hz.pow hn (mul_comm _ _)) j.1 i.1 x.1 y.1
    obtain ⟨Q, hQ⟩ := G.poly _ (hz.pow hn rfl) j.2 i.2 x.2 y.2
    refine ⟨P.comp (Polynomial.X ^ G.N) * Q.comp (Polynomial.X ^ F.N), ?_⟩
    rw [map_mul, Polynomial.aeval_comp, Polynomial.aeval_comp, map_pow, map_pow,
      Polynomial.aeval_X, hP, hQ]

end
end StabilizerFlatness.Mixed
