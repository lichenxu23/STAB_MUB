import StabilizerFlatness.MixedBasic
import StabilizerFlatness.MixedSplitCRT
import StabilizerFlatness.MixedSplitFactor

namespace StabilizerFlatness.Mixed

open scoped ComplexConjugate
open Polynomial
set_option autoImplicit false

variable {X B Y D : Type} [Fintype X] [DecidableEq X] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype D]

omit [DecidableEq X] in
private theorem born_expansion (b ψ : X → ℂ) :
    bornWeight b ψ = ∑ st : X × X,
      (conj (b st.1) * b st.2) * pureKernel ψ st.1 st.2 := by
  simp only [bornWeight, map_sum, map_mul, Complex.conj_conj,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  unfold pureKernel
  ring

/-- Apply the dual reconstruction equation to the rank-one kernel. The
weights are the actual Born probabilities of the supplied amplitude array. -/
theorem joint_reconstruction (F : Data X B) (ψ : X → ℂ) (x y : X) :
    (∑ ji : B × X, F.dual ji.1 ji.2 x y * bornWeight (F.basis ji.1 ji.2) ψ) =
      pureKernel ψ x y := by
  simp only [born_expansion, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h (st : X × X) :
      (∑ ji : B × X, F.dual ji.1 ji.2 x y *
        (conj (F.basis ji.1 ji.2 st.1) * F.basis ji.1 ji.2 st.2)) =
      if (x,y) = st then 1 else 0 := by
    rcases st with ⟨s,t⟩
    simpa only [Fintype.sum_prod_type, Prod.mk.injEq] using F.recon x y s t
  simp only [← Finset.sum_mul, ← mul_assoc] at h ⊢
  simp only [h, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

/-- Orthogonality supplies normalization, so flatness makes every actual
coefficient in the reconstruction a rational number. -/
theorem rational_coefficients (F : Data X B) (ψ : X → ℂ)
    (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hf : ∀ j, IsFlat (fun i => bornProbability (F.basis j i) ψ)) (r : B × X) :
    ∃ c : ℚ, algebraMap ℚ ℂ c = bornWeight (F.basis r.1 r.2) ψ := by
  apply (rational_born_iff _ _).mp
  exact (hf r.1).rational (fun _ => Complex.normSq_nonneg _)
    (sum_bornProbability _ ψ (basis_resolution (F.orth r.1)) hn) r.2

/-- One polynomial per joint matrix entry, with rational coefficients.
At the first root this gives the kernel. At the second it gives its partial
transpose because the left dual is Hermitian. -/
theorem partial_transpose_polynomials (F : Data X B) (G : Data Y D)
    (hc : Nat.Coprime F.N G.N) (ψ : X × Y → ℂ)
    (hq : ∀ r : (B × D) × (X × Y), ∃ c : ℚ,
      algebraMap ℚ ℂ c = bornWeight ((prod F G).basis r.1 r.2) ψ)
    {α β : ℂ} (ha : IsPrimitiveRoot α F.N) (hb : IsPrimitiveRoot β G.N)
    (x y : X × Y) :
    ∃ P : Polynomial ℚ, aeval (α * β) P = pureKernel ψ x y ∧
      aeval (conj α * β) P = partialTranspose (pureKernel ψ) x y := by
  have hterm (r : (B × D) × (X × Y)) :
      ∃ P : Polynomial ℚ, aeval (α * β) P =
          (prod F G).dual r.1 r.2 x y * bornWeight ((prod F G).basis r.1 r.2) ψ ∧
        aeval (conj α * β) P = (prod F G).dual r.1 r.2 (y.1,x.2) (x.1,y.2) *
          bornWeight ((prod F G).basis r.1 r.2) ψ := by
    obtain ⟨c,hc'⟩ := hq r
    obtain ⟨P,hP⟩ := F.poly _ ha r.1.1 r.2.1 x.1 y.1
    obtain ⟨Q,hQ⟩ := G.poly _ hb r.1.2 r.2.2 x.2 y.2
    obtain ⟨T,hT,hT'⟩ := selective_polynomial hc ha hb P Q
    refine ⟨T * C c, ?_, ?_⟩
    · rw [map_mul, hT, hP, hQ, aeval_C, hc']
      rfl
    · rw [map_mul, hT', hP, hQ, F.herm, aeval_C, hc']
      rfl
  choose P hP hP' using hterm
  refine ⟨∑ r, P r, ?_, ?_⟩
  · simp only [map_sum, hP, joint_reconstruction]
  · simp only [map_sum, hP', joint_reconstruction, partialTranspose]

/-- Rational joint probabilities and coprime conductors force all minors
of the partially transposed kernel to vanish. -/
theorem partial_transpose_minors (F : Data X B) (G : Data Y D)
    (hc : Nat.Coprime F.N G.N) (ψ : X × Y → ℂ)
    (hq : ∀ r : (B × D) × (X × Y), ∃ c : ℚ,
      algebraMap ℚ ℂ c = bornWeight ((prod F G).basis r.1 r.2) ψ) :
    VanishingMinors (partialTranspose (pureKernel ψ)) := by
  have ha : IsPrimitiveRoot (primeRoot F.N) F.N :=
    Complex.isPrimitiveRoot_exp _ F.pos.ne'
  have hb : IsPrimitiveRoot (primeRoot G.N) G.N :=
    Complex.isPrimitiveRoot_exp _ G.pos.ne'
  choose P hP hP' using partial_transpose_polynomials F G hc ψ hq ha hb
  have h := primitive_root_minors (Nat.mul_pos F.pos G.pos) (primitive_product hc ha hb)
    (primitive_product hc (primitive_conjugate ha) hb) P
  simp only [hP,hP'] at h
  exact h (pureKernel_minors ψ)

/-- Across any cut with coprime conductors, a normalized ket with flat
joint tables splits into two normalized kets. -/
theorem split (F : Data X B) (G : Data Y D) (hc : Nat.Coprime F.N G.N)
    (ψ : X × Y → ℂ) (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hf : ∀ j, IsFlat (fun i => bornProbability ((prod F G).basis j i) ψ)) :
    ∃ (f : X → ℂ) (g : Y → ℂ), (∑ x, Complex.normSq (f x) = 1) ∧
      (∑ y, Complex.normSq (g y) = 1) ∧ ∀ x y, ψ (x,y) = f x * g y :=
  factor_of_partialTranspose ψ hn (partial_transpose_minors F G hc ψ
    (rational_coefficients _ ψ hn hf))

end StabilizerFlatness.Mixed

#print axioms StabilizerFlatness.Mixed.joint_reconstruction
#print axioms StabilizerFlatness.Mixed.partial_transpose_minors
#print axioms StabilizerFlatness.Mixed.split
