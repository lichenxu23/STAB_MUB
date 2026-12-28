import StabilizerFlatness.MixedSetup
import StabilizerFlatness.MixedCommutation

namespace StabilizerFlatness.Mixed
set_option autoImplicit false

variable {A D : Setup}

theorem Allowed.physical (h : Allowed A) : A.weyl.Physical := by
  induction h with
  | other => exact System.prime_physical _ _
  | three => exact System.prime_physical _ _
  | product _ _ hc ha hd => exact ha.tensor hd hc

/-- On normalized pure states the global matrix definition implies actual
factorization across every allowed cut, and conversely. -/
theorem joint_product (hA : Allowed A) (hD : Allowed D)
    (hc : Nat.Coprime (Fintype.card A.X) (Fintype.card D.X))
    (ψ : A.X × D.X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (join A D).weyl.MatrixJoint ψ ↔ TensorStab A.weyl.MatrixJoint D.weyl.MatrixJoint ψ := by
  rw [← (hA.product hD hc).physical.joint_iff]
  simp only [← hA.physical.joint_iff, ← hD.physical.joint_iff, TensorStab]
  exact System.tensor_joint _ _ hA.laws hD.laws ψ hψ

/-- Flat joint data alone imply factorization, even at cuts involving three. -/
theorem flat_split (hA : Allowed A) (hD : Allowed D)
    (hc : Nat.Coprime (Fintype.card A.X) (Fintype.card D.X))
    (ψ : A.X × D.X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (hf : Flat (join A D).data ψ) :
    ∃ f g, (∑ x, Complex.normSq (f x) = 1) ∧ (∑ y, Complex.normSq (g y) = 1) ∧
      (∀ x y, ψ (x,y) = f x * g y) ∧ Flat A.data f ∧ Flat D.data g := by
  obtain ⟨f,g,hn,hm,he⟩ := split A.data D.data (hA.conductors hD hc) ψ hψ hf
  exact ⟨f,g,hn,hm,he,(flat_prod_iff A.data D.data hn hm he).mp hf⟩

/-- Theorem 2. The state is an arbitrary vector on the entire product.
The existential commuting subgroup is not restricted to the tested bases. -/
theorem mixed_rigidity (A : Setup) (h : Allowed A) (ψ : A.X → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    A.weyl.MatrixJoint ψ ↔ ∀ j,
      IsFlat (fun i => bornProbability (A.data.basis j i) ψ) ∧
      Binary.supportCount (fun i => bornProbability (A.data.basis j i) ψ) ∣ Fintype.card A.X := by
  rw [← h.physical.joint_iff]
  constructor
  · intro hs
    obtain ⟨hf,hd,_⟩ := h.certified.sound ψ hψ hs
    exact fun j => ⟨hf j,hd j⟩
  · intro hg
    exact h.certified.rigid ψ hψ (fun j => (hg j).1) (fun _ j => (hg j).2)

/-- Theorem 1. Away from characteristic three, flatness alone suffices. -/
theorem mixed_flatness (A : Setup) (h : Allowed A) (hd : ¬ 3 ∣ Fintype.card A.X)
    (ψ : A.X → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    A.weyl.MatrixJoint ψ ↔ ∀ j, IsFlat (fun i => bornProbability (A.data.basis j i) ψ) := by
  refine ⟨fun hs j => ((mixed_rigidity A h ψ hψ).mp hs j).1, fun hf => ?_⟩
  apply (h.physical.joint_iff ψ).mp
  apply h.certified.rigid ψ hψ hf
  have prime : Nat.Prime 3 := by decide
  have hc := (h.coprime 3).mpr (prime.coprime_iff_not_dvd.mpr hd).symm
  exact fun h3 => (prime.coprime_iff_not_dvd.mp hc.symm h3).elim

end StabilizerFlatness.Mixed

#print axioms StabilizerFlatness.Mixed.mixed_rigidity
#print axioms StabilizerFlatness.Mixed.mixed_flatness
