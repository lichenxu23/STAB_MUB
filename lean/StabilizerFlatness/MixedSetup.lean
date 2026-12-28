import StabilizerFlatness.MixedPrime

namespace StabilizerFlatness.Mixed
set_option autoImplicit false
noncomputable section

/-- Bookkeeping for the computational labels, the measured bases and
the elementary Weyl action. No predicate on the measured state is stored. -/
structure Setup where
  X : Type
  B : Type
  [fx : Fintype X]
  [dx : DecidableEq X]
  [fb : Fintype B]
  [nx : Nonempty X]
  [nb : Nonempty B]
  data : Data X B
  weyl : System X

attribute [instance] Setup.fx Setup.dx Setup.fb Setup.nx Setup.nb

open Ternary

def block {p n : ℕ} [Fact p.Prime] {B : Type} [Fintype B] (hn : 1 ≤ n)
    (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB) : Setup where
  X := Labels (Fin n) p
  B := B
  nb := Fintype.card_pos_iff.mp (by rw [hF.1]; omega)
  data := oneBlock hn F hF
  weyl := System.prime p n

def join (A D : Setup) : Setup where
  X := A.X × D.X
  B := A.B × D.B
  data := prod A.data D.data
  weyl := A.weyl.tensor D.weyl

/-- All nonempty finite products of distinct prime-power blocks, in
any order and parenthesization. Only the ternary leaf is prescribed. -/
inductive Allowed : Setup → Prop where
  | other {p n : ℕ} [Fact p.Prime] {B : Type} [Fintype B] (hp : p ≠ 3) (hn : 1 ≤ n)
      (F : StabilizerBases p n B (primeRoot p)) (hF : F.IsCompleteMUB) :
      Allowed (block hn F hF)
  | three {n : ℕ} {K : Type} [Field K] [Fintype K] [Algebra (ZMod 3) K]
      (hn : 1 ≤ n) (e : Labels (Fin n) 3 ≃ₗ[ZMod 3] K) :
      Allowed (block hn (fieldBases e) (field_complete e))
  | product {A D : Setup} (hA : Allowed A) (hD : Allowed D)
      (hc : Nat.Coprime (Fintype.card A.X) (Fintype.card D.X)) : Allowed (join A D)

namespace Allowed
variable {A D : Setup}

theorem coprime (h : Allowed A) (m : ℕ) :
    Nat.Coprime A.data.N m ↔ Nat.Coprime (Fintype.card A.X) m := by
  induction h with
  | other _ hn F hF => exact oneBlock_coprime hn F hF m
  | three hn e => exact oneBlock_coprime hn (fieldBases e) (field_complete e) m
  | @product A D _ _ _ ha hd =>
    change Nat.Coprime (A.data.N * D.data.N) m ↔ Nat.Coprime (Fintype.card (A.X × D.X)) m
    rw [Fintype.card_prod, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, ha, hd]

theorem conductors (hA : Allowed A) (hD : Allowed D)
    (hc : Nat.Coprime (Fintype.card A.X) (Fintype.card D.X)) :
    Nat.Coprime A.data.N D.data.N :=
  (hA.coprime _).mpr ((hD.coprime _).mpr hc.symm).symm

theorem laws (h : Allowed A) : A.weyl.Laws := by
  induction h with
  | other => exact System.prime_laws _ _
  | three => exact System.prime_laws _ _
  | product _ _ _ ha hd => exact System.tensor_laws _ _ ha hd

/-- The induction produces all reconstruction, support and rigidity facts.
The input consists only of complete measurement families and arithmetic
coprimality of the dimensions. -/
theorem certified (h : Allowed A) : Certified A.data A.weyl.Joint := by
  induction h with
  | other hp hn F hF =>
    exact (oneBlock_certified hp hn F hF).congr System.prime_joint
  | three hn e =>
    exact (ternary_certified hn e).congr System.prime_joint
  | product hA hD hc ha hd =>
    exact (certified_prod (hA.conductors hD hc) ha hd).congr
      (System.tensor_joint _ _ hA.laws hD.laws)

end Allowed
end
end StabilizerFlatness.Mixed
