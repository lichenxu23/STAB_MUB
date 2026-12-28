import StabilizerFlatness.GaussianResidue
import StabilizerFlatness.PairingIntegral

namespace StabilizerFlatness.Binary

open Matrix
open scoped Pointwise
set_option autoImplicit false

variable {n : ℕ} {B : Type*}

/-- On the lattice the division is exact, as proved in pairing_spec. -/
noncomputable def pairing (f g : Bits n → G) : G := innerG f g / η ^ n

theorem pairing_spec {f g : Bits n → G} (hf : f ∈ lattice n) (hg : g ∈ lattice n) :
    η ^ n * pairing f g = innerG f g :=
  EuclideanDomain.mul_div_cancel' (pow_ne_zero _ eta_ne_zero) (pairing_integral hf hg)

theorem pairing_sum {A : Type*} [Fintype A] {f : Bits n → G} (hf : f ∈ lattice n)
    {w : A → Bits n → G} (hw : ∀ i, w i ∈ lattice n) (c : A → G) :
    pairing f (∑ i, c i • w i) = ∑ i, pairing f (w i) * c i := by
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  have hsum : ∑ i, c i • w i ∈ lattice n :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hw i))
  rw [pairing_spec hf hsum, Finset.mul_sum]
  simp only [← mul_assoc, fun i => pairing_spec hf (hw i)]
  simp only [innerG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem pairing_smul {f g : Bits n → G} (hf : f ∈ lattice n) (hg : g ∈ lattice n)
    (c : G) : pairing f (c • g) = c * pairing f g := by
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  rw [pairing_spec hf ((lattice n).smul_mem _ hg), mul_left_comm, pairing_spec hf hg]
  simp only [innerG, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm c]

noncomputable def pairMatrix (v : B → Bits n → G) : Matrix B B G :=
  Matrix.of fun r s => pairing (v r) (v s)

def allOnes (B : Type*) : Matrix B B (ZMod 2) := Matrix.of fun _ _ => 1

/-- The diagonal reduces to zero, and every off-diagonal entry to one. -/
theorem reduce_pairMatrix [DecidableEq B] (hn : 1 ≤ n)
    {v : B → Bits n → G} (hv : ∀ r, v r ∈ lattice n)
    (hdiag : ∀ r, innerG (v r) (v r) = 2 ^ n)
    (hoff : ∀ r s, r ≠ s →
      star (innerG (v r) (v s)) * innerG (v r) (v s) = 2 ^ n) :
    (pairMatrix v).map residue = 1 + allOnes B := by
  ext r s
  rw [Matrix.map_apply, pairMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
    allOnes, Matrix.of_apply]
  by_cases hrs : r = s
  · subst s
    rw [if_pos rfl, diag_residue hn ((pairing_spec (hv r) (hv r)).trans (hdiag r))]
    decide
  · rw [if_neg hrs, zero_add]
    apply offdiag_residue (n := n)
    rw [pairing_spec (hv r) (hv s), hoff r s hrs]

variable [Fintype B]

theorem allOnes_square (hn : 1 ≤ n) (hc : Fintype.card B = 2 ^ n) :
    allOnes B * allOnes B = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext i j
  simp only [Matrix.mul_apply, allOnes, Matrix.of_apply, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat, h2,
    zero_pow (Nat.ne_of_gt hn), Matrix.zero_apply]

theorem identity_add_allOnes_square [DecidableEq B] (hn : 1 ≤ n)
    (hc : Fintype.card B = 2 ^ n) :
    (1 + allOnes B) * (1 + allOnes B) = 1 := by
  have hj : allOnes B + allOnes B = 0 := by
    ext i j
    change (1 : ZMod 2) + 1 = 0
    decide
  rw [add_mul, one_mul, mul_add, mul_one, allOnes_square hn hc, add_zero,
    add_assoc, hj, add_zero]

/-- The selected vectors are independent modulo ηR. -/
theorem independent_mod_eta {v : B → Bits n → G} (hv : ∀ r, v r ∈ lattice n)
    [DecidableEq B] (hinv : (pairMatrix v).map residue * (pairMatrix v).map residue = 1)
    (c : B → G) (he : ∑ s, c s • v s ∈ η • lattice n) : ∀ s, η ∣ c s := by
  obtain ⟨g, hg, heq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp he
  have hz : ((pairMatrix v).map residue) *ᵥ (residue ∘ c) = 0 := by
    funext r
    rw [← RingHom.map_mulVec]
    change residue (∑ s, pairing (v r) (v s) * c s) = 0
    rw [← pairing_sum (hv r) hv, ← heq, pairing_smul (hv r) hg, map_mul,
      residue_eta, zero_mul]
  have hzero : residue ∘ c = 0 := by
    calc
      _ = ((pairMatrix v).map residue * (pairMatrix v).map residue) *ᵥ (residue ∘ c) :=
        by rw [hinv, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, hz, mulVec_zero]
  intro s
  exact (residue_eq_zero_iff _).mp (congrFun hzero s)

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.reduce_pairMatrix
#print axioms StabilizerFlatness.Binary.identity_add_allOnes_square
#print axioms StabilizerFlatness.Binary.independent_mod_eta
