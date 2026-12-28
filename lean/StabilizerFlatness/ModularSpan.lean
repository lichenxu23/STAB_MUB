import StabilizerFlatness.PairMatrix
import StabilizerFlatness.Lattice

namespace StabilizerFlatness.Binary

open Matrix
open scoped Pointwise
set_option autoImplicit false

variable {n : ℕ} {B : Type*} [Fintype B]

/-- The columns of A are lattice coordinates of the selected vectors.
Pairing each monomial with the selected rows gives D, so K = DA. The
explicit left inverse K D after reduction is also a right inverse because
the row and column index sets have the same finite cardinality. -/
theorem coefficient_right_inverse [DecidableEq B] (hc : Fintype.card B = 2 ^ n)
    {v : B → Bits n → G} (hv : ∀ r, v r ∈ lattice n)
    (hinv : (pairMatrix v).map residue * (pairMatrix v).map residue = 1)
    (A : Matrix (Bits n) B G) (hA : ∀ r, (∑ t, A t r • monomial t) = v r) :
    ∃ C : Matrix B (Bits n) (ZMod 2), A.map residue * C = 1 := by
  let D : Matrix B (Bits n) G := Matrix.of fun r t => pairing (v r) (monomial t)
  have hk : D * A = pairMatrix v := by
    apply Matrix.ext
    intro r s
    rw [Matrix.mul_apply]
    change (∑ t, pairing (v r) (monomial t) * A t s) = pairing (v r) (v s)
    rw [← pairing_sum (hv r) lattice_monomial (fun t => A t s), hA]
  let C := (pairMatrix v).map residue * D.map residue
  have hleft : C * A.map residue = 1 := by
    dsimp only [C]
    rw [Matrix.mul_assoc, ← Matrix.map_mul, hk, hinv]
  let e : B ≃ Bits n := Fintype.equivOfCardEq (hc.trans (card_bits n).symm)
  exact ⟨C, (Matrix.mul_eq_one_comm_of_equiv e).mp hleft⟩

/-- Lift a solution of the reduced coefficient system one coordinate at
a time. The error is η times another lattice coefficient vector. -/
theorem lift_coefficients (A : Matrix (Bits n) B G)
    (C : Matrix B (Bits n) (ZMod 2)) (hC : A.map residue * C = 1) (d : Bits n → G) :
    ∃ (b : B → G) (r : Bits n → G), ∀ t, d t - (A *ᵥ b) t = η * r t := by
  let u := C *ᵥ (residue ∘ d)
  choose b hb using fun s => residue_surjective (u s)
  have hu : residue ∘ b = u := funext hb
  have he : A.map residue *ᵥ (residue ∘ b) = residue ∘ d := by
    rw [hu]
    dsimp only [u]
    rw [mulVec_mulVec, hC, one_mulVec]
  have hd (t) : η ∣ d t - (A *ᵥ b) t := by
    rw [← residue_eq_zero_iff, map_sub, RingHom.map_mulVec, he]
    exact sub_self _
  choose r hr using hd
  exact ⟨b, r, hr⟩

private theorem coordinates_sum {v : B → Bits n → G}
    (A : Matrix (Bits n) B G) (hA : ∀ r, (∑ t, A t r • monomial t) = v r)
    (b : B → G) :
    ∑ t, (A *ᵥ b) t • monomial t = ∑ s, b s • v s := by
  simp only [← hA, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm]

/-- A submodule containing the chosen vectors has full image in R/ηR.
This constructs the integral correction, not just a spanning claim over
the residue field. -/
theorem span_mod_eta [DecidableEq B] (hc : Fintype.card B = 2 ^ n)
    {v : B → Bits n → G} (hv : ∀ r, v r ∈ lattice n)
    (hinv : (pairMatrix v).map residue * (pairMatrix v).map residue = 1)
    {H : Submodule G (Bits n → G)} (hH : H ≤ lattice n) (hsel : ∀ r, v r ∈ H) :
    lattice n = H ⊔ η • lattice n := by
  choose a ha using fun s => (Submodule.mem_span_range_iff_exists_fun G).mp (hv s)
  let A : Matrix (Bits n) B G := Matrix.of fun t s => a s t
  have hA : ∀ s, (∑ t, A t s • monomial t) = v s := ha
  obtain ⟨C, hC⟩ := coefficient_right_inverse hc hv hinv A hA
  apply le_antisymm
  · intro f hf
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun G).mp hf
    obtain ⟨b, r, hr⟩ := lift_coefficients A C hC d
    let h := ∑ s, b s • v s
    let g := ∑ t, r t • monomial t
    have hh : h ∈ H := H.sum_mem (fun s _ => H.smul_mem _ (hsel s))
    have hg : g ∈ lattice n :=
      (lattice n).sum_mem (fun t _ => (lattice n).smul_mem _ (lattice_monomial t))
    have he : f - h = η • g := by
      dsimp only [g, h]
      rw [← hd, ← coordinates_sum A hA b, ← Finset.sum_sub_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← sub_smul, hr, SemigroupAction.mul_smul]
    refine Submodule.mem_sup.mpr ⟨h, hh, η • g, ?_, ?_⟩
    · exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨g, hg, rfl⟩
    · rw [← he, add_sub_cancel]
  · refine sup_le hH ?_
    intro f hf
    obtain ⟨g, hg, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hf
    exact (lattice n).smul_mem _ hg

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.coefficient_right_inverse
#print axioms StabilizerFlatness.Binary.lift_coefficients
#print axioms StabilizerFlatness.Binary.span_mod_eta
