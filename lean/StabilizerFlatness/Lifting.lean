import StabilizerFlatness.ModularSpan
import StabilizerFlatness.Walsh

namespace StabilizerFlatness.Binary

open scoped Pointwise
set_option autoImplicit false

variable {n : ℕ} {H : Submodule G (Bits n → G)}

/-- After m substitutions the new remainder still belongs to the same
lattice. No completion or local ring hypothesis is involved. -/
theorem lift_remainder (hmod : lattice n = H ⊔ η • lattice n)
    (m : ℕ) {z : Bits n → G} (hz : z ∈ lattice n) :
    ∃ h ∈ H, ∃ y ∈ lattice n, z = h + η ^ m • y := by
  induction m generalizing z with
  | zero => exact ⟨0, H.zero_mem, z, hz, by rw [pow_zero, one_smul, zero_add]⟩
  | succ m ih =>
    obtain ⟨h, hh, u, hu, he⟩ := Submodule.mem_sup.mp (hmod ▸ hz : z ∈ H ⊔ η • lattice n)
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    obtain ⟨k, hk, y, hy, hw'⟩ := ih hw
    refine ⟨h + η • k, H.add_mem hh (H.smul_mem _ hk), y, hy, ?_⟩
    rw [← he, hw', smul_add, ← add_assoc, pow_succ', mul_smul]

/-- Equality of submodules at every finite stage of the lift. -/
theorem lift_all_powers (hmod : lattice n = H ⊔ η • lattice n) (m : ℕ) :
    lattice n = H ⊔ (η ^ m) • lattice n := by
  apply le_antisymm
  · intro z hz
    obtain ⟨h, hh, y, hy, he⟩ := lift_remainder hmod m hz
    exact Submodule.mem_sup.mpr ⟨h, hh, _, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨y, hy, rfl⟩, he.symm⟩
  · have hH : H ≤ lattice n := le_sup_left.trans hmod.ge
    refine sup_le hH ?_
    intro u hu
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    exact (lattice n).smul_mem _ hw

/-- The remainder at depth 2n belongs to the span of any one full graph
basis. The Fourier reconstruction supplies the factor 2^n integrally. -/
theorem graph_absorbs_remainder (M : BinMat n) (y : Bits n → G) :
    η ^ (2 * n) • y ∈ Submodule.span G (Set.range (graph M)) := by
  rw [pow_mul, eta_sq, mul_pow, mul_smul]
  exact Submodule.smul_mem _ _ (graph_fourier_span M y)

/-- Finite lifting from the residue field to the Gaussian lattice. -/
theorem lift_from_one_basis (hmod : lattice n = H ⊔ η • lattice n)
    (M : BinMat n) (hM : ∀ y, graph M y ∈ H) :
    H = lattice n := by
  have hspan : Submodule.span G (Set.range (graph M)) ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    exact hM y
  have hrem : (η ^ (2 * n)) • lattice n ≤ H := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    exact hspan (graph_absorbs_remainder M y)
  exact ((lift_all_powers hmod (2 * n)).trans (sup_eq_left.mpr hrem)).symm

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.lift_remainder
#print axioms StabilizerFlatness.Binary.lift_all_powers
#print axioms StabilizerFlatness.Binary.graph_absorbs_remainder
#print axioms StabilizerFlatness.Binary.lift_from_one_basis
