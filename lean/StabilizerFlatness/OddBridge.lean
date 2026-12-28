import StabilizerFlatness.Flatness
import StabilizerFlatness.Rationality
import StabilizerFlatness.Reps

namespace StabilizerFlatness

open scoped BigOperators ComplexConjugate
set_option autoImplicit false

variable {p n : ℕ} [Fact p.Prime] {B : Type*}

/-- Complete any normalized joint eigenvector to a stabilizer basis.
Choose one Weyl displacement per coset of the original Lagrangian. Its
spectrum vanishes off the Lagrangian, giving orthogonality for distinct
cosets. The zero representative retains the input exactly. -/
theorem stabilizerState_iff_joint_half {a : ZMod p} (ha : a+a=1)
    {ψ : Labels (Fin n) p → ℂ} (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    IsStabilizerState ψ ↔ IsStabilizer (primeRoot p) 0 ψ := by
  constructor
  · rintro ⟨L, b, hl, _, hj, i, hi⟩
    rw [← hi]
    exact (isStabilizer_iff_lagrangian _ _ _).mpr ⟨L, hl, hj i⟩
  · intro hs
    obtain ⟨L, hl, he⟩ := (isStabilizer_iff_lagrangian _ _ _).mp hs
    have hω := primeRoot_primitive p
    have hcenter : ∀ v ∈ L.toAddSubgroup, ∃ c, EigenAt (primeRoot p) a ψ v c :=
      fun v hv => (eigen_exists_centered_iff hω a ψ v).mpr (he v hv)
    obtain ⟨_, _, hoff⟩ := spectrum_on_block hω ha hψ L.toAddSubgroup
      (lagrangian_card hl) hcenter
    obtain ⟨r, hr0, hr⟩ := exists_representatives L.toAddSubgroup (lagrangian_card hl)
    refine ⟨L, fun i => displace (primeRoot p) (r i) ψ, hl, ?_, ?_, 0, ?_⟩
    · intro i k
      by_cases hik : i = k
      · subst k
        rw [if_pos rfl]
        exact displace_norm hω hψ (r i)
      · rw [if_neg hik]
        exact displace_ortho hω ha ψ (r i) (r k) (hoff _ (hr i k (Ne.symm hik)))
    · intro i v hv
      obtain ⟨_, hc⟩ := he v hv
      exact displace_eigen hω hc (r i)
    · change displace (primeRoot p) (r 0) ψ = ψ
      rw [hr0, displace_zero]

namespace StabilizerBases
variable {ω : ℂ} {a : ZMod p} (F : StabilizerBases p n B ω)
theorem complete_iff_spread_half [Fintype B] (ha : a+a=1) (hn : 1 ≤ n)
    (hω : IsPrimitiveRoot ω p) : F.IsCompleteMUB ↔ F.IsSpread := by
  constructor
  · rintro ⟨hc, hu⟩
    refine (spread_iff_count hn F.block F.lagrangian ?_).mpr hc
    intro j k v hv hj hk
    by_contra h
    exact hv ((F.unbiased_iff hω ha j k 0 0).mp (hu j k h 0 0) v hj hk)
  · intro hs
    have hd : ∀ j k v, v ≠ 0 → v ∈ F.block j → v ∈ F.block k → j = k :=
      fun _ _ v hv hj hk => (hs v hv).unique hj hk
    refine ⟨(spread_iff_count hn F.block F.lagrangian hd).mp hs, ?_⟩
    intro j k hjk i l
    apply (F.unbiased_iff hω ha j k i l).mpr
    intro v hj hk
    by_contra hv
    exact hjk (hd j k v hv hj hk)

end StabilizerBases
end StabilizerFlatness
