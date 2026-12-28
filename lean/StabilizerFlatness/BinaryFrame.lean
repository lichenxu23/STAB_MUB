import StabilizerFlatness.BinaryFrameUnitary
import StabilizerFlatness.PropositionS213

namespace StabilizerFlatness.Binary
open scoped ComplexConjugate
open Frame

set_option autoImplicit false

variable {n : ℕ} {B : Type*}

/-- A symplectic coordinate change takes a Lagrangian to a Lagrangian. -/
private theorem lagrangian_map (e : V n ≃ₗ[K] V n)
    (he : ∀ x y, symp (e x) (e y) = symp x y)
    {L : Submodule K (V n)} (hl : Lagrangian L) : Lagrangian (L.map e.toLinearMap) := by
  refine ⟨(e.submoduleMap L).finrank_eq.symm.trans hl.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (he x y).trans (hl.2 x hx y hy)

private theorem lagrangian_comap (e : V n ≃ₗ[K] V n)
    (he : ∀ x y, symp (e x) (e y) = symp x y)
    {L : Submodule K (V n)} (hl : Lagrangian L) : Lagrangian (L.comap e.toLinearMap) := by
  have h : ∀ x y, symp (e.symm x) (e.symm y) = symp x y := by
    intro x y
    rw [← he (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
  have hm := lagrangian_map e.symm h hl
  rw [Submodule.map_equiv_eq_comap_symm] at hm
  exact hm

private theorem restore_basis {e : V n ≃ₗ[K] V n}
    (he : ∀ x y, symp (e x) (e y) = symp x y)
    (R : Adapted (primeRoot 2) e) (ψ : Ket n)
    (hs : IsStabilizerState (R.coords ψ)) : IsStabilizerState ψ := by
  obtain ⟨L, b, hl, ho, hj, i, hi⟩ := hs
  refine ⟨L.map e.toLinearMap, fun k => R.coords.symm (b k), lagrangian_map e he hl,
    ?_, ?_, i, R.coords.symm_apply_eq.mpr hi⟩
  · intro j k
    change ip (R.coords.symm (b j)) (R.coords.symm (b k)) = _
    rw [← R.coords_ip, R.coords.apply_symm_apply, R.coords.apply_symm_apply]
    exact ho j k
  · rintro k _ ⟨v, hv, rfl⟩
    apply (R.coords_eigen_iff (primeRoot_primitive 2) v (R.coords.symm (b k))).mp
    rw [R.coords.apply_symm_apply]
    exact hj k v hv

/-- Decode a chosen member of an arbitrary complete binary stabilizer MUB.
A second member supplies a transverse block. The coordinate change acts
on every measurement vector and on the input by the same unitary, so the
Born table is retained with its original indices. -/
theorem exists_vertical_frame [Fintype B] (hn : 1 ≤ n)
    (F : StabilizerBases 2 n B (primeRoot 2)) (hF : F.IsCompleteMUB)
    (hs : F.IsSpread) (j₀ : B) (ψ : Bits n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    ∃ (F' : StabilizerBases 2 n B (primeRoot 2)) (ψ' : Bits n → ℂ),
      F'.IsCompleteMUB ∧ F'.IsSpread ∧
      (∀ h z, (h, z) ∈ F'.block j₀ ↔ h = 0) ∧
      (∑ x, Complex.normSq (ψ' x) = 1) ∧
      (∀ j i, bornProbability (F'.basis j i) ψ' = bornProbability (F.basis j i) ψ) ∧
      (IsStabilizerState ψ' → IsStabilizerState ψ) := by
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [hF.1]
    have := Nat.one_lt_pow (Nat.ne_of_gt hn) (by decide : 1 < 2)
    omega)
  obtain ⟨k, hk⟩ := exists_ne j₀
  have hd (v) (hv : v ∈ F.block k) (hu : v ∈ F.block j₀) : v = 0 := by
    by_contra hne
    exact hk ((hs v hne).unique hv hu)
  obtain ⟨C⟩ := chart_exists _ _ (F.lagrangian k) (F.lagrangian j₀) hd
  have norm (j) : ip (F.basis j 0) (F.basis j 0) = 1 :=
    (F.orthonormal j 0 0).trans (if_pos rfl)
  obtain ⟨R⟩ := adapted_exists C (primeRoot_primitive 2) _ _ (norm j₀) (norm k)
    (F.joint j₀ 0) (F.joint k 0)
  let F' : StabilizerBases 2 n B (primeRoot 2) :=
    { block := fun j => (F.block j).comap C.e.toLinearMap
      lagrangian := fun j => lagrangian_comap C.e C.pairing (F.lagrangian j)
      basis := fun j i => R.coords (F.basis j i)
      orthonormal := fun j i l => (R.coords_ip _ _).trans (F.orthonormal j i l)
      joint := fun j i v hv => (R.coords_eigen_iff (primeRoot_primitive 2) v _).mpr
        (F.joint j i (C.e v) hv) }
  refine ⟨F', R.coords ψ, ⟨hF.1, ?_⟩, ?_, fun h z => C.vert_iff (h, z),
    (R.coords_norm ψ).trans hψ, fun j i => R.coords_born _ _, restore_basis C.pairing R ψ⟩
  · intro j l hjl i m
    exact (R.coords_born _ _).trans (hF.2 j l hjl i m)
  · intro v hv
    exact hs (C.e v) (fun h => hv (C.e.injective (h.trans (map_zero C.e).symm)))

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.exists_vertical_frame
