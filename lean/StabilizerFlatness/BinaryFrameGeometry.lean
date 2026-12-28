import StabilizerFlatness.Lagrangian
import StabilizerFlatness.BinaryBasic

namespace StabilizerFlatness.Binary.Frame
set_option autoImplicit false

abbrev V (n : ℕ) := PhaseSpace (Fin n) 2
abbrev K := ZMod 2

variable {n : ℕ}

private theorem sp_add (v w u : V n) : symp (v + w) u = symp v u + symp w u := by
  simp only [symp, coordinateDot, Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
  abel

private theorem sp_smul (c : K) (v w : V n) : symp (c • v) w = c * symp v w := by
  rcases (show ∀ t : K, t = 0 ∨ t = 1 by decide) c with rfl | rfl
  · simp [symp, coordinateDot]
  · simp

private theorem sp_flip (v w : V n) : symp v w = -symp w v :=
  (neg_sub _ _).symm

private theorem sp_right (v w u : V n) : symp v (w + u) = symp v w + symp v u := by
  rw [sp_flip v, sp_add, neg_add, ← sp_flip v w, ← sp_flip v u]

private theorem sp_nondegenerate (v : V n) (h : ∀ w, symp v w = 0) : v = 0 := by
  apply Prod.ext
  · funext i
    simpa [symp, coordinateDot, Pi.single_apply] using h (0, Pi.single i 1)
  · funext i
    simpa [symp, coordinateDot, Pi.single_apply] using h (Pi.single i 1, 0)

private def dual (H : Bits n →ₗ[K] V n) : V n →ₗ[K] Bits n where
  toFun v i := symp v (H (Pi.single i 1))
  map_add' v w := by funext i; exact sp_add v w _
  map_smul' c v := by funext i; exact sp_smul c v _

private theorem dual_pair (H : Bits n →ₗ[K] V n) (v : V n) (x : Bits n) :
    symp v (H x) = coordinateDot (dual H v) x := by
  let f : Bits n →ₗ[K] K :=
    { toFun := fun y => symp v (H y)
      map_add' := fun y z => by rw [map_add, sp_right]
      map_smul' := fun c y => by rw [map_smul, sp_flip, sp_smul, sp_flip v];
                                   simp only [RingHom.id_apply, smul_eq_mul, mul_neg] }
  have hx : x = ∑ i, x i • (Pi.single i 1 : Bits n) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  change f x = _
  conv_lhs => rw [hx, map_sum]
  unfold coordinateDot
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- A coordinate chart sending the two standard axes to the two prescribed
transverse blocks. The second axis is dual to the first. -/
structure Chart (T L : Submodule K (V n)) where
  e : V n ≃ₗ[K] V n
  horizontal : ∀ h : Bits n, e (h, 0) ∈ T
  vertical : ∀ z : Bits n, e (0, z) ∈ L
  pairing : ∀ x y, symp (e x) (e y) = symp x y
  vert_iff : ∀ x : V n, e x ∈ L ↔ x.1 = 0

theorem chart_exists (T L : Submodule K (V n)) (ht : Lagrangian T) (hl : Lagrangian L)
    (hd : ∀ v, v ∈ T → v ∈ L → v = 0) : Nonempty (Chart T L) := by
  classical
  have ht' : Module.finrank K (Bits n) = Module.finrank K T := by
    unfold Bits
    rw [Module.finrank_pi, Fintype.card_fin]
    exact ht.1.symm
  let b := LinearEquiv.ofFinrankEq (Bits n) T ht'
  let H := T.subtype.comp b.toLinearMap
  have hh (x) : H x ∈ T := (b x).property
  have hH : Function.Injective H :=
    fun _ _ e => b.injective (Subtype.ext e)
  let s := H.coprod L.subtype
  have hs : Function.Bijective s := by
    apply (Fintype.bijective_iff_injective_and_card s).mpr
    constructor
    · rintro ⟨x, u⟩ ⟨y, w⟩ he
      change H x + u.val = H y + w.val at he
      have hr : H x - H y = w.val - u.val := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm w.val]
        exact he
      have hz := hd (H x - H y) (T.sub_mem (hh _) (hh _))
        (hr.symm ▸ L.sub_mem w.property u.property)
      have heq := hH (sub_eq_zero.mp hz)
      subst y
      exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
    · have hc : Nat.card L = Nat.card (Bits n) := lagrangian_card hl
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
      rw [Fintype.card_prod, Fintype.card_prod, hc]
  let d := (dual H).comp L.subtype
  have hd' : Function.Bijective d := by
    apply (Fintype.bijective_iff_injective_and_card d).mpr
    constructor
    · intro u w he
      have hz : dual H (u.val - w.val) = 0 := by
        rw [map_sub, sub_eq_zero]; exact he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply sp_nondegenerate
      intro v
      obtain ⟨⟨x, z⟩, rfl⟩ := hs.surjective v
      change symp _ (H x + z.val) = _
      rw [sp_right, dual_pair, hz, hl.2 _ (L.sub_mem u.property w.property) _ z.property]
      simp [coordinateDot]
    · have hc : Nat.card L = Nat.card (Bits n) := lagrangian_card hl
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  let D := LinearEquiv.ofBijective d hd'
  let Z := L.subtype.comp D.symm.toLinearMap
  have hv (z) : Z z ∈ L := (D.symm z).property
  have hp (z x) : symp (Z z) (H x) = coordinateDot z x := by
    rw [dual_pair, show dual H (Z z) = z from D.apply_symm_apply z]
  let e := ((LinearEquiv.refl K (Bits n)).prodCongr D.symm).trans (LinearEquiv.ofBijective s hs)
  have he (x z) : e (x, z) = H x + Z z := rfl
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro x; rw [he, map_zero, add_zero]; exact hh x
  · intro z; rw [he, map_zero, zero_add]; exact hv z
  · rintro ⟨x, z⟩ ⟨y, w⟩
    rw [he, he, sp_add, sp_right, sp_right, ht.2 _ (hh x) _ (hh y),
      hl.2 _ (hv z) _ (hv w), hp, sp_flip (H x) (Z w), hp, zero_add, add_zero,
      add_comm, ← sub_eq_add_neg]
    rfl
  · rintro ⟨x, z⟩
    rw [he]
    constructor
    · intro h
      have hxl : H x ∈ L := by simpa using L.sub_mem h (hv z)
      exact hH ((hd (H x) (hh x) hxl).trans (map_zero H).symm)
    · intro h
      change x = 0 at h
      rw [h, map_zero, zero_add]; exact hv z

end StabilizerFlatness.Binary.Frame
#print axioms StabilizerFlatness.Binary.Frame.chart_exists
