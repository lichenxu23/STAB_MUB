import StabilizerFlatness.Flatness
import StabilizerFlatness.BinaryLiftBasic

namespace StabilizerFlatness.Prime
open scoped ComplexConjugate Classical
set_option autoImplicit false
variable {p n : ℕ} [Fact p.Prime] {B : Type*}

local notation "V" => PhaseSpace (Fin n) p
local notation "ω" => primeRoot p

theorem card_labels : Fintype.card (Labels (Fin n) p) = p^n := by
  unfold Labels
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- An uncentered displacement, also available in characteristic two. -/
noncomputable def uncentered (ψ : (Labels (Fin n) p) → ℂ) (v : V) : ℂ :=
  ∑ x, pureKernel ψ x (x + v.1) * phaseValue ω (coordinateDot v.2 x)

theorem cross_walsh (f g : (Labels (Fin n) p) → ℂ) :
    (∑ z : (Labels (Fin n) p), conj (∑ x, f x * phaseValue ω (coordinateDot z x)) *
      (∑ x, g x * phaseValue ω (coordinateDot z x))) =
    (Fintype.card ((Labels (Fin n) p)) : ℂ) * ∑ x, conj (f x) * g x := by
  have hω := primeRoot_primitive p
  have hneg (z u : (Labels (Fin n) p)) : -coordinateDot z u = coordinateDot z (-u) := by
    simp [coordinateDot, Finset.sum_neg_distrib]
  let A (z : (Labels (Fin n) p)) := ∑ u, g u * phaseValue ω (coordinateDot z u)
  change (∑ z, conj (∑ u, f u * phaseValue ω (coordinateDot z u)) * A z) = _
  simp only [map_sum, map_mul, phaseValue_conj hω, hneg, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  calc
    _ = conj (f u) * ∑ z, A z * phaseValue ω (coordinateDot z (-u)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      dsimp only [A]
      rw [coordinate_fourier_inversion (Fact.out : p.Prime).pos hω g u]
      ring

theorem uncentered_cross (φ ψ : (Labels (Fin n) p) → ℂ) :
    (∑ v, conj (uncentered φ v) * uncentered ψ v) =
      (Fintype.card ((Labels (Fin n) p)) : ℂ) * bornWeight φ ψ := by
  let F (x y : (Labels (Fin n) p)) := conj (pureKernel φ x y) * pureKernel ψ x y
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ h : (Labels (Fin n) p), (Fintype.card ((Labels (Fin n) p)) : ℂ) * ∑ x, F x (x + h) := by
      apply Finset.sum_congr rfl
      intro h _
      exact cross_walsh (fun x => pureKernel φ x (x + h)) (fun x => pureKernel ψ x (x + h))
    _ = (Fintype.card ((Labels (Fin n) p)) : ℂ) * ∑ x, ∑ y, F x y := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun x _ =>
        Equiv.sum_comp (Equiv.addLeft x) (F x))
    _ = _ := by
      congr 1
      unfold bornWeight
      simp only [map_sum, map_mul, Complex.conj_conj]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [F, pureKernel, map_mul, Complex.conj_conj]
      ring

theorem unit_pair {φ ψ : (Labels (Fin n) p) → ℂ} {v : V} {c d : ℂ}
    (hf : EigenAt ω 0 φ v c) (hg : EigenAt ω 0 ψ v d)
    (h : (∑ x, conj (φ x) * ψ x) ≠ 0) : conj c * d = 1 := by
  have hz : scaled 0 v.1 = 0 := by funext i; exact zero_mul _
  simp only [EigenAt, hz, add_zero] at hf hg
  apply mul_right_cancel₀ h
  rw [one_mul]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight v.1) (fun x => conj (φ x) * ψ x)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hu := congrArg Complex.ofReal (phaseValue_normSq (primeRoot_primitive p)
    (coordinateDot v.2 x))
  rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one] at hu
  change conj c * d * (conj (φ (x + v.1)) * ψ (x + v.1)) = _
  calc
    _ = conj (c * φ (x + v.1)) * (d * ψ (x + v.1)) := by rw [map_mul]; ring
    _ = _ := by rw [← hf, ← hg, map_mul, mul_mul_mul_comm, hu, one_mul]

theorem uncentered_eigen {ψ : (Labels (Fin n) p) → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    {v : V} {c : ℂ} (he : EigenAt ω 0 ψ v c) : uncentered ψ v = c := by
  have hz : scaled 0 v.1 = 0 := by funext i; exact zero_mul _
  simp only [EigenAt, hz, add_zero] at he
  have h : ∑ x, Complex.normSq (ψ (x + v.1)) = 1 :=
    (Equiv.sum_comp (Equiv.addRight v.1) (fun x => Complex.normSq (ψ x))).trans hn
  have ht := congrArg Complex.ofRealHom h
  rw [map_sum, map_one] at ht
  calc
    _ = c * ∑ x, Complex.ofRealHom (Complex.normSq (ψ (x + v.1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [pureKernel, Complex.ofRealHom_eq_coe, ← Complex.mul_conj, ← mul_assoc,
        ← he]
      ring
    _ = _ := by rw [ht, mul_one]

theorem self_one {ψ : (Labels (Fin n) p) → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1) :
    (∑ x, conj (ψ x) * ψ x) = 1 := by
  simpa only [map_sum, Complex.ofRealHom_eq_coe, Complex.normSq_eq_conj_mul_self, map_one]
    using congrArg Complex.ofRealHom hn

theorem vanish_off {ψ : (Labels (Fin n) p) → ℂ} (hn : ∑ x, Complex.normSq (ψ x) = 1)
    {L : Submodule (ZMod p) V} (hl : Lagrangian L)
    (he : ∀ v ∈ L, ∃ c, EigenAt ω 0 ψ v c) :
    ∀ v ∉ L, uncentered ψ v = 0 := by
  let f (v : V) := Complex.normSq (uncentered ψ v)
  have hall : (∑ v, f v) = (Fintype.card ((Labels (Fin n) p)) : ℝ) := by
    apply Complex.ofReal_injective
    simp only [f, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      uncentered_cross, bornWeight, self_one hn, map_one, mul_one, Complex.ofReal_natCast]
  have hin : (∑ v : L, f v.val) = (Fintype.card ((Labels (Fin n) p)) : ℝ) := by
    have hon (v : L) : f v = 1 := by
      obtain ⟨c, hc⟩ := he v v.property
      apply Complex.ofReal_injective
      unfold f
      rw [Complex.normSq_eq_conj_mul_self, uncentered_eigen hn hc, Complex.ofReal_one]
      exact unit_pair hc hc (by rw [self_one hn]; exact one_ne_zero)
    have hc : Nat.card L = Nat.card ((Labels (Fin n) p)) := lagrangian_card hl
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    simp [hon, hc]
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ L) f
  have hout : (∑ v : {v // v ∉ L}, f v.val) = 0 := by
    rw [hall, ← hin] at hsum
    exact add_left_cancel (hsum.trans (add_zero _).symm)
  intro v hv
  apply Complex.normSq_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hout
    ⟨v, hv⟩ (Finset.mem_univ _)

/-- Nonorthogonal joint eigenvectors have matching eigenvalues on their
intersection. Its cardinality gives the overlap, also for qubits. -/
theorem joint_overlap {φ ψ : (Labels (Fin n) p) → ℂ}
    (hf : ∑ x, Complex.normSq (φ x) = 1) (hg : ∑ x, Complex.normSq (ψ x) = 1)
    {L M : Submodule (ZMod p) V} (hl : Lagrangian L) (hm : Lagrangian M)
    (ef : ∀ v ∈ L, ∃ c, EigenAt ω 0 φ v c) (eg : ∀ v ∈ M, ∃ c, EigenAt ω 0 ψ v c)
    (hp : 0 < bornProbability φ ψ) :
    (p : ℝ)^n * bornProbability φ ψ = (Nat.card ↥(L ⊓ M) : ℝ) := by
  have hn : (∑ x, conj (φ x) * ψ x) ≠ 0 :=
    fun h => hp.ne' (Complex.normSq_eq_zero.mpr h)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    bornProbability_coe, Complex.ofReal_natCast]
  have h := uncentered_cross φ ψ
  rw [card_labels, Nat.cast_pow] at h
  rw [← h]
  have hs : (∑ v, conj (uncentered φ v) * uncentered ψ v) = ∑ _u : ↥(L ⊓ M), (1 : ℂ) := by
    apply Finset.sum_congr_set (↑(L ⊓ M) : Set V)
      (fun v => conj (uncentered φ v) * uncentered ψ v) (fun _ => 1)
    · intro v hv
      obtain ⟨_, h1⟩ := ef v hv.1
      obtain ⟨_, h2⟩ := eg v hv.2
      rw [uncentered_eigen hf h1, uncentered_eigen hg h2]
      exact unit_pair h1 h2 hn
    · intro v hv
      by_cases hv' : v ∈ L
      · rw [vanish_off hg hm eg v (fun hr => hv ⟨hv', hr⟩), mul_zero]
      · rw [vanish_off hf hl ef v hv', map_zero, zero_mul]
  rw [hs, Nat.card_eq_fintype_card]
  simp

theorem complete_spread [Fintype B] (hn : 1 ≤ n)
    (F : StabilizerBases p n B ω) (hF : F.IsCompleteMUB) : F.IsSpread := by
  refine (spread_iff_count hn F.block F.lagrangian ?_).mpr hF.1
  intro j k v hv hj hk
  by_contra hne
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ht := hF.2 j k hne 0 0
  push_cast at ht
  have h := joint_overlap (basis_norm (F.orthonormal j) 0) (basis_norm (F.orthonormal k) 0)
    (F.lagrangian j) (F.lagrangian k) (F.joint j 0) (F.joint k 0) (by rw [ht]; positivity)
  rw [ht, mul_inv_cancel₀ (by positivity)] at h
  have ho : Nat.card ↥(F.block j ⊓ F.block k) = 1 := by exact_mod_cast h.symm
  exact hv (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp ho).1.elim
    (⟨v, hj, hk⟩ : ↥(F.block j ⊓ F.block k)) 0))


theorem projector (b : Labels (Fin n) p → ℂ) (x y : Labels (Fin n) p) :
    b x * conj (b y) * (p:ℂ)^n =
    ∑ z, uncentered b (y-x,z) * phaseValue ω (coordinateDot z (-x)) := by
  have h := coordinate_fourier_inversion (Fact.out : p.Prime).pos (primeRoot_primitive p)
    (fun t => pureKernel b t (t + (y-x))) x
  have hc : Fintype.card (Fin n → ZMod p) = p^n := card_labels
  rw [hc, Nat.cast_pow, show x + (y-x) = y by abel] at h
  exact h.symm

end StabilizerFlatness.Prime
#print axioms StabilizerFlatness.Prime.joint_overlap
#print axioms StabilizerFlatness.Prime.complete_spread
#print axioms StabilizerFlatness.Prime.projector
