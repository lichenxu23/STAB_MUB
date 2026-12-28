import StabilizerFlatness.MixedWeyl

namespace StabilizerFlatness.Mixed.System

set_option autoImplicit false

variable {X Y : Type} [Fintype X] [Fintype Y] {A : System X} {B : System Y}

/-- The ratio of the two orders of multiplication is independent of the
coordinate and has order dividing the dimension. -/
def Physical (A : System X) : Prop :=
  ∃ ratio : A.V → A.V → ℂ,
    (∀ v w, ratio v w ^ Fintype.card X = 1) ∧
    (∀ v w, A.comm v w ↔ ratio v w = 1) ∧
    (∀ v w x, A.phase v (A.shift w x) * A.phase w x =
      ratio v w * (A.phase w (A.shift v x) * A.phase v x)) ∧
    (∀ v w x, A.shift v (A.shift w x) = A.shift w (A.shift v x)) ∧
    (∀ v x, A.phase v x ≠ 0) ∧ ∀ v, Function.Bijective (A.shift v)

/-- The matrix column at input x is the phase at x times the shifted ket. -/
noncomputable def matrix (A : System X) (v : A.V) : Matrix X X ℂ := by
  classical
  exact Matrix.of fun y x => if y = A.shift v x then A.phase v x else 0

theorem matrix_product (A : System X) (v w : A.V) (y x : X) [Decidable (y = A.shift v (A.shift w x))] :
    (A.matrix v * A.matrix w) y x = if y = A.shift v (A.shift w x)
      then A.phase v (A.shift w x) * A.phase w x else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [matrix, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ite_mul, zero_mul]
  split_ifs <;> rfl

theorem Physical.shift_comm (hA : A.Physical) (v w : A.V) (x : X) :
    A.shift v (A.shift w x) = A.shift w (A.shift v x) :=
  hA.choose_spec.2.2.2.1 v w x

theorem Physical.phase_ne_zero (hA : A.Physical) (v : A.V) (x : X) :
    A.phase v x ≠ 0 := hA.choose_spec.2.2.2.2.1 v x

/-- Literal commutation of the two complex matrices is equivalent to
the condition on labels. Nonempty coordinates allow cancellation at one
nonzero matrix entry. -/
theorem Physical.comm_iff [Nonempty X] (hA : A.Physical) (v w : A.V) :
    A.comm v w ↔ A.matrix v * A.matrix w = A.matrix w * A.matrix v := by
  classical
  obtain ⟨r, _, hr, hp, hs, hz, _⟩ := hA
  rw [hr]
  constructor
  · intro h
    apply Matrix.ext
    intro y x
    rw [matrix_product, matrix_product, hp, h, one_mul, hs]
  · intro he
    obtain ⟨x⟩ := ‹Nonempty X›
    have hm := congrArg (fun M : Matrix X X ℂ => M (A.shift v (A.shift w x)) x) he
    change (A.matrix v * A.matrix w) _ x = (A.matrix w * A.matrix v) _ x at hm
    rw [matrix_product, matrix_product, if_pos rfl, if_pos (hs v w x), hp] at hm
    exact mul_right_cancel₀ (mul_ne_zero (hz _ _) (hz _ _)) (hm.trans (one_mul _).symm)

theorem Physical.shift_bijective (hA : A.Physical) (v : A.V) :
    Function.Bijective (A.shift v) := hA.choose_spec.2.2.2.2.2 v

/-- Evaluate the output amplitude at the unique destination of input x. -/
theorem Physical.mulVec_shift (hA : A.Physical) (v : A.V) (f : X → ℂ) (x : X) :
    (A.matrix v).mulVec f (A.shift v x) = A.phase v x * f x := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [matrix]
  · intro y _ hy
    have h : A.shift v x ≠ A.shift v y := (hA.shift_bijective v).1.ne hy.symm
    simp [matrix, h]

theorem Physical.eig_iff (hA : A.Physical) (f : X → ℂ) (v : A.V) (c : ℂ) :
    A.eig f v c ↔ (A.matrix v).mulVec f = c • f := by
  constructor
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := (hA.shift_bijective v).2 y
    rw [hA.mulVec_shift, h x]
    rfl
  · intro h x
    rw [← hA.mulVec_shift, h]
    rfl

/-- A joint eigenket for a full-size additive group of labels whose
complex Weyl matrices commute pairwise. The state is normalized separately. -/
def MatrixJoint (A : System X) (f : X → ℂ) : Prop :=
  ∃ L : AddSubgroup A.V, Nat.card L = Fintype.card X ∧
    (∀ v ∈ L, ∀ w ∈ L, A.matrix v * A.matrix w = A.matrix w * A.matrix v) ∧
    ∀ v ∈ L, ∃ c : ℂ, (A.matrix v).mulVec f = c • f

/-- This conversion keeps the label subgroup and all eigenvalues intact. -/
theorem Physical.joint_iff [Nonempty X] (hA : A.Physical) (f : X → ℂ) :
    A.Joint f ↔ A.MatrixJoint f := by
  simp only [Joint, iso, MatrixJoint, hA.comm_iff, hA.eig_iff]

/-- The phases of two coprime blocks cannot cancel nontrivially. -/
private theorem prod_ratio_eq_one {m n : ℕ} (hc : Nat.Coprime m n)
    {a b : ℂ} (ha : a ^ m = 1) (hb : b ^ n = 1) : a*b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro he
    have han : a ^ n = 1 := by
      have h := congrArg (fun z : ℂ => z ^ n) he
      simpa only [mul_pow, hb, mul_one, one_pow] using h
    have ha1 : a = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
      (hc.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha)
        (orderOf_dvd_of_pow_eq_one han)))
    exact ⟨ha1, by simpa [ha1] using he⟩
  · rintro ⟨rfl, rfl⟩
    exact one_mul _

/-- Tensoring systems of coprime dimensions preserves the literal
meaning of the componentwise commutation predicate. -/
theorem Physical.tensor (hA : A.Physical) (hB : B.Physical)
    (hc : Nat.Coprime (Fintype.card X) (Fintype.card Y)) :
    (A.tensor B).Physical := by
  obtain ⟨r, hr, cr, pr, sr, nr, ir⟩ := hA
  obtain ⟨s, hs, cs, ps, ss, ns, is⟩ := hB
  refine ⟨fun v w => r v.1 w.1 * s v.2 w.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    rw [Fintype.card_prod, mul_pow, pow_mul, hr, one_pow, one_mul,
      Nat.mul_comm, pow_mul, hs, one_pow]
  · intro v w
    exact (and_congr (cr _ _) (cs _ _)).trans (prod_ratio_eq_one hc (hr _ _) (hs _ _)).symm
  · intro v w x
    change (A.phase v.1 (A.shift w.1 x.1) * B.phase v.2 (B.shift w.2 x.2)) *
      (A.phase w.1 x.1 * B.phase w.2 x.2) = (r v.1 w.1 * s v.2 w.2) *
      ((A.phase w.1 (A.shift v.1 x.1) * B.phase w.2 (B.shift v.2 x.2)) *
        (A.phase v.1 x.1 * B.phase v.2 x.2))
    rw [mul_mul_mul_comm, pr, ps]
    ac_rfl
  · intro v w x
    exact Prod.ext (sr _ _ _) (ss _ _ _)
  · intro v x
    exact mul_ne_zero (nr _ _) (ns _ _)
  · intro v
    constructor
    · intro x y he
      exact Prod.ext ((ir v.1).1 (congrArg Prod.fst he)) ((is v.2).1 (congrArg Prod.snd he))
    · rintro ⟨x, y⟩
      obtain ⟨a, ha⟩ := (ir v.1).2 x
      obtain ⟨b, hb⟩ := (is v.2).2 y
      exact ⟨(a, b), Prod.ext ha hb⟩

/-- Uncentered Weyl representatives have symplectic commutator phase,
also in characteristics two and three. -/
theorem prime_physical (p n : ℕ) [Fact p.Prime] : (prime p n).Physical := by
  have hω := primeRoot_primitive p
  refine ⟨fun v w => phaseValue (primeRoot p) (symp v w), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w
    have he : Fintype.card (Labels (Fin n) p) = p ^ n := by
      unfold Labels
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [he]
    cases n with
    | zero => simp [symp, coordinateDot, phaseValue]
    | succ n =>
      unfold phaseValue
      rw [pow_succ', pow_mul, pow_right_comm (primeRoot p) _ p, hω.pow_eq_one, one_pow, one_pow]
  · intro v w
    change symp v w = 0 ↔ _
    rw [← phaseValue_zero (primeRoot p) (p := p), (phaseValue_injective hω).eq_iff]
  · intro v w x
    dsimp only [prime]
    rw [← phaseValue_add (Fact.out : p.Prime).pos hω,
      ← phaseValue_add (Fact.out : p.Prime).pos hω,
      ← phaseValue_add (Fact.out : p.Prime).pos hω]
    congr 1
    simp only [symp, coordinateDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    abel
  · intro v w x
    exact add_right_comm x w.1 v.1
  · intro v x
    exact phaseValue_ne_zero hω _
  · intro v
    exact (Equiv.addRight v.1).bijective

end StabilizerFlatness.Mixed.System

#print axioms StabilizerFlatness.Mixed.System.Physical.comm_iff
#print axioms StabilizerFlatness.Mixed.System.Physical.tensor
#print axioms StabilizerFlatness.Mixed.System.prime_physical
#print axioms StabilizerFlatness.Mixed.System.Physical.eig_iff
#print axioms StabilizerFlatness.Mixed.System.Physical.joint_iff
