import StabilizerFlatness.MixedWeyl
import StabilizerFlatness.MixedWeylProjection

namespace StabilizerFlatness.Mixed.System

set_option autoImplicit false

variable {X Y : Type} [Fintype X] [Fintype Y]
    (A : System X) (B : System Y) (ha : A.Laws) (hb : B.Laws)

omit [Fintype X] [Fintype Y] in
private theorem fiber_left {ψ : X × Y → ℂ} {v : A.V} {c : ℂ}
    (he : (A.tensor B).eig ψ (v, 0) c) (y : Y) : A.eig (fun x => ψ (x,y)) v c := by
  intro x
  have h := he (x,y)
  change (A.phase v x * B.phase 0 y) * ψ (x,y) = c * ψ (A.shift v x, B.shift 0 y) at h
  rwa [B.phase_zero, mul_one, B.shift_zero] at h

omit [Fintype X] [Fintype Y] in
private theorem fiber_right {ψ : X × Y → ℂ} {w : B.V} {c : ℂ}
    (he : (A.tensor B).eig ψ (0, w) c) (x : X) : B.eig (fun y => ψ (x,y)) w c := by
  intro y
  have h := he (x,y)
  change (A.phase 0 x * B.phase w y) * ψ (x,y) = c * ψ (A.shift 0 x, B.shift w y) at h
  rwa [A.phase_zero, one_mul, A.shift_zero] at h

/-- The direct product of the two local eigenlabel groups commutes and
has exactly the cardinality of the product coordinate space. -/
private theorem joint_of_factors {ψ : X × Y → ℂ} {f : X → ℂ} {g : Y → ℂ}
    (he : ∀ x y, ψ (x,y) = f x * g y) (hf : A.Joint f) (hg : B.Joint g) :
    (A.tensor B).Joint ψ := by
  obtain ⟨U, hU, hi, hu⟩ := hf
  obtain ⟨V, hV, hj, hv⟩ := hg
  refine ⟨U.prod V, ?_, ?_, ?_⟩
  · change Nat.card (U.prod V) = _
    rw [Nat.card_congr (U.prodEquiv V).toEquiv, Nat.card_prod, hU, hV, Fintype.card_prod]
  · rintro ⟨v,w⟩ ⟨h₁,h₂⟩ ⟨v',w'⟩ ⟨h₁',h₂'⟩
    exact ⟨hi v h₁ v' h₁', hj w h₂ w' h₂'⟩
  · rintro ⟨v,w⟩ ⟨h₁,h₂⟩
    obtain ⟨c,hc⟩ := hu v h₁
    obtain ⟨d,hd⟩ := hv w h₂
    refine ⟨c*d, ?_⟩
    rintro ⟨x,y⟩
    change A.phase v x * B.phase w y * ψ (x,y) = c*d * ψ (A.shift v x, B.shift w y)
    rw [he, he, mul_mul_mul_comm, hc x, hd y, mul_mul_mul_comm]

include ha hb in
/-- Maximal eigenvalue multiplicity one is preserved under tensoring.
First compare columns and then rows with the shared eigenvalues. -/
theorem tensor_laws : (A.tensor B).Laws where
  bound := tensor_bound A B ha hb
  unique := by
    intro L hc hl f g he
    obtain ⟨U,V,hU,hV,hi,hj,hu,hv⟩ := tensor_split A B ha hb L hc hl
    rintro ⟨x,y⟩ ⟨x',y'⟩
    calc
      f (x,y) * g (x',y') = f (x',y) * g (x,y') := by
        apply ha.unique U hU hi (fun s => f (s,y)) (fun s => g (s,y')) _ x x'
        intro v h
        obtain ⟨c, hf, hg⟩ := he _ (hu v h)
        exact ⟨c, fiber_left A B hf y, fiber_left A B hg y'⟩
      _ = f (x',y') * g (x,y) := by
        apply hb.unique V hV hj (fun t => f (x',t)) (fun t => g (x,t)) _ y y'
        intro w h
        obtain ⟨c, hf, hg⟩ := he _ (hv w h)
        exact ⟨c, fiber_right A B hf x', fiber_right A B hg x⟩

include ha hb in
/-- For a blockwise commutator, a normalized maximal joint eigenvector
is exactly a tensor of normalized maximal joint eigenvectors. -/
theorem tensor_joint (ψ : X × Y → ℂ) (hn : ∑ x, Complex.normSq (ψ x) = 1) :
    (A.tensor B).Joint ψ ↔ TensorStab A.Joint B.Joint ψ := by
  constructor
  · rintro ⟨L,hc,hl,he⟩
    obtain ⟨U,V,hU,hV,hi,hj,hu,hv⟩ := tensor_split A B ha hb L hc hl
    have hm : VanishingMinors (fun x y => ψ (x,y)) := by
      intro x x' y y'
      rw [mul_comm (ψ (x,y'))]
      apply ha.unique U hU hi (fun s => ψ (s,y)) (fun s => ψ (s,y')) _ x x'
      intro v h
      obtain ⟨c, hψ⟩ := he _ (hu v h)
      exact ⟨c, fiber_left A B hψ y, fiber_left A B hψ y'⟩
    obtain ⟨⟨x₀,y₀⟩,hp⟩ : ∃ r, ψ r ≠ 0 := by
      by_contra! h
      simp [h] at hn
    obtain ⟨a,b,hab⟩ := hm.factor (i₀ := x₀) (j₀ := y₀) hp
    obtain ⟨f,g,hf,hg,hfg⟩ := normalize_factors ψ hn a b hab
    rw [hfg] at hp
    refine ⟨f,g,hf,hg,hfg,⟨U,hU,hi,?_⟩,⟨V,hV,hj,?_⟩⟩
    · intro v h
      obtain ⟨c,hψ⟩ := he _ (hu v h)
      refine ⟨c, fun x => ?_⟩
      have hxy := fiber_left A B hψ y₀ x
      simp only [hfg, ← mul_assoc] at hxy
      exact mul_right_cancel₀ (right_ne_zero_of_mul hp) hxy
    · intro w h
      obtain ⟨c,hψ⟩ := he _ (hv w h)
      refine ⟨c, fun y => ?_⟩
      have hxy := fiber_right A B hψ x₀ y
      simp only [hfg, mul_left_comm _ (f x₀)] at hxy
      exact mul_left_cancel₀ (left_ne_zero_of_mul hp) hxy
  · rintro ⟨f,g,_,_,he,hf,hg⟩
    exact joint_of_factors A B he hf hg

end StabilizerFlatness.Mixed.System

#print axioms StabilizerFlatness.Mixed.System.tensor_laws
#print axioms StabilizerFlatness.Mixed.System.tensor_joint
