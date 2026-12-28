import StabilizerFlatness.MixedStats
import StabilizerFlatness.MixedSplit

namespace StabilizerFlatness.Mixed

set_option autoImplicit false

variable {X B Y D : Type} [Fintype X] [DecidableEq X] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype D]

/-- A tensor of normalized states satisfying their own stabilizer predicates. -/
def TensorStab (S : (X → ℂ) → Prop) (T : (Y → ℂ) → Prop) (ψ : X × Y → ℂ) : Prop :=
  ∃ (f : X → ℂ) (g : Y → ℂ), (∑ x, Complex.normSq (f x) = 1) ∧
    (∑ y, Complex.normSq (g y) = 1) ∧ (∀ x y, ψ (x,y) = f x * g y) ∧ S f ∧ T g

/-- The forward direction always gives support divisibility and a full basis.
Rigidity uses the divisibility test only for conductors divisible by three. -/
structure Certified (F : Data X B) (S : (X → ℂ) → Prop) : Prop where
  sound : ∀ ψ, (∑ x, Complex.normSq (ψ x) = 1) → S ψ →
    Flat F ψ ∧ Divides F ψ ∧ ∃ j, count F ψ j = Fintype.card X
  rigid : ∀ ψ, (∑ x, Complex.normSq (ψ x) = 1) → Flat F ψ →
    (3 ∣ F.N → Divides F ψ) → S ψ

theorem divides_left (F : Data X B) (G : Data Y D) [Nonempty Y]
    {ψ : X × Y → ℂ} {f : X → ℂ} {g : Y → ℂ}
    (he : ∀ x y, ψ (x,y) = f x * g y)
    (hs : ∃ k, count G g k = Fintype.card Y) (hd : Divides (prod F G) ψ) :
    Divides F f := by
  obtain ⟨k,hk⟩ := hs
  intro j
  have h := hd (j,k)
  rw [count_prod F G he, hk, Fintype.card_prod] at h
  exact (Nat.mul_dvd_mul_iff_right Fintype.card_pos).mp h

/-- In any coprime split, at least one factor is rigid without a divisibility
test. Its full-support basis lets us recover the test on the other factor. -/
theorem certified_prod [Nonempty X] [Nonempty Y] [Nonempty B] [Nonempty D]
    {F : Data X B} {G : Data Y D} {S : (X → ℂ) → Prop} {T : (Y → ℂ) → Prop}
    (hc : Nat.Coprime F.N G.N) (hF : Certified F S) (hG : Certified G T) :
    Certified (prod F G) (TensorStab S T) where
  sound := by
    rintro ψ _ ⟨f,g,hf,hg,he,hs,ht⟩
    obtain ⟨hl,dl,j,hj⟩ := hF.sound f hf hs
    obtain ⟨hr,dr,k,hk⟩ := hG.sound g hg ht
    refine ⟨(flat_prod_iff F G hf hg he).mpr ⟨hl,hr⟩,
      divides_prod F G he dl dr, (j,k), ?_⟩
    rw [count_prod F G he, hj, hk, Fintype.card_prod]
  rigid := by
    intro ψ hn hflat hd
    obtain ⟨f,g,hf,hg,he⟩ := split F G hc ψ hn hflat
    obtain ⟨hl,hr⟩ := (flat_prod_iff F G hf hg he).mp hflat
    refine ⟨f,g,hf,hg,he,?_⟩
    by_cases h3 : 3 ∣ F.N
    · have ht : T g := by
        apply hG.rigid g hg hr
        intro h3'
        have h : 3 ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd h3 h3'
        exact (by decide : ¬ 3 ∣ 1).elim h
      refine ⟨hF.rigid f hf hl (fun _ => ?_),ht⟩
      exact divides_left F G he (hG.sound g hg ht).2.2 (hd (dvd_mul_of_dvd_left h3 G.N))
    · have hs := hF.rigid f hf hl (fun h => (h3 h).elim)
      refine ⟨hs,hG.rigid g hg hr (fun h => ?_)⟩
      exact divides_right F G he (hF.sound f hf hs).2.2 (hd (dvd_mul_of_dvd_right h F.N))

end StabilizerFlatness.Mixed

#print axioms StabilizerFlatness.Mixed.certified_prod
