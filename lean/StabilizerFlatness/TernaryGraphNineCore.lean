import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The finite geometric core of SM S3, three qutrits, k=9.
After selecting a missing direction, the support is the graph of f : F_3^2 → F_3.
The constraints below are precisely the small-intersection and common-direction
obstructions obtained from the Fourier support bound.
-/
namespace StabilizerFlatness.TernaryGraphNine

open Finset
abbrev F := ZMod 3
abbrev U := F × F
abbrev V := U × F

def graph (f : U → F) : Finset V :=
  (Finset.univ : Finset U).image fun x => (x, f x)

def shiftIntersection (f : U → F) (h : V) : Finset V :=
  (graph f).filter fun x => x + h ∈ graph f

def line (x d : V) : Finset V := {x, x + d, x + d + d}

def IsLine (s : Finset V) : Prop :=
  ∃ x ∈ s, ∃ d : V, d ≠ 0 ∧ s = line x d

def Independent (h k : V) : Prop :=
  h ≠ 0 ∧ k ≠ 0 ∧ h ≠ k ∧ h ≠ -k

def IsAffine (f : U → F) : Prop :=
  ∀ x : U, f x = f (0, 0) + (f (1, 0) - f (0, 0)) * x.1 +
    (f (0, 1) - f (0, 0)) * x.2

def SmallCondition (f : U → F) : Prop :=
  ∀ h : V, h ≠ 0 → (shiftIntersection f h).card ≠ 1 ∧
    (shiftIntersection f h).card ≠ 2 ∧
    ((shiftIntersection f h).card = 3 → IsLine (shiftIntersection f h))

/-- The two intersections are lines with a common nonzero direction,
and the associated shifts represent independent vectors. -/
def ParallelWitness (f : U → F) : Prop :=
  ∃ h k : V, Independent h k ∧
    (shiftIntersection f h).card = 3 ∧ (shiftIntersection f k).card = 3 ∧
    ∃ x ∈ shiftIntersection f h, ∃ y ∈ shiftIntersection f k,
      ∃ d : V, d ≠ 0 ∧ shiftIntersection f h = line x d ∧
        shiftIntersection f k = line y d

def Admissible (f : U → F) : Prop :=
  SmallCondition f ∧ ¬ ParallelWitness f

instance (s : Finset V) : Decidable (IsLine s) := by unfold IsLine; infer_instance
instance (h k : V) : Decidable (Independent h k) := by unfold Independent; infer_instance
instance (f : U → F) : Decidable (IsAffine f) := by unfold IsAffine; infer_instance
instance (f : U → F) : Decidable (SmallCondition f) := by unfold SmallCondition; infer_instance
instance (f : U → F) : Decidable (ParallelWitness f) := by unfold ParallelWitness; infer_instance
instance (f : U → F) : Decidable (Admissible f) := by unfold Admissible; infer_instance

def table (a b c d e f g h i : F) : U → F := fun x =>
  if x = (0,0) then a else if x = (1,0) then b else if x = (2,0) then c else
  if x = (0,1) then d else if x = (1,1) then e else if x = (2,1) then f else
  if x = (0,2) then g else if x = (1,2) then h else i

theorem table_eq (f : U → F) :
  table (f (0,0)) (f (1,0)) (f (2,0))
    (f (0,1)) (f (1,1)) (f (2,1)) (f (0,2)) (f (1,2)) (f (2,2)) = f := by
  funext x
  rcases x with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> rfl


/-- Subtract an affine function from the vertical coordinate. -/
def subAffine (f : U → F) (a b c : F) : U → F :=
  fun x => f x - (c + a*x.1 + b*x.2)

def shear (a b c : F) : V ≃ V where
  toFun x := (x.1, x.2 - (c + a*x.1.1 + b*x.1.2))
  invFun x := (x.1, x.2 + (c + a*x.1.1 + b*x.1.2))
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem shear_zero (a b : F) : shear a b 0 0 = 0 := by
  simp [shear]

theorem shear_add (a b c : F) (x d : V) :
    shear a b c (x + d) = shear a b c x + shear a b 0 d := by
  apply Prod.ext
  · rfl
  · simp [shear]; ring

theorem shear_neg (a b : F) (x : V) :
    shear a b 0 (-x) = -shear a b 0 x := by
  apply Prod.ext
  · rfl
  · simp [shear]; ring

@[simp] theorem mem_graph (f : U → F) (v : V) :
    v ∈ graph f ↔ v.2 = f v.1 := by
  rcases v with ⟨x,z⟩
  simp [graph, Prod.mk.injEq, eq_comm]

theorem shear_mem_graph (f : U → F) (a b c : F) (x : V) :
    shear a b c x ∈ graph (subAffine f a b c) ↔ x ∈ graph f := by
  simp [mem_graph, subAffine, shear]

theorem shift_shear (f : U → F) (a b c : F) (h : V) :
    shiftIntersection (subAffine f a b c) (shear a b 0 h) =
      (shiftIntersection f h).map (shear a b c).toEmbedding := by
  ext v
  obtain ⟨x,rfl⟩ := (shear a b c).surjective v
  rw [Finset.mem_map]
  simp only [Equiv.toEmbedding_apply, (shear a b c).injective.eq_iff,
    exists_eq_right]
  rw [shiftIntersection, Finset.mem_filter, ← shear_add]
  rw [shear_mem_graph, shear_mem_graph]
  simp [shiftIntersection]

theorem line_shear (a b c : F) (x d : V) :
    (line x d).map (shear a b c).toEmbedding =
      line (shear a b c x) (shear a b 0 d) := by
  simp [line, shear_add]

theorem shear_ne_zero (a b : F) {d : V} (hd : d ≠ 0) :
    shear a b 0 d ≠ 0 := by
  intro h
  apply hd
  exact (shear a b 0).injective (h.trans (shear_zero a b).symm)

theorem shear_independent (a b : F) {h k : V}
    (hi : Independent h k) : Independent (shear a b 0 h) (shear a b 0 k) := by
  obtain ⟨hh,hk,hne,hn⟩ := hi
  refine ⟨shear_ne_zero a b hh, shear_ne_zero a b hk, ?_, ?_⟩
  · intro eq
    exact hne ((shear a b 0).injective eq)
  · intro eq
    exact hn ((shear a b 0).injective (eq.trans (shear_neg a b k).symm))


theorem shear_ne_zero_iff (a b : F) (d : V) :
    shear a b 0 d ≠ 0 ↔ d ≠ 0 := by
  refine ⟨fun h hd => h (hd ▸ shear_zero a b), shear_ne_zero a b⟩

theorem shear_independent_iff (a b : F) (h k : V) :
    Independent (shear a b 0 h) (shear a b 0 k) ↔ Independent h k := by
  refine ⟨?_, shear_independent a b⟩
  rintro ⟨hh,hk,hne,hn⟩
  refine ⟨(shear_ne_zero_iff a b h).mp hh,
    (shear_ne_zero_iff a b k).mp hk, ?_, ?_⟩
  · intro eq
    exact hne (congrArg (shear a b 0) eq)
  · intro eq
    exact hn ((congrArg (shear a b 0) eq).trans (shear_neg a b k))

theorem small_subAffine (f : U → F) (a b c : F)
    (hf : SmallCondition f) : SmallCondition (subAffine f a b c) := by
  intro h' hnz
  obtain ⟨h,rfl⟩ := (shear a b 0).surjective h'
  have hh := (shear_ne_zero_iff a b h).mp hnz
  rw [shift_shear, Finset.card_map]
  obtain ⟨h1,h2,h3⟩ := hf h hh
  refine ⟨h1,h2,?_⟩
  intro hc
  obtain ⟨x,hx,d,hd,he⟩ := h3 hc
  refine ⟨shear a b c x, Finset.mem_map.mpr ⟨x,hx,rfl⟩,
    shear a b 0 d, shear_ne_zero a b hd, ?_⟩
  rw [he, line_shear]

theorem parallel_subAffine (f : U → F) (a b c : F) :
    ParallelWitness (subAffine f a b c) → ParallelWitness f := by
  rintro ⟨h',k',hi,hc,hc',x',hx,y',hy,d',hd,he,he'⟩
  obtain ⟨h,rfl⟩ := (shear a b 0).surjective h'
  obtain ⟨k,rfl⟩ := (shear a b 0).surjective k'
  obtain ⟨x,rfl⟩ := (shear a b c).surjective x'
  obtain ⟨y,rfl⟩ := (shear a b c).surjective y'
  obtain ⟨d,rfl⟩ := (shear a b 0).surjective d'
  rw [shift_shear, Finset.card_map] at hc hc'
  rw [shift_shear, ← line_shear] at he he'
  rw [shift_shear] at hx hy
  have hxx : x ∈ shiftIntersection f h := by simpa using hx
  have hyy : y ∈ shiftIntersection f k := by simpa using hy
  refine ⟨h,k,(shear_independent_iff a b h k).mp hi,hc,hc',x,hxx,y,hyy,d,
    (shear_ne_zero_iff a b d).mp hd, ?_, ?_⟩
  · exact Finset.map_injective _ he
  · exact Finset.map_injective _ he'

theorem admissible_subAffine (f : U → F) (a b c : F)
    (hf : Admissible f) : Admissible (subAffine f a b c) :=
  ⟨small_subAffine f a b c hf.1, fun h => hf.2 (parallel_subAffine f a b c h)⟩


/-- Each certificate specifies one exact reason a normalized graph is affine
or contradicts the two constraints. Checking it needs no search over shifts. -/
inductive Certificate
  | affine
  | one (h : V)
  | two (h : V)
  | nonline (h : V)
  | parallel (h k x y d : V)

def Check (f : U → F) : Certificate → Prop
  | .affine => IsAffine f
  | .one h => h ≠ 0 ∧ (shiftIntersection f h).card = 1
  | .two h => h ≠ 0 ∧ (shiftIntersection f h).card = 2
  | .nonline h => h ≠ 0 ∧ (shiftIntersection f h).card = 3 ∧
      ¬ IsLine (shiftIntersection f h)
  | .parallel h k x y d =>
      Independent h k ∧ (shiftIntersection f h).card = 3 ∧
      (shiftIntersection f k).card = 3 ∧ x ∈ shiftIntersection f h ∧
      y ∈ shiftIntersection f k ∧ d ≠ 0 ∧
      shiftIntersection f h = line x d ∧ shiftIntersection f k = line y d

instance (f : U → F) (c : Certificate) : Decidable (Check f c) := by
  cases c <;> simp only [Check] <;> infer_instance

theorem certificate_sound (f : U → F) (c : Certificate)
    (hc : Check f c) (hf : Admissible f) : IsAffine f := by
  cases c with
  | affine => exact hc
  | one h => exact False.elim ((hf.1 h hc.1).1 hc.2)
  | two h => exact False.elim ((hf.1 h hc.1).2.1 hc.2)
  | nonline h => exact False.elim (hc.2.2 ((hf.1 h hc.1).2.2 hc.2.1))
  | parallel h k x y d =>
    exact False.elim (hf.2 ⟨h,k,hc.1,hc.2.1,hc.2.2.1,x,hc.2.2.2.1,
      y,hc.2.2.2.2.1,d,hc.2.2.2.2.2.1,hc.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2⟩)

end StabilizerFlatness.TernaryGraphNine


