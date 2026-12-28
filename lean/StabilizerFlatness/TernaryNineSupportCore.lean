import StabilizerFlatness.TernaryGraphNineCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

namespace StabilizerFlatness.TernaryGraphNine

open Finset
open scoped BigOperators
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def intersection (S : Finset V) (h : V) : Finset V :=
  S.filter fun x => x + h ∈ S

theorem shiftIntersection_eq (f : U → F) (h : V) :
    shiftIntersection f h = intersection (graph f) h := rfl

def SetSmall (S : Finset V) : Prop :=
  ∀ h : V, h ≠ 0 → (intersection S h).card ≠ 1 ∧
    (intersection S h).card ≠ 2 ∧
    ((intersection S h).card = 3 → IsLine (intersection S h))

def SetParallel (S : Finset V) : Prop :=
  ∃ h k : V, Independent h k ∧
    (intersection S h).card = 3 ∧ (intersection S k).card = 3 ∧
    ∃ x ∈ intersection S h, ∃ y ∈ intersection S k,
      ∃ d : V, d ≠ 0 ∧ intersection S h = line x d ∧
        intersection S k = line y d

def SetAdmissible (S : Finset V) : Prop :=
  SetSmall S ∧ ¬ SetParallel S

theorem graph_admissible_iff (f : U → F) :
    SetAdmissible (graph f) ↔ Admissible f := Iff.rfl

@[simp] theorem intersection_zero (S : Finset V) : intersection S 0 = S := by
  simp [intersection]

/-- Ordered pairs in the support are in bijection with (point, shift). -/
theorem intersection_sum (S : Finset V) :
    (∑ h : V, (intersection S h).card) = S.card * S.card := by
  simp only [intersection, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_const_nat
  intro x _
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun h _ => x + h)
  · intro h hh
    exact (Finset.mem_filter.mp hh).2
  · intro h _ k _ he
    exact add_left_cancel he
  · intro y hy
    refine ⟨y - x, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa [add_comm, sub_add_cancel] using hy
    · simp

/-- With nine points, there must be a missing nonzero difference:
72 ordered pairs cannot fill 26 nonzero shifts at three per shift. -/
theorem missing_shift (S : Finset V) (hS : S.card = 9) (hs : SetSmall S) :
    ∃ h : V, h ≠ 0 ∧ intersection S h = ∅ := by
  by_contra! hno
  have hn (h : V) (hz : h ≠ 0) : 3 ≤ (intersection S h).card := by
    obtain ⟨h1,h2,_⟩ := hs h hz
    have h0 : (intersection S h).card ≠ 0 :=
      Nat.ne_of_gt (Finset.card_pos.mpr (hno h hz))
    omega
  have hv : Fintype.card V = 27 := by simp [V,U,F,Fintype.card_prod,ZMod.card]
  have hcard : ((Finset.univ : Finset V).erase 0).card = 26 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,hv]
  have hle : (∑ h ∈ (Finset.univ : Finset V).erase 0, (3 : ℕ)) ≤
      ∑ h ∈ (Finset.univ : Finset V).erase 0, (intersection S h).card :=
    Finset.sum_le_sum fun h hm => hn h (Finset.ne_of_mem_erase hm)
  rw [Finset.sum_const_nat (fun _ _ => rfl),hcard] at hle
  have hsum := Finset.sum_erase_add (Finset.univ : Finset V)
    (fun h => (intersection S h).card) (mem_univ (0 : V))
  simp only at hsum
  rw [intersection_zero, intersection_sum,hS] at hsum
  omega

/-- Coordinates in which the missing direction is vertical. -/
def vertical : V := ((0,0),1)

def swapFirst : V ≃+ V where
  toFun x := ((x.2,x.1.2),x.1.1)
  invFun x := ((x.2,x.1.2),x.1.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  map_add' := by intros; rfl

def swapSecond : V ≃+ V where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  map_add' := by intros; rfl

def align (t : V) (ht : t.2 ≠ 0) : V ≃+ V where
  toFun x := ((x.1.1 - (x.2/t.2)*t.1.1, x.1.2 - (x.2/t.2)*t.1.2),x.2/t.2)
  invFun x := ((x.1.1 + x.2*t.1.1,x.1.2 + x.2*t.1.2),x.2*t.2)
  left_inv x := by
    rcases x with ⟨⟨u,v⟩,z⟩
    simp [ht]
  right_inv x := by
    rcases x with ⟨⟨u,v⟩,z⟩
    simp [ht]
  map_add' x y := by
    apply Prod.ext
    · apply Prod.ext <;> simp [add_div] <;> ring
    · simp [add_div]

theorem align_vertical (t : V) (ht : t.2 ≠ 0) : align t ht t = vertical := by
  simp [align,vertical,ht]

theorem exists_vertical_chart (t : V) (ht : t ≠ 0) :
    ∃ e : V ≃+ V, e t = vertical := by
  by_cases hz : t.2 = 0
  · by_cases hx : t.1.1 = 0
    · have hy : t.1.2 ≠ 0 := by
        intro hy
        apply ht
        rcases t with ⟨⟨x,y⟩,z⟩
        simp_all
      exact ⟨swapSecond.trans (align (swapSecond t) hy), align_vertical (swapSecond t) hy⟩
    · exact ⟨swapFirst.trans (align (swapFirst t) hx), align_vertical (swapFirst t) hx⟩
  · exact ⟨align t hz,align_vertical _ hz⟩


theorem intersection_map (S : Finset V) (e : V ≃+ V) (h : V) :
    intersection (S.map e.toEquiv.toEmbedding) (e h) =
      (intersection S h).map e.toEquiv.toEmbedding := by
  ext v
  obtain ⟨x,rfl⟩ := e.surjective v
  simp [intersection]

theorem line_map (e : V ≃+ V) (x d : V) :
    (line x d).map e.toEquiv.toEmbedding = line (e x) (e d) := by
  simp [line, map_add]

theorem indep_map_iff (e : V ≃+ V) (h k : V) :
    Independent (e h) (e k) ↔ Independent h k := by
  have hz (x : V) : e x = 0 ↔ x = 0 := by
    constructor
    · intro h
      exact e.injective (h.trans e.map_zero.symm)
    · intro h
      rw [h,e.map_zero]
  have hn : e h = -e k ↔ h = -k := by
    rw [← e.map_neg, e.injective.eq_iff]
  simp only [Independent,ne_eq,hz,e.injective.eq_iff,hn]

theorem setSmall_map (S : Finset V) (e : V ≃+ V) (hs : SetSmall S) :
    SetSmall (S.map e.toEquiv.toEmbedding) := by
  intro h' hne
  obtain ⟨h,rfl⟩ := e.surjective h'
  have hh : h ≠ 0 := by
    intro h0
    exact hne (h0 ▸ e.map_zero)
  rw [intersection_map, Finset.card_map]
  obtain ⟨h1,h2,h3⟩ := hs h hh
  refine ⟨h1,h2,?_⟩
  intro hc
  obtain ⟨x,hx,d,hd,he⟩ := h3 hc
  refine ⟨e x, Finset.mem_map.mpr ⟨x,hx,rfl⟩, e d, ?_, ?_⟩
  · intro eq
    exact hd (e.injective (eq.trans e.map_zero.symm))
  · rw [he,line_map]

theorem setParallel_map (S : Finset V) (e : V ≃+ V) :
    SetParallel (S.map e.toEquiv.toEmbedding) → SetParallel S := by
  rintro ⟨h',k',hi,hc,hc',x',hx,y',hy,d',hd,he,he'⟩
  obtain ⟨h,rfl⟩ := e.surjective h'
  obtain ⟨k,rfl⟩ := e.surjective k'
  obtain ⟨x,rfl⟩ := e.surjective x'
  obtain ⟨y,rfl⟩ := e.surjective y'
  obtain ⟨d,rfl⟩ := e.surjective d'
  rw [intersection_map,Finset.card_map] at hc hc'
  rw [intersection_map,← line_map] at he he'
  rw [intersection_map] at hx hy
  have hxx : x ∈ intersection S h := by simpa using hx
  have hyy : y ∈ intersection S k := by simpa using hy
  refine ⟨h,k,(indep_map_iff e h k).mp hi,hc,hc',x,hxx,y,hyy,d,?_,?_,?_⟩
  · intro eq
    exact hd (eq ▸ e.map_zero)
  · exact Finset.map_injective _ he
  · exact Finset.map_injective _ he'

theorem setAdmissible_map (S : Finset V) (e : V ≃+ V) (hs : SetAdmissible S) :
    SetAdmissible (S.map e.toEquiv.toEmbedding) :=
  ⟨setSmall_map S e hs.1,fun h => hs.2 (setParallel_map S e h)⟩

private theorem nonzero_one_or_minus_one : ∀ x : F, x ≠ 0 → x=1 ∨ x= -1 := by decide

/-- In a support with the vertical shift missing, the projection to the
horizontal plane is injective. -/
theorem projection_injOn (S : Finset V) (hm : intersection S vertical = ∅) :
    Set.InjOn Prod.fst (↑S : Set V) := by
  rintro ⟨x,z⟩ h1 ⟨y,w⟩ h2 he
  change x = y at he
  subst y
  by_contra hn
  have hn' : w-z ≠ 0 := by
    intro hz
    exact hn (Prod.ext rfl (sub_eq_zero.mp hz).symm)
  rcases nonzero_one_or_minus_one _ hn' with hp|hn
  · have hzw : z + 1 = w := by
      rw [← hp]
      ring
    have hmem : (x,z) ∈ intersection S vertical := by
      rw [intersection,Finset.mem_filter]
      refine ⟨h1,?_⟩
      change (x+0,z+1) ∈ S
      rw [add_zero,hzw]
      exact h2
    rw [hm] at hmem
    simp at hmem
  · have hwz : w + 1 = z := by
      have hh : -(w-z) = 1 := by rw [hn]; simp
      rw [← hh]
      ring
    have hmem : (x,w) ∈ intersection S vertical := by
      rw [intersection,Finset.mem_filter]
      refine ⟨h2,?_⟩
      change (x+0,w+1) ∈ S
      rw [add_zero,hwz]
      exact h1
    rw [hm] at hmem
    simp at hmem

/-- If nine points avoid the vertical shift, they form the graph of a
function on the entire nine-element horizontal plane. -/
theorem graph_of_missing_vertical (S : Finset V) (hS : S.card = 9)
    (hm : intersection S vertical = ∅) :
    ∃ f : U → F, S = graph f := by
  have hi := projection_injOn S hm
  have hCard : (S.image Prod.fst).card = 9 := by
    rw [← hS]
    exact Finset.card_image_of_injOn hi
  have hfull : S.image Prod.fst = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hCard, Finset.card_univ]
    decide
  have hex (x : U) : ∃ z : F, (x,z) ∈ S := by
    have hx : x ∈ S.image Prod.fst := hfull.symm ▸ Finset.mem_univ x
    obtain ⟨⟨y,z⟩,hy,he⟩ := Finset.mem_image.mp hx
    change y=x at he
    subst y
    exact ⟨z,hy⟩
  choose f hf using hex
  refine ⟨f,?_⟩
  ext v
  rcases v with ⟨x,z⟩
  rw [mem_graph]
  constructor
  · intro hv
    exact congrArg Prod.snd (hi hv (hf x) rfl)
  · intro hz
    change z=f x at hz
    subst z
    exact hf x

#print axioms missing_shift
#print axioms exists_vertical_chart
#print axioms setAdmissible_map
#print axioms graph_of_missing_vertical


/-- Coordinate multiplication over F_3, used to express the affine plane
in the original coordinates. -/
def scale (a : F) (v : V) : V :=
  ((a*v.1.1,a*v.1.2),a*v.2)

@[simp] theorem scale_zero (v : V) : scale 0 v = 0 := by simp [scale]
@[simp] theorem scale_one (v : V) : scale 1 v = v := by simp [scale]
theorem scale_two (v : V) : scale 2 v = v+v := by
  apply Prod.ext
  · apply Prod.ext <;> simp [scale,two_mul]
  · simp [scale,two_mul]

theorem addEquiv_scale (e : V ≃+ V) (a : F) (v : V) :
    e (scale a v) = scale a (e v) := by
  fin_cases a
  · simp
  · simp
  · simp [scale_two,e.map_add]

theorem graph_affine_image (f : U → F) (ha : IsAffine f) :
    let x : V := ((0,0),f (0,0))
    let u : V := ((1,0),f (1,0)-f (0,0))
    let v : V := ((0,1),f (0,1)-f (0,0))
    Independent u v ∧
    graph f = (Finset.univ : Finset U).image (fun k => x + scale k.1 u + scale k.2 v) := by
  dsimp only
  constructor
  · refine ⟨?_,?_,?_,?_⟩
    · intro h
      have hh := congrArg (fun x : V => x.1.1) h
      change (1 : F) = 0 at hh
      exact one_ne_zero hh
    · intro h
      have hh := congrArg (fun x : V => x.1.2) h
      change (1 : F) = 0 at hh
      exact one_ne_zero hh
    · intro h
      have hh := congrArg (fun x : V => x.1.1) h
      change (1 : F) = 0 at hh
      exact one_ne_zero hh
    · intro h
      have hh := congrArg (fun x : V => x.1.1) h
      change (1 : F) = -0 at hh
      exact one_ne_zero (α := F) (by simpa only [neg_zero] using hh)
  · unfold graph
    apply Finset.image_congr
    intro k hk
    apply Prod.ext
    · apply Prod.ext <;> simp [scale]
    · simp [scale,ha k,mul_comm]

#print axioms addEquiv_scale
#print axioms graph_affine_image

end StabilizerFlatness.TernaryGraphNine


