import StabilizerFlatness.TernaryGraphNine
import StabilizerFlatness.TernaryNineSupportCore

namespace StabilizerFlatness.TernaryGraphNine

open Finset

/-- If a nine-point support satisfies both finite-geometric consequences of
the Fourier bound, a linear coordinate chart carries it to an affine graph.
This is the full size-nine support rigidity statement, without assuming a
missing direction or graph structure as input. -/
theorem nine_support_chart (S : Finset V) (hS : S.card = 9)
    (hs : SetAdmissible S) :
    ∃ e : V ≃+ V, ∃ f : U → F, IsAffine f ∧ S.map e.toEquiv.toEmbedding = graph f := by
  obtain ⟨t,ht,hm⟩ := missing_shift S hS hs.1
  obtain ⟨e,he⟩ := exists_vertical_chart t ht
  have hsize : (S.map e.toEquiv.toEmbedding).card = 9 := by
    rw [Finset.card_map,hS]
  have hmissing : intersection (S.map e.toEquiv.toEmbedding) vertical = ∅ := by
    rw [← he,intersection_map,hm]
    simp
  obtain ⟨f,hf⟩ := graph_of_missing_vertical _ hsize hmissing
  have hgraph := setAdmissible_map S e hs
  rw [hf] at hgraph
  exact ⟨e,f,graph_nine_rigidity f ((graph_admissible_iff f).mp hgraph),hf⟩


/-- The exact finite-geometric conclusion used in the manuscript:
S is a genuine affine plane in the original F_3^3 coordinates. -/
theorem nine_support_affine (S : Finset V) (hS : S.card = 9)
    (hs : SetAdmissible S) :
    ∃ x u v : V, Independent u v ∧
      S = (Finset.univ : Finset U).image (fun k => x + scale k.1 u + scale k.2 v) := by
  obtain ⟨e,f,hfa,hf⟩ := nine_support_chart S hS hs
  let x : V := ((0,0),f (0,0))
  let u : V := ((1,0),f (1,0)-f (0,0))
  let v : V := ((0,1),f (0,1)-f (0,0))
  obtain ⟨hi,hgraph⟩ := graph_affine_image f hfa
  change Independent u v at hi
  change graph f = (Finset.univ : Finset U).image (fun k => x+scale k.1 u+scale k.2 v) at hgraph
  refine ⟨e.symm x,e.symm u,e.symm v,(indep_map_iff e.symm u v).mpr hi,?_⟩
  have hm : (S.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = S := by
    ext z
    simp
  calc
    S = (S.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding := hm.symm
    _ = (graph f).map e.symm.toEquiv.toEmbedding := by rw [hf]
    _ = _ := by
      rw [hgraph,Finset.map_eq_image,Finset.image_image]
      apply Finset.image_congr
      intro k _
      simp [addEquiv_scale]

#print axioms nine_support_chart
#print axioms nine_support_affine

end StabilizerFlatness.TernaryGraphNine
