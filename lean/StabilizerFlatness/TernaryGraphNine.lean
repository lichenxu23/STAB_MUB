import StabilizerFlatness.TernaryGraphNineCertificate

namespace StabilizerFlatness.TernaryGraphNine

theorem normalized_graph (f : U → F)
    (h0 : f (0,0) = 0) (h1 : f (1,0) = 0) (h2 : f (0,1) = 0)
    (hf : Admissible f) : IsAffine f := by
  have ht := table_eq f
  rw [h0,h1,h2] at ht
  rw [← ht] at hf ⊢
  exact normalized_slice _ _ _ _ _ _ hf

/-- For every graph of nine points in F_3^3, the two geometric
consequences of the Fourier support bound imply that the graph is affine.
No restriction on the phase function is imposed. Affine subtraction is
an invertible shear, so it suffices to check the 3^6 normalized graphs. -/
theorem graph_nine_rigidity (f : U → F) (hf : Admissible f) :
    IsAffine f := by
  let c := f (0,0)
  let a := f (1,0) - c
  let b := f (0,1) - c
  let g := subAffine f a b c
  have h0 : g (0,0) = 0 := by simp [g, subAffine, c]
  have h1 : g (1,0) = 0 := by simp [g, subAffine, a, c]
  have h2 : g (0,1) = 0 := by simp [g, subAffine, b, c]
  have hg := normalized_graph g h0 h1 h2 (admissible_subAffine f a b c hf)
  intro x
  have hx := hg x
  rw [h0,h1,h2] at hx
  simp [g,subAffine] at hx
  change f x = c + a * x.1 + b * x.2
  exact sub_eq_zero.mp hx

#print axioms normalized_graph
#print axioms graph_nine_rigidity

end StabilizerFlatness.TernaryGraphNine
