import Mathlib.Algebra.Field.Basic

namespace StabilizerFlatness

set_option autoImplicit false

/-- All two-by-two minors of a coefficient array vanish. -/
def VanishingMinors {I J K : Type*} [Mul K] (a : I → J → K) : Prop :=
  ∀ i i' j j', a i j * a i' j' = a i j' * a i' j

theorem VanishingMinors.map {I J K L : Type*}
    [CommRing K] [CommRing L] {a : I → J → K} (ha : VanishingMinors a)
    (σ : K →+* L) : VanishingMinors (fun i j => σ (a i j)) := by
  intro i i' j j'
  simpa only [map_mul] using congrArg σ (ha i i' j j')

/-- Direct factorization of a bipartite coefficient array via one pivot.
This avoids a dependency on a formal development of the Schmidt decomposition. -/
theorem VanishingMinors.factor {I J K : Type*} [Field K]
    {a : I → J → K} (ha : VanishingMinors a) {i₀ : I} {j₀ : J}
    (h₀ : a i₀ j₀ ≠ 0) : ∃ u : I → K, ∃ v : J → K, ∀ i j, a i j = u i * v j := by
  refine ⟨fun i => a i j₀, fun j => a i₀ j / a i₀ j₀, ?_⟩
  intro i j
  rw [← mul_div_assoc, ← ha i i₀ j j₀, mul_div_cancel_right₀ _ h₀]

end StabilizerFlatness

#print axioms StabilizerFlatness.VanishingMinors.map
#print axioms StabilizerFlatness.VanishingMinors.factor
