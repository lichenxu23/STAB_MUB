import Mathlib.Algebra.BigOperators.Ring.Finset

namespace StabilizerFlatness

open scoped BigOperators

set_option autoImplicit false

/-- Transport of the centered inverse Fourier formula. The two covariance
hypotheses are the identities for the Pauli expectation and the phase;
here the reindexing of the modulation sum is performed exactly. -/
theorem inverseFourier_transport {H Z U K : Type*} [Fintype Z] [CommRing K]
    (σ : K →+* K) (twiceH : H → H) (twiceZ : Z ≃ Z)
    (c : K) (hc : σ c = c) (r : H → Z → K) (phase : Z → U → K)
    (hr : ∀ h z, σ (r h z) = r (twiceH h) (twiceZ z))
    (hp : ∀ z u, σ (phase z u) = phase (twiceZ z) u)
    (h : H) (u : U) :
    σ (c * ∑ z, r h z * phase z u) =
       c * ∑ z, r (twiceH h) z * phase z u := by
  simp only [map_mul, map_sum, hc, hr, hp]
  exact congrArg (c * ·) (twiceZ.sum_comp (fun z => r (twiceH h) z * phase z u))

end StabilizerFlatness

#print axioms StabilizerFlatness.inverseFourier_transport
