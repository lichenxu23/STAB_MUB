import StabilizerFlatness.GraphDecoder
import StabilizerFlatness.BinaryLiftCoordinates

namespace StabilizerFlatness.Binary

open scoped ComplexConjugate
set_option autoImplicit false

variable {n : ℕ}

/-- The squared modulus of an unnormalized graph overlap is the dimension
times the squared modulus of its Gaussian decoded coordinate. -/
theorem graph_overlap_decoded {z : Bits n → G} (hz : z ∈ lattice n)
    (M : BinMat n) (y : Bits n) :
    star (innerG (graph M y) z) * innerG (graph M y) z =
      (2 : G)^n * (star (decG M z y) * decG M z y) := by
  rw [← decG_spec M hz, star_mul, star_pow, ← star_eta_mul, mul_pow]
  ac_rfl

/-- In the graph basis, Gaussian decoding accounts exactly for the
normalization of the basis vectors. Only the input scalar remains. -/
theorem decoded_probability {z : Bits n → G} (hz : z ∈ lattice n)
    {c : ℂ} {ψ : Bits n → ℂ} (he : ∀ x, ψ x = c * GaussianInt.toComplex (z x))
    (M : BinMat n) (y : Bits n) :
    (bornProbability (normalizedGraph M y) ψ : ℂ) =
      (c * conj c) * GaussianInt.toComplex (star (decG M z y) * decG M z y) := by
  apply mul_left_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0))
  rw [funext he, scaled_graph_probability, graph_overlap_decoded hz M y,
    map_mul, map_pow, map_ofNat, mul_left_comm]

/-- If the original coordinates have constant squared modulus, every
occupied output of a flat graph measurement has squared modulus equal
to the total Gaussian squared norm divided by the support size. -/
theorem decoded_norm {z : Bits n → G} (hz : z ∈ lattice n)
    (hu : ∀ x, star (z x) * z x = star (z 0) * z 0)
    {c : ℂ} {ψ : Bits n → ℂ} (he : ∀ x, ψ x = c * GaussianInt.toComplex (z x))
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) (M : BinMat n)
    (hf : IsFlat (fun y => bornProbability (normalizedGraph M y) ψ)) :
    ∀ y, decG M z y ≠ 0 →
      (supportCount (fun y => bornProbability (normalizedGraph M y) ψ) : G) *
        (star (decG M z y) * decG M z y) = 2^n * (star (z 0) * z 0) := by
  let P (y : Bits n) := bornProbability (normalizedGraph M y) ψ
  have hp (y : Bits n) : 0 ≤ P y := Complex.normSq_nonneg _
  have hs : ∑ y, P y = 1 := sum_graph_probability M ψ hψ
  have ha (y : Bits n) : (P y : ℂ) =
      (c * conj c) * GaussianInt.toComplex (star (decG M z y) * decG M z y) :=
    decoded_probability hz he M y
  have hscale : (c * conj c) * GaussianInt.toComplex (2^n * (star (z 0) * z 0)) = 1 := by
    have hsum : ∑ y, (P y : ℂ) = 1 := by
      change ∑ y, Complex.ofRealHom (P y) = 1
      rw [← map_sum, hs, map_one]
    have hn : innerG z z = (2 : G)^n * (star (z 0) * z 0) := by
      simp only [innerG, hu, Finset.sum_const, Finset.card_univ, card_bits, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [← hn, ← decG_inner M hz hz, innerG, map_sum, Finset.mul_sum]
    simpa only [ha] using hsum
  have hc : c * conj c ≠ 0 := left_ne_zero_of_mul (hscale.trans_ne one_ne_zero)
  intro y hy
  have hpos : 0 < P y := by
    apply lt_of_le_of_ne (hp y)
    intro h
    have hh := ha y
    rw [← h, Complex.ofReal_zero] at hh
    have hd : GaussianInt.toComplex (star (decG M z y) * decG M z y) = 0 :=
      (mul_eq_zero.mp hh.symm).resolve_left hc
    exact mul_ne_zero (star_ne_zero.mpr hy) hy
      (GaussianInt.toComplex_injective (hd.trans (map_zero _).symm))
  have heq := count_times_entry hf hp hs y hpos
  apply GaussianInt.toComplex_injective
  apply mul_left_cancel₀ hc
  rw [hscale, map_mul, map_natCast, mul_left_comm, ← ha]
  exact heq

/-- Once the support size divides the dimension, the common squared
modulus divides the squared norm of every ordinary graph overlap. -/
theorem decoded_dvd {z : Bits n → G} (hz : z ∈ lattice n) (M : BinMat n)
    {k : ℕ} {Q : G} (hk : k ∣ 2^n)
    (hf : ∀ y, decG M z y ≠ 0 →
      (k : G) * (star (decG M z y) * decG M z y) = 2^n * Q)
    (y : Bits n) : Q ∣ star (innerG (graph M y) z) * innerG (graph M y) z := by
  rw [graph_overlap_decoded hz M y]
  by_cases hy : decG M z y = 0
  · rw [hy, mul_zero, mul_zero]
    exact dvd_zero _
  obtain ⟨r, hr⟩ := hk
  have he : (2 : G)^n = (k : G) * r := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] using congrArg (Nat.cast : ℕ → G) hr
  rw [he, mul_comm (k : G), mul_assoc, hf y hy]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.decoded_probability
#print axioms StabilizerFlatness.Binary.decoded_norm
#print axioms StabilizerFlatness.Binary.decoded_dvd
