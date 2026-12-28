import StabilizerFlatness.LemmaS211
import StabilizerFlatness.SupportEquality
import StabilizerFlatness.BinaryLift
import StabilizerFlatness.DecodedNorm
import StabilizerFlatness.Shear

namespace StabilizerFlatness.Binary

set_option autoImplicit false
variable {n : ℕ} {B : Type*} [Fintype B]

/-- The canonical representative is constant. All decoded norms are
supplied by the measured flat distributions, with no restriction on k. -/
theorem canonical_rigidity (hn : 1 ≤ n) (F : DecodedSpread n B)
    {z : Bits n → G} (hz : z ∈ lattice n) (ho : residue (z 0) = 1)
    (hu : ∀ x, star (z x) * z x = star (z 0) * z 0)
    (hc : ∀ x, (4 : G) ∣ z x - z 0)
    (k : B → ℕ) (hp : ∀ j, 0 < k j)
    (hk : ∀ j y, decG (F.matrix j) z y ≠ 0 →
      (k j : G) * (star (decG (F.matrix j) z y) * decG (F.matrix j) z y) =
      2^n * (star (z 0) * z 0)) :
    ∀ x, z x = z 0 := by
  have hQ : residue (star (z 0) * z 0) = 1 := by
    rw [map_mul, Translation.residue_star, ho, one_mul]
  obtain ⟨_, hdesc⟩ := lemma_S2_11 hn F hz ho hc k hp hk
  have hd := support_dvd F hz hQ hu hdesc k hp hk
  exact canonical_constant F z ho hu hc (fun j => decoded_dvd hz _ (hd j) (hk j))

/-- S2.8 constructs a full-support representative. S2.9 then acts on the
state and all blocks by a single diagonal Clifford. In these coordinates
the descent and the collision comparison force the original graph phase. -/
theorem decoded_rigidity (hn : 1 ≤ n) (F : DecodedSpread n B) (ψ : Bits n → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1)
    (h0 : IsFlat (fun x => Complex.normSq (ψ x)))
    (hg : ∀ j, IsFlat (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ))
    (hmax : ∀ j,
      (supportCount (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ)).factorization 2 ≤
      (supportCount (fun x => Complex.normSq (ψ x))).factorization 2) :
    IsStabilizerState ψ := by
  obtain ⟨c, _, z, he, hz, ho, hu⟩ := lemma_S2_8 hn F ψ hψ h0 hg hmax
  obtain ⟨N, hs, b, hc⟩ := canonicalize z hz ho hu
  let k (j : B) := supportCount (fun y => bornProbability (normalizedGraph (F.matrix j) y) ψ)
  have hp (j : B) : 0 < k j :=
    supportCount_pos (fun _ => Complex.normSq_nonneg _) (sum_graph_probability _ ψ hψ)
  let w := star (graph N b) * z
  have hw : w ∈ lattice n := phase_mem _ _ hz
  have hw0 : w 0 = z 0 := phase_at_zero _ _ _
  have hwo : residue (w 0) = 1 := hw0.symm ▸ ho
  have hwu (x) : star (w x) * w x = star (w 0) * w 0 :=
    (phase_unit N b z x).trans ((hu x).trans (phase_unit N b z 0).symm)
  have eq : ∀ x, w x = w 0 := by
    apply canonical_rigidity hn (shear F N hs) hw hwo hwu (phase_canonical N b hc) k hp
    intro j y
    rw [shear_matrix, hw0, show w = star (graph N b) * z from rfl, decG_shear _ _ _ hz]
    exact decoded_norm hz hu he hψ _ (hg j) _
  apply graph_state N hs b hψ (c * GaussianInt.toComplex (z 0))
  intro x
  have hx : z x = z 0 * graph N b x := by
    rw [← hw0, ← eq x]
    change _ = star (graph N b x) * z x * graph N b x
    rw [mul_right_comm, graph_point_unit, one_mul]
  rw [he, hx, map_mul, mul_assoc]

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.canonical_rigidity
#print axioms StabilizerFlatness.Binary.decoded_rigidity
