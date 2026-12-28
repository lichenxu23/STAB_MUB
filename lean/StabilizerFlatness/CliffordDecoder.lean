import StabilizerFlatness.DecoderCircuit
import StabilizerFlatness.BinaryOverlap
import StabilizerFlatness.GraphState
import StabilizerFlatness.HadamardGeometry
import StabilizerFlatness.HadamardCovariance
import StabilizerFlatness.GateUnitary
import StabilizerFlatness.GateDyadic

namespace StabilizerFlatness.Binary
open scoped ComplexConjugate
open GateLattice
set_option autoImplicit false
variable {n : ℕ}
local notation "V" => PhaseSpace (Fin n) 2

/-- A decoding circuit reads off the probabilities for every input and
retains a single permutation of the original outcomes. -/
def Decodes (b : Bits n → Bits n → ℂ) (us : List (Gate n)) (e : Equiv.Perm (Bits n)) : Prop :=
  ∀ ψ i, Complex.normSq (run us ψ i) = bornProbability (b (e i)) ψ

/-- On the given basis kets the circuit is exactly a permutation and
a unit phase in each column. This follows from its readout formula. -/
theorem Decodes.on_basis {b : Bits n → Bits n → ℂ} {us : List (Gate n)}
    {e : Equiv.Perm (Bits n)} (hd : Decodes b us e)
    (hb : ∀ i j, ∑ x, conj (b i x) * b j x = if i = j then 1 else 0)
    (i : Bits n) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      ∀ j, run us (b (e i)) j = if j = i then c else 0 := by
  refine ⟨run us (b (e i)) i, ?_, fun j => ?_⟩
  · rw [hd, bornProbability, hb, if_pos rfl, map_one]
  · by_cases hi : j = i
    · simp [hi]
    · rw [if_neg hi]
      apply Complex.normSq_eq_zero.mp
      rw [hd, bornProbability, hb, if_neg (e.injective.ne hi), map_zero]

private theorem graph_readout (M : BinMat n) (ψ : Bits n → ℂ) (y : Bits n) :
    Complex.normSq (run (decoderWord M 0 0) ψ y) =
    bornProbability (normalizedGraph M y) ψ := by
  have h : Complex.normSq (decoderPhase n) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self, Complex.ofReal_one, decoderPhase_unit]
  have hz : graph (0 : BinMat n) 0 y = 1 := by simp [graph, chirp, diagPhase, signBit, walsh_zero]
  rw [run_decoderWord, Complex.normSq_mul, h, one_mul]
  simp only [correctedDecoder, hz, map_one, one_mul, bornProbability]

private def HasDecoder (L : Submodule (ZMod 2) V) : Prop :=
  ∀ (b : Bits n → Bits n → ℂ),
    (∀ i j, ∑ x, conj (b i x) * b j x = if i = j then 1 else 0) →
    (∀ i, ∀ v ∈ L, ∃ c, EigenAt (primeRoot 2) 0 (b i) v c) →
    ∃ us e, Decodes b us e

private theorem graph_decoder (M : BinMat n) (hm : ∀ j k, M j k = M k j) :
    HasDecoder (graphBlock M) := by
  intro b hb he
  have eg (y : Bits n) (v : V) (hv : v ∈ graphBlock M) :
      ∃ c, EigenAt (primeRoot 2) 0 (normalizedGraph M y) v c := by
    obtain ⟨h,z⟩ := v
    obtain rfl := (mem_graphBlock M h z).mp hv
    refine ⟨GaussianInt.toComplex (star (graph M y h)), ?_⟩
    intro x
    have hz : scaled 0 h = 0 := by funext j; exact zero_mul _
    have hg := congrArg GaussianInt.toComplex (graph_eigen M hm y h x)
    rw [map_mul, map_mul, walsh_toComplex (primeRoot_primitive 2)] at hg
    simp only [hz, add_zero, normalizedGraph, ← mul_div_assoc, hg]
  obtain ⟨e, he'⟩ := match_outcomes (graph_lagrangian M hm) hb
    (normalizedGraph_orthonormal M) he eg
  exact ⟨decoderWord M 0 0, e, fun ψ i => (graph_readout M ψ i).trans (he' i ψ)⟩

private theorem decoder_step (L : Submodule (ZMod 2) V) (_ : Lagrangian L) (j : Fin n)
    (ih : HasDecoder (L.map (swapLabel j).toLinearMap)) : HasDecoder L := by
  intro b hb he
  let d (i) := act (.H' j) (b i)
  have hd (i k) : ∑ x, conj (d i x) * d k x = if i = k then 1 else 0 :=
    (act_inner (.H' j) (b i) (b k)).trans (hb i k)
  have hj : ∀ i, ∀ v ∈ L.map (swapLabel j).toLinearMap,
      ∃ c, EigenAt (primeRoot 2) 0 (d i) v c := by
    rintro i v ⟨u, hu, rfl⟩
    obtain ⟨_, hc⟩ := he i u hu
    exact hadamard_eigen j hc
  obtain ⟨us, e, hu⟩ := ih d hd hj
  refine ⟨.H' j :: us, e, fun ψ i => ?_⟩
  rw [run, hu (act (.H' j) ψ) i]
  unfold bornProbability d
  rw [act_inner]

/-- The same circuit and its inverse both have dyadic Gaussian entries.
No MUB extension of the input stabilizer basis is required. -/
theorem lemma_S2_2 (L : Submodule (ZMod 2) V) (hl : Lagrangian L)
    (b : Bits n → Bits n → ℂ)
    (hb : ∀ i j, ∑ x, conj (b i x) * b j x = if i = j then 1 else 0)
    (he : ∀ i, ∀ v ∈ L, ∃ c, EigenAt (primeRoot 2) 0 (b i) v c) :
    ∃ (us vs : List (Gate n)) (e : Equiv.Perm (Bits n)),
      Decodes b us e ∧ (∀ ψ, run vs (run us ψ) = ψ) ∧ (∀ ψ, run us (run vs ψ) = ψ) ∧
      ∀ ws ∈ [us, vs], ∀ x y : Bits n, ∃ a : G,
        (2:ℂ)^n * run ws (fun t => if y = t then 1 else 0) x = GaussianInt.toComplex a := by
  have h := lagrangian_swap_induction HasDecoder graph_decoder decoder_step L hl
  obtain ⟨us, e, hdec⟩ := h b hb he
  obtain ⟨vs, h₁, h₂⟩ := run_inverse us
  exact ⟨us, vs, e, hdec, h₁, h₂, fun ws _ => run_dyadic ws⟩

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.lemma_S2_2
