import StabilizerFlatness.GraphState
import StabilizerFlatness.GraphDecoder
import StabilizerFlatness.TranslationBasic
import StabilizerFlatness.Canonical

namespace StabilizerFlatness.Binary

set_option autoImplicit false
variable {n : ℕ} {B : Type*}

def diagCarry (M N : BinMat n) : Bits n := fun j => M j j * N j j

/-- Multiplication of graph phases adds the two polar forms. The
extra Walsh factor accounts for carries on the diagonal. -/
theorem graph_product (M N : BinMat n) (y b x : Bits n) :
    graph M y x * graph N b x = graph (M + N) (diagCarry M N + y + b) x := by
  have hd : ∀ a b x : ZMod 2, diagPhase (a * x) * diagPhase (b * x) =
      diagPhase ((a + b) * x) * signBit (a * b * x) := by decide
  have hc : chirp M x * chirp N x = chirp (M+N) x * walsh (diagCarry M N) x := by
    unfold chirp
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp only [hd, Matrix.add_apply, Finset.prod_mul_distrib, add_mul, signBit_add,
      walsh, diagCarry]
    have hi (p : Prop) [Decidable p] (s t : G) : (if p then s * t else 1) = (if p then s else 1) * (if p then t else 1) := by split <;> simp
    simp only [hi]
    simp only [Finset.prod_mul_distrib]
    ac_rfl
  rw [graph, graph, graph, mul_mul_mul_comm, hc, walsh_add, walsh_add]
  ac_rfl

theorem phase_unit (N : BinMat n) (b : Bits n) (z : Bits n → G) (x : Bits n) :
    star ((star (graph N b) * z) x) * ((star (graph N b) * z) x) = star (z x) * z x := by
  simp only [Pi.mul_apply, Pi.star_apply, star_mul, star_star]
  rw [mul_assoc, ← mul_assoc (graph N b x), mul_comm (graph N b x) (star _),
    graph_point_unit, one_mul]

theorem phase_mem (N : BinMat n) (b : Bits n) {z : Bits n → G} (hz : z ∈ lattice n) :
    star (graph N b) * z ∈ lattice n :=
  lattice_mul (lattice_star (graph_mem N b)) hz

theorem phase_at_zero (N : BinMat n) (b : Bits n) (z : Bits n → G) :
    (star (graph N b) * z) 0 = z 0 := by
  simp [graph, Translation.chirp_zero, walsh_comm b 0, walsh_zero]

theorem phase_canonical (N : BinMat n) (b : Bits n) {z : Bits n → G}
    (hc : ∀ x, (4 : G) ∣ z x - graph N b x * z 0) (x : Bits n) :
    (4 : G) ∣ (star (graph N b) * z) x - (star (graph N b) * z) 0 := by
  have h := dvd_mul_of_dvd_right (hc x) (star (graph N b x))
  rw [mul_sub, ← mul_assoc, graph_point_unit, one_mul] at h
  rw [phase_at_zero]
  exact h

theorem decG_shear (M N : BinMat n) (b : Bits n) {z : Bits n → G} (hz : z ∈ lattice n)
    (y : Bits n) :
    decG (M + N) (star (graph N b) * z) y =
      decG M z (diagCarry (M+N) N + y + b) := by
  apply mul_left_cancel₀ (pow_ne_zero n eta_ne_zero)
  rw [decG_spec _ (phase_mem N b hz), decG_spec _ hz]
  have he : M + N + N = M := by
    ext j k
    simp only [Matrix.add_apply, add_assoc, show ∀ t : ZMod 2, t + t = 0 by decide, add_zero]
  apply Finset.sum_congr rfl
  intro x _
  have h := graph_product (M+N) N y b x
  rw [he] at h
  rw [← h, star_mul, mul_comm (star (graph N b x)), mul_assoc]
  rfl


/-- Shearing an arbitrary spread by a symmetric matrix transports each
block separately, without changing the index set or imposing closure. -/
noncomputable def shear (F : DecodedSpread n B) (N : BinMat n) (hs : ∀ i j, N i j = N j i) :
    DecodedSpread n B where
  block j := graphBlock (F.matrix j + N)
  lagrangian j := graph_lagrangian _ (by
    intro k l
    simp only [Matrix.add_apply, F.symmetric j k l, hs k l])
  vertical j z hz := by simpa using (mem_graphBlock _ _ _).mp hz
  partition h z hh := by
    have e (j : B) : (h,z) ∈ graphBlock (F.matrix j + N) ↔
        (h,z - N.mulVec h) ∈ F.block j := by
      rw [mem_graphBlock, Matrix.add_mulVec, F.graph_iff, sub_eq_iff_eq_add]
    simp only [e]
    exact F.partition _ _ hh

theorem shear_matrix (F : DecodedSpread n B) (N : BinMat n) (hs : ∀ i j, N i j = N j i)
    (j : B) : (shear F N hs).matrix j = F.matrix j + N := by
  have hv (h : Bits n) : ((shear F N hs).matrix j).mulVec h = (F.matrix j + N).mulVec h :=
    ((shear F N hs).graph_iff j _ _ |>.mp ((mem_graphBlock _ _ _).mpr rfl)).symm
  ext k l
  have he := congrFun (hv (Pi.single l 1)) k
  simpa only [Matrix.mulVec_single_one, Matrix.col] using he

end StabilizerFlatness.Binary
#print axioms StabilizerFlatness.Binary.decG_shear
#print axioms StabilizerFlatness.Binary.shear_matrix
