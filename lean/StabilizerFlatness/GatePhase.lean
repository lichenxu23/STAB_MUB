import StabilizerFlatness.GateLattice
import StabilizerFlatness.Canonical

namespace StabilizerFlatness.Binary

set_option autoImplicit false

variable {n : ℕ}

namespace GateLattice

/-- Only phase and controlled bit-flip gates occur in these diagonal circuits. -/
def phaseGate : Gate n → Prop
  | .H' _ => False
  | .S _ => True
  | .CNOT _ _ _ => True

theorem run_append (u v : List (Gate n)) (ψ : Bits n → ℂ) :
    run (u ++ v) ψ = run v (run u ψ) := by
  induction u generalizing ψ with
  | nil => rfl
  | cons g gs ih => exact ih (act g ψ)

private def realizes (us : List (Gate n)) (d : Bits n → G) : Prop :=
  (∀ u ∈ us, phaseGate u) ∧
    ∀ (ψ : Bits n → ℂ) (x : Bits n), run us ψ x = GaussianInt.toComplex (d x) * ψ x

private theorem realizes_nil : realizes ([] : List (Gate n)) (fun _ => 1) :=
  ⟨by simp, by simp [run]⟩

private theorem realizes_append {u v : List (Gate n)} {a b : Bits n → G}
    (hu : realizes u a) (hv : realizes v b) :
    realizes (u ++ v) (fun x => a x * b x) := by
  constructor
  · intro g hg
    exact (List.mem_append.mp hg).elim (hu.1 g) (hv.1 g)
  · intro ψ x
    rw [run_append, hv.2, hu.2, map_mul, mul_left_comm, mul_assoc]

private theorem realizes_prod (u : Fin n → List (Gate n)) (a : Fin n → Bits n → G)
    (hu : ∀ j, realizes (u j) (a j)) :
    realizes ((List.finRange n).flatMap u) (fun x => ∏ j, a j x) := by
  have h (l : List (Fin n)) : realizes (l.flatMap u)
      (fun x => (l.map (fun j => a j x)).prod) := by
    induction l with
    | nil => exact realizes_nil
    | cons i l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
      exact realizes_append (hu i) ih
  simpa only [← List.prod_toFinset _ (List.nodup_finRange n), List.toFinset_finRange] using
    h (List.finRange n)

/-- S⁻¹ on a selected wire is S³. -/
private def diagWord (j : Fin n) (b : ZMod 2) : List (Gate n) :=
  if b = 0 then [] else [.S j, .S j, .S j]

private theorem realizes_diag (j : Fin n) (b : ZMod 2) :
    realizes (diagWord j b) (fun x => star (diagPhase (b * x j))) := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b with rfl | rfl
  · simpa [diagWord, diagPhase] using (realizes_nil (n := n))
  · refine ⟨by simp [diagWord, phaseGate], ?_⟩
    intro ψ x
    have he : ∀ a : ZMod 2, diagPhase a * (diagPhase a * diagPhase a) =
        star (diagPhase a) := by decide
    simp only [diagWord, if_neg one_ne_zero, run, act, one_mul,
      ← mul_assoc, ← map_mul]
    rw [mul_assoc, he]

/-- Each Walsh sign is S². -/
private def signWord (j : Fin n) (b : ZMod 2) : List (Gate n) :=
  if b = 0 then [] else [.S j, .S j]

private theorem realizes_sign (j : Fin n) (b : ZMod 2) :
    realizes (signWord j b) (fun x => star (signBit (b * x j))) := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b with rfl | rfl
  · simpa [signWord, signBit] using (realizes_nil (n := n))
  · refine ⟨by simp [signWord, phaseGate], ?_⟩
    intro ψ x
    have he : ∀ a : ZMod 2, diagPhase a * diagPhase a = star (signBit a) := by decide
    simp only [signWord, if_neg one_ne_zero, run, act, one_mul, ← mul_assoc, ← map_mul, he]

/-- Controlled Z via the phase of the two bits minus the phase of their XOR.
The two CNOTs restore both computational labels. -/
def czWord (j k : Fin n) (hjk : j ≠ k) : List (Gate n) :=
  [.S j, .S k, .CNOT j k hjk, .S k, .S k, .S k, .CNOT j k hjk]

private theorem realizes_cz (j k : Fin n) (hjk : j ≠ k) :
    realizes (czWord j k hjk) (fun x => star (signBit (x j * x k))) := by
  refine ⟨by simp [czWord, phaseGate], ?_⟩
  intro ψ x
  have hf : flip j k x k = x k + x j := by simp [flip]
  have he : ∀ a b : ZMod 2, diagPhase (b + a) * diagPhase (b + a) *
      diagPhase (b + a) * diagPhase b * diagPhase a = star (signBit (a * b)) := by decide
  simp only [czWord, run, act, flip_twice hjk, hf, ← mul_assoc, ← map_mul, he]

private def pairWord (j k : Fin n) (b : ZMod 2) : List (Gate n) :=
  if h : j < k then (if b = 0 then [] else czWord j k h.ne) else []

private theorem realizes_pair (j k : Fin n) (b : ZMod 2) :
    realizes (pairWord j k b)
      (fun x => star (if j < k then signBit (b * x j * x k) else 1)) := by
  by_cases h : j < k
  · rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b with rfl | rfl
    · simpa [pairWord, h, signBit] using (realizes_nil (n := n))
    · simpa [pairWord, h] using realizes_cz j k h.ne
  · simpa [pairWord, h] using (realizes_nil (n := n))

/-- A concrete gate list for the conjugate graph phase. Each loop runs in
increasing wire order. Only the strict upper triangle contributes pair gates. -/
def graphPhaseWord (M : BinMat n) (y : Bits n) : List (Gate n) :=
  ((List.finRange n).flatMap (fun j => diagWord j (M j j)) ++
    (List.finRange n).flatMap (fun j =>
      (List.finRange n).flatMap (fun k => pairWord j k (M j k)))) ++
    (List.finRange n).flatMap (fun j => signWord j (y j))

private theorem graph_phase_realizes (M : BinMat n) (y : Bits n) :
    realizes (graphPhaseWord M y) (fun x => star (graph M y x)) := by
  have h := realizes_append (realizes_append
    (realizes_prod _ _ (fun j => realizes_diag j (M j j)))
    (realizes_prod _ _ (fun j => realizes_prod _ _ (fun k => realizes_pair j k (M j k)))))
    (realizes_prod _ _ (fun j => realizes_sign j (y j)))
  simp only [graph, chirp, walsh, star_mul, star_prod]
  simpa only [graphPhaseWord, mul_comm, mul_left_comm, mul_assoc] using h

theorem graphPhaseWord_gates (M : BinMat n) (y : Bits n) :
    ∀ u ∈ graphPhaseWord M y, phaseGate u := (graph_phase_realizes M y).1

theorem run_graphPhaseWord (M : BinMat n) (y : Bits n) (ψ : Bits n → ℂ) (x : Bits n) :
    run (graphPhaseWord M y) ψ x = GaussianInt.toComplex (star (graph M y x)) * ψ x :=
  (graph_phase_realizes M y).2 ψ x

end GateLattice

open GateLattice

private theorem invertible_mod_four {c : G} (ho : residue c = 1) :
    ∃ b : G, (4 : G) ∣ b * c - 1 := by
  have hd : η ∣ c - 1 := by rw [← residue_eq_zero_iff, map_sub, ho, map_one, sub_self]
  obtain ⟨t, ht⟩ := hd
  refine ⟨1 - η * t + (η * t) ^ 2 - (η * t) ^ 3, t ^ 4, ?_⟩
  rw [sub_eq_iff_eq_add.mp ht]
  calc
    _ = -(η ^ 4) * t ^ 4 := by ring
    _ = _ := by rw [show -(η ^ 4) = 4 by decide]

/-- S2.9. The circuit acts diagonally on every input. Its Gaussian-unit
diagonal is synthesized using S and CNOT alone. The new vector is in the
lattice and has one common invertible residue modulo four. -/
theorem lemma_S2_9 (w : Bits n → G) (hw : w ∈ lattice n) (Q : ℕ) (hQ : Odd Q)
    (he : ∀ x, star (w x) * w x = (Q : G)) :
    ∃ (us : List (Gate n)) (d : Bits n → G),
      (∀ u ∈ us, phaseGate u) ∧
      (∀ (ψ : Bits n → ℂ) (x : Bits n), run us ψ x = GaussianInt.toComplex (d x) * ψ x) ∧
      (∀ x, IsUnit (d x)) ∧ d * w ∈ lattice n ∧
      (∀ x, (4 : G) ∣ d x * w x - w 0) ∧
      (∃ b : G, (4 : G) ∣ b * w 0 - 1) := by
  have ho : residue (w 0) = 1 := by
    have hr := congrArg residue (he 0)
    rw [map_mul, map_natCast, ZMod.natCast_eq_one_iff_odd.mpr hQ] at hr
    refine (show ∀ c : ZMod 2, c ≠ 0 → c = 1 by decide) _ ?_
    intro h
    rw [h, mul_zero] at hr
    exact zero_ne_one hr
  obtain ⟨M, _, y, hy⟩ := canonicalize w hw ho (fun x => (he x).trans (he 0).symm)
  refine ⟨graphPhaseWord M y, star (graph M y), graphPhaseWord_gates M y,
    run_graphPhaseWord M y, fun x => IsUnit.of_mul_eq_one _ (graph_point_unit M y x),
    lattice_mul (lattice_star (graph_mem M y)) hw, ?_, invertible_mod_four ho⟩
  intro x
  have h := dvd_mul_of_dvd_right (hy x) (star (graph M y x))
  rwa [mul_sub, ← mul_assoc, graph_point_unit, one_mul] at h

end StabilizerFlatness.Binary

#print axioms StabilizerFlatness.Binary.GateLattice.run_graphPhaseWord
#print axioms StabilizerFlatness.Binary.lemma_S2_9
