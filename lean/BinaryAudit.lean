import StabilizerFlatness.PropositionS212
import Lean.Util.CollectAxioms

open StabilizerFlatness.Binary
open Lean

#check @proposition_S2_12
#print axioms proposition_S2_12
#print axioms proposition_S2_12_of_spread

-- Traverse the checked kernel constants of each proof individually.
-- This tests use of S2.7 in *both* places, independently of import order.
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let checks : Array (Name × Array Name) := #[
    (``lemma_S2_8, #[``DecodedSpread.generation, ``mem_lattice_iff_pairing]),
    (``lemma_S2_11, #[``DecodedSpread.generation, ``pairing_criterion, ``graph_descent,
      ``translation_reality, ``translation_half, ``lattice_descent]),
    (``proposition_S2_12, #[``binary_spread, ``binary_flat_of_stabilizer,
      ``exists_vertical_frame, ``decoded_born, ``lemma_S2_8, ``canonicalize,
      ``shear_matrix, ``lemma_S2_11, ``support_eq, ``collision_sum,
      ``canonical_constant, ``graph_state])]
  for (root, expected) in checks do
    let (_, s) := ((CollectAxioms.collect root).run env).run {}
    for dep in s.axioms do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {root}"
    for dep in expected do
      unless s.visited.contains dep do
        throwError "Missing proof dependency {dep} in {root}"
      logInfo m!"{root} uses {dep}"
    if s.visited.contains ``StabilizerFlatness.proposition_S2_13 then
      throwError "Unexpected odd-prime dependency in {root}"
  logInfo "Binary dependency checks passed. Neither branch uses Proposition S2.13."
