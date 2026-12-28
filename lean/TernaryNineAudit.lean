import StabilizerFlatness.TernaryNineSupport
import Lean.Util.CollectAxioms

set_option pp.funBinderTypes true
set_option pp.piBinderTypes true

#print StabilizerFlatness.TernaryGraphNine.intersection
#print StabilizerFlatness.TernaryGraphNine.line
#print StabilizerFlatness.TernaryGraphNine.Independent
#print StabilizerFlatness.TernaryGraphNine.SetSmall
#print StabilizerFlatness.TernaryGraphNine.SetParallel
#print StabilizerFlatness.TernaryGraphNine.SetAdmissible
#print StabilizerFlatness.TernaryGraphNine.scale
#check @StabilizerFlatness.TernaryGraphNine.nine_support_affine
#print axioms StabilizerFlatness.TernaryGraphNine.nine_support_affine
#print axioms StabilizerFlatness.TernaryGraphNine.normalized_slice

open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[``StabilizerFlatness.TernaryGraphNine.nine_support_affine,
    ``StabilizerFlatness.TernaryGraphNine.normalized_slice,
    ``StabilizerFlatness.TernaryGraphNine.missing_shift,
    ``StabilizerFlatness.TernaryGraphNine.exists_vertical_chart,
    ``StabilizerFlatness.TernaryGraphNine.setAdmissible_map,
    ``StabilizerFlatness.TernaryGraphNine.graph_of_missing_vertical]
  let (_, s) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for dep in s.axioms do
    unless allowed.contains dep do
      throwError "Unexpected axiom dependency {dep}"
  logInfo m!"All six roots checked; axioms {s.axioms}"
