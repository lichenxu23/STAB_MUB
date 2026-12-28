# Three-qutrit size-nine support: SM ↔ Lean (2026-12-28 addendum)

Source: STAB_MUB commit 1bf38851932fd657ad595bb6026dcb3b4aa916ad,
SM.tex lines 2980–3067 (the three-qutrit argument, especially Steps 3 and 5).
The prior formalization v0.8 is unchanged mathematically. It does not cover
the entire arbitrary-ternary-spread proposition.

## Exact theorem

Let V = F₃² × F₃, U = F₃², S ⊆ V, |S| = 9, and
T_h = {x ∈ S : x+h ∈ S}. Assume the two geometric consequences
of the manuscript's Fourier bound:

1. For every h ≠ 0, |T_h| is not 1 or 2, and if |T_h|=3, T_h is an affine line.
2. There are no two independent shifts h,k for which T_h and T_k
   are both size-three affine lines of the same nonzero direction.

Then S is an affine plane: there are x,u,v ∈ V with u,v independent
and S = {x + a u + b v : a,b ∈ F₃}.

This is exactly StabilizerFlatness.TernaryGraphNine.nine_support_affine.
All hypotheses are visible in SetSmall, SetParallel, and SetAdmissible;
the output is expressed as an actual Finset image, not a predicate that
assumes rigidity. In F₃, independence means u,v nonzero and
u ≠ ±v. The proof is unconditional given the two stated geometric
conditions, with no supplementary axioms.

## Proof correspondence

| Manuscript ingredient | Lean declaration |
| --- | --- |
| Count ordered pairs and find a missing shift (72 < 26×3) | intersection_sum, missing_shift |
| Choose invertible linear coordinates sending missing shift to vertical | exists_vertical_chart |
| Transport intersection structure under this coordinate choice | intersection_map, setAdmissible_map |
| Nine horizontal fibers are singly occupied | projection_injOn, graph_of_missing_vertical |
| Subtract affine part without changing admissibility (invertible shear) | shear, shift_shear, line_shear, admissible_subAffine |
| Only six free graph values after normalizing f(0,0), f(1,0), f(0,1) | normalized_graph, graph_nine_rigidity |
| Check all 729 normalized graphs | normalized_slice (certificate_sound and exact local witnesses) |
| Return affine graph to original coordinates | nine_support_chart, nine_support_affine |

The finite certificate is a different closing proof from the manuscript's
line-by-line argument: it is a complete kernel-checked finite verification
after the structural normalizations. The generator emits 729 witnesses:
1 affine, 504 intersections of size 1 or 2, 216 noncollinear three-point
intersections, and 8 pairs of independent shifts and parallel line
intersections. Each is verified using Lean's ordinary kernel-checked
decision procedure, never native_decide. The Python generator is not a
trusted proof oracle. It is supplied for reproducibility; malicious or
incorrect certificates would fail type checking.

The **quantum-to-geometric bridge** is not claimed formalized here:
the manuscript still supplies graph coordinates for an arbitrary
stabilizer spread, bound |P|≤12 from collision probabilities, Fourier
support Step 2→3, and the 15>12 argument ruling out parallel witnesses.
The size-three support case and the general affine-support suffices
step are outside this targeted addition. Consequently this is a verified
geometric lemma, not yet a Lean proof of the entire new arbitrary-spread
proposition or Theorem 3.

## Reproduction

In the existing pinned Lean 4.26.0/mathlib project (see README):

    python3 scripts/generate-ternary-graph-nine.py /tmp/new-certificate.lean
    cmp /tmp/new-certificate.lean StabilizerFlatness/TernaryGraphNineCertificate.lean
    lake build StabilizerFlatness.TernaryNineSupport
    lake env lean TernaryNineAudit.lean

The audit prints the input/output definitions, the exact theorem type,
and transitive axiom dependencies for six roots. Only propext,
Classical.choice, Quot.sound are permitted. The full root library now
imports the new module; Audit.lean requires the new theorem to occur
among the checked project declarations. The earlier v0.8 logs retain
their historical scope.
