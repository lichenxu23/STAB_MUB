#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# The manifest pins the complete dependency graph. Fetch the direct Mathlib
# imports and their transitive dependencies only.
lake exe cache get \
  Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Algebra.BigOperators.Ring.Finset \
  Mathlib.Algebra.Field.Basic \
  Mathlib.Algebra.Field.ZMod \
  Mathlib.Algebra.Group.AddChar \
  Mathlib.Algebra.Module.ZMod \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.Star.BigOperators \
  Mathlib.Data.Complex.Basic \
  Mathlib.Data.Nat.Basic \
  Mathlib.Data.Nat.ModEq \
  Mathlib.Data.Real.Basic \
  Mathlib.Data.ZMod.Basic \
  Mathlib.FieldTheory.Finite.Basic \
  Mathlib.FieldTheory.Finite.Trace \
  Mathlib.FieldTheory.Finiteness \
  Mathlib.GroupTheory.Coset.Card \
  Mathlib.GroupTheory.QuotientGroup.Defs \
  Mathlib.LinearAlgebra.LinearIndependent.Defs \
  Mathlib.LinearAlgebra.Matrix.SemiringInverse \
  Mathlib.NumberTheory.Zsqrtd.GaussianInt \
  Mathlib.RingTheory.Polynomial.Cyclotomic.Roots \
  Mathlib.Tactic.Ring
