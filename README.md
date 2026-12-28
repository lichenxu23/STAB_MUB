# Flat states are exactly stabilizer states, except in dimensions divisible by three

**Chenxu Li and Hao Dai** · Version 1 (2026)

## Main result

For pure states in dimensions not divisible by three, flatness of the outcome distributions in a fixed small family of stabilizer bases characterizes stabilizer states. For a prime-power dimension, any complete stabilizer MUB suffices. In dimensions divisible by three, flat magic states exist; requiring each support size to divide the dimension restores the characterization for the specified measurement families (using the standard finite-field MUB on the ternary block). The paper also gives an operational application to accessible information.

## Paper

- [Letter and Supplemental Material (combined PDF)](MagicFromNonflatness4_full.pdf)
- [Letter source](main_text.tex), [Supplemental Material source](SM.tex), [bibliography](ref.bib), [APS preamble](APShead.tex)

## Formal verification (Lean 4)

The following are principal entry points for the accompanying machine-checked mathematics:

| Result | Lean entry point |
|---|---|
| Tested-basis equivalences in Theorems 1 and 2 | [MixedRigidity.lean](lean/StabilizerFlatness/MixedRigidity.lean) |
| Necessity of the support-size condition in dimensions divisible by three | [MixedStrange.lean](lean/StabilizerFlatness/MixedStrange.lean) |
| Complete classification of the 21 flat single-qutrit rays | [QutritCount.lean](lean/StabilizerFlatness/QutritCount.lean) |
| Nine-point geometric rigidity lemma for three qutrits | [TernaryNineSupport.lean](lean/StabilizerFlatness/TernaryNineSupport.lean) |

See the [technical verification README](lean/README.md), [TeX-to-Lean correspondence](lean/S3-TeX-Lean.md), [nine-point correspondence](lean/S3-TernaryNine-TeX-Lean.md), [build log](lean/logs/v0.9-build.log), and [axiom audit](lean/logs/v0.9-axioms.log).

The pinned Lean project was built from a clean environment. The audit covers 2,127 declarations in 152 project modules and reports only `propext`, `Classical.choice`, and `Quot.sound`. Chenxu Li checked the mathematical definitions and principal theorem statements against the manuscript. The formalization does not cover the separate all-Clifford formulation in the main theorems, the full arbitrary ternary-spread extension, or the accessible-information result (Theorem 3).

## Reproduction

The manuscript can be built using a complete TeX Live installation with RevTeX 4.2 and BibTeX (`latexmk -pdf main_text.tex SM.tex`). See the [Lean instructions](lean/README.md) for the locked releases of Lean 4.26.0 and Mathlib, dependencies and clean build:

```bash
cd lean
python3 scripts/fetch-pinned.py
bash scripts/cache.sh
lake build
lake env lean Audit.lean
lake env lean BinaryAudit.lean
lake env lean TernaryAudit.lean
lake env lean QutritAudit.lean
lake env lean TernaryNineAudit.lean
```

## Citation and license

Chenxu Li and Hao Dai, *Flat states are exactly stabilizer states, except in dimensions divisible by three* (2026), version 1, Zenodo. DOI: [10.5281/zenodo.25717553](https://doi.org/10.5281/zenodo.25717553).

The exact v1 source and verification snapshot is available at [the frozen commit](https://github.com/lichenxu23/STAB_MUB/tree/88dcbd08ef01aff6e1b3de1cf8d9859661300776).

License: [MITNC-1.0](LICENSE).
