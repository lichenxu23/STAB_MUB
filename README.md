# Flat states are exactly stabilizer states, except in dimensions divisible by three

LaTeX sources of the Letter and its Supplemental Material.

| File | Content |
|---|---|
| `main_text.tex` | Letter: abstract, main text, and End Matter (proof outline, Fig. 1 in TikZ) |
| `SM.tex` | Supplemental Material (stand-alone, `revtex4-2`) |
| `ref.bib` | Bibliography used by both documents |

## Building

- `SM.tex` is a stand-alone document for pdfLaTeX and BibTeX (`revtex4-2`, `apsrev4-2`).
- `main_text.tex` starts with `\input{APShead}`, a local header with the document class and
  packages, which is not part of this repository. Any `revtex4-2` PRL preamble that loads
  `amsmath`, `amssymb` and a `theorem` environment works in its place; the file itself adds
  `tikz` with the libraries `arrows.meta`, `positioning`, `fit` and `calc` for Fig. 1.
