# Ring CSP

Paper and Lean development for Ring CSPs in subexponential time.

**Paper:** *A Refutation of #ETH via Ring CSPs, and Its Algorithmic Consequences*, by
Serge Gaspers (UNSW Sydney, Australia).

## Contents

- `paper/`: the LaTeX source of the paper (`main.tex`, `references.bib`) and its PDF
  (`main.pdf`). Build with `latexmk -pdf main.tex` in `paper/`.
- `anc/`: the ancillary Lean 4 development, which formalises the results listed in the
  appendix of the paper on the Lean development. `anc/README.md` explains how to build it and
  maps the statements of the paper to Lean theorems.

The paper and the Lean development are added in release v1.0.

## Citation

All versions of this repository are archived on Zenodo under the DOI
[10.5281/zenodo.25393241](https://doi.org/10.5281/zenodo.25393241). Citation metadata are in
[`CITATION.cff`](CITATION.cff).

## Licence

Lean code and other ancillary files: Apache License 2.0 (`LICENSE`).
Contents of the paper (`paper/`): copyright Serge Gaspers, all rights reserved (`paper/LICENSE`).
