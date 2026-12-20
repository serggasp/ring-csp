# Ring CSP

Paper and Lean development for Ring CSPs in subexponential time.

**Paper:** *A Refutation of #ETH via Ring CSPs, and Its Algorithmic Consequences*, by
Serge Gaspers (UNSW Sydney, Australia).

## Abstract

A Ring CSP gives every constraint a function into a commutative ring, and its partition
function sums, over all assignments, the product of these functions. We give a short proof
that, for every $\varepsilon>0$, the partition function of an instance whose constraint widths
are at most $B$ and sum to $L$ can be computed with $C_\varepsilon^B\,2^{\varepsilon L}$
operations. With the counting sparsification lemma, this refutes the Exponential Time
Hypothesis and its counting version. Our fastest algorithm uses
$2^{O(L/\sqrt{\log(2+L/B)})}$ operations, polynomial space and no division, and so recovers
the running times of the recent subexponential-time algorithms for counting satisfying
assignments in this more general setting. The same decomposition gives an
$N^{\sqrt2+o(1)}$ upper bound for the sum-of-squares composition problem over every
commutative ring. Applications include the chromatic number in time subexponential in the
number of edges, TSP on digraphs of any density, Maximum-Weight $d$-Set Packing, and the
amplitudes of quantum circuits.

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
