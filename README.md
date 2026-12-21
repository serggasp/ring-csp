# Ring CSP

Paper and Lean development for Ring CSPs in subexponential time.

**Paper:** *A Refutation of #ETH via Ring CSPs, and Its Algorithmic Consequences*, by
Serge Gaspers (UNSW Sydney, Australia).

## Abstract

We generalize recent subexponential-time algorithms for #$k$-SAT to Ring CSPs. We start with a
short proof that refutes #ETH, then recover the running times of the original algorithms, and
analyse the consequences for simplicity and generality.

A Ring CSP gives every constraint a function into a commutative ring, and its partition function
sums their product over all assignments. Our fastest algorithm computes the partition function
of an instance whose constraint widths (logarithms of their numbers of assignments) are at most
$B$ and sum to $L$ using $2^{O(L/\sqrt{\log(2+L/B)})}$ operations in polynomial space, with a
division-free decomposition of the crossing test. This decomposition also writes the product of
two sums of $N$ squares as a sum of $N^{\sqrt2+o(1)}$ products of two bilinear forms with
integer coefficients, an identity that holds over every commutative ring.

A toolkit of reductions to Ring CSPs, often simpler than to CNF formulas, computes the chromatic
number in time subexponential in the number of edges. For integer weights, we give deterministic
algorithms whose running times are polynomial in the largest weight: for Weighted $k$-Set Cover,
in the running time previously known without weights; for TSP on digraphs of any density, in
time subexponential in the number of vertices; and for Maximum-Weight $d$-Set Packing, in time
subexponential in the solution size and in polynomial space, partially answering an open
question of Kundu, Panolan, Saurabh and Zehavi. Finally, we compute the amplitudes of quantum
circuits with $m$ gates, each acting on a bounded number of qubits, exactly for gate entries in
a fixed number field, and within any additive error $\varepsilon$ for gates of operator norm at
most 1 with efficiently approximable entries, in time $2^{O(m/\sqrt{\log m})}$ times a
polynomial in the input size and $\log(1/\varepsilon)$.

## Contents

- `paper/`: the LaTeX source of the paper (`main.tex`, `references.bib`) and its PDF
  (`main.pdf`). Build with `latexmk -pdf main.tex` in `paper/`.
- `anc/`: the ancillary Lean 4 development, which proves every formal statement of the paper.
  `anc/README.md` explains how to build it and maps the statements of the paper to Lean
  theorems.

## Citation

All versions of this repository are archived on Zenodo under the DOI
[10.5281/zenodo.25393241](https://doi.org/10.5281/zenodo.25393241); release v1.0 has the DOI
[10.5281/zenodo.25488230](https://doi.org/10.5281/zenodo.25488230). Citation metadata are in
[`CITATION.cff`](CITATION.cff).

## Licence

Lean code and other ancillary files: Apache License 2.0 (`LICENSE`).
Contents of the paper (`paper/`): copyright Serge Gaspers, all rights reserved (`paper/LICENSE`).
