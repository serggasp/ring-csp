# Counting Connected and Acyclic Sets in Subexponential Time via Ring CSPs

Serge Gaspers (UNSW Sydney, Australia). Technical report.

## Abstract

We count the vertex sets of a graph with $n$ vertices that induce connected subgraphs, by size
and by total cost for polynomially bounded integer vertex costs, in time $2^{O(n(\log\log
n)^2/\sqrt{\log n})}$, independently of the number of edges. More generally, for a Ring CSP
whose Boolean variables sit on the vertices, we compute the partition function, the sum over all
assignments of the product of the constraint values, by the number of components of the subgraph
induced by the vertices whose variable is set to $1$. This counts node-weighted Steiner trees
and connected dominating sets, among others. For a directed graph with $n$ vertices, Stanley's
reciprocity theorem lets order polynomials evaluated at $-1$ detect acyclic and strongly
connected subgraphs: in the same time and for every number of arcs, we count the directed
feedback vertex sets and the vertex sets inducing strongly connected subgraphs, by size and
cost. Constraints on many variables in Tandon's construction let us add any polynomial number of
constraints with values $0$ and $1$ on at most $d$ vertices each, for a fixed $d\ge3$, in a time
that is still $2^{o(n)}$. Counting edges as well, we compute the Tutte polynomial of graphs with
parallel edges and count feedback arc sets and multicuts in time subexponential in the number of
vertices plus edges. All algorithms are deterministic, use polynomial space and build on our
adaptation to Ring CSPs of a theorem of Tandon, for integer variables and constraints that
compare them.

## Contents

- `paper/`: the LaTeX source of the technical report (`main.tex`, `references.bib`) and its PDF
  (`main.pdf`). Build with `latexmk -pdf main.tex` in `paper/`.
- `lean/`: a Lean 4 development of the paper. It states the formal statements of the paper and
  of its Appendix A in Lean and proves every mathematical statement, every statement of reduction
  correctness and every operation count, except the imported sparsification lemma. Running times
  are not formalised. `lean/README.md` explains how to build it, what is proved and what is
  assumed.
- `checks/`: Python scripts that test statements of the paper by brute force on small instances
  (`checks/own-encoding/` for Appendix A; the files `*_common.py` there are shared helpers, not checks). Each script names the statements it tests by their
  LaTeX labels. Run one with `python3 -I checks/<name>.py` from this folder; it prints whether
  the checks pass. They need only the Python standard library, except
  `successive_orderings.py`, which needs numpy.
