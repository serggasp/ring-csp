# Lean 4 development of the technical report

This directory states the formal statements of the technical report in `../paper/main.tex` in
Lean 4, those of its Appendix A included, and proves all of them except the ones listed under
*What is not proved*. Statements are named after the LaTeX labels of the paper. The proofs use no
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

The project depends on the Lean development of the #ETH refutation paper in
`../../refutation/anc` (package `RingCSP`), which proves the engine of the paper (`thm:engine`,
`RingCSPSpec.ThmRcspSqrt`) and pins the versions of Lean, Mathlib, Cslib, Physlib and Algolean.

## Layout

- `PaperII/Defs.lean`: shared definitions (graphs, Ring CSP instances, the cost models).
- `PaperII/Spec/*.lean`: the statements, as `def … : Prop`, without proofs. The header of each
  file lists its statements with their paper labels, explains how each is formalised and records
  the deviations from the paper. `*Sanity.lean` files test the definitions on small examples.
- `PaperII/Proofs/*.lean`: the proofs.
- `DESIGN.md`: the design of the formalisation (models, tiers, the list of statements).
- `PROOF-STATUS.md`: for every statement, its tier, its proof and the axioms it uses.
- `Axioms.lean`: prints the axioms of every proved statement.

## Build

Requirements: Lean `v4.36.0` (pinned in `lean-toolchain`); the other dependencies are pinned in
`lake-manifest.json` and in `../../refutation/anc`.

```sh
lake exe cache get
lake build PaperII
lake env lean Axioms.lean
```

## Tiers

Each statement has a tier:

- **M** (mathematics): identities and combinatorial statements.
- **R** (reduction correctness): an instance built by a proof of the paper has the claimed
  partition function, variables, domains, scopes and parameters.
- **O** (operations): a straight-line program over every commutative ring with the claimed number
  of ring operations and constraint evaluations, as in the Lean development of the first paper.
- **T** (time): a running time, stated against an abstract time model `TimeModel`.

## What is not proved

- **Running times (tier T).** No machine model is fixed for the time statements, so none of them is
  proved. Our adaptation of Tandon's theorem (`thm:tandon`) enters as a named hypothesis
  (`TandonHyp`), while the correctness of the reductions of Appendix A that prove it is formalised
  and proved (tier R).
- **The sparsification lemma** (`lem:sparsification`, `LemSparsificationM`), which the paper
  imports.

`PROOF-STATUS.md` lists every statement with its status.
