# Ancillary files: Lean 4 formalisation

This directory proves every formal statement of the paper in `../paper/main.tex` in Lean 4: the
theorems, lemmas, propositions, corollaries and remarks, and the rows of `tab:toolkit`,
`tab:weighted` and `tab:further`. It builds on Mathlib, the Cslib library of computational models
and the query-complexity library Algolean, and uses no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Statements of the paper are named by their LaTeX labels.

The statements are in the specification files `RingCSP/Spec*.lean` (statements only, no
proofs); the header of each file describes its model and lists its deviations from the paper. The
proofs are in the other files under `RingCSP/`. The directory `External/FormalMathEth/` is a port
of the Lean development of the Anthropic ETH preprint
([anthropics/formal-math](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth),
Apache 2.0) to the versions of Lean and Mathlib used here; its `LICENSE`, `NOTICE` and
`PORTING.md` are in that directory, and modified files are marked.

## Build

Requirements: Lean `v4.36.0` (pinned in `lean-toolchain`); Mathlib, Cslib and Algolean are pinned
in `lake-manifest.json`.

```sh
lake exe cache get
lake build
for f in checks/Axioms*.lean; do lake env lean "$f"; done
```

The files `checks/Axioms*.lean` print the axioms of every theorem listed below. On Linux,
`checks/Axioms.lean` needs `sysctl -w vm.max_map_count=262144` (with the default limit of 65530
memory maps Lean fails to read some `.olean` files).

## Models of the statements

- Statements over an arbitrary commutative ring (`thm:rcsp`, `prop:rcsp-rate`, `thm:rcsp-sqrt`
  and the corollaries that count operations) are stated for straight-line programs: for each
  shape of the instance (the variables, their domain sizes and the scopes), a sequence of the
  operations 0, 1, -a, a+b, ab and evaluations of constraint functions whose last result is the
  partition function over every commutative ring and for all constraint functions. They bound the
  number of ring operations and evaluations, but not the bookkeeping, and the program may depend
  on the shape.
- `thm:rcsp`, `thm:rcsp-sqrt` and `cor:small-width` are also proved for Algolean programs whose
  queries are the ring operations and evaluations, each at unit cost, written by one explicit
  machine in time polynomial in the size of the shape.
- Statements with a running time are stated for single-tape Turing machines of Cslib, with time
  bounds that include a factor polynomial in the length of the input. `cor:main` and the single
  algorithm at the start of `sec:weighted-rate` decode the input, rename the variables, apply the
  counting sparsification of the Lean development of the Anthropic ETH preprint, and run the
  algorithm of `lem:general` on each formula as a step machine; a time-bounded simulation of the
  resulting multi-stack machine by a single tape, with quadratic overhead, gives the statement.
- Space is Cslib's `SingleTapeTM.Cfg.spaceUsed`, every tape cell counted, for the machine and the
  run that meet the time bound, or, for register programs, the number of registers. The bounds in
  `log W` of `prop:space`(`it:space-costs`) are stated for register programs over the Galois rings
  of `lem:space-w`.
- A randomised algorithm is a deterministic machine that reads its random choices after the
  instance.

## Deviations

These are the places where the Lean proof differs from the paper's.

- The Lean proof of `thm:rcsp-sqrt` uses a weaker form of `lem:pieces`, whose rank bound is
  2√2 λ + D_P φ(λ) with φ(λ) = √λ log(λ+2) in place of 2√2 λ + c₀ log(2λ); this does not change the
  bound of `thm:rcsp-sqrt`. `lem:pieces` itself, `lem:amplify-pieces` and `lem:sqrt-params` are
  proved separately with the paper's constants.
- `cor:main` uses the counting sparsification of the Lean development of the Anthropic ETH
  preprint, and `lem:lemmaA` is proved with the bound on the occurrences that
  `sec:sparsify-clauses` derives from `prop:hypergraph-sparsify`.
- `cor:chromatic` uses brute force on the `q`-core in place of the algorithm of Björklund, Husfeldt
  and Koivisto, within the same bound.
- The last row of `tab:further` uses a hash family built from polynomial and multiplicative
  hashing, and `prop:tsp-randomised` draws one value for each arc once for all containers.
- `lem:part-lower` is proved with the constant 3·10^5 in place of 5, `lem:lopsided` with
  (c/a)^{O(a)} in place of (c/a)^a in its running time on a Turing machine,
  `thm:circuits`(`it:circ-approx`) for gates whose rounded entries are part of the input, and
  `cor:arith-circuits` with the constants 0 and 1 and negation as gates in place of the operand -1.

The headers of the specification files list the smaller deviations (encodings, the form of
constants, strengthenings).

## Statements and Lean theorems

### Main results over commutative rings

| Paper label | Lean statement | Lean proof |
|---|---|---|
| `thm:rcsp` | `RingCSPSpec.ThmRcsp` | `RingCSP.Rcsp.thm_rcsp` |
| `prop:rcsp-rate` | `RingCSPSpec.ThmRcspRate` | `RingCSP.Rcsp.thm_rcsp_rate` |
| `thm:rcsp-sqrt` | `RingCSPSpec.ThmRcspSqrt` | `RingCSP.Rcsp.thm_rcsp_sqrt` |

### Main results for Turing machines

| Paper label | Lean statement | Lean proof |
|---|---|---|
| `cor:main` | `RingCSPSpec.CorMainCount` | `RingCSP.Main.corMainCount` |
| `sec:weighted-rate` (single algorithm) | `RingCSPSpec.CorRatesUniform` | `RingCSP.Main.corRatesUniform` |
| ETH is false | `RingCSPSpec.EthFalse` | `RingCSP.Main.ethFalse` |

### Corollaries and uniform programs

| Paper label | Lean statement | Lean proof |
|---|---|---|
| `cor:small-width`(`it:sw-bounded`) | `RingCSPSpecGroup2.CorBounded` | `RingCSP.Group2.cor_bounded` |
| `cor:small-width`(`it:sw-tensor`) | `RingCSPSpecGroup2.CorTensor` | `RingCSP.Group2.cor_tensor` |
| `cor:small-width`(`it:sw-structured`) | `RingCSPSpecGroup2.CorStructured` | `RingCSP.Group2.cor_structured` |
| `cor:genfun`(`it:genfun-poly`) | `RingCSPSpecGroup2.CorGenfun` | `RingCSP.Group2.cor_genfun` |
| `thm:rcsp`, `prop:rcsp-rate`, `thm:rcsp-sqrt` (Algolean query programs) | `RingCSPSpecProg.ThmRcspP`, `ThmRcspRateP`, `ThmRcspSqrtP` | `RingCSP.Prog.thm_rcsp_p`, `thm_rcsp_rate_p`, `thm_rcsp_sqrt_p` |
| `cor:small-width`(`it:sw-bounded`, `it:sw-tensor`, `it:sw-structured`) (query programs) | `RingCSPSpecProg.CorBoundedP`, `CorTensorP`, `CorStructuredP` | `RingCSP.Prog.cor_bounded_p`, `cor_tensor_p`, `cor_structured_p` |
| `cor:genfun`(`it:genfun-poly`) (bit costs) | `RingCSPSpecProg.CorGenfunBit` | `RingCSP.Prog.Bit.cor_genfun_bit` |
| bound for CSPs of `sec:sat` | `RingCSPSpecGroup3.CorBoolean` | `RingCSP.Group3.cor_boolean` |
| `cor:weighted` | `RingCSPSpecGroup3.CorWeighted`, `CorWeightedModelCount` | `RingCSP.Group3W.cor_weighted`, `cor_weighted_model_count` |
| `cor:wide` | `RingCSPSpecGroup3.CorWide` | `RingCSP.Group3W.cor_wide` |
| `cor:rates` | `RingCSPSpecRatesA.CorRatesA` | `RingCSP.RA.cor_rates_a` |
| `thm:rcsp`, `prop:rcsp-rate`, `thm:rcsp-sqrt` (uniform: one explicit machine writes the program) | `RingCSPSpecUniform.ThmRcspU`, `ThmRcspRateU`, `ThmRcspSqrtU` | `RingCSP.Unif.thmRcspU`, `thmRcspRateU`, `thmRcspSqrtU` |
| `cor:small-width`(`it:sw-bounded`, `it:sw-tensor`, `it:sw-structured`) (uniform) | `RingCSPSpecUniform.CorBoundedU`, `CorTensorU`, `CorStructuredU` | `RingCSP.Unif.corBoundedU`, `corTensorU`, `corStructuredU` |
| `cor:value` | `RingCSPSpecValue.CorValue` | `RingCSP.Value.cor_value` |

### Further statements

The entries marked "(time)" cover the running time; their space bounds are in the next table.

| Paper label | Specification file | Lean proof |
|---|---|---|
| `prop:space` | `RingCSPSpecSpace` | `RingCSP.Space.spaceRcspSqrt`, `spaceRcsp`, `spaceRcspRate` |
| `rem:necessary` | `RingCSPSpecA3` | `RingCSP.A3.rem_necessary_upper`, `rem_necessary_lower` (and `_c`, `_w`, `_prog`) |
| `rem:cost` | `RingCSPSpecA3` | `RingCSP.A3.rem_cost_time`, `rem_cost_call` |
| `lem:recovery` | `RingCSPSpecA3` | `RingCSP.A3.lem_recovery` (and `lem_recovery_run`) |
| `lem:grouping-balanced` | `RingCSPSpecA3` | `RingCSP.A3.lem_grouping_balanced` |
| `thm:sum-squares` | `RingCSPSpecA3` | `RingCSP.A3.rem_pieces_count`, `thm_sum_squares_pack`, `thm_sum_squares_polylog` |
| `lem:part-lower` | `RingCSPSpecA3` | `RingCSP.A3.thm_part_lower` |
| `cor:large-constraints` (operations) | `RingCSPSpecA3` | `RingCSP.A3.cor_large_constraints` |
| `cor:chromatic` (time) | `RingCSPSpecChrom` | `RingCSP.Chrom.cor_chromatic` |
| `thm:tsp` (time) | `RingCSPSpecCont` | `RingCSP.Cont.TM.thm_tsp` |
| `thm:subset-cycles` (time) | `RingCSPSpecCont` | `RingCSP.Cont.Y.thm_subset_cycles` |
| `thm:setcover` (time) | `RingCSPSpecCont` | `RingCSP.Cont.SC.thm_setcover` |
| `thm:packing` (time, a second proof, with the sparsification of [Kundu, Panolan, Saurabh and Zehavi](https://arxiv.org/abs/2612.10660) as a cited input) | `RingCSPSpecCont` | `RingCSP.Cont.Pack.thm_packing` |
| `cor:costs` | `RingCSPSpecCosts` | `RingCSP.Costs.cor_costs` |
| `cor:linear-constraints`(a) | `RingCSPSpecCosts` | `RingCSP.Costs.cor_linear_sparsify` |
| `cor:linear-constraints`(c) | `RingCSPSpecCosts` | `RingCSP.Costs.Lin.cor_linear_sparse_bit` |
| `thm:weighted-rate` (operations) | `RingCSPSpecWRate` | `RingCSP.WR.thm_weighted_rate` |
| `cor:linear-constraints`(b) | `RingCSPSpecWRate` | `RingCSP.WR.Lin.cor_linear_rate` |
| `cor:parity-isolation` | `RingCSPSpecParity` | `RingCSP.Par.cor_parity_isolation'` |
| the connected problems of `tab:further` | `RingCSPSpecParity` | `RingCSP.Par.cor_connected'` |

### Polynomial space

`RingCSPSpecSpace2` states `prop:space` for the results below, for the same machine (or register
program) and the same run that meets the time bound. `RingCSPSpecSpace3` states the space of
`thm:tsp` and `thm:subset-cycles` independently of `W` (`RingCSP.WFree.thm_tsp_spaceW`,
`thm_subset_cycles_spaceW`).

| Paper label | Lean proof |
|---|---|
| `thm:weighted-rate`, `cor:linear-constraints`(b), `cor:parity-isolation`, the connected problems of `tab:further`, in registers | `RingCSP.Space2.thmWeightedRateSpace`, `corLinearRateSpace`, `corParityIsolationSpace`, `corConnectedSpace`; `impliesOps` |
| `cor:main`, `cor:rates`(b), ETH, the bound for CSPs of `sec:sat`, `cor:weighted`, `cor:wide` | `RingCSP.Space2.corMainCountSpace`, `corRatesUniformSpace`, `ethFalseSpace`, `corBooleanSpace`, `corWeightedSpace`, `corWeightedModelCountSpace`, `corWideSpace`; `impliesTierA` |
| `thm:setcover`, `thm:tsp`, `thm:subset-cycles` | `RingCSP.ContSp.thm_setcover_space`, `thm_tsp_space`, `thm_subset_cycles_space` |
| `cor:chromatic`, `cor:value`, `cor:rates`(a) | `RingCSP.ContSp.cor_chromatic_space`, `cor_value_space`, `cor_rates_a_space`; `impliesTierB` |

### Sparsification, cited results, applications and the remaining statements

Lean also proves the cited results that the paper's proofs use: the counting sparsification of the
[OpenAI ETH preprint](https://github.com/openai/math/tree/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026)
(without its space bound, which no claim of polynomial space uses), the sparsification of
[Ajaykrishnan, Lokshtanov, Saurabh and Xue](https://arxiv.org/abs/2612.06420) (ALSX), with which
it proves the least cost of `thm:tsp` a second time, and Theorem A of
[Campos and Samotij](https://arxiv.org/abs/2408.06617).

| Paper label | Specification file | Lean proof |
|---|---|---|
| ALSX sparsification (not a statement of the paper; [Ajaykrishnan, Lokshtanov, Saurabh and Xue](https://arxiv.org/abs/2612.06420)) | `RingCSPSpecHamSparse` | `RingCSP.HSM.alsxSparsify` |
| the counting sparsification of the [OpenAI ETH preprint](https://github.com/openai/math/tree/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026) | `RingCSPSpecOaiSparsify` | `RingCSP.OS.oaiSparsifyAll` |
| `thm:sum-squares`(`it:sos-poly`), exponent `2+2√2`, and every `N ≥ 1` | `RingCSPSpecSumSquares2` | `RingCSP.SumSq2.thm_sum_squares_polylog2`, `thm_sum_squares_polylog2_explicit`, `thm_sum_squares_all_n` |
| `thm:sum-squares`(`it:sos-poly`), exponent `1+2√2`, and every `N ≥ 1` | `RingCSPSpecSumSquares3` | `RingCSP.SumSq3.thm_sum_squares_polylog3`, `thm_sum_squares_polylog3_explicit`, `thm_sum_squares_all_n3` |
| `cor:arith-circuits` | `RingCSPSpecArithCircuits` | `RingCSP.Arith.cor_arith_circuits`, `cor_arith_circuits_size` |
| `thm:circuits` | `RingCSPSpecCircuits` | `RingCSP.Circ.thm_circuits` (`circExact`, `circApprox`) |
| `prop:space` for `cor:small-width`, `cor:large-constraints`, `cor:genfun`, `it:linear-sparse`, `cor:costs`, `thm:circuits` | `RingCSPSpecSpace4` | `RingCSP.Space4.*` |
| `lem:space-w` over Galois rings; `prop:space`(`it:space-costs`) for `cor:linear-constraints`, `cor:parity-isolation`, the connected row of `tab:further`, `cor:genfun`(`it:genfun-costs`); `thm:setcover` in space polynomial in `log W` | `RingCSPSpecSpaceLogW` | `RingCSP.SpaceLogW.*` |
| `prop:space`(`it:space-costs`) for `cor:value`, the least and largest cost of `cor:genfun`(`it:genfun-costs`), rows (G) and (K) of `tab:weighted` | `RingCSPSpecSpaceLogW2` | `RingCSP.SpaceLogW2.*` |
| `prop:space`(`it:space-costs`) for the rows (S) of `tab:weighted` and the rows of `tab:further` (Vertex Cover by `h`, Independent/Dominating Set with degree `Δ`, circuit CSPs, list edge colourings) | `RingCSPSpecSpaceLogW3` | `RingCSP.SpaceLogW3.*` |
| `prop:space`(`it:space-costs`) for the rows Max-SAT (G) and Partial Max-`k`-SAT (K) of `tab:weighted` | `RingCSPSpecSpaceLogW4` | `RingCSP.SpaceLogW4.tabGMaxSatLogW`, `tabKPartialMaxSatLogW` |
| last row of `tab:further` (least cost of a proper list edge colouring, by the reduction of [Zamir](https://hexagonmath.org/2612.00667v1) to 3-Set Cover and `thm:setcover`; one machine, time and space) | `RingCSPSpecZamir` | `RingCSP.Zamir.zamirRowSpaceLogW` |
| `lem:partition`, Theorem A of [Campos and Samotij](https://arxiv.org/abs/2408.06617), `prop:hypergraph-sparsify`, `lem:first-pieces`, `lem:heavy-containers`, `prop:containers`, `lem:lopsided` (combinatorial content) | `RingCSPSpecSparsify` | `RingCSP.Sparse.*` |
| `lem:lopsided` (writing out), `lem:preferred-packing` and `prop:packing-sparsify` (machines), `thm:packing` in polynomial space (via `prop:packing-sparsify`) | `RingCSPSpecSparsify`, `RingCSPSpecSparsify2` | `RingCSP.Sparse2.sparse2_targets` |
| `prop:hypergraph-sparsify` (running time), `prop:containers` (listing), `lem:lemmaA` with the weaker occurrence bound from `prop:hypergraph-sparsify` | `RingCSPSpecSparsify2` | `RingCSP.Sparse3.sparse3_targets` |
| `prop:tsp-randomised` (one machine on the instance and the random choices, time and space, probability at least 1/2) | `RingCSPSpecTspRand` | `RingCSP.TspRand.prop_tsp_randomised` |
| the lemmas of `sec:pieces`, `lem:profile-sum`, `prop:checks`, `prop:linkages`, `prop:ham-csp` as statements of their own | `RingCSPSpecSteps` | `RingCSP.Steps.steps_all` |
| `lem:dual-basis`, `lem:locality`, `lem:three-identities`, `lem:normal-ordering`, `lem:modes-integral`, `lem:pairing`, `lem:pieces-explicit` (the lemmas of `sec:pieces`) | `RingCSPSpecSteps` | `RingCSP.Steps.lemDualBasis`, `lemLocality`, `lemThreeIdentities`, `lemNormalOrdering`, `lemModesIntegral`, `lemPairing`, `lemPiecesExplicit` |
| `def:weighted-sum`, `def:profile-network` (definitions) | `RingCSPSpecSteps` (`Strunc`, `Sfull`, `psi0`, `psi1`, `f0`, `W0`, `W1`, `cvalP`, `Zprof`) | used by `lemProfileSum`, `propChecksA`, `propChecksB` |
| `lem:sqrt-params` (with `eq:sqrt-params`), `lem:amplify-pieces` with the paper's constants `3ζ_j`, `q_j`, `3/K`, and `lem:general` for every nondecreasing factor `M` | `RingCSPSpecLastA` | `RingCSP.LastA.lem_sqrt_params`, `lem_amplify_piecesU`, `lem_general` (all: `lastA_final`) |
| `rem:negative-costs`, `rem:sum-squares`, `rem:bond-two` | `RingCSPSpecLastB` | `RingCSP.LastB.remNegativeCosts`, `remSumSquares`, `remBondTwo` (all: `lastB`) |
| `thm:tsp` (minimum) via `lem:cycle-containers`, as in the paper | `RingCSPSpecCont`, `RingCSPSpecSpace2`, `RingCSPSpecSpace3` | `RingCSP.Cont.TM.thm_tsp` (space versions in `RingCSP/ContSp/`, `RingCSP/WFree/`) |
| `thm:tsp` (minimum) via the ALSX sparsification | `RingCSPSpecSpace3`, `RingCSPSpecSpace2`, `RingCSPSpecCont` | `RingCSP.TSPA.thm_tsp_min_spaceW_alsx`, `thm_tsp_spaceW_alsx`, `thm_tsp_space_alsx`, `thm_tsp_alsx` |

`rem:quantum` is an informal remark and `tab:pieces-notation` is a table of notation; neither
makes a formal claim.

## Correspondence with the Anthropic ETH preprint

The Anthropic ETH preprint is the folder `eth/` of
https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth.
Page numbers refer to its `paper.pdf`; Lean file names are relative to `eth/proof/networks/`. The
preprint speaks of networks: sums, over one variable for each pair of nodes, of products of one
table per node. A network is a read-twice instance whose constraints are the nodes and in which
every two constraints share exactly one variable, as in the normal form of `sec:normal`.

| Here | Source | Relation |
|---|---|---|
| `thm:rcsp`, `prop:rcsp-rate`, `lem:general` | Lemma 1, pp. 15–16, and Proposition 3, pp. 18–19, for networks with integer tables on a prescribed number of nodes; §6, p. 19, applies them to the network of a 3-CNF formula; OpenAI ETH preprint, Theorem D.1, for Boolean tensor networks | `lem:readtwice` and the blocks of `lem:general` generalise the occurrence chains ("equality tests") and the clusters of consecutive clauses of §6 of the source |
| `lem:lemmaA` | Lemma 4, p. 19 | cited there as well |
| `def:achievable` | Definition 4 and the remark after it, p. 15 | same normalisation of the running time by 2^{eK²λ}, and base exponent 1/2; the source also tracks the bit size of values |
| `lem:onebit`, `eq:onebit` | `Groundwork/Cross/Bit.lean`, lines 22–24 (`uncross`) | same identity |
| `eq:D0row`, `eq:D1col` | `Groundwork/Cross/Cuts.lean`, lines 49–65 (`rowBit`) and 66–81 (`colBit`) | identical tables |
| `lem:crossing` (`it:split`) | `Bit.lean`, lines 39–47 (`sum_A`: T = Σ_{i=0}^λ A_i) | T^row = Σ_{i≥λ/2} A_i and T^col = Σ_{i<λ/2} A_i |
| `lem:crossing` (`it:R`, `it:C`) | `Cuts.lean`, lines 146–160 (`A_rows`, `A_cols`) | the label sets of A_i are nested in i, so summing over i gives the row and column labels; the main text of the source uses Lemma 2, p. 17, on blocks of three bits, instead |
| `lem:grouping` | Lemma 1, pp. 15–16; §2.6, pp. 12–13; `Variance/Grouping.lean`, lines 104–165 | same probabilistic existence and exhaustive search; here a summed second moment replaces Chebyshev's inequality and union bounds |
| `lem:amplify` | Proposition 3 and its proof, pp. 18–19 | same grid, rectangles, row and column networks; the source chooses the smaller total, here the majority of σ decides; two pieces per rectangle instead of ⌈λ/3⌉+1, and g = K^6, K' = K^12 instead of g = 3K^8, K' = 9K^16 |
| `lem:pieces` | Theorem B and Lemmas 9 and 10, Appendix B, pp. 30–33 | same operators and index sets; the labels Φ(f_β) and e_β replace a_μ and b_μ, where (f_β) is the basis dual to the elementary symmetric functions (e_β) under the Hall pairing, and coordinates in the basis (e_β) replace monomial coefficients, so that the pieces sum to T instead of h! T; as in the Lean development, the proof uses elementary symmetric functions and the commutation relations of the free boson |
| `lem:grouping-balanced`, `thm:rcsp-sqrt` | Theorem A and Lemma 8, Appendix A, pp. 26–29 | same levels and Hoeffding grouping; no division, unit-cost ring operations and widths in place of bits of table entries; general instances by `lem:general` instead of Theorem A(c) |
| `lem:iterate` | (38) and Algorithm 1, p. 22 | same recursion shape, e_{ℓ+1} = (ρ_s + 2/K_ℓ) e_ℓ + 2/K_ℓ there, with the source's index ℓ and ratio ρ_s = 11/12 < ρ |
