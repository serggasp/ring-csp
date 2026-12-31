# Proof status of the Lean statements

Lean v4.36.0. The statements are the 184 definitions in `PaperII/Spec/*.lean` (files
`*Sanity.lean` excluded) of type `Prop` or `TimeModel → Prop`. Each is listed in the table at the
top of its Spec file, except the design sanity obligation `SlpIntWithinTrivial` and the
bookkeeping identity `VEWide.OfVER`.

A statement is *proved unconditionally* when a theorem's type is exactly the statement.
`Axioms.lean` checks this for every proved statement and prints the axioms of its proof: all of
them use only `propext`, `Classical.choice` and `Quot.sound`. No file under `PaperII/` uses
`sorry`, `axiom`, `admit`, `native_decide` or `implemented_by`.

## Counts

| Tier | Proved unconditionally | Unproved | Total |
|---|---|---|---|
| M | 67 | 1 (`LemSparsificationM`) | 68 |
| R | 54 | 0 | 54 |
| O | 4 | 0 | 4 |
| T | 0 | 51 (by design: no machine model) | 51 |
| M+T | 0 | 1 (`LemSparsification`) | 1 |
| named hypothesis (T) | 0 | 3 (`ThmTandon` = `TandonHyp`, `ThmTandonWidthT`, `VEWide.LemVertexEncodingIIIT`) | 3 |
| link | 1 (`ThmTandonWidthFullImpliesT`) | 1 (`LemVertexEncodingIIIFullImpliesT` (T); false for the vacuous model, needs a machine model) | 2 |
| design sanity | 0 | 1 (`SlpIntWithinTrivial`; Batch1Sanity checks only an `example` instance) | 1 |
| **all** | **126** | **58** | **184** |

All M, R and O statements except `LemSparsificationM` are proved, with no hypotheses
beyond those written inside the frozen statements themselves. For example, `TWCountFixedR`
and `TWCountGenR` take a reduction satisfying `FixedSpec`/`GenSpec`, and `ThmComponentsClausesR`
assumes the total literal bound. No proved statement takes `TandonHyp` or `LemSparsificationM` as a
hypothesis. The T statements that would use them are unproved.

## Table

Tier: M mathematics, R reduction correctness, O operations (straight-line programs), T running
time against `TimeModel`. Names are relative to `PaperII.`. "T hyp" lists the hypotheses that a
T statement takes inside its own text (from the Spec tables).

| Statement | Tier | Paper label | Proof | Status | Axioms | Notes |
|---|---|---|---|---|---|---|
| `Batch1.EngineBridge` | O | thm:engine (bridge) | `Batch1.Proofs.engineBridge` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.LemNetworkOps` | O | lem:network | `Batch1.Proofs.lemNetworkOps` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.LemNetworkTime` | T | lem:network | — | unproved | — |  |
| `Batch1.LemPolynomialValues` | T | lem:polynomial-values | — | unproved | — | T hyp: TandonHyp |
| `Batch1.LemPolynomialValuesR` | R | lem:polynomial-values | `Batch1.Proofs.lemPolynomialValuesR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.LemReciprocity` | M | lem:reciprocity | `Batch1.lemReciprocity` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.LemSizeCostGammaTime` | T | lem:size-cost | — | unproved | — |  |
| `Batch1.LemSizeCostI` | M | lem:size-cost | `Batch1.lemSizeCostI` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.LemSizeCostII` | R | lem:size-cost | `Batch1.lemSizeCostII` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.LemSparsification` | M+T | lem:sparsification | — | unproved | — |  |
| `Batch1.LemSparsificationM` | M | lem:sparsification | — | unproved | — | imported lemma (Gaspers arXiv:2612.34699v1 Sec. 7.2) |
| `Batch1.LemSurjections` | M | lem:surjections | `Batch1.lemSurjections` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.LemTruncation` | M | lem:truncation | `Batch1.lemTruncation` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.LemWideExponents` | M | lem:wide-exponents | `Batch1.lemWideExponents` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.SlpIntWithinTrivial` | – | design sanity (DESIGN.md §2.3) | — | unproved | — | not a paper result; only an `example` instance in Batch1Sanity |
| `Batch1.SlpRcspIff` | O | thm:engine (bridge) | `Batch1.Proofs.slpRcspIff` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.ThmEngine` | O | thm:engine | `Batch1.Proofs.thm_engine` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch1.ThmTandon` | hyp (T) | thm:tandon | — | unproved | — | = TandonHyp; named hypothesis, never an axiom |
| `Batch2.ClausesParamM` | M | thm:components-clauses | `Batch2.Proofs.ClausesParam.clausesParamM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.CorComponentsCsp` | T | cor:components-csp | — | unproved | — | T hyp: TandonHyp |
| `Batch2.CorComponentsCspCompressR` | R | cor:components-csp | `Batch2.corComponentsCspCompressR` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch2.ComponentsCspProof.corComponentsCspCompressR` |
| `Batch2.CorComponentsCspR` | R | cor:components-csp | `Batch2.corComponentsCspR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.CorDirectedClauses` | T | cor:directed-clauses | — | unproved | — | T hyp: TandonHyp, ThmTandonWidthT |
| `Batch2.CorDirectedClausesR` | R | cor:directed-clauses | `Batch2.Proofs.DirectedClauses.corDirectedClausesR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.CorTutte` | T | cor:tutte | — | unproved | — | T hyp: TandonHyp |
| `Batch2.CorTutteR` | R | cor:tutte | `Batch2.corTutteR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.LemVertexEncodingI` | T | lem:vertex-encoding (i),(ii) | — | unproved | — | T hyp: TandonHyp |
| `Batch2.LemVertexEncodingII2` | T | lem:vertex-encoding (i),(ii) | — | unproved | — | T hyp: TandonHyp |
| `Batch2.LemVertexEncodingII3` | T | lem:vertex-encoding (ii), k≥3 | — | unproved | — | T hyp: TandonHyp, ThmTandonWidthT |
| `Batch2.LemVertexEncodingR` | R | lem:vertex-encoding (i),(ii) | `Batch2.lemVertexEncodingR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.PropDense` | T | prop:dense | — | unproved | — | T hyp: algorithm for T(G;x,y) |
| `Batch2.PropDensePottsM` | M | prop:dense | `Batch2.Proofs.Dense.propDensePottsM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.PropDenseR` | R | prop:dense | `Batch2.Proofs.Dense.propDenseR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.PropDenseTutteM` | M | prop:dense | `Batch2.Proofs.Dense.propDenseTutteM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.ThmComponents` | T | thm:components | — | unproved | — | T hyp: TandonHyp |
| `Batch2.ThmComponentsClauses` | T | thm:components-clauses | — | unproved | — | T hyp: TandonHyp, ThmTandonWidthT |
| `Batch2.ThmComponentsClausesR` | R | thm:components-clauses | `Batch2.Proofs.Clauses.thmComponentsClausesR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.ThmComponentsR` | R | thm:components | `Batch2.thmComponentsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch2.ThmDirected` | T | thm:directed | — | unproved | — | T hyp: TandonHyp |
| `Batch2.ThmDirectedR` | R | thm:directed | `Batch2.thmDirectedR` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch2.DirectedProof.thmDirectedR_of_scalar`, `Batch2.DirectedProof.thmDirectedR_of` |
| `Batch2.ThmOrderCsp` | T | thm:order-csp | — | unproved | — | T hyp: TandonHyp |
| `Batch2.ThmOrderCspR` | R | thm:order-csp | `Batch2.Proofs.OrderCsp.thmOrderCspR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `ThmTandonWidthT` | hyp (T) | thm:tandon-width (hypothesis form) | — | unproved | — | named hypothesis used by T statements |
| `Batch3.CorClassCounts` | T | cor:class-counts | — | unproved | — | T hyp: TandonHyp |
| `Batch3.CorClassCountsR` | R | cor:class-counts | `Batch3.ClassCountsProof.corClassCountsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorConnectedHFree` | T | cor:connected-H-free | — | unproved | — | T hyp: TandonHyp; p≥3 also ThmTandonWidthT |
| `Batch3.CorConnectedHFreeR` | R | cor:connected-H-free | `Batch3.HFreeProof.corConnectedHFreeR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorConnectedLocal` | T | cor:connected-local | — | unproved | — | T hyp: TandonHyp; k≥3 also ThmTandonWidthT |
| `Batch3.CorConnectedLocalR` | R | cor:connected-local | `Batch3.LocalProof.corConnectedLocalR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorConnectedPartitions` | T | cor:connected-partitions | — | unproved | — | T hyp: TandonHyp, LemVertexEncodingIIIT |
| `Batch3.CorConnectedPartitionsR` | R | cor:connected-partitions | `Batch3.corConnectedPartitionsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorConnectedSeparators` | T | cor:connected-separators | — | unproved | — | T hyp: TandonHyp |
| `Batch3.CorConnectedSeparatorsR` | R | cor:connected-separators | `Batch3.SepProof.corConnectedSeparatorsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorConnectedSetsI` | T | cor:connected-sets | — | unproved | — | T hyp: TandonHyp |
| `Batch3.CorConnectedSetsII` | T | cor:connected-sets (ii) | — | unproved | — | T hyp: TandonHyp, LemVertexEncodingIIIT |
| `Batch3.CorConnectedSetsIIR` | R | cor:connected-sets | `Batch3.corConnectedSetsIIR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorConnectedSetsIR` | R | cor:connected-sets | `Batch3.corConnectedSetsIR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorOct` | T | cor:oct | — | unproved | — | T hyp: TandonHyp |
| `Batch3.CorOctR` | R | cor:oct | `Batch3.OctProof.corOctR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorSigmaRho` | T | cor:sigma-rho | — | unproved | — | T hyp: LemVertexEncodingIIIT |
| `Batch3.CorSigmaRhoDense` | T | cor:sigma-rho-dense | — | unproved | — | T hyp: TandonHyp; D≥2 also ThmTandonWidthT |
| `Batch3.CorSigmaRhoDenseR` | R | cor:sigma-rho-dense | `Batch3.SRDenseProof.corSigmaRhoDenseR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorSigmaRhoR` | R | cor:sigma-rho | `Batch3.SigmaRhoProof.corSigmaRhoR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorSteinerCostValuesExpM` | M | cor:steiner-cost-values | `Batch3.SteinerCostExpProof.corSteinerCostValuesExpM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorSteinerCostValuesI` | T | cor:steiner-cost-values | — | unproved | — | T hyp: TandonHyp |
| `Batch3.CorSteinerCostValuesII` | M | cor:steiner-cost-values | `Batch3.SteinerTreeProof.corSteinerCostValuesII` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorSteinerCostValuesR` | R | cor:steiner-cost-values | `Batch3.SteinerCostProof.corSteinerCostValuesR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.CorSteinerForestEdges` | T | cor:steiner-forest-edges | — | unproved | — | T hyp: TandonHyp |
| `Batch3.CorSteinerForestEdgesR` | R | cor:steiner-forest-edges | `Batch3.corSteinerForestEdgesR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch3.ThmSteinerForest` | T | thm:steiner-forest | — | unproved | — | T hyp: TandonHyp |
| `Batch3.ThmSteinerForestR` | R | thm:steiner-forest | `Batch3.thmSteinerForestR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `VEWide.LemVertexEncodingIIIT` | hyp (T) | lem:vertex-encoding (iii) (hypothesis form) | — | unproved | — | named hypothesis used by T statements |
| `VEWide.OfVER` | R | lem:vertex-encoding (bookkeeping) | `PaperII.VEWide.LinksVE.ofVER` (LinksVE.lean) | proved | propext, Classical.choice, Quot.sound | not a paper environment |
| `Batch4.CorAllMulticuts` | T | cor:all-multicuts | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorAllMulticutsR` | R | cor:all-multicuts | `Batch4.AllMulticutsProof.corAllMulticutsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorDfvs` | T | cor:dfvs | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorDfvsR` | R | cor:dfvs | `Batch4.Proofs.Dfvs.corDfvsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorDirectedColourings` | T | cor:directed-colourings | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorDirectedColouringsR` | R | cor:directed-colourings | `Batch4.Proofs.DColProof.corDirectedColouringsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorDirectedCounts` | T | cor:directed-counts | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorDirectedCountsIIIR` | R | cor:directed-counts | `Batch4.Proofs.DirectedCountsIII.corDirectedCountsIIIR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorDirectedCountsR` | R | cor:directed-counts | `Batch4.Proofs.DirectedCounts.corDirectedCountsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorDirectedMultiwayCuts` | T | cor:directed-multiway-cuts | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorDirectedMultiwayCutsExpM` | M | cor:directed-multiway-cuts | `Batch4.Proofs.DirectedMultiwayCutsExp.corDirectedMultiwayCutsExpM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorDirectedMultiwayCutsR` | R | cor:directed-multiway-cuts | `Batch4.Proofs.DirectedMultiwayCuts.corDirectedMultiwayCutsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorEdgeMultiwayCuts` | T | cor:edge-multiway-cuts | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorEdgeMultiwayCutsR` | R | cor:edge-multiway-cuts | `Batch4.EdgeMultiwayCutsProof.corEdgeMultiwayCutsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorFas` | T | cor:fas | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorFasR` | R | cor:fas | `Batch4.FasProof.corFasR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorModes` | T | cor:modes | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorModesR` | R | cor:modes | `Batch4.Proofs.Modes.corModesR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorMulticuts` | T | cor:multicuts | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorMulticutsR` | R | cor:multicuts | `Batch4.MulticutsProof.corMulticutsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorPartitions` | T | cor:partitions | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorPartitionsR` | R | cor:partitions | `Batch4.corPartitionsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorRootedSets` | T | cor:rooted-sets | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorRootedSetsR` | R | cor:rooted-sets | `Batch4.Proofs.StrongSets.corRootedSetsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.CorSuccessiveOrderings` | T | cor:successive-orderings | — | unproved | — | T hyp: TandonHyp |
| `Batch4.CorSuccessiveOrderingsR` | R | cor:successive-orderings | `Batch4.SuccProof.corSuccessiveOrderingsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.ThmArcSets` | T | thm:arc-sets | — | unproved | — | T hyp: TandonHyp |
| `Batch4.ThmArcSetsR` | R | thm:arc-sets | `Batch4.Proofs.ArcSets.thmArcSetsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch4.ThmStrongSets` | T | thm:strong-sets | — | unproved | — | T hyp: TandonHyp |
| `Batch4.ThmStrongSetsR` | R | thm:strong-sets | `Batch4.Proofs.StrongSets.thmStrongSetsR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch5.CW.CorComponentsWidthR` | R | cor:components-width | `Batch5.corComponentsWidthR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch5.CorComponentsWidth` | T | cor:components-width | — | unproved | — | T hyp: ThmTandonWidthT |
| `Batch5.CorDirectedWidth` | T | cor:directed-width | — | unproved | — | T hyp: ThmTandonWidthT |
| `Batch5.CorDirectedWidthR` | R | cor:directed-width | `Batch5.corDirectedWidthR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch5.Enc.EncReductionFixedT` | T | enc:reduction-fixed | — | unproved | — |  |
| `Batch5.Enc.EncReductionT` | T | enc:reduction | — | unproved | — |  |
| `Batch5.LemVertexEncodingIIIFromWidth` | T | lem:vertex-encoding (iii) (link) | — | unproved | — |  |
| `Batch5.LemVertexEncodingIIIFull` | T | lem:vertex-encoding (iii) | — | unproved | — |  |
| `Batch5.LemVertexEncodingIIIFullImpliesT` | link (T) | lem:vertex-encoding (iii) (link) | — | unproved | — | not provable for an abstract `TimeModel`: `LinksTandon.not_forall_lemVertexEncodingIIIFullImpliesT` (LinksTandon.lean) shows it fails in the vacuous model (`Within P F T` iff `F = ∅`); needs closure laws of a machine model |
| `Batch5.LemVertexEncodingIIIR` | R | lem:vertex-encoding (iii) | `Batch5.lemVertexEncodingIIIR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch5.TWBlockCountM` | M | thm:tandon-width | `Batch5.twBlockCountM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch5.TWBlocksR` | R | thm:tandon-width | `Batch5.twBlocksR` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch5.TWBlocksProof.twBlocks` |
| `Batch5.TWCountFixedR` | R | thm:tandon-width | `Batch5.twCountFixedR` | proved unconditionally | propext, Classical.choice, Quot.sound | given FixedSpec (inside the statement); also conditional variants: `Batch5.TWCountProof.twCountFixed` |
| `Batch5.TWCountGenR` | R | thm:tandon-width | `Batch5.twCountGenR` | proved unconditionally | propext, Classical.choice, Quot.sound | given GenSpec (inside the statement); also conditional variants: `Batch5.TWCountProof.twCountGen` |
| `Batch5.TWIntegerBoundR` | R | thm:tandon-width | `Batch5.twIntegerBoundR` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch5.TWIntegerBoundProof.twIntegerBound` |
| `Batch5.TWNormalFormR` | R | thm:tandon-width | `Batch5.twNormalFormR` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch5.TWParamsM` | M | thm:tandon-width | `Batch5.twParamsM` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch5.TWParamsProof.twParams` |
| `Batch5.TWPrimesM` | M | thm:tandon-width | `Batch5.twPrimesM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch5.TWScaleR` | R | thm:tandon-width | `Batch5.twScaleR` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch5.TWStepsProof.twScale` |
| `Batch5.TWZeroOneR` | R | thm:tandon-width | `Batch5.twZeroOneR` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch5.TWZeroOneProof.twZeroOne` |
| `Batch5.TandonFromAppendixA` | T | thm:tandon (link) | — | unproved | — |  |
| `Batch5.TandonViaWidthR` | R | thm:tandon via width (link) | `Batch5.tandonViaWidthR` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch5.TWStepsProof.tandonViaWidth` |
| `Batch5.ThmTandonWidthFromAppendixA` | T | thm:tandon-width (link) | — | unproved | — |  |
| `Batch5.ThmTandonWidthFull` | T | thm:tandon-width | — | unproved | — |  |
| `Batch5.ThmTandonWidthFullImpliesT` | link | thm:tandon-width (link) | `PaperII.Batch5.LinksTandon.thmTandonWidthFullImpliesT` (LinksTandon.lean) | proved | propext, Classical.choice, Quot.sound | projection |
| `Batch6.EncAssemblyFixedM` | M | enc:assembly-fixed | `Batch6.Assembly.encAssemblyFixedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncCentroidsM` | M | enc:centroids | `Batch6.CentroidsProof.encCentroidsM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncCodesM` | M | enc:codes | `Batch6.CodesProof.encCodesM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncCodesT` | T | enc:codes | — | unproved | — |  |
| `Batch6.EncCountingM` | M | enc:counting | `Batch6.CountingProof.encCountingM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncDeterminedComputedM` | M | enc:determined (a) | `Batch6.DeterminedProof.encDeterminedComputedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncDeterminedM` | M | enc:determined | `Batch6.DeterminedProof.encDeterminedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncDeterminedUnusedM` | M | enc:determined (b) | `Batch6.DeterminedProof.encDeterminedUnusedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncExposureI` | M | enc:exposure (i) | `Batch6.Exposure1.encExposureI` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncExposureII` | M | enc:exposure (ii) | `Batch6.Exposure2.encExposureII` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncExposureIII` | M | enc:exposure (iii) | `Batch6.Exposure3.encExposureIII` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncExposureIV` | M | enc:exposure (iv) | `Batch6.Exposure4.encExposureIV` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncExposureV` | M | enc:exposure (v) | `Batch6.Exposure5.encExposureV` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncExposureVI` | M | enc:exposure (vi) | `Batch6.Exposure6.encExposureVI` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncKeysM` | M | enc:keys | `Batch6.encKeysM` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch6.KeysProof.encKeysM'` |
| `Batch6.EncMessagesM` | M | enc:messages | `Batch6.MessagesProof.encMessagesM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.EncTruncCodesM` | M | enc:trunc-codes | `Batch6.TruncCodesProof.encTruncCodesM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.NFEmptyInstanceM` | M | (text of enc:notation) Q_∅ | `Batch6.EmptyProof.nfEmptyInstanceM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch6.NFFirstDiffM` | M | (text after enc:def-normal) first differences | `Batch6.FirstDiffProof.nfFirstDiffM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncBijectionFixedM` | M | enc:bijection-fixed | `Batch7.Proofs.Bij.encBijectionFixedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncBlocksFixedM` | M | enc:def-blocks-fixed | `Batch7.Proofs.encBlocksFixedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncCopyGraphM` | M | enc:def-copy-fixed | `Batch7.Proofs.encCopyGraphM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncCountM` | M | enc:count | `Batch7.Proofs.Count.encCountM_of_lo` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncKruskalM` | M | enc:kruskal | `Batch7.Proofs.encKruskalM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncParametersFixedM` | M | enc:parameters-fixed | `Batch7.Proofs.encParametersFixedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncParamsF2M` | M | enc:rounding-fixed | `Batch7.Proofs.encParamsF2M` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncPayloadFixedM` | M | enc:payload-fixed | `Batch7.Proofs.encPayloadFixedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncRecordFixedM` | M | enc:record-fixed | `Batch7.Proofs.Count.encRecordFixedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncRoundingFixedM` | M | enc:rounding-fixed | `Batch7.Proofs.encRoundingFixedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.EncTreePartM` | M | enc:tree-part | `Batch7.Proofs.TreePart.encTreePartM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.PF.VarpiWellDefinedM` | M | enc:def-copy-fixed | `Batch7.Proofs.varpiWellDefinedM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch7.RedF.EncReductionFixedExplicit` | R | proof of enc:reduction-fixed | `Batch7.Proofs.RedMain.encReductionFixedExplicit` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch7.Proofs.RedBounds.encReductionFixedExplicit_of` |
| `Batch7.RedF.ProofClassesM` | M | proof of enc:reduction-fixed | `Batch7.Proofs.proofClassesM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.ScanExactM` | M | enc:scan-exact | `Batch8.G.Enc8ScanExact.scanExactM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.StripM` | M | enc:strip | `Batch8.G.stripM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.CheckProgM` | M | enc:checkprog | `Batch8.G.checkProgM` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch8.G.Enc8CheckProg.checkProgM` |
| `Batch8.G.MarksM` | M | enc:marks | `Batch8.G.marksM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.ParityM` | M | enc:parity | `Batch8.G.parityM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.RowsM` | M | enc:rows | `Batch8.G.Enc8Rows.rowsM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.TranscriptM` | M | enc:transcript | `Batch8.G.transcriptM` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch8.G.Enc8Transcript.transcriptM` |
| `Batch8.G.TrialSumM` | M | enc:trial-sum | `Batch8.G.trialSumM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.FinalSumM` | M | enc:final-sum | `Batch8.G.finalSumM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.LocalityM` | M | enc:locality | `Batch8.G.Enc8RecCount.localityM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.RecordIdentityM` | M | enc:record-identity | `Batch8.G.Enc8RecId.recordIdentityM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.AssemblyPotM` | M | enc:assembly (potential pairs) | `Batch8.G.Enc8AsmPot.assemblyPotM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.PathsM` | M | enc:paths (i) | `Batch8.G.pathsM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.BlocksM` | M | enc:def-blocks | `Batch8.G.blocksM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.RoutingM` | M | enc:paths (iii) | `Batch8.G.routingM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.FinalSumNuM` | M | enc:def-terms (naming) | `Batch8.G.finalSumNuM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.NamingPotM` | M | enc:def-terms (naming) | `Batch8.G.Enc8Naming.namingPotM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.PotEmbedM` | M | enc:def-copy (vertex names); enc:assembly (containment) | `Batch8.G.Enc8PotEmbed.potEmbedM` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch8.G.Enc8PotEmbed.potEmbedM_of_sorted` |
| `Batch8.G.EncBijectionGM` | M | enc:bijection | `Batch8.G.BijG.encBijectionGM` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch8.G.BijG.encBijectionGM_of_vertK`, `Batch8.G.BijG.encBijectionGM_of_vert`, `Batch8.G.BijG.encBijectionGM_of`, `Batch8.G.BijG.encBijectionGM_of_SO`, `Batch8.G.BijG.encBijectionGM_of_vertA` |
| `Batch8.G.EncParametersGM` | M | enc:parameters | `Batch8.G.Enc8ParamsG.encParametersGM` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch8.G.Enc8ParamsG.encParametersGM_of_nX` |
| `Batch8.G.EncPayloadGM` | M | enc:payload | `Batch8.G.Enc8PayloadG.encPayloadGM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.ProofClassesGM` | M | proof of enc:reduction (classes) | `Batch8.G.proofClassesGM` | proved unconditionally | propext, Classical.choice, Quot.sound |  |
| `Batch8.G.RedG.EncReductionExplicit` | R | enc:reduction (explicit reduction) | `Batch8.G.Enc8RedG.encReductionExplicit` | proved unconditionally | propext, Classical.choice, Quot.sound | also conditional variants: `Batch8.G.Enc8RedG.encReductionExplicit_of` |
