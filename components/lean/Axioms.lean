import PaperII

/-! Checks that each proof has the type of its statement, and prints the axioms of the proof of every proved statement (see `PROOF-STATUS.md`).
Each line should show only `propext`, `Classical.choice` and `Quot.sound`. -/

example : PaperII.Batch1.EngineBridge := PaperII.Batch1.Proofs.engineBridge
#print axioms PaperII.Batch1.Proofs.engineBridge
example : PaperII.Batch1.LemNetworkOps := PaperII.Batch1.Proofs.lemNetworkOps
#print axioms PaperII.Batch1.Proofs.lemNetworkOps
example : PaperII.Batch1.LemPolynomialValuesR := PaperII.Batch1.Proofs.lemPolynomialValuesR
#print axioms PaperII.Batch1.Proofs.lemPolynomialValuesR
example : PaperII.Batch1.LemReciprocity := PaperII.Batch1.lemReciprocity
#print axioms PaperII.Batch1.lemReciprocity
example : PaperII.Batch1.LemSizeCostI := PaperII.Batch1.lemSizeCostI
#print axioms PaperII.Batch1.lemSizeCostI
example : PaperII.Batch1.LemSizeCostII := PaperII.Batch1.lemSizeCostII
#print axioms PaperII.Batch1.lemSizeCostII
example : PaperII.Batch1.LemSurjections := PaperII.Batch1.lemSurjections
#print axioms PaperII.Batch1.lemSurjections
example : PaperII.Batch1.LemTruncation := PaperII.Batch1.lemTruncation
#print axioms PaperII.Batch1.lemTruncation
example : PaperII.Batch1.LemWideExponents := PaperII.Batch1.lemWideExponents
#print axioms PaperII.Batch1.lemWideExponents
example : PaperII.Batch1.SlpRcspIff := PaperII.Batch1.Proofs.slpRcspIff
#print axioms PaperII.Batch1.Proofs.slpRcspIff
example : PaperII.Batch1.ThmEngine := PaperII.Batch1.Proofs.thm_engine
#print axioms PaperII.Batch1.Proofs.thm_engine
example : PaperII.Batch2.ClausesParamM := PaperII.Batch2.Proofs.ClausesParam.clausesParamM
#print axioms PaperII.Batch2.Proofs.ClausesParam.clausesParamM
example : PaperII.Batch2.CorComponentsCspCompressR := PaperII.Batch2.corComponentsCspCompressR
#print axioms PaperII.Batch2.corComponentsCspCompressR
example : PaperII.Batch2.CorComponentsCspR := PaperII.Batch2.corComponentsCspR
#print axioms PaperII.Batch2.corComponentsCspR
example : PaperII.Batch2.CorDirectedClausesR := PaperII.Batch2.Proofs.DirectedClauses.corDirectedClausesR
#print axioms PaperII.Batch2.Proofs.DirectedClauses.corDirectedClausesR
example : PaperII.Batch2.CorTutteR := PaperII.Batch2.corTutteR
#print axioms PaperII.Batch2.corTutteR
example : PaperII.Batch2.LemVertexEncodingR := PaperII.Batch2.lemVertexEncodingR
#print axioms PaperII.Batch2.lemVertexEncodingR
example : PaperII.Batch2.PropDensePottsM := PaperII.Batch2.Proofs.Dense.propDensePottsM
#print axioms PaperII.Batch2.Proofs.Dense.propDensePottsM
example : PaperII.Batch2.PropDenseR := PaperII.Batch2.Proofs.Dense.propDenseR
#print axioms PaperII.Batch2.Proofs.Dense.propDenseR
example : PaperII.Batch2.PropDenseTutteM := PaperII.Batch2.Proofs.Dense.propDenseTutteM
#print axioms PaperII.Batch2.Proofs.Dense.propDenseTutteM
example : PaperII.Batch2.ThmComponentsClausesR := PaperII.Batch2.Proofs.Clauses.thmComponentsClausesR
#print axioms PaperII.Batch2.Proofs.Clauses.thmComponentsClausesR
example : PaperII.Batch2.ThmComponentsR := PaperII.Batch2.thmComponentsR
#print axioms PaperII.Batch2.thmComponentsR
example : PaperII.Batch2.ThmDirectedR := PaperII.Batch2.thmDirectedR
#print axioms PaperII.Batch2.thmDirectedR
example : PaperII.Batch2.ThmOrderCspR := PaperII.Batch2.Proofs.OrderCsp.thmOrderCspR
#print axioms PaperII.Batch2.Proofs.OrderCsp.thmOrderCspR
example : PaperII.Batch3.CorClassCountsR := PaperII.Batch3.ClassCountsProof.corClassCountsR
#print axioms PaperII.Batch3.ClassCountsProof.corClassCountsR
example : PaperII.Batch3.CorConnectedHFreeR := PaperII.Batch3.HFreeProof.corConnectedHFreeR
#print axioms PaperII.Batch3.HFreeProof.corConnectedHFreeR
example : PaperII.Batch3.CorConnectedLocalR := PaperII.Batch3.LocalProof.corConnectedLocalR
#print axioms PaperII.Batch3.LocalProof.corConnectedLocalR
example : PaperII.Batch3.CorConnectedPartitionsR := PaperII.Batch3.corConnectedPartitionsR
#print axioms PaperII.Batch3.corConnectedPartitionsR
example : PaperII.Batch3.CorConnectedSeparatorsR := PaperII.Batch3.SepProof.corConnectedSeparatorsR
#print axioms PaperII.Batch3.SepProof.corConnectedSeparatorsR
example : PaperII.Batch3.CorConnectedSetsIIR := PaperII.Batch3.corConnectedSetsIIR
#print axioms PaperII.Batch3.corConnectedSetsIIR
example : PaperII.Batch3.CorConnectedSetsIR := PaperII.Batch3.corConnectedSetsIR
#print axioms PaperII.Batch3.corConnectedSetsIR
example : PaperII.Batch3.CorOctR := PaperII.Batch3.OctProof.corOctR
#print axioms PaperII.Batch3.OctProof.corOctR
example : PaperII.Batch3.CorSigmaRhoDenseR := PaperII.Batch3.SRDenseProof.corSigmaRhoDenseR
#print axioms PaperII.Batch3.SRDenseProof.corSigmaRhoDenseR
example : PaperII.Batch3.CorSigmaRhoR := PaperII.Batch3.SigmaRhoProof.corSigmaRhoR
#print axioms PaperII.Batch3.SigmaRhoProof.corSigmaRhoR
example : PaperII.Batch3.CorSteinerCostValuesExpM := PaperII.Batch3.SteinerCostExpProof.corSteinerCostValuesExpM
#print axioms PaperII.Batch3.SteinerCostExpProof.corSteinerCostValuesExpM
example : PaperII.Batch3.CorSteinerCostValuesII := PaperII.Batch3.SteinerTreeProof.corSteinerCostValuesII
#print axioms PaperII.Batch3.SteinerTreeProof.corSteinerCostValuesII
example : PaperII.Batch3.CorSteinerCostValuesR := PaperII.Batch3.SteinerCostProof.corSteinerCostValuesR
#print axioms PaperII.Batch3.SteinerCostProof.corSteinerCostValuesR
example : PaperII.Batch3.CorSteinerForestEdgesR := PaperII.Batch3.corSteinerForestEdgesR
#print axioms PaperII.Batch3.corSteinerForestEdgesR
example : PaperII.Batch3.ThmSteinerForestR := PaperII.Batch3.thmSteinerForestR
#print axioms PaperII.Batch3.thmSteinerForestR
example : PaperII.VEWide.OfVER := PaperII.PaperII.VEWide.LinksVE.ofVER` (LinksVE.lean)
#print axioms PaperII.PaperII.VEWide.LinksVE.ofVER` (LinksVE.lean)
example : PaperII.Batch4.CorAllMulticutsR := PaperII.Batch4.AllMulticutsProof.corAllMulticutsR
#print axioms PaperII.Batch4.AllMulticutsProof.corAllMulticutsR
example : PaperII.Batch4.CorDfvsR := PaperII.Batch4.Proofs.Dfvs.corDfvsR
#print axioms PaperII.Batch4.Proofs.Dfvs.corDfvsR
example : PaperII.Batch4.CorDirectedColouringsR := PaperII.Batch4.Proofs.DColProof.corDirectedColouringsR
#print axioms PaperII.Batch4.Proofs.DColProof.corDirectedColouringsR
example : PaperII.Batch4.CorDirectedCountsIIIR := PaperII.Batch4.Proofs.DirectedCountsIII.corDirectedCountsIIIR
#print axioms PaperII.Batch4.Proofs.DirectedCountsIII.corDirectedCountsIIIR
example : PaperII.Batch4.CorDirectedCountsR := PaperII.Batch4.Proofs.DirectedCounts.corDirectedCountsR
#print axioms PaperII.Batch4.Proofs.DirectedCounts.corDirectedCountsR
example : PaperII.Batch4.CorDirectedMultiwayCutsExpM := PaperII.Batch4.Proofs.DirectedMultiwayCutsExp.corDirectedMultiwayCutsExpM
#print axioms PaperII.Batch4.Proofs.DirectedMultiwayCutsExp.corDirectedMultiwayCutsExpM
example : PaperII.Batch4.CorDirectedMultiwayCutsR := PaperII.Batch4.Proofs.DirectedMultiwayCuts.corDirectedMultiwayCutsR
#print axioms PaperII.Batch4.Proofs.DirectedMultiwayCuts.corDirectedMultiwayCutsR
example : PaperII.Batch4.CorEdgeMultiwayCutsR := PaperII.Batch4.EdgeMultiwayCutsProof.corEdgeMultiwayCutsR
#print axioms PaperII.Batch4.EdgeMultiwayCutsProof.corEdgeMultiwayCutsR
example : PaperII.Batch4.CorFasR := PaperII.Batch4.FasProof.corFasR
#print axioms PaperII.Batch4.FasProof.corFasR
example : PaperII.Batch4.CorModesR := PaperII.Batch4.Proofs.Modes.corModesR
#print axioms PaperII.Batch4.Proofs.Modes.corModesR
example : PaperII.Batch4.CorMulticutsR := PaperII.Batch4.MulticutsProof.corMulticutsR
#print axioms PaperII.Batch4.MulticutsProof.corMulticutsR
example : PaperII.Batch4.CorPartitionsR := PaperII.Batch4.corPartitionsR
#print axioms PaperII.Batch4.corPartitionsR
example : PaperII.Batch4.CorRootedSetsR := PaperII.Batch4.Proofs.StrongSets.corRootedSetsR
#print axioms PaperII.Batch4.Proofs.StrongSets.corRootedSetsR
example : PaperII.Batch4.CorSuccessiveOrderingsR := PaperII.Batch4.SuccProof.corSuccessiveOrderingsR
#print axioms PaperII.Batch4.SuccProof.corSuccessiveOrderingsR
example : PaperII.Batch4.ThmArcSetsR := PaperII.Batch4.Proofs.ArcSets.thmArcSetsR
#print axioms PaperII.Batch4.Proofs.ArcSets.thmArcSetsR
example : PaperII.Batch4.ThmStrongSetsR := PaperII.Batch4.Proofs.StrongSets.thmStrongSetsR
#print axioms PaperII.Batch4.Proofs.StrongSets.thmStrongSetsR
example : PaperII.Batch5.CW.CorComponentsWidthR := PaperII.Batch5.corComponentsWidthR
#print axioms PaperII.Batch5.corComponentsWidthR
example : PaperII.Batch5.CorDirectedWidthR := PaperII.Batch5.corDirectedWidthR
#print axioms PaperII.Batch5.corDirectedWidthR
example : PaperII.Batch5.LemVertexEncodingIIIR := PaperII.Batch5.lemVertexEncodingIIIR
#print axioms PaperII.Batch5.lemVertexEncodingIIIR
example : PaperII.Batch5.TWBlockCountM := PaperII.Batch5.twBlockCountM
#print axioms PaperII.Batch5.twBlockCountM
example : PaperII.Batch5.TWBlocksR := PaperII.Batch5.twBlocksR
#print axioms PaperII.Batch5.twBlocksR
example : PaperII.Batch5.TWCountFixedR := PaperII.Batch5.twCountFixedR
#print axioms PaperII.Batch5.twCountFixedR
example : PaperII.Batch5.TWCountGenR := PaperII.Batch5.twCountGenR
#print axioms PaperII.Batch5.twCountGenR
example : PaperII.Batch5.TWIntegerBoundR := PaperII.Batch5.twIntegerBoundR
#print axioms PaperII.Batch5.twIntegerBoundR
example : PaperII.Batch5.TWNormalFormR := PaperII.Batch5.twNormalFormR
#print axioms PaperII.Batch5.twNormalFormR
example : PaperII.Batch5.TWParamsM := PaperII.Batch5.twParamsM
#print axioms PaperII.Batch5.twParamsM
example : PaperII.Batch5.TWPrimesM := PaperII.Batch5.twPrimesM
#print axioms PaperII.Batch5.twPrimesM
example : PaperII.Batch5.TWScaleR := PaperII.Batch5.twScaleR
#print axioms PaperII.Batch5.twScaleR
example : PaperII.Batch5.TWZeroOneR := PaperII.Batch5.twZeroOneR
#print axioms PaperII.Batch5.twZeroOneR
example : PaperII.Batch5.TandonViaWidthR := PaperII.Batch5.tandonViaWidthR
#print axioms PaperII.Batch5.tandonViaWidthR
example : PaperII.Batch5.ThmTandonWidthFullImpliesT := PaperII.PaperII.Batch5.LinksTandon.thmTandonWidthFullImpliesT` (LinksTandon.lean)
#print axioms PaperII.PaperII.Batch5.LinksTandon.thmTandonWidthFullImpliesT` (LinksTandon.lean)
example : PaperII.Batch6.EncAssemblyFixedM := PaperII.Batch6.Assembly.encAssemblyFixedM
#print axioms PaperII.Batch6.Assembly.encAssemblyFixedM
example : PaperII.Batch6.EncCentroidsM := PaperII.Batch6.CentroidsProof.encCentroidsM
#print axioms PaperII.Batch6.CentroidsProof.encCentroidsM
example : PaperII.Batch6.EncCodesM := PaperII.Batch6.CodesProof.encCodesM
#print axioms PaperII.Batch6.CodesProof.encCodesM
example : PaperII.Batch6.EncCountingM := PaperII.Batch6.CountingProof.encCountingM
#print axioms PaperII.Batch6.CountingProof.encCountingM
example : PaperII.Batch6.EncDeterminedComputedM := PaperII.Batch6.DeterminedProof.encDeterminedComputedM
#print axioms PaperII.Batch6.DeterminedProof.encDeterminedComputedM
example : PaperII.Batch6.EncDeterminedM := PaperII.Batch6.DeterminedProof.encDeterminedM
#print axioms PaperII.Batch6.DeterminedProof.encDeterminedM
example : PaperII.Batch6.EncDeterminedUnusedM := PaperII.Batch6.DeterminedProof.encDeterminedUnusedM
#print axioms PaperII.Batch6.DeterminedProof.encDeterminedUnusedM
example : PaperII.Batch6.EncExposureI := PaperII.Batch6.Exposure1.encExposureI
#print axioms PaperII.Batch6.Exposure1.encExposureI
example : PaperII.Batch6.EncExposureII := PaperII.Batch6.Exposure2.encExposureII
#print axioms PaperII.Batch6.Exposure2.encExposureII
example : PaperII.Batch6.EncExposureIII := PaperII.Batch6.Exposure3.encExposureIII
#print axioms PaperII.Batch6.Exposure3.encExposureIII
example : PaperII.Batch6.EncExposureIV := PaperII.Batch6.Exposure4.encExposureIV
#print axioms PaperII.Batch6.Exposure4.encExposureIV
example : PaperII.Batch6.EncExposureV := PaperII.Batch6.Exposure5.encExposureV
#print axioms PaperII.Batch6.Exposure5.encExposureV
example : PaperII.Batch6.EncExposureVI := PaperII.Batch6.Exposure6.encExposureVI
#print axioms PaperII.Batch6.Exposure6.encExposureVI
example : PaperII.Batch6.EncKeysM := PaperII.Batch6.encKeysM
#print axioms PaperII.Batch6.encKeysM
example : PaperII.Batch6.EncMessagesM := PaperII.Batch6.MessagesProof.encMessagesM
#print axioms PaperII.Batch6.MessagesProof.encMessagesM
example : PaperII.Batch6.EncTruncCodesM := PaperII.Batch6.TruncCodesProof.encTruncCodesM
#print axioms PaperII.Batch6.TruncCodesProof.encTruncCodesM
example : PaperII.Batch6.NFEmptyInstanceM := PaperII.Batch6.EmptyProof.nfEmptyInstanceM
#print axioms PaperII.Batch6.EmptyProof.nfEmptyInstanceM
example : PaperII.Batch6.NFFirstDiffM := PaperII.Batch6.FirstDiffProof.nfFirstDiffM
#print axioms PaperII.Batch6.FirstDiffProof.nfFirstDiffM
example : PaperII.Batch7.PF.EncBijectionFixedM := PaperII.Batch7.Proofs.Bij.encBijectionFixedM
#print axioms PaperII.Batch7.Proofs.Bij.encBijectionFixedM
example : PaperII.Batch7.PF.EncBlocksFixedM := PaperII.Batch7.Proofs.encBlocksFixedM
#print axioms PaperII.Batch7.Proofs.encBlocksFixedM
example : PaperII.Batch7.PF.EncCopyGraphM := PaperII.Batch7.Proofs.encCopyGraphM
#print axioms PaperII.Batch7.Proofs.encCopyGraphM
example : PaperII.Batch7.PF.EncCountM := PaperII.Batch7.Proofs.Count.encCountM_of_lo
#print axioms PaperII.Batch7.Proofs.Count.encCountM_of_lo
example : PaperII.Batch7.PF.EncKruskalM := PaperII.Batch7.Proofs.encKruskalM
#print axioms PaperII.Batch7.Proofs.encKruskalM
example : PaperII.Batch7.PF.EncParametersFixedM := PaperII.Batch7.Proofs.encParametersFixedM
#print axioms PaperII.Batch7.Proofs.encParametersFixedM
example : PaperII.Batch7.PF.EncParamsF2M := PaperII.Batch7.Proofs.encParamsF2M
#print axioms PaperII.Batch7.Proofs.encParamsF2M
example : PaperII.Batch7.PF.EncPayloadFixedM := PaperII.Batch7.Proofs.encPayloadFixedM
#print axioms PaperII.Batch7.Proofs.encPayloadFixedM
example : PaperII.Batch7.PF.EncRecordFixedM := PaperII.Batch7.Proofs.Count.encRecordFixedM
#print axioms PaperII.Batch7.Proofs.Count.encRecordFixedM
example : PaperII.Batch7.PF.EncRoundingFixedM := PaperII.Batch7.Proofs.encRoundingFixedM
#print axioms PaperII.Batch7.Proofs.encRoundingFixedM
example : PaperII.Batch7.PF.EncTreePartM := PaperII.Batch7.Proofs.TreePart.encTreePartM
#print axioms PaperII.Batch7.Proofs.TreePart.encTreePartM
example : PaperII.Batch7.PF.VarpiWellDefinedM := PaperII.Batch7.Proofs.varpiWellDefinedM
#print axioms PaperII.Batch7.Proofs.varpiWellDefinedM
example : PaperII.Batch7.RedF.EncReductionFixedExplicit := PaperII.Batch7.Proofs.RedMain.encReductionFixedExplicit
#print axioms PaperII.Batch7.Proofs.RedMain.encReductionFixedExplicit
example : PaperII.Batch7.RedF.ProofClassesM := PaperII.Batch7.Proofs.proofClassesM
#print axioms PaperII.Batch7.Proofs.proofClassesM
example : PaperII.Batch8.G.ScanExactM := PaperII.Batch8.G.Enc8ScanExact.scanExactM
#print axioms PaperII.Batch8.G.Enc8ScanExact.scanExactM
example : PaperII.Batch8.G.StripM := PaperII.Batch8.G.stripM
#print axioms PaperII.Batch8.G.stripM
example : PaperII.Batch8.G.CheckProgM := PaperII.Batch8.G.checkProgM
#print axioms PaperII.Batch8.G.checkProgM
example : PaperII.Batch8.G.MarksM := PaperII.Batch8.G.marksM
#print axioms PaperII.Batch8.G.marksM
example : PaperII.Batch8.G.ParityM := PaperII.Batch8.G.parityM
#print axioms PaperII.Batch8.G.parityM
example : PaperII.Batch8.G.RowsM := PaperII.Batch8.G.Enc8Rows.rowsM
#print axioms PaperII.Batch8.G.Enc8Rows.rowsM
example : PaperII.Batch8.G.TranscriptM := PaperII.Batch8.G.transcriptM
#print axioms PaperII.Batch8.G.transcriptM
example : PaperII.Batch8.G.TrialSumM := PaperII.Batch8.G.trialSumM
#print axioms PaperII.Batch8.G.trialSumM
example : PaperII.Batch8.G.FinalSumM := PaperII.Batch8.G.finalSumM
#print axioms PaperII.Batch8.G.finalSumM
example : PaperII.Batch8.G.LocalityM := PaperII.Batch8.G.Enc8RecCount.localityM
#print axioms PaperII.Batch8.G.Enc8RecCount.localityM
example : PaperII.Batch8.G.RecordIdentityM := PaperII.Batch8.G.Enc8RecId.recordIdentityM
#print axioms PaperII.Batch8.G.Enc8RecId.recordIdentityM
example : PaperII.Batch8.G.AssemblyPotM := PaperII.Batch8.G.Enc8AsmPot.assemblyPotM
#print axioms PaperII.Batch8.G.Enc8AsmPot.assemblyPotM
example : PaperII.Batch8.G.PathsM := PaperII.Batch8.G.pathsM
#print axioms PaperII.Batch8.G.pathsM
example : PaperII.Batch8.G.BlocksM := PaperII.Batch8.G.blocksM
#print axioms PaperII.Batch8.G.blocksM
example : PaperII.Batch8.G.RoutingM := PaperII.Batch8.G.routingM
#print axioms PaperII.Batch8.G.routingM
example : PaperII.Batch8.G.FinalSumNuM := PaperII.Batch8.G.finalSumNuM
#print axioms PaperII.Batch8.G.finalSumNuM
example : PaperII.Batch8.G.NamingPotM := PaperII.Batch8.G.Enc8Naming.namingPotM
#print axioms PaperII.Batch8.G.Enc8Naming.namingPotM
example : PaperII.Batch8.G.PotEmbedM := PaperII.Batch8.G.Enc8PotEmbed.potEmbedM
#print axioms PaperII.Batch8.G.Enc8PotEmbed.potEmbedM
example : PaperII.Batch8.G.EncBijectionGM := PaperII.Batch8.G.BijG.encBijectionGM
#print axioms PaperII.Batch8.G.BijG.encBijectionGM
example : PaperII.Batch8.G.EncParametersGM := PaperII.Batch8.G.Enc8ParamsG.encParametersGM
#print axioms PaperII.Batch8.G.Enc8ParamsG.encParametersGM
example : PaperII.Batch8.G.EncPayloadGM := PaperII.Batch8.G.Enc8PayloadG.encPayloadGM
#print axioms PaperII.Batch8.G.Enc8PayloadG.encPayloadGM
example : PaperII.Batch8.G.ProofClassesGM := PaperII.Batch8.G.proofClassesGM
#print axioms PaperII.Batch8.G.proofClassesGM
example : PaperII.Batch8.G.RedG.EncReductionExplicit := PaperII.Batch8.G.Enc8RedG.encReductionExplicit
#print axioms PaperII.Batch8.G.Enc8RedG.encReductionExplicit
