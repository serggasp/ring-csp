import RingCSP.Space.SpaceMain
import RingCSP.A3.NecUpper
import RingCSP.A3.NecLower
import RingCSP.A3.NecLowerC
import RingCSP.A3.NecLowerW
import RingCSP.A3.NecLowerProg
import RingCSP.A3.CostTime
import RingCSP.A3.CostCall
import RingCSP.A3.Recovery
import RingCSP.A3.RecRun
import RingCSP.A3.GroupBalI
import RingCSP.A3.GroupBalW
import RingCSP.A3.SumSquares
import RingCSP.A3.SumSquaresPack
import RingCSP.A3.SumSquaresPolylog
import RingCSP.A3.SumSquaresRateExpl
import RingCSP.A3.SqRings
import RingCSP.A3.SqComplex
import RingCSP.A3.SqRateH
import RingCSP.A3.SosPolylogOfU
import RingCSP.A3.PartLowerThm
import RingCSP.A3.PartLowerWeakU
import RingCSP.A3.LargeConstraints
import RingCSP.Chrom.CorChromatic
import RingCSP.Cont.ThmSetCover
import RingCSP.Cont.ThmPacking
import RingCSP.Cont.ThmTsp
import RingCSP.Cont.ThmSubsetCycles
import RingCSP.Costs.CorCosts
import RingCSP.Costs.CorLinSparsify
import RingCSP.Costs.CorLinSparse
import RingCSP.WR.ThmWeightedRate
import RingCSP.WR.CorLinearRate
import RingCSP.Par.Uncond

-- Round 3. Expected: only `propext`, `Classical.choice`, `Quot.sound`.

-- RingCSPSpecSpace (prop:space)
#print axioms RingCSP.Space.spaceRcspSqrt
#print axioms RingCSP.Space.spaceRcsp
#print axioms RingCSP.Space.spaceRcspRate

-- RingCSPSpecA3
#print axioms RingCSP.A3.rem_necessary_upper
#print axioms RingCSP.A3.rem_necessary_lower
#print axioms RingCSP.A3.rem_necessary_lower_c
#print axioms RingCSP.A3.rem_necessary_lower_w
#print axioms RingCSP.A3.rem_necessary_lower_prog
#print axioms RingCSP.A3.rem_cost_time
#print axioms RingCSP.A3.rem_cost_call
#print axioms RingCSP.A3.lem_recovery_hom
#print axioms RingCSP.A3.lem_recovery_coeff
#print axioms RingCSP.A3.lem_recovery_lift
#print axioms RingCSP.A3.lem_recovery_cost
#print axioms RingCSP.A3.lem_recovery_run
#print axioms RingCSP.A3.lem_recovery
#print axioms RingCSP.A3.lem_grouping_balanced_w
#print axioms RingCSP.A3.lem_grouping_balanced
#print axioms RingCSP.A3.thm_sum_squares
#print axioms RingCSP.A3.sos_all_rings
#print axioms RingCSP.A3.sos_complex
#print axioms RingCSP.A3.rem_pieces_count
#print axioms RingCSP.A3.sos_bound_rate
#print axioms RingCSP.A3.thm_sum_squares_pack
#print axioms RingCSP.A3.cor_large_constraints
#print axioms RingCSP.A3.thm_part_lower
#print axioms RingCSP.A3.sos_polylog_of
#print axioms RingCSP.A3.thm_sum_squares_polylog
#print axioms RingCSP.A3.thm_part_lower_weak
#print axioms RingCSP.A3.thm_sum_squares_rate_explicit

-- RingCSPSpecChrom
#print axioms RingCSP.Chrom.cor_chromatic

-- RingCSPSpecCont
#print axioms RingCSP.Cont.SC.thm_setcover
#print axioms RingCSP.Cont.Pack.thm_packing
#print axioms RingCSP.Cont.TM.thm_tsp
#print axioms RingCSP.Cont.Y.thm_subset_cycles

-- RingCSPSpecCosts
#print axioms RingCSP.Costs.cor_costs
#print axioms RingCSP.Costs.cor_linear_sparsify
#print axioms RingCSP.Costs.Lin.cor_linear_sparse_bit

-- RingCSPSpecWRate
#print axioms RingCSP.WR.thm_weighted_rate
#print axioms RingCSP.WR.Lin.cor_linear_rate

-- RingCSPSpecParity
#print axioms RingCSP.Par.cor_parity_isolation'
#print axioms RingCSP.Par.cor_connected'
