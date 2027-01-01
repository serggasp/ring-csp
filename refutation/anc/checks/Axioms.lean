import RingCSP
import RingCSP.TM
import RingCSP.Alg
import RingCSP.Front
import RingCSP.AlgSize
import RingCSP.Main
import RingCSP.Group2
import RingCSP.Prog
import RingCSP.Group3.CorBoolean
import CountedRoute.Main
import RingCSP.RA.CorRatesA
import RingCSP.Group3W.CorWeighted
import RingCSP.Group3W.CorWide
import RingCSP.Unif.UKSqrt
import RingCSP.Unif.UKRate
import RingCSP.Unif.UKEps
import RingCSP.Unif.UKBounded
import RingCSP.Unif.UKTensor
import RingCSP.Unif.UKStructured
import RingCSP.Value.CorValue
open RingCSP RingCSP.SLP
#print axioms runFrom_append
#print axioms getD_runFrom
#print axioms runFrom_shift
#print axioms runSLP_append_shift
#print axioms Computes.binop_add
#print axioms Computes.binop_mul
#print axioms Computes.unop_neg
#print axioms computes_sumProg
#print axioms computes_prodProg
#print axioms length_sumProg
#print axioms Expr.compile_spec
#print axioms Computes.append_expr
#print axioms length_bruteForce
#print axioms computes_bruteForce
#print axioms bruteForce_computesWithin_exact
#print axioms sum_width_le_totalWidth
#print axioms m_le_totalWidth
#print axioms bruteForce_computesWithin
-- Stage 2: thm:rcsp
open RingCSP.Rcsp in
#print axioms thm_rcsp
#print axioms RingCSP.Rcsp.general
#print axioms RingCSP.Rcsp.general_arith
#print axioms RingCSP.Rcsp.achievable_seq
#print axioms RingCSP.Rcsp.amplify
#print axioms RingCSP.Rcsp.achievable_half
#print axioms RingCSP.Rcsp.cost_Z_grouped
#print axioms RingCSP.Rcsp.cost_Z_of_achievable
#print axioms RingCSP.Rcsp.RT.Z_rtGI
#print axioms RingCSP.Rcsp.OCost.toSpec
#print axioms RingCSP.Rcsp.OCost.subst
-- Stage 3a: prop:rcsp-rate
#print axioms RingCSP.Rcsp.thm_rcsp_rate
-- Stage 3b-I: thm:rcsp-sqrt conditional on lem:pieces (PiecesSpec), and the partition bounds
#print axioms RingCSP.Rcsp.thm_rcsp_sqrt_of_pieces
#print axioms RingCSP.Rcsp.achievableS_seq
#print axioms RingCSP.Rcsp.amplifyS
#print axioms RingCSP.Rcsp.general_S
#print axioms RingCSP.Rcsp.hr_upper
#print axioms RingCSP.Rcsp.hr_lower
#print axioms RingCSP.Rcsp.pieces_rank
#print axioms RingCSP.Rcsp.pieces_spec
#print axioms RingCSP.Rcsp.thm_rcsp_sqrt
#print axioms RingCSP.TM.tm2_single_tape
#print axioms RingCSP.TM.countsWithin_of_tm2
#print axioms RingCSP.Alg.CG.cmerge_Z
#print axioms RingCSP.Alg.CG_exp_Z
#print axioms RingCSP.Alg.ZC_piece_eq_ZNF
#print axioms RingCSP.Alg.ZNF_eq_sum_sigma
#print axioms RingCSP.Alg.CG_rt_Z_eq_partitionFn
#print axioms RingCSP.Alg.TreeSpec.valF_root_eq_mean
#print axioms RingCSP.Front.decodeWord_encode
#print axioms RingCSP.Front.countSat_eq_val
#print axioms RingCSP.Front.RCNF.numSat_eq_CG_rt_compress
#print axioms RingCSP.Alg.rcsp_correct
#print axioms RingCSP.Alg.rcsp_correct_val
#print axioms RingCSP.Alg.heightOK_all
#print axioms RingCSP.Alg.height_rootJ
#print axioms RingCSP.Alg.TreeSpec.evalM_runs
#print axioms RingCSP.Alg.TreeSpec.evalM_size_le
#print axioms RingCSP.Alg.TreeSpec.evalM_isPolyT
#print axioms RingCSP.Alg.tach_all
#print axioms RingCSP.Alg.tsz_rootJ_explicit
#print axioms RingCSP.Alg.tsz_leafRoot_rate
#print axioms RingCSP.Alg.tsz_leafRoot_rate_k
#print axioms RingCSP.Alg.tsz_leafRoot_nil
#print axioms RingCSP.Alg.nodeBits_leafRoot
#print axioms RingCSP.Alg.evalM_size_leafRoot
#print axioms RingCSP.Alg.rcsp_evalM_isPolyT
#print axioms RingCSP.Alg.leafM_runs
#print axioms RingCSP.Alg.leafM_isPolyT
#print axioms RingCSP.Main.mainM_runs
#print axioms RingCSP.Main.mainM_isPolyT
#print axioms RingCSP.Main.mainM_singleTape
#print axioms RingCSP.Main.const_time
#print axioms RingCSP.Main.uniform_time
#print axioms RingCSP.Main.corMainCount
#print axioms RingCSP.Main.ethFalse
#print axioms RingCSP.Main.corRatesUniform
#print axioms RingCSP.Group2.cor_bounded
#print axioms RingCSP.Group2.cor_tensor
#print axioms RingCSP.Group2.cor_structured
#print axioms RingCSP.Group2.cor_genfun
#print axioms RingCSP.Prog.thm_rcsp_p
#print axioms RingCSP.Prog.thm_rcsp_rate_p
#print axioms RingCSP.Prog.thm_rcsp_sqrt_p
#print axioms RingCSP.Prog.cor_bounded_p
#print axioms RingCSP.Prog.cor_tensor_p
#print axioms RingCSP.Prog.cor_structured_p
#print axioms RingCSP.Prog.Bit.cor_genfun_bit
#print axioms RingCSP.Group3.cor_boolean
#print axioms CountedRoute.boundInMHolds
#print axioms RingCSP.RA.cor_rates_a
#print axioms RingCSP.Group3W.cor_weighted
#print axioms RingCSP.Group3W.cor_weighted_model_count
#print axioms RingCSP.Group3W.cor_wide

#print axioms RingCSP.Unif.thmRcspSqrtU
#print axioms RingCSP.Unif.thmRcspU
#print axioms RingCSP.Unif.thmRcspRateU
#print axioms RingCSP.Unif.corBoundedU
#print axioms RingCSP.Unif.corTensorU
#print axioms RingCSP.Unif.corStructuredU
#print axioms RingCSP.Value.cor_value
