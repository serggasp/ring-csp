# Porting notes: formal-math `eth` (Lean 4.33.1) to ring-csp (Lean v4.36.0 and current Mathlib)

**Upstream:** https://github.com/anthropics/formal-math, directory `eth/`, at commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b` (2026-12-02).

**Ported code:** `proof/` holds the import closure of the modules ring-csp uses: `UniformInK.*`,
`CountKSatRate.*` and `CountKSat.*`, plus `ToTuring.Machine.Host`, `ToTuring.Poly.Basic`,
`ToTuring.Lib.List3`, `ToTuring.Lib.Table`, `ToTuring.Lib.Unary` and
`SparsifyWidthK.Thresholds`. In the second round the closure was extended by upstream module
`CountedRoute.Main` (for the bound in m used for the paper's cor:rates). The closure of
`CountedRoute.Main` (which includes the earlier modules) has 808 `.lean` files. `proof/` also keeps
`consequences/CountKSat/EndLemmas.lean` from the first round, which no file here imports any more;
so `proof/` has 809 `.lean` files. With `proof/README.md`, `LICENSE`, `NOTICE` and this file, the
directory has 813 files.

**Unchanged files:**
- `LICENSE`, `NOTICE` and `proof/README.md` are byte-identical to upstream. `NOTICE` mentions
  `paper.pdf`, which is not included here; it is at the upstream location above.
- 744 of the 809 `.lean` files are byte-identical to upstream at the paths given (relative to
  `eth/proof/`).

**Modified files:** 65 files: 18 from the first round (first table) and 47 from the second round
(second table), listed below.
- First round: only proofs were changed; no theorem or definition statement was modified. Second
  round: some statements and definition bodies changed in form only: a name qualification (such as
  `MvPolynomial.coeff_add`, or dot notation `f.coeff m`), or the ring argument of `pderiv` becoming
  implicit (written `pderiv (R := A) i`). These are listed in the second-round section. No statement
  changed in meaning.
- Each file carries the line
  `-- Modified for Lean v4.36 / current Mathlib in ring-csp (proof repairs only).`
  next to its copyright header.
- The list is exactly the set of files that differ from upstream. To reproduce it, diff each file
  of `proof/` against `eth/proof/` at the commit above.

## Modified files and changes

| File (under `proof/`) | Change |
|---|---|
| `machines/ToTuring/Closure/Cases.lean` | `code` is ambiguous in Lean 4.36 (new `_root_.code`); qualified as `TM.code` in `simp` sets. |
| `machines/ToTuring/Lib/List1.lean` | `bif`/`if` simp normal form: in three folds the induction hypothesis no longer fires after `simp`; `rw [List.foldr_cons, ih]` is done first. |
| `machines/ToTuring/Lib/List3.lean` | The same fold repair (`takeWhile`). In `elem`, the `decide` step is given explicitly (`any (decide_eq _ _) hl`), since `fun_prop` fails on `decide` now that `Decidable` is a structure. |
| `machines/ToTuring/Lib/List1b.lean` | `eqStep_poly`: explicit `prodMk (and' _ (decide_eq _ _)) _` instead of `fun_prop` (the `decide` issue). |
| `machines/ToTuring/Lib/Nat1.lean` | `instance : EqT ℕ`: explicit `decide_eq` (the `decide` issue). |
| `machines/ToTuring/Lib/Nat1b.lean` | `testBit`: `Nat.testBit_eq_inth` is no longer in the import closure, so its proof is inlined as a local `have`. `count` and `idxOf`: explicit `decide_eq`, and `ite' (decide_eq ..) ..` (the `decide` issue). |
| `machines/ToTuring/Poly/Sat.lean` | `posZ_polyT`: `PolyT.decide_ltZ` given explicitly (the `decide` issue). |
| `machines/ToTuring/Poly/Decode.lean` | `clauses_polyT`: `PolyT.div` given explicitly. `fun_prop` timed out on `a / (k * w)`, because the candidate `PolyT.div_pow` makes the unifier unfold `k * w =?= ?b ^ ?q`. |
| `consequences/WidthK/Poly/Decode.lean` | The same `PolyT.div` repair. |
| `rates/ClauseBound/Alg/Decode.lean` | The same `PolyT.div` repair. |
| `machines/StepMachines/Prog/GridLoop.lean` | `Finset.prod_le_prod` with a nonnegativity argument is now `Finset.prod_le_prod₀` (3 places). |
| `networks/Groundwork/Grid/Size.lean` | `prod_le_prod` renamed to `prod_le_prod₀` (2 places). |
| `networks/Groundwork/Cross/Bit.lean` | `prod_le_one` renamed to `prod_le_one₀`. |
| `rates/PaddedDescent/Col/Colouring.lean` | `prod_le_prod` renamed to `prod_le_prod₀`. `two_pow_le_exp`: `Real.exp_one_pow` is no longer imported; replaced by `Real.exp_nat_mul`. |
| `rates/PaddedDescent/F/MarkPi.lean` | `card_layP_vset`: `congr 1` now closes the goal; the redundant `ext e; simp [clAt]` was removed. |
| `rates/PaddedDescent/F/Price.lean` | `rho_lt`: `norm_num` no longer evaluates powers above `exponentiation.threshold` (256); `set_option exponentiation.threshold 1000 in norm_num`. |
| `rates/PaddedDescent/Choice.lean` | `decay_aux`, base cases 0 to 2: the same `exponentiation.threshold` repair. |
| `rates/PaddedDescent/Seq.lean` | `Ytop_lower`: `4 ≤ 2^500` is proved via `4 ≤ 2^2` and `Nat.pow_le_pow_right`, avoiding the big power. |

## Second round (CountedRoute.Main closure)

The 47 files below were modified in the second round. Each also carries the marker line
`-- Modified for Lean v4.36 / current Mathlib in ring-csp (proof repairs only).` The "statement form"
changes are listed after the table.

| File (under `proof/`) | Change |
|---|---|
| `machines/Wrap/CodingExists.lean` | `initOf_polyT`: final `fun_prop` replaced by `exact PolyT.prodMk (by fun_prop) h2` (the `decide` issue). |
| `networks/Eight/SecCrossing_Cert.lean` | `fTop_polyT`: `fun_prop` on the list-equality condition of the last `PolyT.ite'` replaced by `PolyT.decide_eq` with explicit `f` and `g`. |
| `networks/Eight/SecCrossing_Fact.lean` | `abs_prodL_le`: `prod_le_one` renamed to `prod_le_one₀`. |
| `networks/Eight/SecCrossing_PiecesAC.lean` | `abs_A_le_choose`: `prod_le_one` renamed to `prod_le_one₀`. |
| `rates/ClauseBound/Alg/CertLevel.lean` | `divZ_polyT`, inner `key`: `fun_prop` replaced by an explicit `PolyT.ite'` term (the `decide` issue). |
| `rates/ClauseBound/Alg/Level.lean` | `abs_value_le` (3 places): `Finset.prod_le_prod` renamed to `Finset.prod_le_prod₀`. |
| `rates/ClauseBound/Grid/Size.lean` | `Finset.prod_le_prod` renamed to `Finset.prod_le_prod₀` (2 places: `abs_prod_le_pow`, `card_labels_le`). |
| `rates/ClauseBound/Inst/CertHalfPart.lean` | `pzF_polyT`: `unfold pzF; fun_prop` replaced by an explicit `PolyT.ite'` (the `decide` issue). |
| `rates/ClauseBound/Inst/CertHalfTab.lean` | `betF_polyT`, `oneT_polyT`, `topF_polyT`: `fun_prop` replaced by explicit `PolyT.ite'` over `PolyT.decide_eq` (the `decide` issue). |
| `rates/ClauseBound/ParityChecks/Approx.lean` | `abs_prod_ev_le`: `Finset.prod_le_one` renamed to `Finset.prod_le_one₀`. |
| `rates/ClauseBound/Part/Lower.lean` | Added the import `public import Mathlib.Analysis.PSeries` (for the root-level `sum_Ioc_inv_sq_le_sub`). No proof or statement change. |
| `rates/CountedToPadded/Compare.lean` | Bare `code` qualified as `TM.code` in 20 proof-body places (ambiguous with `_root_.code`). |
| `rates/CountedRecursion/CliqueReads.lean` | `Net.abs_value_le` (3 places): `Finset.prod_le_prod` renamed to `Finset.prod_le_prod₀`. |
| `rates/CountedRecursion/PatternIs.lean` | `abs_weight_lt`: `Finset.prod_le_prod` renamed to `Finset.prod_le_prod₀`. |
| `rates/ExplicitCost/GroupingCall.lean` | `abs_value_le`, card bound on `piFinset`: `Finset.prod_le_prod` renamed to `Finset.prod_le_prod₀`. |
| `rates/ExplicitCost/SameRuns.lean` | `entrySameRuns`: term-mode proof replaced by a tactic proof (a whnf heartbeat timeout on the large `entryData`). Statement unchanged. |
| `rates/GeneralPieces/DefGenPieces/MayAssume.lean` | `trimV_isPieces`, field `time_top`: `fun_prop` replaced by `PolyT.cond'`, `PolyT.ite'` over `PolyT.decide_eq`, and `ht.comp`. |
| `rates/GeneralPieces/Group/Lemma.lean` | `abs_toInst_merge_le`: `Finset.prod_le_prod` renamed to `Finset.prod_le_prod₀`. |
| `rates/GeneralPieces/GenF/Borel.lean` | Statement form: `pderiv R i` becomes `pderiv i` (ring implicit) in the definition `pdL` and in its lemmas. |
| `rates/GeneralPieces/GenF/Bra.lean` | Statement form: `MvPolynomial.coeff m p` becomes `AddMonoidAlgebra.coeff p m` (in `Lin1`, `coeff_linear_mul`, `coeff_bra` and others); `pderiv S i` becomes `pderiv i` in `pderiv_braW`. New helper `mvCoeff_zero_apply` (proof `rfl`) before `coeff_bra`, replacing `MvPolynomial.coeff_zero m`. |
| `rates/GeneralPieces/GenF/Coeff.lean` | Statement form: `pderiv_lin` uses `pderiv (R := A) i` (ring implicit). |
| `rates/GeneralPieces/GenF/Normal.lean` | Statement form: `pderiv A i`, `pderiv Tv i`, `pderiv S i` become `pderiv i` in `pderiv_rat_smul`, `pderiv_expD_prod`, `pderiv_three`, `der_factor`, `pderiv_Phi_ket`, `pderiv_normal`; the coercion in `pderiv_expD_prod` becomes `(MvPowerSeries.pderiv (R := A) i).toLinearMap.toAddMonoidHom`. |
| `rates/GeneralPieces/GenF/NormalL.lean` | Statement form: `StNeq` and `coeff_add_single` use `pderiv i` (ring implicit). |
| `rates/GeneralPieces/GenF/PDeriv.lean` | Statement form: `pderiv A i` becomes `pderiv (R := A) i` (11 places, statements and proofs). |
| `rates/GeneralPieces/GenF/Y.lean` | Statement form: `pderiv_rat_smul` uses `pderiv i`; `pderiv Tv i` becomes `pderiv (R := Tv) i` in `pderiv_factor`, `pderiv_ket`, `pderiv_xo_outer`, `pderiv_xi_outer`. `set_option maxHeartbeats 400000 in` added before `pderiv_xo_outer` (a whnf timeout at `congr 1`). |
| `rates/GeneralPieces/GenF/Y2.lean` | Statement form: `y0_nil` uses `p.coeff (Multiset.toFinsupp σ)`; `pderiv` ring arguments made `(R := …)` or implicit in `pderiv_prod`, `pderiv_GG_xo`, `pderiv_GG_xi`, `Y2` (`hw'`). |
| `rates/GeneralPieces/GenF/YY.lean` | Statement form: `pderiv Tv (xi rd n)` becomes `pderiv (xi rd n)` in `StY1'`, `StY2`, `stY_of`; `MvPolynomial.coeff` becomes `AddMonoidAlgebra.coeff` with the series first, in the statements `form_eq_sum` and `map_eq_fP` (and their proofs). |
| `rates/GeneralPieces/Half/List.lean` | `coef_op_polyK`, `h3`: `coeff_add` qualified as `MvPolynomial.coeff_add` (proof only). |
| `rates/GeneralPieces/Ring/Basic.lean` | Statement form: `eq_sum_tpow` uses `f.coeff d`. Proofs: `mem_VE_iff` uses `show coef μ (0 : V) = 0 from rfl` (`coeff_zero` is protected and deprecated); `mem_VE_zero` uses `f.coeff 0`. |
| `rates/GeneralPieces/Ring/LemmaQ.lean` | `coeff_add` qualified as `MvPolynomial.coeff_add` (3 places, proofs); `coef_zero` proof is `rfl`. |
| `rates/GeneralPieces/Ring/Op.lean` | `isInt_add`, `isInt_zsmul`: `coeff_add` and `coeff_smul` qualified as `MvPolynomial.…` (proof only). |
| `rates/GeneralPieces/Ring/OpFacts.lean` | Statement form: `op_eq_sum` uses `a.coeff m`. Proofs: `coeff_add`, `coeff_smul` qualified as `MvPolynomial.…`. |
| `rates/GeneralPieces/Ring/Pieces.lean` | `isInt_add`: `coeff_add` qualified as `MvPolynomial.coeff_add` (proof only). |
| `rates/GeneralPieces/Ring/Sizes.lean` | Statement and definition form: `l1` uses `a.coeff m`; `coeff_angle` and `coef_op` use dot notation. Proofs: `coeff_add`, `coeff_smul`, `coeff_monomial`, `coeff_sum`, `coeff_weightedHomogeneousComponent` qualified as `MvPolynomial.…`. |
| `statements/AppHalfPiecesStatement.lean` | Definition form: `coef`, `op`, `IsInt`, `pairing` use dot notation (`f.coeff m`, `a.coeff m`) instead of `coeff m f`, since `MvPolynomial.coeff` is no longer a constant. |
| `threesat/Printed/GroupingEntry.lean` | `abs_prod_le_pow`, `card_settings_le` (2 places): `Finset.prod_le_prod` renamed to `Finset.prod_le_prod₀`. |
| `variables/RecursionToBound/OneOutput.lean` | `clog_facts`: `Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := Δ)` becomes `Nat.pow_pred_clog_lt_self 2 (x := Δ)`, following the lemma's new argument form. |
| `variables/VariableBound/Field/Cert.lean` | `irrS_polyT`: `fun_prop` replaced by explicit `PolyT.decide_eq`, `PolyT.any`, `PolyT.or'`, `PolyT.all`. `two_pow_sD_le`: `Nat.pow_pred_clog_lt_self 2 h1` (new argument form). |
| `variables/VariableBound/Field/Transfer.lean` | `sD_lt`: the extra positional `(by norm_num)` in `Nat.pow_pred_clog_lt_self` removed. |
| `variables/VariableBound/Net/SizeP.lean` | `colD_eq`: the redundant `ext j` and `simp` after `congr 1` removed (no goals left). |
| `variables/VariableBound/Net/Tests.lean` | `sum_length_tst_le'` and `sum_length_tst_node_le`: the redundant `ext e` and `simp` after `congr 1` removed (2 places). |
| `variables/VariableBound/Search/Cert.lean` | `argminD_polyT`: `fun_prop` on `stepD` replaced by explicit `PolyT.ite'` and `PolyT.optionElim`. `roundD_polyT`: final `fun_prop` replaced by `PolyT.ite'` over `PolyT.decide_eq`. |
| `variables/VariableBound/StepParity.lean` | `allEven_le_one`: `prod_le_one` renamed to `prod_le_one₀`. |
| `rates/PaddedDescent/F/ArithMark.lean` | `prof_exponent_le`: `(by set_option exponentiation.threshold 600 in norm_num)` for `3 ≤ 2 ^ 500`. |
| `rates/PaddedDescent/F/ArithStack.lean` | `set_option exponentiation.threshold 600 in` before `nine_size_le` and `mul_size_le` (`48 ≤ 2^500`, `2 ≤ 2^500`). |
| `rates/PaddedDescent/F/MarkSize.lean` | The redundant `ext e` and `simp` after `congr 1` removed (3 places: `sum_length_tst_le`, `sum_length_tst_node_le`, `U_markN_le`). |
| `rates/PiecesCounted/Trimmed.lean` | `afterFirst_polyT`: `fun_prop` fails on `ite` with a `Decidable` condition, so it got new `@[fun_prop] theorem ite_le_polyT` and a new `@[expose] def eqOne` with `@[fun_prop] theorem eqOne_polyT`; the list-equality `if` in the proof is rewritten to `eqOne`. |

**Statement form (same meaning).** These statements or definition bodies changed only in form:
- `pderiv` ring argument: now implicit, so it is written `pderiv (R := A) i` or `pderiv i`. Files:
  `PDeriv`, `Coeff`, `Borel`, `Bra`, `Normal`, `NormalL`, `Y`, `Y2`, `YY`.
- Coefficient notation: `MvPolynomial.coeff` is no longer a constant, so `coeff m p` is written
  `p.coeff m` or `AddMonoidAlgebra.coeff p m` (argument order reversed in `Bra` and `YY`). Files:
  `AppHalfPiecesStatement`, `Bra`, `Y2`, `YY`, `Ring/Basic`, `Ring/OpFacts`, `Ring/Sizes`.
- Name qualifications of protected lemmas (`MvPolynomial.coeff_add`, `MvPolynomial.coeff_smul`, …)
  appear only in proofs, except as listed in the table.

**Helpers and options added in the second round.**
- `@[fun_prop]` lemmas `ite_le_polyT` and `eqOne_polyT`, and the definition `eqOne`, in
  `PiecesCounted/Trimmed.lean`.
- `mvCoeff_zero_apply` in `GenF/Bra.lean`.
- `set_option maxHeartbeats 400000 in` before `pderiv_xo_outer` in `GenF/Y.lean`.
- `set_option exponentiation.threshold 600 in` in `PaddedDescent/F/ArithStack.lean` (2 places) and
  `PaddedDescent/F/ArithMark.lean` (1 place).
- The import `Mathlib.Analysis.PSeries` in `ClauseBound/Part/Lower.lean`.

## Build integration

`lakefile.toml` of ring-csp declares the upstream `lean_lib`s (`EthStatements`, …, with the same
`srcDir`s and globs below `External/FormalMathEth/proof/`) and the options
`autoImplicit = false` and `relaxedAutoImplicit = false`. The upstream option
`exponentiation.threshold`, unknown to Lean 4.36, was dropped; the three files above that need it
set it locally.
