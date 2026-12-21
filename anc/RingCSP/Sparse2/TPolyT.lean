module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Sparse2.PSPolyT
public import RingCSP.Sparse2.PPPolyT
public import RingCSP.Sparse2.LMPolyT
public import RingCSP.WFree.PtPolyT
public import RingCSP.Cont.PMPolyT

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

open Groundwork.PolyT

/-! ## Lists and bounds (copies of the private helpers of `RingCSP.Cont.PMStepPolyT`) -/

theorem TPolyT_foldrMax {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).foldr max 0 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  refine foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (by fun_prop)
    ⟨b, hb, fun x c e he => ?_⟩
  have := hfb x e he
  rcases le_total e c with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem TPolyT_freshL {α : Type} [Enc α] {S : α → List (List ℕ)} (hS : PolyT S) :
    PolyT fun x => freshL (S x) := by
  unfold freshL
  exact add (TPolyT_foldrMax (flatten hS)) (const 1)

theorem TPolyT_pbound (d : ℕ) {α : Type} [Enc α] {S : α → List (List ℕ)} (hS : PolyT S) :
    PolyT fun x => pbound d (S x) := by
  unfold pbound
  exact add (add (TPolyT_freshL hS) (mul (const d) (length hS))) (const d)

theorem TPolyT_psetsL (d : ℕ) {α : Type} [Enc α] {S : α → List (List ℕ)} (hS : PolyT S) :
    PolyT fun x => psetsL d (S x) := by
  unfold psetsL padL
  have hS' : PolyT fun p : α × ℕ => (S p.1).getD p.2 [] :=
    getD (by fun_prop) (by fun_prop) (const [])
  have hf : PolyT fun p : α × ℕ => (S p.1).getD p.2 [] ++
      (List.range (d - ((S p.1).getD p.2 []).length)).map
        fun t => freshL (S p.1) + d * p.2 + t := by
    refine append hS' (map (f := fun (p : α × ℕ) t => freshL (S p.1) + d * p.2 + t) ?_
      (range (Unary.of_le (Unary.const d) (sub (const d) (length hS')) fun _ => Nat.sub_le _ _)))
    exact add (add ((TPolyT_freshL hS).comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop))
      (by fun_prop)) (by fun_prop)
  exact map hf (range (Unary.of_length hS))

theorem TPolyT_wtL_of {α : Type} [Enc α] {w Q : α → List ℕ} (hw : PolyT w) (hQ : PolyT Q) :
    PolyT fun x => wtL (w x) (Q x) := by
  unfold wtL
  exact sum (map (f := fun x (i : ℕ) => (w x).getD i 0) (by fun_prop) hQ)

theorem TPolyT_bigBL : PolyT fun p : PI × List ℕ => bigBL (piWt p.1) p.2 := by
  unfold bigBL
  exact add (TPolyT_wtL_of (by unfold piWt; fun_prop) (by fun_prop)) (const 1)

theorem TPolyT_bTarget {α : Type} [Enc α] {k : α → ℕ} (hk : PolyT k) :
    PolyT fun x => bTarget (k x) := by
  have h : PolyT fun x => Nat.log2 (k x + 2) * (Nat.log2 (Nat.log2 (k x + 4)) + 1) ^ 2 :=
    mul (log2' (add hk (const 2))) (pow_const (add (log2' (log2' (add hk (const 4)))) (const 1)) 2)
  refine h.congr fun x => ?_
  simp only [bTarget, Nat.log2_eq_log_two]

theorem TPolyT_bTarget_le (k : ℕ) :
    bTarget k + 1 ≤ Nat.size (k + 4) * (Nat.size (k + 4) * Nat.size (k + 4)) + 1 := by
  unfold bTarget
  have hs : Nat.log 2 (k + 4) < Nat.size (k + 4) :=
    Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))
  have h1 : Nat.log 2 (k + 2) ≤ Nat.size (k + 4) :=
    ((Nat.log_mono_right (by omega)).trans hs.le)
  have h2 : Nat.log 2 (Nat.log 2 (k + 4)) + 1 ≤ Nat.size (k + 4) := by
    have := Nat.log_le_self 2 (Nat.log 2 (k + 4))
    omega
  have := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
  have e : Nat.size (k + 4) ^ 2 = Nat.size (k + 4) * Nat.size (k + 4) := by ring
  rw [e] at this
  omega

theorem TPolyT_bTarget_unary {α : Type} [Enc α] {k : α → ℕ} (hk : PolyT k) :
    Unary fun x => bTarget (k x) + 1 := by
  have hs : Unary fun x => Nat.size (k x + 4) :=
    (Unary.of_length (bits (f := fun x => k x + 4) (by fun_prop))).congr
      fun x => by dsimp only; rw [Nat.size_eq_bits_len]
  refine Unary.of_le (Unary.add (Unary.mul hs (Unary.mul hs hs)) (Unary.const 1))
    (add (TPolyT_bTarget hk) (const 1)) fun x => TPolyT_bTarget_le (k x)

theorem TPolyT_bParL (d : ℕ) {α : Type} [Enc α] {k : α → ℕ} (hk : PolyT k) :
    PolyT fun x => bParL d (k x) := by
  unfold bParL
  have hb : PolyT fun p : α × ℕ => bTarget (k p.1) :=
    TPolyT_bTarget (k := fun p : α × ℕ => k p.1) (by fun_prop)
  refine max' (const 2) (optionGetD (find? ?_ (range (TPolyT_bTarget_unary hk))) (const 0))
  exact decide_or (decide_le hb (pow_const (by fun_prop) _)) (decide_le hb (by fun_prop))

/-! ## Preparation of the instance -/

/-- The prepared instance from a compressed tuple (`tpInst` through `pkPrep`). -/
def TPolyT_instP (d : ℕ) (s : SCT) : PI :=
  (pbound d s.2.2.1, s.2.1, (psetsL d s.2.2.1).map (fun A => A.map (· + 1)), s.2.2.2)

theorem TPolyT_instP_poly (d : ℕ) : PolyT (TPolyT_instP d) := by
  unfold TPolyT_instP
  have hS : PolyT fun s : SCT => s.2.2.1 := by fun_prop
  have hP : PolyT fun s : SCT => psetsL d s.2.2.1 := TPolyT_psetsL d hS
  refine prodMk (TPolyT_pbound d hS) (prodMk (by fun_prop) (prodMk ?_ (by fun_prop)))
  exact map (f := fun (s : SCT) (A : List ℕ) => A.map (· + 1))
    (by fun_prop) hP

/-- The packing input of a word, through `pkPrep`. -/
theorem TPolyT_packIn (d : ℕ) : PolyT (tpPackIn d) := by
  have hp := pkPrep_decSC_polyT
  have h1 : PolyT fun x : List Bool => (pkPrep (decSC x)).1 := by fun_prop
  have h2 : PolyT fun x : List Bool => TPolyT_instP d (pkPrep (decSC x)) :=
    (TPolyT_instP_poly d).comp hp
  exact (prodMk h1 h2).congr fun x => rfl

/-- The packing input of a coverage word, through `covPrep`. -/
theorem TPolyT_covIn (d : ℕ) : PolyT (tpCovIn d) := by
  have hc := covPrep_polyT d
  have h1 : PolyT fun x : List Bool => (covPrep d x).1 := by fun_prop
  have h2 : PolyT fun x : List Bool => TPolyT_instP d (covPrep d x) :=
    (TPolyT_instP_poly d).comp hc
  exact (prodMk h1 h2).congr fun x => rfl

/-! ## Pads, ranges and the choice of `ρ` -/

theorem TPolyT_padLen (d : ℕ) : PolyT fun m : ℕ => tpPadLen d m := by
  unfold tpPadLen psPadLen psN
  have hc : PolyT fun m : ℕ => Nat.clog 2 ((d * m) ^ 2) :=
    PPPolyT_clog (n := fun m : ℕ => (d * m) ^ 2) (by fun_prop)
  fun_prop

theorem TPolyT_rangeP : PolyT fun q : List Unit × ℕ => rangeP q.1 q.2 := by
  have hU : Unary fun q : List Unit × ℕ => min q.2 q.1.length :=
    Unary.of_le (Unary.of_length (w := fun q : List Unit × ℕ => q.1) (by fun_prop))
      (by fun_prop) fun q => min_le_right _ _
  have h : PolyT fun q : List Unit × ℕ => (List.range (min q.2 q.1.length)).map (· + 1) :=
    map (f := fun (_ : List Unit × ℕ) (i : ℕ) => i + 1) (by fun_prop) (range hU)
  refine h.congr fun q => ?_
  unfold rangeP
  have hl : (List.range' 0 (min q.2 q.1.length)).length ≤ (q.1.take q.2).length := by simp
  have key := List.map_snd_zip (l₁ := q.1.take q.2) (l₂ := List.range' 0 (min q.2 q.1.length)) hl
  rw [List.zipIdx_eq_zip_range', List.range_eq_range']
  rw [show (q.1.take q.2).length = min q.2 q.1.length by simp]
  conv_rhs => rw [show (fun p : Unit × ℕ => p.2 + 1) = (fun x => x + 1) ∘ Prod.snd from rfl]
  rw [← List.map_map, key]

theorem TPolyT_tpRho : PolyT fun q : ℕ × ℕ × ℕ => tpRho q.1 q.2.1 q.2.2 := by
  have hc : PolyT fun q : ℕ × ℕ × ℕ => Nat.clog 2 (q.1 * q.2.2) :=
    PPPolyT_clog (n := fun q : ℕ × ℕ × ℕ => q.1 * q.2.2) (by fun_prop)
  have hdiv : PolyT fun q : ℕ × ℕ × ℕ => q.2.2 / q.2.1 := div (by fun_prop) (by fun_prop)
  exact max' hdiv hc

theorem TPolyT_tpSmall : PolyT fun q : ℕ × ℕ × ℕ => tpSmall q.1 q.2.1 q.2.2 := by
  have h2 : PolyT fun q : ℕ × ℕ × ℕ => 2 * tpRho q.1 q.2.1 q.2.2 :=
    mul (const 2) TPolyT_tpRho
  exact PolyT.decide_lt (by fun_prop) h2

/-! ## The family evaluator -/

theorem TPolyT_famB : PolyT fun x : (PI × ℕ) × List ℕ => tpFamB x.1.1 x.1.2 x.2 := by
  have hz : PolyT fun x : (PI × ℕ) × List ℕ =>
      (((((0, 0, piSets x.1.1, piWt x.1.1), ([] : List Unit)), x.1.2), [x.2]), (0 : ℕ)) := by
    unfold piSets piWt
    fun_prop
  exact (famB_polyT.comp hz).congr fun x => rfl

theorem TPolyT_famEv_hf : PolyT fun p : ((PI × ℕ) × List ℕ) × ℕ =>
      (tpFamB p.1.1.1 p.1.1.2 p.1.2, p.2 + p.1.1.2 * bigBL (piWt p.1.1.1) p.1.2) := by
  have hF : PolyT fun p : ((PI × ℕ) × List ℕ) × ℕ => tpFamB p.1.1.1 p.1.1.2 p.1.2 :=
    TPolyT_famB.comp (g := fun p : ((PI × ℕ) × List ℕ) × ℕ => ((p.1.1.1, p.1.1.2), p.1.2)) (by fun_prop)
  have hB : PolyT fun p : ((PI × ℕ) × List ℕ) × ℕ => bigBL (piWt p.1.1.1) p.1.2 :=
    TPolyT_bigBL.comp (g := fun p : ((PI × ℕ) × List ℕ) × ℕ => (p.1.1.1, p.1.2)) (by fun_prop)
  exact prodMk hF (by fun_prop)

theorem TPolyT_famEvM (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (famEvM c1 cp x0)) := by
  obtain ⟨hE⟩ := engPtM_isPolyT c1 cp x0 hx htab tabEv tabEv_polyT
  have hM : IsPolyT (Stepped.mapIn (fun p : ((PI × ℕ) × List ℕ) × ℕ =>
      (tpFamB p.1.1.1 p.1.1.2 p.1.2, p.2 + p.1.1.2 * bigBL (piWt p.1.1.1) p.1.2))
      (engPtM c1 cp x0 tabEv)) := IsPolyT.mapIn TPolyT_famEv_hf
  have hN : PolyT fun z : (PI × ℕ) × List ℕ => bigBL (piWt z.1.1) z.2 :=
    TPolyT_bigBL.comp (g := fun z : (PI × ℕ) × List ℕ => (z.1.1, z.2)) (by fun_prop)
  have hg : PolyT fun p : Option ℕ × ℕ × ℕ => (if p.2.2 = 0 then p.1 else some p.2.1) :=
    ite' (c := fun p : Option ℕ × ℕ × ℕ => p.2.2 = 0)
      (PolyT.decide_eq (by fun_prop) (PolyT.const 0)) (by fun_prop) (PolyT.some' (by fun_prop))
  unfold famEvM
  exact ⟨IsPolyT.foldRange hN hg (PolyT.const none)⟩

/-- The body of the sparse case is `IsPolyT`. -/
theorem TPolyT_famBodyB (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (famBodyB c1 cp x0)) := by
  obtain ⟨hF⟩ := TPolyT_famEvM c1 cp x0 hx htab
  have hf : PolyT fun p : PSC (Option ℕ) × List ℕ => ((psI p.1.1, psJ p.1.1), p.2) := by
    unfold psI psJ
    fun_prop
  unfold famBodyB
  exact ⟨IsPolyT.mapIn hf⟩

/-! ## The small case and the sparse case -/

set_option maxHeartbeats 2000000 in
theorem TPolyT_ppCtx : PolyT fun p : (TJ × ℕ) × ℕ => tpPpCtx p.1.1 p.1.2 p.2 := by
  unfold tpPpCtx tcPad tcI tcD tjJ tcPn imgInst psN hashP piSets piWt piW
  fun_prop

theorem TPolyT_optMapW : PolyT fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
    r.2.map (wtL (piWt (tcI r.1.1.1.1))) := by
  have hW : PolyT fun p : (((TJ × ℕ) × ℕ) × Option (List ℕ)) × List ℕ =>
      wtL (piWt (tcI p.1.1.1.1.1)) p.2 :=
    TPolyT_wtL_of (w := fun p : (((TJ × ℕ) × ℕ) × Option (List ℕ)) × List ℕ => piWt (tcI p.1.1.1.1.1))
      (Q := fun p => p.2) (by unfold piWt tcI; fun_prop) (by fun_prop)
  have h := optionElim (o := fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) => r.2)
    (d := fun _ => (none : Option ℕ))
    (f := fun r (Q : List ℕ) => some (wtL (piWt (tcI r.1.1.1.1)) Q))
    (by fun_prop) (PolyT.const none) (PolyT.some' hW)
  exact h.congr fun r => by rcases r with ⟨_, _ | Q⟩ <;> rfl

theorem TPolyT_optMaxPair : PolyT fun p : Option ℕ × Option ℕ => optMax p.1 p.2 := by
  have h : PolyT fun p : Option ℕ × Option ℕ =>
      p.1.elim p.2 (fun a => some (p.2.elim a (fun b => max a b))) := by
    refine optionElim (by fun_prop) (by fun_prop) ?_
    exact some' (optionElim (by fun_prop) (by fun_prop) (by fun_prop))
  refine h.congr fun p => ?_
  rcases p with ⟨_ | a, _ | b⟩ <;> rfl

theorem TPolyT_small : Nonempty (IsPolyT tpSmallM) := by
  obtain ⟨hP⟩ := PPPolyT_ppM
  have hf : PolyT fun p : (TJ × ℕ) × ℕ => (tpPpCtx p.1.1 p.1.2 p.2, tjJ p.1.1,
      rangeP (tcPad p.1.1.1) (psN (tcD p.1.1.1) (tjJ p.1.1))) := by
    have hN : PolyT fun p : (TJ × ℕ) × ℕ => psN (tcD p.1.1.1) (tjJ p.1.1) := by
      unfold psN tcD tjJ; fun_prop
    have hR : PolyT fun p : (TJ × ℕ) × ℕ => rangeP (tcPad p.1.1.1) (psN (tcD p.1.1.1) (tjJ p.1.1)) :=
      TPolyT_rangeP.comp (g := fun p : (TJ × ℕ) × ℕ => (tcPad p.1.1.1, psN (tcD p.1.1.1) (tjJ p.1.1)))
        (by unfold tcPad; fun_prop)
    exact prodMk TPolyT_ppCtx (prodMk (by unfold tjJ; fun_prop) hR)
  have hM : IsPolyT (Stepped.mapIn (fun p : (TJ × ℕ) × ℕ => (tpPpCtx p.1.1 p.1.2 p.2, tjJ p.1.1,
      rangeP (tcPad p.1.1.1) (psN (tcD p.1.1.1) (tjJ p.1.1)))) ppM) := IsPolyT.mapIn hf
  have hO : IsPolyT (Stepped.ofFun fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
      r.2.map (wtL (piWt (tcI r.1.1.1.1)))) := IsPolyT.ofFun TPolyT_optMapW
  have hB : IsPolyT (Stepped.bind (Stepped.mapIn (fun p : (TJ × ℕ) × ℕ => (tpPpCtx p.1.1 p.1.2 p.2, tjJ p.1.1,
      rangeP (tcPad p.1.1.1) (psN (tcD p.1.1.1) (tjJ p.1.1)))) ppM)
      (Stepped.ofFun fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
        r.2.map (wtL (piWt (tcI r.1.1.1.1))))) := IsPolyT.bind
  have hN : PolyT fun q : TJ × ℕ => (tcPn q.1.1 - 1) * tcPn q.1.1 := by
    unfold tcPn; fun_prop
  have hg : PolyT fun p : Option ℕ × ℕ × Option ℕ => optMax p.1 p.2.2 :=
    TPolyT_optMaxPair.comp (g := fun p : Option ℕ × ℕ × Option ℕ => (p.1, p.2.2)) (by fun_prop)
  unfold tpSmallM
  exact ⟨IsPolyT.foldRange hN hg (PolyT.const none)⟩

theorem TPolyT_sparse (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (tpSparseM c1 cp x0)) := by
  obtain ⟨hF⟩ := LMPolyT_fieldM
  obtain ⟨hB⟩ := TPolyT_famBodyB c1 cp x0 hx htab
  obtain ⟨hPS⟩ := PSPolyT_fold (famBodyB c1 cp x0) (g := optMax) TPolyT_optMaxPair
  have hf1 : PolyT fun q : TJ × ℕ => (tcPad q.1.1, lMu (psN (tcD q.1.1) (tjJ q.1))
      (tcD q.1.1 * tpRho (tcD q.1.1) (tcB q.1.1) (tjJ q.1))) := by
    have hD : PolyT fun q : TJ × ℕ => tcD q.1.1 := by unfold tcD; fun_prop
    have hJ : PolyT fun q : TJ × ℕ => tjJ q.1 := by unfold tjJ; fun_prop
    have hB : PolyT fun q : TJ × ℕ => tcB q.1.1 := by unfold tcB; fun_prop
    have hN : PolyT fun q : TJ × ℕ => psN (tcD q.1.1) (tjJ q.1) := by
      unfold psN; exact pow_const (mul hD hJ) 2
    have hc : PolyT fun q : TJ × ℕ => Nat.clog 2 (psN (tcD q.1.1) (tjJ q.1)) :=
      PPPolyT_clog hN
    have hR : PolyT fun q : TJ × ℕ => tpRho (tcD q.1.1) (tcB q.1.1) (tjJ q.1) :=
      TPolyT_tpRho.comp (g := fun q : TJ × ℕ => (tcD q.1.1, tcB q.1.1, tjJ q.1)) (by fun_prop)
    unfold lMu
    exact prodMk (by unfold tcPad; fun_prop) (add hc (mul (const 2) (mul hD hR)))
  have hM1 : IsPolyT (Stepped.mapIn (fun q : TJ × ℕ => (tcPad q.1.1, lMu (psN (tcD q.1.1) (tjJ q.1))
      (tcD q.1.1 * tpRho (tcD q.1.1) (tcB q.1.1) (tjJ q.1)))) fieldM) := IsPolyT.mapIn hf1
  have hf2 : PolyT fun q : (TJ × ℕ) × List Bool => (tpPSD q.1.1 q.1.2 q.2, (none : Option ℕ)) := by
    have hR : PolyT fun q : (TJ × ℕ) × List Bool => tpRho (tcD q.1.1.1) (tcB q.1.1.1) (tjJ q.1.1) :=
      TPolyT_tpRho.comp (g := fun q : (TJ × ℕ) × List Bool => (tcD q.1.1.1, tcB q.1.1.1, tjJ q.1.1))
        (by unfold tcD tcB tjJ; fun_prop)
    have c1' : PolyT fun q : (TJ × ℕ) × List Bool => tcPad q.1.1.1 := by unfold tcPad; fun_prop
    have c2' : PolyT fun q : (TJ × ℕ) × List Bool => tcI q.1.1.1 := by unfold tcI; fun_prop
    have c3' : PolyT fun q : (TJ × ℕ) × List Bool => tcD q.1.1.1 := by unfold tcD; fun_prop
    have c4' : PolyT fun q : (TJ × ℕ) × List Bool => tjJ q.1.1 := by unfold tjJ; fun_prop
    have c6' : PolyT fun q : (TJ × ℕ) × List Bool => tcPn q.1.1.1 := by unfold tcPn; fun_prop
    have c7' : PolyT fun q : (TJ × ℕ) × List Bool => q.1.2 := by fun_prop
    have c8' : PolyT fun q : (TJ × ℕ) × List Bool => q.2 := by fun_prop
    have h8 : PolyT fun q : (TJ × ℕ) × List Bool => (tcPad q.1.1.1, tcI q.1.1.1, tcD q.1.1.1,
        tjJ q.1.1, tpRho (tcD q.1.1.1) (tcB q.1.1.1) (tjJ q.1.1), tcPn q.1.1.1, q.1.2, q.2) :=
      prodMk c1' (prodMk c2' (prodMk c3' (prodMk c4' (prodMk hR (prodMk c6' (prodMk c7' c8'))))))
    exact (prodMk h8 (const none)).congr fun q => rfl
  have hM2 : IsPolyT (Stepped.mapIn (fun q : (TJ × ℕ) × List Bool => (tpPSD q.1.1 q.1.2 q.2,
      (none : Option ℕ))) (psFoldM (famBodyB c1 cp x0) optMax)) := IsPolyT.mapIn hf2
  unfold tpSparseM
  exact ⟨IsPolyT.bind⟩

theorem TPolyT_jm (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (tpJM c1 cp x0)) := by
  obtain ⟨hS⟩ := TPolyT_small
  obtain ⟨hSp⟩ := TPolyT_sparse c1 cp x0 hx htab
  obtain ⟨hPr⟩ := primeFromM_isPolyT
  have hf : PolyT fun z : TJ => psN (tcD z.1) (tjJ z) + 1 := by
    unfold psN tcD tjJ; fun_prop
  have hM : IsPolyT (Stepped.mapIn (fun z : TJ => psN (tcD z.1) (tjJ z) + 1) primeFromM) :=
    IsPolyT.mapIn hf
  have hT : PolyT fun q : TJ × ℕ => tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) :=
    TPolyT_tpSmall.comp (g := fun q : TJ × ℕ => (tcD q.1.1, tcB q.1.1, tjJ q.1))
      (by unfold tcD tcB tjJ; fun_prop)
  have hc : PolyT fun q : TJ × ℕ => decide (tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) = true) :=
    PolyT.decide_eq hT (PolyT.const true)
  have hsel : PolyT fun q : TJ × ℕ =>
      (if tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) then (Sum.inl q : (TJ × ℕ) ⊕ (TJ × ℕ))
        else Sum.inr q) :=
    ite' (c := fun q : TJ × ℕ => tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) = true) hc
      (PolyT.inl' (by fun_prop)) (PolyT.inr' (by fun_prop))
  have hBr : IsPolyT (Stepped.branch (fun q : TJ × ℕ =>
      (if tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) then (Sum.inl q : (TJ × ℕ) ⊕ (TJ × ℕ))
        else Sum.inr q)) tpSmallM (tpSparseM c1 cp x0)) := IsPolyT.branch hsel
  unfold tpJM
  exact ⟨IsPolyT.bind⟩

theorem TPolyT_core (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (tpCoreM c1 cp x0)) := by
  obtain ⟨hJ⟩ := TPolyT_jm c1 cp x0 hx htab
  have hN : PolyT fun z : TC => min (tcK z) (piSets (tcI z)).length := by
    unfold tcK tcI piSets; fun_prop
  have hg : PolyT fun p : ℕ × ℕ × Option ℕ => max p.1 (p.2.2.getD 0) := by fun_prop
  unfold tpCoreM
  exact ⟨IsPolyT.foldRange hN hg (PolyT.const 0)⟩

theorem TPolyT_main (d c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (tpMainM d c1 cp x0)) := by
  obtain ⟨hC⟩ := TPolyT_core c1 cp x0 hx htab
  have hN : PolyT fun z : ℕ × PI => tpPadLen d (piSets z.2).length :=
    (TPolyT_padLen d).comp (g := fun z : ℕ × PI => (piSets z.2).length) (by unfold piSets; fun_prop)
  obtain ⟨hU⟩ := S2Basic_unaryM_isPolyT hN
  obtain ⟨hPr⟩ := primeFromM_isPolyT
  have hf1 : PolyT fun q : (ℕ × PI) × List Unit => piN q.1.2 + 1 := by
    unfold piN; fun_prop
  have hM1 : IsPolyT (Stepped.mapIn (fun q : (ℕ × PI) × List Unit => piN q.1.2 + 1) primeFromM) :=
    IsPolyT.mapIn hf1
  have hb : PolyT fun q : ((ℕ × PI) × List Unit) × ℕ => bParL d q.1.1.1 :=
    TPolyT_bParL d (k := fun q : ((ℕ × PI) × List Unit) × ℕ => q.1.1.1) (by fun_prop)
  have hf2 : PolyT fun q : ((ℕ × PI) × List Unit) × ℕ =>
      ((q.1.2, q.1.1.2, d, q.1.1.1, bParL d q.1.1.1, q.2) : TC) :=
    prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (const d) (prodMk (by fun_prop)
      (prodMk hb (by fun_prop)))))
  have hM2 : IsPolyT (Stepped.mapIn (fun q : ((ℕ × PI) × List Unit) × ℕ =>
      ((q.1.2, q.1.1.2, d, q.1.1.1, bParL d q.1.1.1, q.2) : TC)) (tpCoreM c1 cp x0)) :=
    IsPolyT.mapIn hf2
  have hInner : IsPolyT (Stepped.bind (Stepped.mapIn (fun q : (ℕ × PI) × List Unit => piN q.1.2 + 1)
      primeFromM) (Stepped.mapIn (fun q : ((ℕ × PI) × List Unit) × ℕ =>
        ((q.1.2, q.1.1.2, d, q.1.1.1, bParL d q.1.1.1, q.2) : TC)) (tpCoreM c1 cp x0))) :=
    IsPolyT.bind
  unfold tpMainM
  exact ⟨IsPolyT.bind⟩

/-- **The machine of `thm:packing` with space, packing part, and coverage part.** -/
theorem TPolyT_top (d c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then RingCSP.Unif.piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (tpTopM d c1 cp x0)) ∧ Nonempty (IsPolyT (tpCovTopM d c1 cp x0)) := by
  obtain ⟨hM⟩ := TPolyT_main d c1 cp x0 hx htab
  have hP : IsPolyT (Stepped.mapIn (tpPackIn d) (tpMainM d c1 cp x0)) := IsPolyT.mapIn (TPolyT_packIn d)
  have hC : IsPolyT (Stepped.mapIn (tpCovIn d) (tpMainM d c1 cp x0)) := IsPolyT.mapIn (TPolyT_covIn d)
  constructor
  · unfold tpTopM
    exact ⟨IsPolyT.mapOut RingCSP.Front.natWord_polyT⟩
  · unfold tpCovTopM
    exact ⟨IsPolyT.mapOut RingCSP.Front.natWord_polyT⟩

end RingCSP.Sparse2
