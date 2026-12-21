module

public import RingCSP.Group3W.WTreeDefs
public import RingCSP.Alg.PolyTLeaf
public import RingCSP.Group3.Decode
public import ToTuring.Lib.Int
public import ToTuring.Lib.List3

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.PolyT RingCSP.Front RingCSP.Alg

/-- `linkedN` with the inner quantifier bounded by the number of clauses. -/
private def WLeafPolyT_linkedB (sc : List (List ℕ)) (c b : ℕ) : List ℕ :=
  (scopeL sc (min c b)).filter fun v => decide (v ∈ scopeL sc (max c b)) &&
    (List.range (min (max c b) sc.length)).all fun c'' =>
      !(decide (min c b < c'')) || !(decide (v ∈ scopeL sc c''))

private theorem WLeafPolyT_linkedN_eq (sc : List (List ℕ)) (c b : ℕ) :
    linkedN sc c b = WLeafPolyT_linkedB sc c b := by
  unfold linkedN linked WLeafPolyT_linkedB
  congr 1
  funext v
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  refine and_congr_right fun _ => ⟨fun h c'' hc => ?_, fun h c'' hc hlt => ?_⟩
  · by_cases hl : c'' ≤ min c b
    · exact Or.inl hl
    · exact Or.inr (h c'' (lt_of_lt_of_le hc (min_le_left _ _)) (by omega))
  · by_cases hs : c'' < sc.length
    · rcases h c'' (lt_min hc hs) with h1 | h1
      · omega
      · exact h1
    · simp [scopeL, List.getElem?_eq_none (not_lt.1 hs)]

/-- `rtAgree` as a Boolean function with bounded loops. -/
private def WLeafPolyT_agreeB (sc : List (List ℕ)) (c : ℕ) (w : List ℕ) (y : ℕ) : Bool :=
  (List.range sc.length).all fun b => decide (b = c) ||
    (List.range (WLeafPolyT_linkedB sc c b).length).all fun i =>
      ((w.getD b 0).testBit i == y.testBit ((scopeL sc c).idxOf ((WLeafPolyT_linkedB sc c b).getD i 0)))

private theorem WLeafPolyT_agree_eq (sc : List (List ℕ)) (c : ℕ) (w : List ℕ) (y : ℕ) :
    rtAgree sc c (getL w) y ↔ WLeafPolyT_agreeB sc c w y = true := by
  simp only [rtAgree, WLeafPolyT_agreeB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, getL, WLeafPolyT_linkedN_eq]
  refine ⟨fun h b hb => ?_, fun h b hb hbc => ?_⟩
  · by_cases hbc : b = c
    · exact Or.inl hbc
    · exact Or.inr (h b hb hbc)
  · exact (h b hb).resolve_left hbc

section RT

variable {β : Type} [Enc β]

private theorem WLeafPolyT_scopeL {sc : β → List (List ℕ)} {c : β → ℕ} (hsc : PolyT sc) (hc : PolyT c) :
    PolyT fun x => scopeL (sc x) (c x) := by
  unfold scopeL
  exact getD hsc hc (const [])

private theorem WLeafPolyT_linkedB_polyT {sc : β → List (List ℕ)} {c b : β → ℕ} (hsc : PolyT sc)
    (hc : PolyT c) (hb : PolyT b) : PolyT fun x => WLeafPolyT_linkedB (sc x) (c x) (b x) := by
  unfold WLeafPolyT_linkedB
  have hsc' : PolyT fun y : β × ℕ => sc y.1 := hsc.comp (by fun_prop)
  have hc' : PolyT fun y : β × ℕ => c y.1 := hc.comp (by fun_prop)
  have hb' : PolyT fun y : β × ℕ => b y.1 := hb.comp (by fun_prop)
  refine filter (f := fun x v => decide (v ∈ scopeL (sc x) (max (c x) (b x))) &&
    (List.range (min (max (c x) (b x)) (sc x).length)).all fun c'' =>
      !(decide (min (c x) (b x) < c'')) || !(decide (v ∈ scopeL (sc x) c''))) ?_
    (WLeafPolyT_scopeL hsc (min' hc hb))
  refine and' (decide_mem (by fun_prop) (WLeafPolyT_scopeL hsc' (max' hc' hb'))) ?_
  have hsc'' : PolyT fun z : (β × ℕ) × ℕ => sc z.1.1 := hsc'.comp (by fun_prop)
  refine all (f := fun (y : β × ℕ) c'' => !(decide (min (c y.1) (b y.1) < c'')) ||
      !(decide (y.2 ∈ scopeL (sc y.1) c''))) ?_
    (range (Unary.of_le (Unary.of_length hsc') (min' (max' hc' hb') (length hsc'))
      fun _ => min_le_right _ _))
  exact or' (not' (decide_lt (min' (hc'.comp (by fun_prop)) (hb'.comp (by fun_prop))) (by fun_prop)))
    (not' (decide_mem (by fun_prop) (WLeafPolyT_scopeL hsc'' (by fun_prop))))

end RT

private theorem WLeafPolyT_scopes : PolyT fun G : RCNF => G.scopes := by
  unfold RCNF.scopes
  exact map (f := fun _ (cl : List (ℕ × Bool)) => (cl.map Prod.fst).dedup)
    (dedup (map (f := fun _ (l : ℕ × Bool) => l.1) (by fun_prop) (by fun_prop))) (by fun_prop)

private theorem WLeafPolyT_zOf : PolyT fun p : ℕ × ℕ => zOf p.1 p.2 := by
  unfold zOf
  exact ite' (decide_eq (by fun_prop) (const 1)) (negZ (natCast (by fun_prop))) (natCast (by fun_prop))

private theorem WLeafPolyT_pairsZ : PolyT pairsZ := by
  unfold pairsZ
  have hid : PolyT fun l : List ℕ => l := by fun_prop
  have hr : PolyT fun l : List ℕ => List.range (l.length / 2) :=
    range (Unary.of_le (Unary.of_length hid) (by fun_prop) fun l => Nat.div_le_self _ _)
  have h1 : PolyT fun p : List ℕ × ℕ => p.1.getD (2 * p.2) 0 :=
    getD (by fun_prop) (by fun_prop) (const 0)
  have h2 : PolyT fun p : List ℕ × ℕ => p.1.getD (2 * p.2 + 1) 0 :=
    getD (by fun_prop) (by fun_prop) (const 0)
  have h3 : PolyT fun p : List ℕ × ℕ => zOf (p.1.getD (2 * p.2) 0) (p.1.getD (2 * p.2 + 1) 0) :=
    WLeafPolyT_zOf.comp (g := fun p : List ℕ × ℕ => (p.1.getD (2 * p.2) 0, p.1.getD (2 * p.2 + 1) 0))
      (prodMk h1 h2)
  exact map (f := fun (l : List ℕ) (i : ℕ) => zOf (l.getD (2 * i) 0) (l.getD (2 * i + 1) 0)) h3 hr

private theorem WLeafPolyT_itemTab : PolyT itemTab := by
  unfold itemTab
  have hsc : PolyT fun it : List (ℕ × Bool) => itemScope it := by
    unfold itemScope
    exact dedup (map (f := fun _ (l : ℕ × Bool) => l.1) (by fun_prop) (by fun_prop))
  refine WLeafPolyT_pairsZ.comp (RingCSP.Group3.decNats_polyT.comp ?_)
  exact map (f := fun _ (l : ℕ × Bool) => l.2) (by fun_prop)
    (take (by fun_prop) (by fun_prop))

/-- The weighted leaf values are polynomial-time. -/
theorem polyT_wLeaf : PolyT fun p : RCNF × ℕ × List ℕ × ℕ => wLeaf p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hsc : PolyT fun p : RCNF × ℕ × List ℕ × ℕ => p.1.scopes := WLeafPolyT_scopes.comp (by fun_prop)
  have hagree : PolyT fun p : RCNF × ℕ × List ℕ × ℕ =>
      WLeafPolyT_agreeB p.1.scopes p.2.1 p.2.2.1 p.2.2.2 := by
    unfold WLeafPolyT_agreeB
    have hsc1 : PolyT fun y : (RCNF × ℕ × List ℕ × ℕ) × ℕ => y.1.1.scopes := hsc.comp (by fun_prop)
    have hL : PolyT fun y : (RCNF × ℕ × List ℕ × ℕ) × ℕ =>
        WLeafPolyT_linkedB y.1.1.scopes y.1.2.1 y.2 :=
      WLeafPolyT_linkedB_polyT hsc1 (by fun_prop) (by fun_prop)
    have hsc2 : PolyT fun z : ((RCNF × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.1.1.1.scopes := hsc1.comp (by fun_prop)
    have hL2 : PolyT fun z : ((RCNF × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
        WLeafPolyT_linkedB z.1.1.1.scopes z.1.1.2.1 z.1.2 := hL.comp (by fun_prop)
    have hin : PolyT fun y : (RCNF × ℕ × List ℕ × ℕ) × ℕ => decide (y.2 = y.1.2.1) ||
        (List.range (WLeafPolyT_linkedB y.1.1.scopes y.1.2.1 y.2).length).all fun i =>
          ((y.1.2.2.1.getD y.2 0).testBit i ==
            y.1.2.2.2.testBit ((scopeL y.1.1.scopes y.1.2.1).idxOf
              ((WLeafPolyT_linkedB y.1.1.scopes y.1.2.1 y.2).getD i 0))) := by
      have hz : PolyT fun z : ((RCNF × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
          ((z.1.1.2.2.1.getD z.1.2 0).testBit z.2 ==
            z.1.1.2.2.2.testBit ((scopeL z.1.1.1.scopes z.1.1.2.1).idxOf
              ((WLeafPolyT_linkedB z.1.1.1.scopes z.1.1.2.1 z.1.2).getD z.2 0))) :=
        beq' (testBit (by fun_prop) (by fun_prop)) (testBit (by fun_prop)
          (idxOf (getD hL2 (by fun_prop) (const 0)) (WLeafPolyT_scopeL hsc2 (by fun_prop))))
      exact or' (decide_eq (by fun_prop) (by fun_prop))
        (all (l := fun y : (RCNF × ℕ × List ℕ × ℕ) × ℕ =>
          List.range (WLeafPolyT_linkedB y.1.1.scopes y.1.2.1 y.2).length) hz (range (Unary.of_length hL)))
    exact all (l := fun p : RCNF × ℕ × List ℕ × ℕ => List.range p.1.scopes.length) hin
      (range (Unary.of_length hsc))
  have hwfn : PolyT fun p : RCNF × ℕ × List ℕ × ℕ => wfn p.1 p.2.1 p.2.2.2 := by
    unfold wfn
    exact getD (WLeafPolyT_itemTab.comp (getD (by fun_prop) (by fun_prop) (const []))) (by fun_prop) (const 0)
  refine (ite' (decide_eq_true hagree) hwfn (const 0)).congr fun p => ?_
  simp only [wLeaf, WLeafPolyT_agree_eq]

end RingCSP.Group3W
