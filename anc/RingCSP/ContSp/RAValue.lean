module

public import RingCSP.ContSp.VCRSDefs
public import RingCSP.Main.Basics
public import RingCSP.Front.Count
public import RingCSP.Cont.EReduce

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSP.Cont RingCSP.Front RingCSP.Main RingCSP.Unif Groundwork

/-- The engine instance of the renamed formula, with `n` variables and the clauses `G`. -/
abbrev RAS1B (n : ℕ) (G : RCNF) : BCsp := RingCSP.ContSp.raB (List.replicate n (), G)

/-- The engine instance of the renamed formula. -/
abbrev raBF (F : RingCSPSpec.Formula) : BCsp := RingCSP.ContSp.raB (List.replicate (nVars F) (), ren F)

private theorem RAS1_split (T : List (List ℕ)) (f : ℕ)
    (hf : (T.map fun t => t.length :: t).flatten.length ≤ f) :
    splitTabs f (T.map fun t => t.length :: t).flatten = T := by
  induction T generalizing f with
  | nil => cases f <;> simp [splitTabs]
  | cons t T ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.map_cons, List.flatten_cons, List.cons_append, splitTabs]
    rw [List.take_left' rfl, List.drop_left' rfl]
    congr 1
    apply ih
    omega

theorem RAS1_n (n : ℕ) (G : RCNF) : (RAS1B n G).n = n := by
  simp [RAS1B, RingCSP.ContSp.raB, BCsp.n, BCsp.dom]

theorem RAS1_m (n : ℕ) (G : RCNF) : (RAS1B n G).m = G.length := by
  simp [RAS1B, RingCSP.ContSp.raB, BCsp.m, BCsp.sc]

theorem RAS1_domAt (n : ℕ) (G : RCNF) (x : ℕ) (hx : x < n) : (RAS1B n G).domAt x = 2 := by
  simp [RAS1B, RingCSP.ContSp.raB, BCsp.domAt, BCsp.dom, List.getD_eq_getElem?_getD, hx]

theorem RAS1_litCode_div (l : ℕ × Bool) : litCode l / 2 = l.1 := by
  obtain ⟨v, p⟩ := l
  cases p <;> simp [litCode] <;> omega

theorem RAS1_litCode_mod (l : ℕ × Bool) : litCode l % 2 = if l.2 then 1 else 0 := by
  obtain ⟨v, p⟩ := l
  cases p <;> simp [litCode] <;> omega

theorem RAS1_wf (n : ℕ) (G : RCNF) (hG : RCNF.WF n G) : (RAS1B n G).WF := by
  refine ⟨?_, ?_⟩
  · intro d hd
    simp [RAS1B, RingCSP.ContSp.raB, BCsp.dom] at hd
    omega
  · intro s hs
    simp only [RAS1B, RingCSP.ContSp.raB, BCsp.sc, List.mem_map] at hs
    obtain ⟨cl, hcl, rfl⟩ := hs
    refine ⟨List.nodup_dedup _, ?_⟩
    intro x hx
    rw [RAS1_n]
    unfold raScope at hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hx)
    exact hG cl hcl l hl

theorem RAS1_optSum (l : List (Option ℕ)) : optSum l = some 0 ↔ ∀ o ∈ l, o = some 0 := by
  induction l with
  | nil => simp [optSum]
  | cons o l ih =>
    rw [List.forall_mem_cons]
    cases o with
    | none => simp [optSum]
    | some a =>
      rcases hs : optSum l with _ | s
      · have hnot : ¬ ∀ o ∈ l, o = some 0 := fun h => by
          have := ih.2 h
          rw [hs] at this
          simp at this
        simp [optSum, hs, hnot]
      · rw [hs] at ih
        have ih' : s = 0 ↔ ∀ o ∈ l, o = some 0 := by
          constructor
          · intro h; exact ih.1 (by rw [h])
          · intro h; have := ih.2 h; simpa using this
        simp only [optSum, hs, Option.some.injEq]
        constructor
        · intro h
          have hs0 : s = 0 := by omega
          exact ⟨by omega, ih'.1 hs0⟩
        · rintro ⟨h1, h2⟩
          have hs0 : s = 0 := ih'.2 h2
          omega

theorem RAS1_lit (x : ℕ) (hx : x < 2) (p : Bool) :
    (decide (x = 1) == p) = true ↔ x = if p then 1 else 0 := by
  cases p
  · simp only [Bool.false_eq_true, ite_false]
    constructor <;> intro h <;> simp_all <;> omega
  · simp only [ite_true]
    simp

theorem RAS1_getD_map (f : ℕ → ℕ) (sc : List ℕ) (v : ℕ) (hv : v ∈ sc) :
    (sc.map f).getD (sc.idxOf v) 0 = f v := by
  have h := List.idxOf_lt_length_iff.2 hv
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    List.getElem_idxOf h]

/-- One literal: the value test of `raEv` and the evaluator of the clause agree. -/
theorem RAS1_pt (n : ℕ) (G : RCNF) (φ : (RAS1B n G).Asg) (x : ℕ) (hx : x < n) (p : Bool) :
    decide ((if h : x < (RAS1B n G).n then (φ ⟨x, h⟩).val else 0) = if p then 1 else 0) = true ↔
      ((decide ((φ (Fin.cast (RAS1_n n G).symm ⟨x, hx⟩)).val = 1)) == p) = true := by
  have hxb : x < (RAS1B n G).n := lt_of_lt_of_eq hx (RAS1_n n G).symm
  have h2 : (φ ⟨x, hxb⟩).val < 2 := lt_of_lt_of_eq (φ ⟨x, hxb⟩).isLt (RAS1_domAt n G x hx)
  rw [dif_pos hxb, decide_eq_true_eq]
  exact (RAS1_lit _ h2 p).symm

/-- The clause of `raEv` on the instance `RAS1B n G`. -/
theorem RAS1_clause (n : ℕ) (G : RCNF) (hG : RCNF.WF n G)
    (φ : (RAS1B n G).Asg) (k : ℕ) (hk : k < G.length) :
    raEv (RAS1B n G).dat k ((RAS1B n G).vals φ ((RAS1B n G).scope k)) = some 0 ↔
      RCNF.clauseEval G[k] (fun v => if h : v < n then
        decide ((φ (Fin.cast (RAS1_n n G).symm ⟨v, h⟩)).val = 1) else false) = true := by
  have hn := RAS1_n n G
  have hdat : (RAS1B n G).dat = raDat G := rfl
  have hsc : (RAS1B n G).scope k = raScope G[k] := by
    simp [RAS1B, RingCSP.ContSp.raB, BCsp.scope, BCsp.sc, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hk]
  have hv : (RAS1B n G).vals φ (raScope G[k]) = (raScope G[k]).map
      (fun x => if h : x < (RAS1B n G).n then (φ ⟨x, h⟩).val else 0) := rfl
  have hsplit : splitTabs (raDat G).length (raDat G) = G.map (List.map litCode) := by
    have e : raDat G = ((G.map (List.map litCode)).map fun t => t.length :: t).flatten := by
      simp [raDat, List.map_map, Function.comp_def]
    have hf : (((G.map (List.map litCode)).map fun t => t.length :: t).flatten).length
        ≤ (raDat G).length := le_of_eq (by rw [← e])
    have := RAS1_split _ _ hf
    rw [← e] at this
    exact this
  have hcodes : (splitTabs (raDat G).length (raDat G)).getD k [] = G[k].map litCode := by
    rw [hsplit]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hsc' : (G[k].map litCode |>.map fun c => c / 2).dedup = raScope G[k] := by
    simp [raScope, List.map_map, Function.comp_def, RAS1_litCode_div]
  have hlt : ∀ l ∈ G[k], l.1 < n := fun l hl => hG _ (List.getElem_mem hk) l hl
  have key : ((G[k].map litCode).any fun c => decide
      (((RAS1B n G).vals φ (raScope G[k])).getD ((raScope G[k]).idxOf (c / 2)) 0 = c % 2)) = true
      ↔ RCNF.clauseEval G[k] (fun v => if h : v < n then
        decide ((φ (Fin.cast (RAS1_n n G).symm ⟨v, h⟩)).val = 1) else false) = true := by
    unfold RCNF.clauseEval
    rw [List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨c, hc, hP⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
      have hl' : l.1 ∈ raScope G[k] := List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
      rw [RAS1_litCode_div, RAS1_litCode_mod, hv, RAS1_getD_map _ _ _ hl'] at hP
      refine ⟨l, hl, ?_⟩
      have hx := hlt l hl
      dsimp only
      rw [dif_pos hx]
      exact (RAS1_pt n G φ l.1 hx l.2).1 hP
    · rintro ⟨l, hl, hP⟩
      have hx := hlt l hl
      dsimp only at hP
      rw [dif_pos hx] at hP
      refine ⟨litCode l, List.mem_map.2 ⟨l, hl, rfl⟩, ?_⟩
      have hl' : l.1 ∈ raScope G[k] := List.mem_dedup.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
      rw [RAS1_litCode_div, RAS1_litCode_mod, hv, RAS1_getD_map _ _ _ hl']
      exact (RAS1_pt n G φ l.1 hx l.2).2 hP
  unfold raEv
  dsimp only
  rw [hdat, hcodes, hsc', hsc]
  simp only [key]
  by_cases hY : RCNF.clauseEval G[k] (fun v => if h : v < n then
        decide ((φ (Fin.cast (RAS1_n n G).symm ⟨v, h⟩)).val = 1) else false) = true <;> simp [hY]

/-- The generating exponent of `RAS1B n G` at an assignment. -/
theorem RAS1_bWt (n : ℕ) (G : RCNF) (hG : RCNF.WF n G) (φ : (RAS1B n G).Asg) :
    bWt raEv (RAS1B n G) φ = some 0 ↔
      G.eval (fun v => if h : v < n then decide ((φ (Fin.cast (RAS1_n n G).symm ⟨v, h⟩)).val = 1)
        else false) = true := by
  unfold bWt RCNF.eval
  rw [RAS1_optSum, List.all_eq_true]
  constructor
  · intro h cl hcl
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hcl
    have hm : k < (RAS1B n G).m := by rw [RAS1_m]; exact hk
    have := h _ (List.mem_map.2 ⟨k, List.mem_range.2 hm, rfl⟩)
    exact (RAS1_clause n G hG φ k hk).1 this
  · intro h o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ho
    have hkG : k < G.length := by rw [← RAS1_m]; exact List.mem_range.1 hk
    exact (RAS1_clause n G hG φ k hkG).2 (h _ (List.getElem_mem hkG))

/-- The inverse of the bijection between assignments and Boolean functions. -/
private def RAS1_inv (n : ℕ) (G : RCNF) (hn : (RAS1B n G).n = n) (a : Fin n → Bool) :
    (RAS1B n G).Asg :=
  fun x => ⟨if a (Fin.cast hn x) then 1 else 0, by
    have hx : x.1 < n := lt_of_lt_of_eq x.2 hn
    rw [RAS1_domAt n G x.1 hx]
    split <;> omega⟩

/-- The coefficient of `t^0` is the count of the renamed formula. -/
theorem RAS1_gfCoef (n : ℕ) (G : RCNF) (hG : RCNF.WF n G) :
    gfCoef raEv (RAS1B n G) 0 = G.numSat n := by
  have hn : (RAS1B n G).n = n := RAS1_n n G
  unfold gfCoef RCNF.numSat
  refine Finset.card_nbij' (fun φ => fun i : Fin n => decide ((φ (Fin.cast hn.symm i)).val = 1))
    (RAS1_inv n G hn) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    exact (RAS1_bWt n G hG φ).1 hφ
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have e : (fun v => if h : v < n then
        decide ((RAS1_inv n G hn a (Fin.cast hn.symm ⟨v, h⟩)).val = 1) else false) =
        (fun v => if h : v < n then a ⟨v, h⟩ else false) := by
      funext v
      by_cases h : v < n
      · simp only [dif_pos h]
        show decide ((if a ⟨v, h⟩ = true then 1 else 0) = 1) = a ⟨v, h⟩
        by_cases hb : a ⟨v, h⟩ = true
        · simp [hb]
        · have h0 : a ⟨v, h⟩ = false := by simpa using hb
          simp [h0]
      · simp only [dif_neg h]
    rw [RAS1_bWt n G hG, e]
    exact ha
  · intro φ _
    funext x
    apply Fin.ext
    have hx : x.1 < n := lt_of_lt_of_eq x.2 hn
    have h2 : (φ x).val < 2 := lt_of_lt_of_eq (φ x).isLt (RAS1_domAt n G x.1 hx)
    show (if decide ((φ x).val = 1) = true then 1 else 0) = (φ x).val
    split_ifs with h
    · simp at h; omega
    · simp at h; omega
  · intro a _
    funext i
    show decide ((if a i = true then 1 else 0) = 1) = a i
    by_cases hb : a i = true
    · simp [hb]
    · have h0 : a i = false := by simpa using hb
      simp [h0]

/-- **RA-S1.** The instance is well formed. -/
theorem raB_wf (F : RingCSPSpec.Formula) : (raBF F).WF := by
  exact RAS1_wf (nVars F) (ren F) (ren_WF F)

/-- **RA-S1.** Its generating polynomial (degree bound `0`) is the count. -/
theorem gf_raB (F : RingCSPSpec.Formula) (hF : hasEmpty F = false) :
    gf RingCSP.ContSp.raEv (raBF F) = [countSat F] := by
  have hD : (raBF F).D = 0 := rfl
  unfold gf
  rw [hD, zero_add, List.range_one]
  simp only [List.map_cons, List.map_nil]
  rw [RAS1_gfCoef _ _ (ren_WF F), countSat_eq_numSat]

/-- **RA-S1.** The selector on the code of `F`. -/
theorem raSel_encWord (F : RingCSPSpec.Formula) :
    RingCSP.ContSp.raSel (encWord F) =
      if hasEmpty F then .inl (natWord 0) else .inr (raBF F) := by
  unfold RingCSP.ContSp.raSel
  rw [frontW_encWord]

private theorem RAS1_and_false : ∀ (l : List Bool), false ∈ l → l.and = false
  | [], h => by cases h
  | b :: l, h => by
    rcases List.mem_cons.1 h with rfl | hm
    · simp
    · cases b <;> simp [RAS1_and_false l hm]

/-- **RA-S1.** A formula with an empty clause has no model. -/
theorem countSat_hasEmpty (F : RingCSPSpec.Formula) (hF : hasEmpty F = true) : countSat F = 0 := by
  unfold RingCSPSpec.countSat
  rw [Fintype.card_eq_zero_iff]
  have h0 : [] ∈ F := (hasEmpty_iff F).1 hF
  refine ⟨fun ⟨φ, hφ⟩ => ?_⟩
  have hφ' : (F.map fun cl => Algolean.Problems.SAT.Clause.eval cl
      (fun v => if h : v ∈ vars F then φ ⟨v, h⟩ else false)).and = true := hφ
  rw [RAS1_and_false _ (List.mem_map.2 ⟨[], h0, rfl⟩)] at hφ'
  exact Bool.false_ne_true hφ'

end RingCSP.ContSp

