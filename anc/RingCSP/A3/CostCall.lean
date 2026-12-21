module

public import RingCSP.A3.A3Defs
public import RingCSP.Prog.Translate
public import RingCSP.A3.CostTime
public import RingCSP.Prog.RunO

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Prog

/-- Shift every operand by `n`. -/
private def c2Shift {Q : Type} (n : ℕ) : OInstr Q → OInstr Q
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (n + i)
  | .add i j => .add (n + i) (n + j)
  | .mul i j => .mul (n + i) (n + j)
  | .query q => .query q

/-- The new index of operand `i`: `pos i` if `i` is an earlier result, else `n` (reads 0). -/
private def c2Op (pos : List ℕ) (n i : ℕ) : ℕ := if i < pos.length then pos.getD i 0 else n

/-- One step of the inlining: state `(code, pos)`. -/
private def c2Step {Q Q' : Type} (G : Q → List (OInstr Q')) (st : List (OInstr Q') × List ℕ)
    (ins : OInstr Q) : List (OInstr Q') × List ℕ :=
  match ins with
  | .zero => (st.1 ++ [.zero], st.2 ++ [st.1.length])
  | .one => (st.1 ++ [.one], st.2 ++ [st.1.length])
  | .neg i => (st.1 ++ [.neg (c2Op st.2 st.1.length i)], st.2 ++ [st.1.length])
  | .add i j => (st.1 ++ [.add (c2Op st.2 st.1.length i) (c2Op st.2 st.1.length j)],
      st.2 ++ [st.1.length])
  | .mul i j => (st.1 ++ [.mul (c2Op st.2 st.1.length i) (c2Op st.2 st.1.length j)],
      st.2 ++ [st.1.length])
  | .query q => (st.1 ++ (G q).map (c2Shift st.1.length),
      st.2 ++ [st.1.length + (G q).length - 1])

private theorem c2_getD_shift {R : Type} [CommRing R] (regs X : List R) (i : ℕ) :
    (regs ++ X).getD (regs.length + i) 0 = X.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

private theorem c2_block {Q R : Type} [CommRing R] (h : Q → R) (regs : List R) :
    ∀ (L : List (OInstr Q)) (X : List R),
      (L.map (c2Shift regs.length)).foldl (oStep h) (regs ++ X) = regs ++ L.foldl (oStep h) X
  | [], X => rfl
  | ins :: L, X => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← c2_block h regs L]
    congr 1
    cases ins <;> simp only [c2Shift, oStep, c2_getD_shift, List.append_assoc]

private theorem c2_getD_ge {R : Type} [CommRing R] (l : List R) (i : ℕ) (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; rfl

private theorem c2_some {R : Type} [CommRing R] (l : List R) (i : ℕ) (hi : i < l.length) :
    l[i]? = some (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem c2_runO_snoc {Q R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q))
    (ins : OInstr Q) : runO R h (P ++ [ins]) = runO R h P ++ [Bit.oVal h (runO R h P) ins] := by
  rw [runO_eq_foldl, List.foldl_append, ← runO_eq_foldl]
  exact Bit.oStep_eq h _ ins

private theorem c2_runO_append {Q R : Type} [CommRing R] (h : Q → R) (P B : List (OInstr Q)) :
    runO R h (P ++ B) = B.foldl (oStep h) (runO R h P) := by
  rw [runO_eq_foldl, List.foldl_append, ← runO_eq_foldl]

private theorem c2_len {Q R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q)) :
    (runO R h P).length = P.length := by
  rw [runO_eq_foldl, Bit.length_foldl_oStep]; simp

private theorem c2_main {Q Q' : Type} (G : Q → List (OInstr Q')) (cm co t : ℕ)
    (hm : cm ≤ t) (ho : co ≤ t) (hG : ∀ q, G q ≠ [])
    (hGt : ∀ q, ((G q).map (iCost cm co)).sum ≤ t)
    (R : Type) [CommRing R] (h : Q' → R) (P : List (OInstr Q)) :
    let st := P.foldl (c2Step G) ([], [])
    st.2.length = P.length ∧
    (∀ k < P.length, st.2.getD k 0 < st.1.length ∧
      (runO R h st.1).getD (st.2.getD k 0) 0 =
        (runO R (fun q => lastVal h (G q)) P).getD k 0) ∧
    (P ≠ [] → st.2.getD (P.length - 1) 0 + 1 = st.1.length) ∧
    (st.1.map (iCost cm co)).sum ≤ t * P.length := by
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton P ins ih =>
    intro st
    obtain ⟨ih1, ih2, -, ih4⟩ := ih
    set code := (P.foldl (c2Step G) ([], [])).1 with hcode
    set pos := (P.foldl (c2Step G) ([], [])).2 with hpos
    have hst : st = c2Step G (code, pos) ins := by
      simp only [st, List.foldl_append, List.foldl_cons, List.foldl_nil, code, pos]
    set h' : Q → R := fun q => lastVal h (G q) with hh'
    have hlenc : (runO R h code).length = code.length := c2_len h code
    -- operand reads
    have hop : ∀ i, (runO R h code).getD (c2Op pos code.length i) 0 = (runO R h' P).getD i 0 := by
      intro i
      unfold c2Op
      split_ifs with hi
      · exact (ih2 i (by omega)).2
      · rw [c2_getD_ge _ _ (by omega), c2_getD_ge _ _ (by rw [c2_len]; omega)]
    have hop' : ∀ i, (runO R h code)[c2Op pos code.length i]?.getD 0 =
        (runO R h' P)[i]?.getD 0 := by
      intro i; simpa only [List.getD_eq_getElem?_getD] using hop i
    -- generic shape of the step
    obtain ⟨B, p, hB, hpB, hpl, hval, hcost⟩ : ∃ (B : List (OInstr Q')) (p : ℕ),
        st = (code ++ B, pos ++ [p]) ∧ code.length ≤ p ∧ p + 1 = code.length + B.length ∧
        (runO R h (code ++ B)).getD p 0 = Bit.oVal h' (runO R h' P) ins ∧
        (B.map (iCost cm co)).sum ≤ t := by
      rw [hst]
      cases ins with
      | zero => exact ⟨_, _, rfl, le_rfl, by simp, by
          simp [c2_runO_snoc, Bit.oVal, hlenc], by simp [iCost]; omega⟩
      | one => exact ⟨_, _, rfl, le_rfl, by simp, by
          simp [c2_runO_snoc, Bit.oVal, hlenc], by simp [iCost]; omega⟩
      | neg i => exact ⟨_, _, rfl, le_rfl, by simp, by
          simp [c2_runO_snoc, Bit.oVal, hlenc, hop'], by simp [iCost]; omega⟩
      | add i j => exact ⟨_, _, rfl, le_rfl, by simp, by
          simp [c2_runO_snoc, Bit.oVal, hlenc, hop'], by simp [iCost]; omega⟩
      | mul i j => exact ⟨_, _, rfl, le_rfl, by simp, by
          simp [c2_runO_snoc, Bit.oVal, hlenc, hop'], by simp [iCost]; omega⟩
      | query q =>
        have hne := hG q
        have hpos : 0 < (G q).length := List.length_pos_iff.mpr hne
        refine ⟨(G q).map (c2Shift code.length), code.length + (G q).length - 1, rfl,
          by omega, by simp; omega, ?_, ?_⟩
        · have hb := c2_block h (runO R h code) (G q) []
          rw [List.append_nil, hlenc] at hb
          rw [c2_runO_append, hb, ← runO_eq_foldl,
            show code.length + (G q).length - 1 =
              (runO R h code).length + ((runO R h (G q)).length - 1) by simp only [c2_len]; omega,
            c2_getD_shift]
          simp only [Bit.oVal, h', lastVal]
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
        · have : ∀ L : List (OInstr Q'), ((L.map (c2Shift code.length)).map (iCost cm co)).sum
              = (L.map (iCost cm co)).sum := by
            intro L
            induction L with
            | nil => rfl
            | cons a L ih => cases a <;> simp_all [c2Shift, iCost]
          rw [this]; exact hGt q
    rw [hB]
    refine ⟨by simp [ih1], ?_, ?_, ?_⟩
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_ge k P.length with hk' | hk'
      · obtain ⟨a1, a2⟩ := ih2 k hk'
        rw [List.getD_append _ _ _ _ (by omega)]
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [c2_runO_append, Bit.getD_foldl_oStep _ _ _ (by omega), a2, c2_runO_snoc,
          List.getD_append _ _ _ _ (by rw [c2_len]; exact hk')]
      · have hk2 : k = pos.length := by omega
        subst hk2
        rw [List.getD_append_right _ _ _ _ le_rfl]
        simp only [Nat.sub_self, List.getD_cons_zero]
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [hval, c2_runO_snoc, ih1, List.getD_append_right _ _ _ _ (by rw [c2_len]),
          c2_len]
        simp
    · intro _
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [ih1]; omega
    · simp only [List.map_append, List.sum_append, List.length_append, List.length_singleton]
      nlinarith

theorem rem_cost_call : RemCostCall := by
  intro Q Q' P G cm co t hm ho hG hGt
  refine ⟨(P.foldl (c2Step G) ([], [])).1, fun k => (P.foldl (c2Step G) ([], [])).2.getD k 0, ?_⟩
  intro R _ h
  have hGt' : ∀ q, ((G q).map (iCost cm co)).sum ≤ t := by
    intro q
    have := hGt q R h
    rwa [toProg_time] at this
  obtain ⟨m1, m2, m3, m4⟩ := c2_main G cm co t hm ho hG hGt' R h P
  refine ⟨fun k hk => (m2 k hk).2, ?_, by rw [toProg_time]; exact m4⟩
  by_cases hP : P = []
  · subst hP; rfl
  · have h3 := m3 hP
    have hPl := List.length_pos_iff.mpr hP
    have hl := m2 (P.length - 1) (by omega)
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, c2_len, c2_len, ← h3,
      Nat.add_sub_cancel, c2_some _ _ (by rw [c2_len]; exact hl.1),
      c2_some _ _ (by rw [c2_len]; omega), hl.2]

end RingCSP.A3
