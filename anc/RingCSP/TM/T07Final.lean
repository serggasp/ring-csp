module

public import RingCSP.TM.T03aMoves

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- The output sweep, over the cells `rest` still to be rewritten. -/
private theorem T07Final_sweep (rest : List (Cell tm)) :
    ∀ (pre : List (Option (Sym tm))) (s : St tm) (p : ℤ),
      s.config.BiTape = tapeAt (pre ++ rest.map fun x => some (Sym.cell x)) pre.length →
      s.headPos = p →
      Reaches tm (whileLoop (.not (symIs tm none))
        (select (allCells tm) (fun x => symIs tm (some (.cell x))) fun x => do
          wr tm (outCell tm x)
          mv tm .Right)) s (fun _ => True)
        (tapeAt (pre ++ rest.map (outCell tm)) (pre.length + rest.length))
        (p + rest.length) rest.length := by
  induction rest with
  | nil =>
    intro pre s p htape hpos
    have hc : (TMCondition.not (symIs tm none)).eval s.config = false := by
      have : (symIs tm none).eval s.config = true := by
        rw [eval_symIs, htape, tapeAt_head]; simp
      rw [eval_not, this]; rfl
    have h := Reaches.while_false (body := (select (allCells tm)
      (fun x => symIs tm (some (.cell x))) fun x => do
          wr tm (outCell tm x)
          mv tm .Right)) hc
    rw [htape, hpos] at h
    simpa using Reaches.mono h (fun _ _ => trivial) le_rfl
  | cons x rest ih =>
    intro pre s p htape hpos
    have hhead : s.config.BiTape.head = some (.cell x) := by
      rw [htape, tapeAt_head]; simp
    have hc : (TMCondition.not (symIs tm none)).eval s.config = true := by
      have : (symIs tm none).eval s.config = false := by
        rw [Bool.eq_false_iff]; intro h; rw [eval_symIs, hhead] at h; cases h
      rw [eval_not, this]; rfl
    have hlen : pre.length < (pre ++ (x :: rest).map fun x => some (Sym.cell x)).length := by
      simp
    have hbody : Reaches tm
        (select (allCells tm) (fun x => symIs tm (some (.cell x))) fun x => do
          wr tm (outCell tm x)
          mv tm .Right) s (fun _ => True)
        (tapeAt (pre ++ [outCell tm x] ++ rest.map fun x => some (Sym.cell x)) (pre.length + 1))
        (p + 1) (0 + 1) := by
      refine Reaches.select (allCells tm) (fun x => symIs tm (some (.cell x))) _ x
        (by simp [allCells]) (by intro a; rw [eval_symIs, hhead]; simp [eq_comm]) ?_
      refine Reaches.seq (lab₁ := fun _ => True)
        (Reaches.mono (reaches_wr s (outCell tm x)) (fun _ _ => trivial) le_rfl)
        (fun s' _ h1 h2 => ?_)
      have h := reaches_mv_right s'
      rw [h1, h2, htape, hpos, tapeAt_write _ _ _ hlen, tapeAt_moveRight] at h
      have e : (pre ++ (x :: rest).map fun x => some (Sym.cell x)).set pre.length (outCell tm x)
          = pre ++ [outCell tm x] ++ rest.map fun x => some (Sym.cell x) := by simp
      rw [e] at h
      exact Reaches.mono h (fun _ _ => trivial) le_rfl
    have key := Reaches.while_step hc hbody (fun s' _ h1 h2 => by
        have := ih (pre ++ [outCell tm x]) s' (p + 1) (by rw [h1]; simp) h2
        simpa using this)
    have e1 : (p + 1 + (rest.length : ℤ)) = p + ((x :: rest).length : ℕ) := by
      simp only [List.length_cons]; push_cast; ring
    rw [e1] at key
    have e2 : tapeAt (pre ++ outCell tm x :: rest.map (outCell tm)) (pre.length + 1 + rest.length)
        = tapeAt (pre ++ (x :: rest).map (outCell tm)) (pre.length + (x :: rest).length) := by
      simp only [List.map_cons, List.length_cons]; congr 1; omega
    rw [e2] at key
    exact Reaches.mono key (fun _ _ => trivial) (by simp only [List.length_cons]; omega)

/-- The left scan to the marker at index 0. -/
private theorem T07Final_scan (w : List (Option (Sym tm)))
    (h0 : w.getD 0 none = some .mark) :
    ∀ (i : ℕ), (∀ j, 1 ≤ j → j ≤ i → w.getD j none ≠ some .mark) →
      ∀ (s : St tm) (p : ℤ), s.config.BiTape = tapeAt w i → s.headPos = p →
      Reaches tm (whileLoop (.not (symIs tm (some .mark))) (mv tm .Left)) s (fun _ => True)
        (tapeAt w 0) (p - i) i := by
  intro i
  induction i with
  | zero =>
    intro _ s p htape hpos
    have hc : (TMCondition.not (symIs tm (some .mark))).eval s.config = false := by
      have : (symIs tm (some .mark)).eval s.config = true := by
        rw [eval_symIs, htape, tapeAt_head, h0]
      rw [eval_not, this]; rfl
    have h := Reaches.while_false (body := mv tm .Left) hc
    rw [htape, hpos] at h
    simpa using Reaches.mono h (fun _ _ => trivial) le_rfl
  | succ i ih =>
    intro hno s p htape hpos
    have hc : (TMCondition.not (symIs tm (some .mark))).eval s.config = true := by
      have : (symIs tm (some .mark)).eval s.config = false := by
        rw [Bool.eq_false_iff]; intro h; rw [eval_symIs, htape, tapeAt_head] at h
        exact hno (i + 1) (by omega) le_rfl h
      rw [eval_not, this]; rfl
    have key := Reaches.while_step (lab₁ := fun _ => True) hc
      (Reaches.mono (reaches_mv_left s) (fun _ _ => trivial) le_rfl)
      (fun s' _ h1 h2 => ih (fun j hj1 hj2 => hno j hj1 (by omega)) s' (p - 1)
        (by rw [h1, htape, tapeAt_moveLeft]) (by rw [h2, hpos]))
    have e1 : p - 1 - (i : ℤ) = p - ((i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at key
    exact Reaches.mono key (fun _ _ => trivial) (by omega)

/-- The output phase: exactly `mk₁ (l.map out)`, head at 0, at most `2R + 2` moves. -/
theorem finalProg_reaches (l : List (tm.Γ tm.k₁)) {R : ℕ}
    (hfit : Fits tm R (Turing.haltList tm l).stk) (s : St tm)
    (htape : s.config.BiTape = simTape tm R (Turing.haltList tm l).stk) (hpos : s.headPos = 0) :
    Reaches tm (finalProg tm) s (fun _ => True) (BiTape.mk₁ (l.map Sym.out)) 0 (2 * R + 2) := by
  set L := layout tm R (Turing.haltList tm l).stk with hL
  have hLlen : L.length = R := layout_length tm R _
  have hsweep := T07Final_sweep L [some .mark] s 0
    (by rw [htape]; rfl) hpos
  simp only [List.length_singleton, hLlen, zero_add] at hsweep
  have hW0 : ([some Sym.mark] ++ L.map (outCell tm)).getD 0 none = some .mark := rfl
  have hWno : ∀ j, 1 ≤ j → j ≤ 1 + R →
      ([some Sym.mark] ++ L.map (outCell tm)).getD j none ≠ some .mark := by
    intro j hj1 _ h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.singleton_append, List.getD_cons_succ] at h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h
    cases hx : L[j]? with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.map_some, Option.getD_some, outCell] at h
      cases hy : x tm.k₁ <;> simp [hy] at h
  have hfinal : tapeAt (L.map (outCell tm)) 0 = BiTape.mk₁ (l.map Sym.out) := by
    rw [hL, layout_haltList_map_outCell tm l R hfit.haltList_length,
      ← tapeAt_map_some_append_replicate (l.map Sym.out) (R - l.length), List.map_map]
    rfl
  refine Reaches.mono (lab := fun _ => True) (t := R + ((1 + R) + (0 + 1))) ?_ (fun _ _ => trivial) (by omega)
  refine Reaches.seq hsweep (fun s1 _ h1 h2 => ?_)
  refine Reaches.seq (T07Final_scan _ hW0 (1 + R) hWno s1 _ h1 h2) (fun s2 _ h3 h4 => ?_)
  refine Reaches.seq (Reaches.mono (reaches_wr s2 none) (fun _ _ => trivial) le_rfl)
    (fun s3 _ h5 h6 => ?_)
  have h := reaches_mv_right s3
  rw [h5, h3, h6, h4, tapeAt_write _ _ _ (by simp)] at h
  have e : (R : ℤ) - ((1 + R : ℕ) : ℤ) + 1 = 0 := by push_cast; ring
  rw [e] at h
  have e2 : ([some Sym.mark] ++ L.map (outCell tm)).set 0 none = none :: L.map (outCell tm) := rfl
  rw [e2, tapeAt_moveRight, tapeAt_cons_none, hfinal] at h
  exact Reaches.mono h (fun _ _ => trivial) le_rfl

end RingCSP.TM
