module

public import RingCSP.Value.ExecPolyT
public import RingCSP.Group3.Decode
public import ToTuring.Poly.IsPoly

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-! ### Parsing the instructions -/

namespace SlpPolyT

open Groundwork.PolyT

/-- The number of numbers of the next instruction (if it is a valid one). -/
private def SlpPolyT_m (sd : SData) (r : List ℕ) : ℕ :=
  if r.headD 0 = 0 ∨ r.headD 0 = 1 then 1
  else if r.headD 0 = 2 then 2
  else if r.headD 0 = 3 ∨ r.headD 0 = 4 then 3
  else (sd.scope (r.getD 1 0)).length + 2

/-- The next numbers start a valid instruction. -/
private def SlpPolyT_ok (r : List ℕ) : Bool :=
  !r.isEmpty && (decide (r.headD 0 ≤ 1) || (decide (r.headD 0 = 2) && decide (2 ≤ r.length)) ||
    ((decide (r.headD 0 = 3) || decide (r.headD 0 = 4)) && decide (3 ≤ r.length)) ||
    (decide (r.headD 0 = 5) && decide (2 ≤ r.length)))

/-- One round of the parser. -/
private def SlpPolyT_step (sd : SData) (s : List ℕ × List (List ℕ)) : List ℕ × List (List ℕ) :=
  if SlpPolyT_ok s.1 then (s.1.drop (SlpPolyT_m sd s.1), s.2 ++ [s.1.take (SlpPolyT_m sd s.1)])
  else (s.1.drop 1, s.2)

set_option linter.unusedSimpArgs false in
private theorem SlpPolyT_fold (sd : SData) : ∀ (f : ℕ) (r : List ℕ) (acc : List (List ℕ)),
    ((List.replicate f ()).foldl (fun s _ => SlpPolyT_step sd s) (r, acc)).2 =
      acc ++ (parseInstrs sd f r).map onats := by
  intro f
  induction f with
  | zero => intro r acc; simp [parseInstrs]
  | succ f ih =>
    intro r acc
    rw [List.replicate_succ, List.foldl_cons, ← Prod.mk.eta (p := SlpPolyT_step sd (r, acc)), ih]
    rcases r with _ | ⟨t, l⟩
    · cases f <;> simp [SlpPolyT_step, SlpPolyT_ok, parseInstrs]
    rcases t with _ | _ | _ | _ | _ | _ | t
    · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
    · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
    · rcases l with _ | ⟨i, l⟩
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
    · rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
    · rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
    · rcases l with _ | ⟨k, l⟩
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
      · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]
    · simp [SlpPolyT_step, SlpPolyT_ok, SlpPolyT_m, parseInstrs, onats]

variable {α : Type} [Enc α]

private theorem SlpPolyT_sc {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).sc := by
  have hr : PolyT fun sd : SData => sd.rep :=
    PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)
  exact (snd (snd (snd (hr.comp h)))).congr fun _ => rfl

private theorem SlpPolyT_m_polyT {sd : α → SData} {r : α → List ℕ} (hs : PolyT sd) (hr : PolyT r) :
    PolyT fun x => SlpPolyT_m (sd x) (r x) := by
  have := SlpPolyT_sc hs
  unfold SlpPolyT_m SData.scope
  fun_prop

private theorem SlpPolyT_ok_polyT {r : α → List ℕ} (hr : PolyT r) : PolyT fun x => SlpPolyT_ok (r x) := by
  unfold SlpPolyT_ok
  fun_prop

private theorem SlpPolyT_step_polyT {sd : α → SData} {s : α → List ℕ × List (List ℕ)} (hs : PolyT sd)
    (hst : PolyT s) : PolyT fun x => SlpPolyT_step (sd x) (s x) := by
  have h1 := SlpPolyT_m_polyT hs (fst hst)
  have h2 := SlpPolyT_ok_polyT (fst hst)
  unfold SlpPolyT_step
  fun_prop

private theorem SlpPolyT_len_step (sd : SData) (s : List ℕ × List (List ℕ)) :
    len (SlpPolyT_step sd s) ≤ len s + 8 := by
  obtain ⟨r, acc⟩ := s
  unfold SlpPolyT_step
  split
  · have e1 := len_append acc [r.take (SlpPolyT_m sd r)]
    have e2 := len_append (r.take (SlpPolyT_m sd r)) (r.drop (SlpPolyT_m sd r))
    rw [List.take_append_drop] at e2
    simp only [len_pair, len_cons, len_nil] at *
    omega
  · have := len_drop_le r 1
    simp only [len_pair]
    omega

private theorem SlpPolyT_parse_polyT :
    PolyT fun p : SData × List ℕ => (parseInstrs p.1 p.2.length p.2).map onats := by
  have h : PolyT fun p : SData × List ℕ =>
      (p.2.map fun _ => ()).foldl (fun s _ => SlpPolyT_step p.1 s) (p.2, ([] : List (List ℕ))) := by
    refine PolyT.foldl_add (l := fun p : SData × List ℕ => p.2.map fun _ => ())
      (a := fun p : SData × List ℕ => (p.2, ([] : List (List ℕ))))
      (g := fun p s _ => SlpPolyT_step p.1 s) (by fun_prop) (by fun_prop) ?_
      ⟨fun _ => 8, PB.const 8, fun x c _ _ => SlpPolyT_len_step x.1 c⟩
    exact SlpPolyT_step_polyT (fst (fst id')) (fst (snd id'))
  refine (snd h).congr fun p => ?_
  rw [List.map_const', SlpPolyT_fold, List.nil_append]

end SlpPolyT

/-- **V12b.** -/
theorem slpInit_polyT : PolyT slpInit := by
  have hq : PolyT fun a : VPrep × List Bool =>
      (parseInstrs a.1.1 (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats :=
    PolyT.comp (g := fun a : VPrep × List Bool => (a.1.1, RingCSP.Group3.decNats a.2))
      SlpPolyT.SlpPolyT_parse_polyT
      (PolyT.prodMk (by fun_prop) (PolyT.comp RingCSP.Group3.decNats_polyT (by fun_prop)))
  have h : PolyT fun a : VPrep × List Bool =>
      ((([] : List Unit), a.1.2.2.2.2.2, a.1.2.2.2.1, a.1.2.2.2.2.1, a.1.2.2.1, a.1.2.1,
        (parseInstrs a.1.1 (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats,
        ([] : List ℕ)) : SlpState) := by
    fun_prop
  exact h.congr fun _ => rfl

/-- **V12b.** -/
theorem slpStep_polyT : PolyT slpStep := by
  have he : PolyT fun p : SlpState × List ℕ × List (List ℕ) =>
      execV (min p.1.2.1 p.1.1.length) p.1.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.2 p.2.1 :=
    PolyT.comp (f := fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      execV (min a.2.1 a.1.length) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2)
      (g := fun p : SlpState × List ℕ × List (List ℕ) =>
        (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2.2, p.2.1))
      execV_polyT (by fun_prop)
  have hc : PolyT fun p : SlpState × List ℕ × List (List ℕ) =>
      ((p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.1, p.2.2,
        p.1.2.2.2.2.2.2.2 ++ [execV (min p.1.2.1 p.1.1.length) p.1.2.2.1 p.1.2.2.2.2.1
          p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.2 p.2.1]) : SlpState) := by
    fun_prop
  have hm := PolyT.listCases (l := fun s : SlpState => s.2.2.2.2.2.2.1) (d := fun s => s)
    (f := fun (s : SlpState) w ws => ((s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ws,
        s.2.2.2.2.2.2.2 ++ [execV (min s.2.1 s.1.length) s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
            s.2.2.2.2.2.2.2 w]) : SlpState)) (by fun_prop) (by fun_prop) hc
  have h := PolyT.ite' (c := fun s : SlpState => s.1.length < s.2.1)
    (f := fun s : SlpState => ((() :: s.1, s.2) : SlpState)) (by fun_prop) (by fun_prop) hm
  refine h.congr fun s => ?_
  unfold slpStep
  split_ifs
  · rfl
  · rcases s with ⟨a, b, c, d, e, f, _ | ⟨w, ws⟩, g⟩ <;> rfl

/-- **V12b.** -/
theorem slpOut_polyT : PolyT slpOut := by
  have h : PolyT fun s : SlpState =>
      if (decide (s.2.1 ≤ s.1.length) && s.2.2.2.2.2.2.1.isEmpty) = true then
        some (decide (s.2.2.1 * s.2.2.2.1 < Nat.size ((s.2.2.2.2.2.2.2.getLast?).getD 0)))
      else none := by
    fun_prop
  refine h.congr fun s => ?_
  unfold slpOut
  simp [List.isEmpty_iff]

/-- **V12b.** -/
theorem slpM_isPolyT : Nonempty (IsPolyT slpM) :=
  ⟨{ enc := inferInstanceAs (Enc SlpState)
     carried := inferInstanceAs (Carried SlpState)
     init := slpInit_polyT
     step := slpStep_polyT
     out := slpOut_polyT }⟩

end RingCSP.Value
