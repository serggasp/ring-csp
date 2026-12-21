module

public import RingCSP.Circ.MDefs
public import RingCSP.Value.MachinePolyT

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

open Groundwork.PolyT

variable {α : Type} [Enc α]

private theorem ExecPolyT_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

/-! ### Parsing the instructions (copy of the parser of `Cont/EPolyT.lean`, renamed) -/

namespace ExecPolyT_Parse

/-- The number of numbers of the next instruction (if it is a valid one). -/
private def m (sd : SData) (r : List ℕ) : ℕ :=
  if r.headD 0 = 0 ∨ r.headD 0 = 1 then 1
  else if r.headD 0 = 2 then 2
  else if r.headD 0 = 3 ∨ r.headD 0 = 4 then 3
  else (sd.scope (r.getD 1 0)).length + 2

/-- The next numbers start a valid instruction. -/
private def ok (r : List ℕ) : Bool :=
  !r.isEmpty && (decide (r.headD 0 ≤ 1) || (decide (r.headD 0 = 2) && decide (2 ≤ r.length)) ||
    ((decide (r.headD 0 = 3) || decide (r.headD 0 = 4)) && decide (3 ≤ r.length)) ||
    (decide (r.headD 0 = 5) && decide (2 ≤ r.length)))

/-- One round of the parser. -/
private def step (sd : SData) (s : List ℕ × List (List ℕ)) : List ℕ × List (List ℕ) :=
  if ok s.1 then (s.1.drop (m sd s.1), s.2 ++ [s.1.take (m sd s.1)])
  else (s.1.drop 1, s.2)

set_option linter.unusedSimpArgs false in
private theorem fold (sd : SData) : ∀ (f : ℕ) (r : List ℕ) (acc : List (List ℕ)),
    ((List.replicate f ()).foldl (fun s _ => step sd s) (r, acc)).2 =
      acc ++ (parseInstrs sd f r).map onats := by
  intro f
  induction f with
  | zero => intro r acc; simp [parseInstrs]
  | succ f ih =>
    intro r acc
    rw [List.replicate_succ, List.foldl_cons, ← Prod.mk.eta (p := step sd (r, acc)), ih]
    rcases r with _ | ⟨t, l⟩
    · cases f <;> simp [step, ok, parseInstrs]
    rcases t with _ | _ | _ | _ | _ | _ | t
    · simp [step, ok, m, parseInstrs, onats]
    · simp [step, ok, m, parseInstrs, onats]
    · rcases l with _ | ⟨i, l⟩
      · simp [step, ok, m, parseInstrs, onats]
      · simp [step, ok, m, parseInstrs, onats]
    · rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
      · simp [step, ok, m, parseInstrs, onats]
      · simp [step, ok, m, parseInstrs, onats]
      · simp [step, ok, m, parseInstrs, onats]
    · rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
      · simp [step, ok, m, parseInstrs, onats]
      · simp [step, ok, m, parseInstrs, onats]
      · simp [step, ok, m, parseInstrs, onats]
    · rcases l with _ | ⟨k, l⟩
      · simp [step, ok, m, parseInstrs, onats]
      · simp [step, ok, m, parseInstrs, onats]
    · simp [step, ok, m, parseInstrs, onats]

private theorem sc_polyT {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).sc :=
  (snd (snd (snd (ExecPolyT_rep.comp h)))).congr fun _ => rfl

private theorem m_polyT {sd : α → SData} {r : α → List ℕ} (hs : PolyT sd) (hr : PolyT r) :
    PolyT fun x => m (sd x) (r x) := by
  have := sc_polyT hs
  unfold m SData.scope
  fun_prop

private theorem ok_polyT {r : α → List ℕ} (hr : PolyT r) : PolyT fun x => ok (r x) := by
  unfold ok
  fun_prop

private theorem step_polyT {sd : α → SData} {s : α → List ℕ × List (List ℕ)} (hs : PolyT sd)
    (hst : PolyT s) : PolyT fun x => step (sd x) (s x) := by
  have h1 := m_polyT hs (fst hst)
  have h2 := ok_polyT (fst hst)
  unfold step
  fun_prop

private theorem len_step (sd : SData) (s : List ℕ × List (List ℕ)) :
    len (step sd s) ≤ len s + 8 := by
  obtain ⟨r, acc⟩ := s
  unfold step
  split
  · have e1 := len_append acc [r.take (m sd r)]
    have e2 := len_append (r.take (m sd r)) (r.drop (m sd r))
    rw [List.take_append_drop] at e2
    simp only [len_pair, len_cons, len_nil] at *
    omega
  · have := len_drop_le r 1
    simp only [len_pair]
    omega

private theorem parse_polyT :
    PolyT fun p : SData × List ℕ => (parseInstrs p.1 p.2.length p.2).map onats := by
  have h : PolyT fun p : SData × List ℕ =>
      (p.2.map fun _ => ()).foldl (fun s _ => step p.1 s) (p.2, ([] : List (List ℕ))) := by
    refine PolyT.foldl_add (l := fun p : SData × List ℕ => p.2.map fun _ => ())
      (a := fun p : SData × List ℕ => (p.2, ([] : List (List ℕ))))
      (g := fun p s _ => step p.1 s) (by fun_prop) (by fun_prop) ?_
      ⟨fun _ => 8, PB.const 8, fun x c _ _ => len_step x.1 c⟩
    exact step_polyT (fst (fst id')) (fst (snd id'))
  refine (snd h).congr fun p => ?_
  rw [List.map_const', fold, List.nil_append]

end ExecPolyT_Parse

/-! ### Sizes -/

private theorem ExecPolyT_Nunary : Unary fun p : CPrep => p.N := by
  have hK : Unary fun p : CPrep => p.2.2.1.length := Unary.of_length (by fun_prop)
  have hD : Unary fun p : CPrep => p.2.2.2.1.length := Unary.of_length (by fun_prop)
  exact Unary.mul hK (Unary.add hD (Unary.const 1))

/-! ### The oracle and the instruction -/

/-- **P2a.** The oracle is a table lookup with one `%`, polynomial-time. -/
theorem cOr_polyT : PolyT fun z : CPrep × UO => cOr z.1 z.2 := by
  have hK : Unary fun z : CPrep × UO => z.1.2.2.1.length := Unary.of_length (by fun_prop)
  have hD : Unary fun z : CPrep × UO => z.1.2.2.2.1.length := Unary.of_length (by fun_prop)
  have hN : Unary fun z : CPrep × UO => z.1.2.2.1.length * (z.1.2.2.2.1.length + 1) :=
    Unary.mul hK (Unary.add hD (Unary.const 1))
  have hBi : PolyT fun z : CPrep × UO => binIdx z.2.2 := by
    unfold binIdx
    refine PolyT.foldr_add (l := fun z : CPrep × UO => z.2.2) (a := fun _ => 0)
      (g := fun _ v acc => v + 2 * acc) (by fun_prop) (by fun_prop) (by fun_prop)
      ⟨fun n => n + 4, PB.id'.add (PB.const 4), ?_⟩
    intro z c v hv
    show len (v + 2 * c) ≤ len c + (len z + 4)
    have h1 := len_le_of_mem hv
    have h2 : len z = len z.1 + len z.2 + 2 := len_pair _ _
    have h3 : len z.2 = len z.2.1 + len z.2.2 + 2 := len_pair _ _
    have h4 := PolyT.len_dbl_add_le c v
    rw [show v + 2 * c = c + c + v by omega]
    omega
  have hT : PolyT fun z : CPrep × UO => z.1.2.1.getD z.2.1 [] :=
    PolyT.getD (by fun_prop) (by fun_prop) (PolyT.const _)
  have hV : PolyT fun z : CPrep × UO => (z.1.2.1.getD z.2.1 []).getD (binIdx z.2.2) 0 :=
    PolyT.getD hT hBi (PolyT.const 0)
  have hM := PolyT.mod hV (PolyT.two_pow hN)
  exact hM.congr fun z => rfl

/-- **P2b.** One instruction, with the modulus `2^N` read from the state. -/
theorem execC_polyT : PolyT fun z : CPrep × List ℕ × List ℕ => execC z.1 z.2.1 z.2.2 := by
  have hP : PolyT fun a : CPrep × List ℕ × List ℕ => 2 ^ a.1.N :=
    PolyT.two_pow (ExecPolyT_Nunary.comp (by fun_prop))
  have hO : PolyT fun a : CPrep × List ℕ × List ℕ =>
      cOr a.1 ((a.2.2.drop 1).headD 0, a.2.2.drop 2) :=
    PolyT.comp (f := fun z : CPrep × UO => cOr z.1 z.2)
      (g := fun a : CPrep × List ℕ × List ℕ => (a.1, ((a.2.2.drop 1).headD 0, a.2.2.drop 2)))
      cOr_polyT (by fun_prop)
  have hA : PolyT fun a : CPrep × List ℕ × List ℕ => a.2.1.getD ((a.2.2.drop 1).headD 0) 0 := by
    fun_prop
  have hB : PolyT fun a : CPrep × List ℕ × List ℕ => a.2.1.getD ((a.2.2.drop 2).headD 0) 0 := by
    fun_prop
  have hT : PolyT fun a : CPrep × List ℕ × List ℕ => a.2.2.headD 0 := by fun_prop
  have h : PolyT fun a : CPrep × List ℕ × List ℕ =>
      if a.2.2.headD 0 = 0 then 0
      else if a.2.2.headD 0 = 1 then 1 % 2 ^ a.1.N
      else if a.2.2.headD 0 = 2 then
        (2 ^ a.1.N - a.2.1.getD ((a.2.2.drop 1).headD 0) 0 % 2 ^ a.1.N) % 2 ^ a.1.N
      else if a.2.2.headD 0 = 3 then
        (a.2.1.getD ((a.2.2.drop 1).headD 0) 0 + a.2.1.getD ((a.2.2.drop 2).headD 0) 0) % 2 ^ a.1.N
      else if a.2.2.headD 0 = 4 then
        (a.2.1.getD ((a.2.2.drop 1).headD 0) 0 * a.2.1.getD ((a.2.2.drop 2).headD 0) 0) % 2 ^ a.1.N
      else cOr a.1 ((a.2.2.drop 1).headD 0, a.2.2.drop 2) := by
    refine PolyT.ite' (PolyT.decide_eq hT (by fun_prop)) (by fun_prop) ?_
    refine PolyT.ite' (PolyT.decide_eq hT (by fun_prop)) (PolyT.mod (by fun_prop) hP) ?_
    refine PolyT.ite' (PolyT.decide_eq hT (by fun_prop))
      (PolyT.mod (PolyT.sub hP (PolyT.mod hA hP)) hP) ?_
    refine PolyT.ite' (PolyT.decide_eq hT (by fun_prop)) (PolyT.mod (PolyT.add hA hB) hP) ?_
    exact PolyT.ite' (PolyT.decide_eq hT (by fun_prop)) (PolyT.mod (PolyT.mul hA hB) hP) hO
  exact h.congr fun a => rfl

/-! ### The interpreter -/

private theorem ExecPolyT_init : PolyT slpCInit := by
  have hq : PolyT fun a : CPrep × List Bool =>
      (parseInstrs a.1.1 (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats :=
    PolyT.comp (g := fun a : CPrep × List Bool => (a.1.1, RingCSP.Group3.decNats a.2))
      ExecPolyT_Parse.parse_polyT
      (PolyT.prodMk (by fun_prop) (PolyT.comp RingCSP.Group3.decNats_polyT (by fun_prop)))
  have h : PolyT fun a : CPrep × List Bool =>
      ((a.1, (parseInstrs a.1.1 (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats,
        ([] : List ℕ)) : CSt) :=
    PolyT.prodMk (by fun_prop) (PolyT.prodMk hq (PolyT.const []))
  exact h.congr fun _ => rfl

private theorem ExecPolyT_step : PolyT slpCStep := by
  have he : PolyT fun p : CSt × List ℕ × List (List ℕ) => execC p.1.1 p.1.2.2 p.2.1 :=
    PolyT.comp (f := fun z : CPrep × List ℕ × List ℕ => execC z.1 z.2.1 z.2.2)
      (g := fun p : CSt × List ℕ × List (List ℕ) => (p.1.1, p.1.2.2, p.2.1))
      execC_polyT (by fun_prop)
  have hc : PolyT fun p : CSt × List ℕ × List (List ℕ) =>
      ((p.1.1, p.2.2, p.1.2.2 ++ [execC p.1.1 p.1.2.2 p.2.1]) : CSt) := by
    fun_prop
  have hm := PolyT.listCases (l := fun s : CSt => s.2.1) (d := fun s : CSt => s)
    (f := fun (s : CSt) w ws => ((s.1, ws, s.2.2 ++ [execC s.1 s.2.2 w]) : CSt))
    (by fun_prop) (by fun_prop) hc
  refine hm.congr fun s => ?_
  unfold slpCStep
  rcases s with ⟨a, _ | ⟨w, ws⟩, g⟩ <;> rfl

private theorem ExecPolyT_out : PolyT slpCOut := by
  have h : PolyT fun s : CSt =>
      if s.2.1.isEmpty = true then some ((s.2.2.getLast?).getD 0) else none := by
    fun_prop
  refine h.congr fun s => ?_
  unfold slpCOut
  simp [List.isEmpty_iff, List.getLastD_eq_getLast?]

/-- **P2c.** The interpreter is polynomial-time step by step. -/
theorem slpCM_isPolyT : Nonempty (IsPolyT slpCM) :=
  ⟨{ enc := inferInstanceAs (Enc CSt)
     carried := inferInstanceAs (Carried CSt)
     init := ExecPolyT_init
     step := ExecPolyT_step
     out := ExecPolyT_out }⟩

end RingCSP.Circ
