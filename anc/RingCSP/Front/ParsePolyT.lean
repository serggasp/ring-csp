module

public import RingCSP.Front.DecodePolyT

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT Groundwork

/-- `pStep` with the symbol given by its number `symIdx s`. -/
private def ParsePolyT_stepN (p : PSt × ℕ) : Option PSt :=
  if p.1.1 = 0 then
    if p.2 = 2 then some (2, p.1.2.1, p.1.2.2.1, false, [])
    else if p.2 = 3 then some (2, p.1.2.1, p.1.2.2.1, true, [])
    else if p.2 = 5 then some (3, p.1.2.1, p.1.2.2.1, false, [])
    else if p.2 = 7 then
      (bif p.1.2.2.1.isEmpty then some (4, p.1.2.1, [], false, []) else none)
    else none
  else if p.1.1 = 2 then
    if p.2 = 0 then some (2, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2 ++ [false])
    else if p.2 = 1 then some (2, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2 ++ [true])
    else if p.2 = 4 then
      some (0, p.1.2.1, p.1.2.2.1 ++ [mkLit p.1.2.2.2.1 p.1.2.2.2.2], false, [])
    else none
  else if p.1.1 = 3 then
    if p.2 = 6 then some (0, p.1.2.1 ++ [p.1.2.2.1], [], false, []) else none
  else none

private theorem ParsePolyT_stepN_eq (st : PSt) (s : CodeSymbol) :
    pStep st s = ParsePolyT_stepN (st, symIdx s) := by
  obtain ⟨m, F, cl, ng, nm⟩ := st
  rcases s with (_ | _) | k
  · rcases m with _ | _ | _ | _ | m <;> simp [pStep, ParsePolyT_stepN, symIdx]
  · rcases m with _ | _ | _ | _ | m <;> simp [pStep, ParsePolyT_stepN, symIdx]
  · fin_cases k <;> rcases m with _ | _ | _ | _ | m <;> cases cl <;>
      simp [pStep, ParsePolyT_stepN, symIdx]

@[fun_prop] private theorem ParsePolyT_mkLit {α : Type} [Enc α] {f : α → Bool} {g : α → Variable}
    (hf : PolyT f) (hg : PolyT g) : PolyT fun x => mkLit (f x) (g x) := by
  have h : PolyT fun p : Bool × Variable => mkLit p.1 p.2 :=
    PolyT.of_wd (f := fun p : Bool × Variable => (!p.1, p.2)) (by fun_prop) id (fun _ => rfl)
      (fun p => by rcases p with ⟨_ | _, nm⟩ <;> rfl)
  exact PolyT.comp h (PolyT.prodMk hf hg)

private theorem ParsePolyT_stepN_polyT : PolyT ParsePolyT_stepN := by
  unfold ParsePolyT_stepN
  refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) ?_ ?_
  · refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) ?_
    refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) ?_
    refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) ?_
    refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) ?_ (by fun_prop)
    exact PolyT.cond' (by fun_prop) (by fun_prop) (by fun_prop)
  refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) ?_ ?_
  · refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) ?_
    refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) ?_
    exact PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) ?_ (by fun_prop)
  exact PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

/-- **F02b.** -/
theorem pStep_polyT : PolyT fun p : PSt × CodeSymbol => pStep p.1 p.2 :=
  PolyT.of_wd ParsePolyT_stepN_polyT (fun p => (p.1, symIdx p.2)) (fun _ => rfl)
    (fun p => by rw [ParsePolyT_stepN_eq])

private theorem ParsePolyT_len_lit (ng : Bool) (nm : Variable) : len (mkLit ng nm) = len nm + 3 := by
  have : len (mkLit ng nm) = len (!ng, nm) := by cases ng <;> rfl
  rw [this, len_pair, len_bool]; omega

private theorem ParsePolyT_len_mode {m : ℕ} (h : m ≤ 4) : len m ≤ 11 :=
  (len_nat_mono h).trans (by decide)

private theorem ParsePolyT_len_step (st st' : PSt) (s : CodeSymbol) (h : pStep st s = some st') :
    len st' ≤ len st + 30 := by
  rw [ParsePolyT_stepN_eq] at h
  obtain ⟨m, F, cl, ng, nm⟩ := st
  have hm : 2 ≤ len m := by rw [len_nat]; omega
  have hF := len_append F [cl]
  have hc := len_append cl [mkLit ng nm]
  have hn := len_append nm [false]
  have hn' := len_append nm [true]
  have h2 : len (2 : ℕ) ≤ 11 := ParsePolyT_len_mode (by omega)
  have h3 : len (3 : ℕ) ≤ 11 := ParsePolyT_len_mode (by omega)
  have h4 : len (4 : ℕ) ≤ 11 := ParsePolyT_len_mode (by omega)
  have h0 : len (0 : ℕ) ≤ 11 := ParsePolyT_len_mode (by omega)
  have hcl := two_le_len_list cl
  have hnm := two_le_len_list nm
  simp only [ParsePolyT_stepN] at h
  split_ifs at h <;>
    first
    | (simp at h; done)
    | (obtain rfl := Option.some.inj h
       simp only [len_pair, len_cons, len_nil, len_bool, ParsePolyT_len_lit] at *; omega)
    | (cases hb : cl.isEmpty <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
       · simp at h
       · obtain rfl := Option.some.inj h
         simp only [len_pair, len_cons, len_nil, len_bool, ParsePolyT_len_lit] at *; omega)

private theorem ParsePolyT_run_polyT :
    PolyT fun w : List CodeSymbol => w.foldl (fun o s => o.bind fun st => pStep st s) (some pInit) := by
  refine PolyT.foldl_add (l := fun w => w) (a := fun _ => some pInit)
    (g := fun _ o s => o.bind fun st => pStep st s) PolyT.id' (PolyT.const _) ?_
    ⟨fun _ => 30, PB.const 30, fun _ o s _ => ?_⟩
  · exact PolyT.optionBind (f := fun (p : List CodeSymbol × Option PSt × CodeSymbol) st => pStep st p.2.2)
      (PolyT.comp pStep_polyT (g := fun q : (List CodeSymbol × Option PSt × CodeSymbol) × PSt =>
        (q.2, q.1.2.2)) (by fun_prop)) (by fun_prop)
  · rcases o with _ | st
    · simp [len_none]
    · show len (pStep st s) ≤ _
      rcases h : pStep st s with _ | st'
      · simp [len_none, len_some]
      · have := ParsePolyT_len_step st st' s h
        simp only [len_some]; omega

/-- **F02b.** -/
theorem parseSyms_polyT : PolyT parseSyms := by
  refine (PolyT.optionBind (f := fun _ st => if st.1 = 4 then some st.2.1 else none)
    ?_ ParsePolyT_run_polyT).congr fun w => ?_
  · exact PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  · unfold parseSyms
    generalize w.foldl (fun o s => o.bind fun st => pStep st s) (some pInit) = o
    rcases o with _ | ⟨m, F, cl, ng, nm⟩
    · rfl
    · rcases m with _ | _ | _ | _ | _ | m <;> simp

/-- **F02b.** The decoder of the TM2 input word is polynomial-time. -/
theorem decodeWord_polyT : PolyT decodeWord :=
  (PolyT.optionBind (f := fun _ F => parseSyms F) (PolyT.comp parseSyms_polyT (by fun_prop))
    decodeBlocks_polyT).congr fun _ => rfl

end RingCSP.Front
