module

public import RingCSP.Cont.EDefs
public import RingCSP.Value.MachinePolyT
public import RingCSP.Unif.UPIsPolyT

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Rcsp RingCSP.Value Groundwork

open Groundwork.PolyT

variable {α : Type} [Enc α]

namespace EPolyT

private theorem EPolyT_prodN {l : α → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => (len_mul_le e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem EPolyT_optSum_eq (l : List (Option ℕ)) :
    optSum l = if l.all (·.isSome) then some (l.map (·.getD 0)).sum else none := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rcases o with _ | a
    · simp [optSum]
    · by_cases h : l.all (·.isSome) = true
      · simp only [ih, h, ite_true, optSum, List.all_cons, Option.isSome_some, Bool.true_and,
          List.map_cons, Option.getD_some, List.sum_cons]
      · simp only [ih, h, optSum, List.all_cons, Option.isSome_some, Bool.true_and]
        simp

private theorem EPolyT_optSum {l : α → List (Option ℕ)} (hl : PolyT l) :
    PolyT fun x => optSum (l x) := by
  have h : PolyT fun x => if (l x).all (·.isSome) = true then some ((l x).map (·.getD 0)).sum
      else none := by
    refine ite' (decide_eq_true (all (f := fun _ (o : Option ℕ) => o.isSome) (by fun_prop) hl))
      (some' (sum (map (f := fun _ (o : Option ℕ) => o.getD 0) (by fun_prop) hl))) (const none)
  exact h.congr fun x => by rw [EPolyT_optSum_eq]

private theorem EPolyT_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

private theorem EPolyT_ofRep {g : α → SData} (h : PolyT fun x => (g x).rep) : PolyT g :=
  PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

private theorem EPolyT_dom {g : α → SData} (h : PolyT g) : PolyT fun x => (g x).dom :=
  ((fst (snd (snd EPolyT_rep))).congr fun _ => rfl).comp h

private theorem EPolyT_KV {g : α → SData} (h : PolyT g) : PolyT fun x => KV (g x) := by
  unfold KV
  exact add (sum (map (f := fun _ (x : ℕ) => Nat.size x) (size' (by fun_prop)) (EPolyT_dom h)))
    (const 1)

private theorem EPolyT_KV_unary {g : α → SData} (h : PolyT g) : Unary fun x => KV (g x) := by
  have hl : Unary fun x => ((g x).dom.flatMap Nat.bits).length :=
    Unary.of_length (flatMap (f := fun _ (d : ℕ) => Nat.bits d) (bits (by fun_prop))
      (EPolyT_dom h))
  refine Unary.of_le (Unary.add hl (Unary.const 1)) (EPolyT_KV h) fun x => ?_
  unfold KV
  rw [List.length_flatMap]
  simp [Nat.size_eq_bits_len]

end EPolyT

open EPolyT

/-! ### The selector -/

private theorem EPolyT_effSc {d s : α → List ℕ} (hd : PolyT d) (hs : PolyT s) :
    PolyT fun x => effSc (d x) (s x) := by
  unfold effSc
  exact filter (f := fun x (y : ℕ) => decide (2 ≤ (d x).getD y 1))
    (decide_le (const 2) (getD (hd.comp (by fun_prop)) (by fun_prop) (const 1))) hs

private theorem EPolyT_keptC : PolyT fun b : BCsp => keptC b := by
  unfold keptC BCsp.m BCsp.scope BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (k : ℕ) => !(effSc b.2.1 (b.2.2.1.getD k [])).isEmpty)
    (not' (isEmpty (EPolyT_effSc (by fun_prop) (by fun_prop))))
    (range (Unary.of_length (by fun_prop)))

private theorem EPolyT_constC : PolyT fun b : BCsp => constC b := by
  unfold constC BCsp.m BCsp.scope BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (k : ℕ) => (effSc b.2.1 (b.2.2.1.getD k [])).isEmpty)
    (isEmpty (EPolyT_effSc (by fun_prop) (by fun_prop)))
    (range (Unary.of_length (by fun_prop)))

private theorem EPolyT_a0 (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT fun b : BCsp => a0 ev b := by
  unfold a0
  refine EPolyT_optSum (map (f := fun (b : BCsp) (k : ℕ) => ev b.dat k ((b.scope k).map fun _ => 0))
    ?_ EPolyT_constC)
  unfold BCsp.dat BCsp.scope BCsp.sc
  exact hev.comp (prodMk (by fun_prop) (prodMk (by fun_prop)
    (map (f := fun _ (_ : ℕ) => (0 : ℕ)) (const 0) (by fun_prop))))

private theorem EPolyT_keptV : PolyT fun b : BCsp => keptV b := by
  unfold keptV BCsp.n BCsp.domAt BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (x : ℕ) =>
      decide (2 ≤ b.2.1.getD x 1) && b.2.2.1.any fun s => s.contains x)
    (and' (decide_le (const 2) (by fun_prop))
      (any (f := fun (p : BCsp × ℕ) (s : List ℕ) => s.contains p.2)
        (contains (by fun_prop) (by fun_prop)) (by fun_prop)))
    (range (Unary.of_length (by fun_prop)))

private theorem EPolyT_freeF : PolyT fun b : BCsp => freeF b := by
  unfold freeF
  refine EPolyT_prodN (map (f := fun (b : BCsp) (x : ℕ) => b.domAt x) ?_ ?_)
  · unfold BCsp.domAt BCsp.dom; fun_prop
  · refine filter (f := fun (b : BCsp) (x : ℕ) => !(keptV b).contains x)
      (not' (contains (by fun_prop) (EPolyT_keptV.comp (by fun_prop)))) ?_
    unfold BCsp.n BCsp.dom
    exact range (Unary.of_length (by fun_prop))

private theorem EPolyT_redSD : PolyT fun b : BCsp => redSD b := by
  have hX := EPolyT_keptV
  have hC := EPolyT_keptC
  have hsc : PolyT fun b : BCsp => (keptC b).map fun k =>
      (List.range (keptV b).length).filter fun i => (b.scope k).contains ((keptV b).getD i 0) := by
    refine map (f := fun (b : BCsp) (k : ℕ) =>
      (List.range (keptV b).length).filter fun i => (b.scope k).contains ((keptV b).getD i 0)) ?_ hC
    have hX' : PolyT fun p : BCsp × ℕ => keptV p.1 := hX.comp (fst id')
    refine filter (f := fun (p : BCsp × ℕ) (i : ℕ) => (p.1.scope p.2).contains ((keptV p.1).getD i 0))
      ?_ (range (Unary.of_length hX'))
    unfold BCsp.scope BCsp.sc
    exact contains (getD (hX'.comp (by fun_prop)) (by fun_prop) (const 0)) (by fun_prop)
  refine EPolyT_ofRep ?_
  unfold redSD SData.rep
  refine prodMk (length hX) (prodMk (length hC) (prodMk ?_ hsc))
  refine map (f := fun (b : BCsp) (x : ℕ) => b.domAt x) ?_ hX
  unfold BCsp.domAt BCsp.dom; fun_prop

private theorem EPolyT_eSel (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT (eSel ev) := by
  have hD : Unary fun b : BCsp => b.D + 1 := by
    unfold BCsp.D BCsp.deg; exact Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)
  have hz : PolyT fun b : BCsp => (List.range (b.D + 1)).map fun _ => (0 : ℕ) :=
    map (f := fun _ _ => (0 : ℕ)) (const 0) (range hD)
  have hsd := EPolyT_redSD
  have hK := EPolyT_KV hsd
  have hS : PolyT fun p : BCsp × ℕ =>
      if p.1.D < p.2 then (.inl ((List.range (p.1.D + 1)).map fun _ => (0 : ℕ)) : List ℕ ⊕ EPrep)
      else if (keptC p.1).isEmpty then
        .inl ((List.range (p.1.D + 1)).map fun e => if e = p.2 then freeF p.1 else 0)
      else .inr (redSD p.1, p.1.dat, p.1.dom, p.1.sc, keptC p.1, KV (redSD p.1),
        KV (redSD p.1) * (p.1.D - p.2 + 1), p.1.deg, p.2, freeF p.1) := by
    have hD' : PolyT fun p : BCsp × ℕ => p.1.D := by
      unfold BCsp.D BCsp.deg; fun_prop
    refine ite' (decide_lt hD' (snd id')) (inl' (hz.comp (fst id'))) ?_
    refine ite' (decide_eq_true (isEmpty (EPolyT_keptC.comp (fst id')))) ?_ ?_
    · refine inl' (map (f := fun (p : BCsp × ℕ) (e : ℕ) => if e = p.2 then freeF p.1 else 0)
        (ite' (decide_eq (snd id') (by fun_prop)) (EPolyT_freeF.comp (by fun_prop)) (const 0))
        (range (hD.comp (fst id'))))
    · unfold BCsp.dat BCsp.dom BCsp.sc BCsp.deg
      unfold BCsp.D BCsp.deg at hD'
      refine inr' (prodMk (hsd.comp (fst id')) (prodMk (by fun_prop) (prodMk (by fun_prop)
        (prodMk (by fun_prop) (prodMk (EPolyT_keptC.comp (fst id')) (prodMk (hK.comp (fst id'))
        (prodMk (mul (hK.comp (fst id')) (add (sub hD' (snd id')) (const 1)))
        (prodMk (by fun_prop) (prodMk (snd id') (EPolyT_freeF.comp (fst id')))))))))))
  have h : PolyT fun b : BCsp => (a0 ev b).elim
      (.inl ((List.range (b.D + 1)).map fun _ => (0 : ℕ)) : List ℕ ⊕ EPrep)
      (fun a => if b.D < a then (.inl ((List.range (b.D + 1)).map fun _ => (0 : ℕ)))
        else if (keptC b).isEmpty then
          .inl ((List.range (b.D + 1)).map fun e => if e = a then freeF b else 0)
        else .inr (redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b),
          KV (redSD b) * (b.D - a + 1), b.deg, a, freeF b)) :=
    optionElim (EPolyT_a0 ev hev) (inl' hz) hS
  refine h.congr fun b => ?_
  unfold eSel
  rcases a0 ev b with _ | a
  · simp [List.map_const']
  · simp only [Option.elim_some, List.map_const', List.length_range, List.isEmpty_iff]

/-! ### The emitter's word -/

private theorem EPolyT_encNats : PolyT encNats := by
  have h1 : PolyT encNat := by
    unfold encNat
    exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) (bits id'))
      (by fun_prop)
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)

private theorem EPolyT_sdNats : PolyT sdNats := by
  have h : PolyT fun r : SDataRep =>
      [r.1, r.2.1] ++ r.2.2.1 ++ (r.2.2.2.map fun s => s.length :: s).flatten :=
    append (append (cons' (by fun_prop) (cons' (by fun_prop) (const []))) (by fun_prop))
      (flatten (map (f := fun _ (s : List ℕ) => s.length :: s) (cons' (length (by fun_prop))
        (by fun_prop)) (by fun_prop)))
  exact (h.comp EPolyT_rep).congr fun _ => rfl

private theorem EPolyT_eWord : PolyT eWord := by
  unfold eWord EPrep.sd
  exact EPolyT_encNats.comp (EPolyT_sdNats.comp (by fun_prop))

/-! ### Parsing the instructions (as `Value/SlpPolyT`) -/

namespace EParse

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
  (snd (snd (snd (EPolyT_rep.comp h)))).congr fun _ => rfl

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

end EParse

/-! ### The interpreter -/

private theorem EPolyT_init : PolyT slpEInit := by
  have hq : PolyT fun a : EPrep × List Bool =>
      (parseInstrs a.1.1 (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats :=
    PolyT.comp (g := fun a : EPrep × List Bool => (a.1.1, RingCSP.Group3.decNats a.2))
      EParse.parse_polyT
      (PolyT.prodMk (by fun_prop) (PolyT.comp RingCSP.Group3.decNats_polyT (by fun_prop)))
  have h : PolyT fun a : EPrep × List Bool =>
      ((a.1, (parseInstrs a.1.1 (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats,
        ([] : List ℕ)) : ESt) :=
    prodMk (by fun_prop) (prodMk hq (const []))
  exact h.congr fun _ => rfl

private theorem EPolyT_Kunary : Unary fun p : EPrep => p.K := by
  have hKV : Unary fun p : EPrep => KV p.1 := EPolyT_KV_unary (by fun_prop)
  refine Unary.of_le hKV ?_ fun p => min_le_right _ _
  unfold EPrep.K EPrep.sd
  exact min' (by fun_prop) hKV.poly

private theorem EPolyT_Nunary : Unary fun p : EPrep => p.N := by
  have hKV : Unary fun p : EPrep => KV p.1 := EPolyT_KV_unary (by fun_prop)
  have hD : Unary fun p : EPrep => p.D + 1 := by
    unfold EPrep.D EPrep.deg
    exact Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)
  have hM := Unary.mul hKV hD
  refine Unary.of_le hM ?_ fun p => min_le_right _ _
  unfold EPrep.N EPrep.sd
  exact min' (by fun_prop) hM.poly

private theorem EPolyT_qVals : PolyT fun z : EPrep × UO => qVals z.1 z.2 := by
  unfold qVals EPrep.sc EPrep.kc EPrep.dom
  have hs : PolyT fun z : EPrep × UO => z.1.2.2.2.1.getD (z.1.2.2.2.2.1.getD z.2.1 0) [] := by
    fun_prop
  refine map (f := fun (z : EPrep × UO) (x : ℕ) => if 2 ≤ z.1.2.2.1.getD x 1 then
      z.2.2.getD ((effSc z.1.2.2.1 (z.1.2.2.2.1.getD (z.1.2.2.2.2.1.getD z.2.1 0) [])).countP
        (· < x)) 0 else 0) ?_ hs
  refine ite' (decide_le (const 2) (by fun_prop)) (getD (by fun_prop) ?_ (const 0)) (const 0)
  exact countP (f := fun (p : (EPrep × UO) × ℕ) (y : ℕ) => decide (y < p.2))
    (decide_lt (by fun_prop) (by fun_prop)) (EPolyT_effSc (by fun_prop) (hs.comp (by fun_prop)))

private theorem EPolyT_eOr (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT fun z : EPrep × UO => eOr ev z.1 z.2 := by
  have hr : PolyT fun z : EPrep × UO => redEv ev z.1 z.2 := by
    unfold redEv
    refine hev.comp (prodMk ?_ (prodMk ?_ EPolyT_qVals))
    · fun_prop
    · exact getD (by unfold EPrep.kc; fun_prop) (by fun_prop) (const 0)
  have hK : PolyT fun p : (EPrep × UO) × ℕ => p.1.1.K * p.2 :=
    mul (EPolyT_Kunary.poly.comp (by fun_prop)) (by fun_prop)
  have hN : Unary fun p : (EPrep × UO) × ℕ => p.1.1.N := EPolyT_Nunary.comp (by fun_prop)
  have hE : PolyT fun p : (EPrep × UO) × ℕ =>
      2 ^ (if p.1.1.K * p.2 < p.1.1.N then p.1.1.K * p.2 else 0) := by
    refine two_pow (Unary.of_le hN (ite' (decide_lt hK hN.poly) hK (const 0)) fun p => ?_)
    split_ifs with h
    · exact h.le
    · exact Nat.zero_le _
  have h : PolyT fun z : EPrep × UO => (redEv ev z.1 z.2).elim 0 fun a =>
      if z.1.K * a < z.1.N then 2 ^ (if z.1.K * a < z.1.N then z.1.K * a else 0) else 0 :=
    optionElim hr (const 0) (ite' (decide_lt hK hN.poly) hE (const 0))
  refine h.congr fun z => ?_
  unfold eOr
  rcases redEv ev z.1 z.2 with _ | a
  · rfl
  · simp only [Option.elim_some]
    split_ifs <;> rfl

private theorem EPolyT_execE (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT fun a : EPrep × List ℕ × List ℕ => execE ev a.1 a.2.1 a.2.2 := by
  have hP : PolyT fun a : EPrep × List ℕ × List ℕ => 2 ^ a.1.N :=
    two_pow (EPolyT_Nunary.comp (by fun_prop))
  have hO : PolyT fun a : EPrep × List ℕ × List ℕ =>
      eOr ev a.1 ((a.2.2.drop 1).headD 0, a.2.2.drop 2) :=
    PolyT.comp (f := fun z : EPrep × UO => eOr ev z.1 z.2)
      (g := fun a : EPrep × List ℕ × List ℕ => (a.1, ((a.2.2.drop 1).headD 0, a.2.2.drop 2)))
      (EPolyT_eOr ev hev) (by fun_prop)
  have hA : PolyT fun a : EPrep × List ℕ × List ℕ => a.2.1.getD ((a.2.2.drop 1).headD 0) 0 := by
    fun_prop
  have hB : PolyT fun a : EPrep × List ℕ × List ℕ => a.2.1.getD ((a.2.2.drop 2).headD 0) 0 := by
    fun_prop
  have hT : PolyT fun a : EPrep × List ℕ × List ℕ => a.2.2.headD 0 := by fun_prop
  have h : PolyT fun a : EPrep × List ℕ × List ℕ =>
      if a.2.2.headD 0 = 0 then 0
      else if a.2.2.headD 0 = 1 then 1 % 2 ^ a.1.N
      else if a.2.2.headD 0 = 2 then
        (2 ^ a.1.N - a.2.1.getD ((a.2.2.drop 1).headD 0) 0 % 2 ^ a.1.N) % 2 ^ a.1.N
      else if a.2.2.headD 0 = 3 then
        (a.2.1.getD ((a.2.2.drop 1).headD 0) 0 + a.2.1.getD ((a.2.2.drop 2).headD 0) 0) % 2 ^ a.1.N
      else if a.2.2.headD 0 = 4 then
        (a.2.1.getD ((a.2.2.drop 1).headD 0) 0 * a.2.1.getD ((a.2.2.drop 2).headD 0) 0) % 2 ^ a.1.N
      else eOr ev a.1 ((a.2.2.drop 1).headD 0, a.2.2.drop 2) := by
    refine ite' (decide_eq hT (by fun_prop)) (by fun_prop) ?_
    refine ite' (decide_eq hT (by fun_prop)) (PolyT.mod (by fun_prop) hP) ?_
    refine ite' (decide_eq hT (by fun_prop))
      (PolyT.mod (PolyT.sub hP (PolyT.mod hA hP)) hP) ?_
    refine ite' (decide_eq hT (by fun_prop)) (PolyT.mod (PolyT.add hA hB) hP) ?_
    exact ite' (decide_eq hT (by fun_prop)) (PolyT.mod (PolyT.mul hA hB) hP) hO
  exact h.congr fun a => rfl

private theorem EPolyT_step (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT (slpEStep ev) := by
  have he : PolyT fun p : ESt × List ℕ × List (List ℕ) => execE ev p.1.1 p.1.2.2 p.2.1 :=
    PolyT.comp (f := fun a : EPrep × List ℕ × List ℕ => execE ev a.1 a.2.1 a.2.2)
      (g := fun p : ESt × List ℕ × List (List ℕ) => (p.1.1, p.1.2.2, p.2.1))
      (EPolyT_execE ev hev) (by fun_prop)
  have hc : PolyT fun p : ESt × List ℕ × List (List ℕ) =>
      ((p.1.1, p.2.2, p.1.2.2 ++ [execE ev p.1.1 p.1.2.2 p.2.1]) : ESt) := by
    fun_prop
  have hm := PolyT.listCases (l := fun s : ESt => s.2.1) (d := fun s => s)
    (f := fun (s : ESt) w ws => ((s.1, ws, s.2.2 ++ [execE ev s.1 s.2.2 w]) : ESt))
    (by fun_prop) (by fun_prop) hc
  refine hm.congr fun s => ?_
  unfold slpEStep
  rcases s with ⟨a, _ | ⟨w, ws⟩, g⟩ <;> rfl

private theorem EPolyT_out : PolyT slpEOut := by
  have h : PolyT fun s : ESt =>
      if s.2.1.isEmpty = true then some ((s.2.2.getLast?).getD 0) else none := by
    fun_prop
  refine h.congr fun s => ?_
  unfold slpEOut
  simp [List.isEmpty_iff, List.getLastD_eq_getLast?]

private theorem EPolyT_slpEM (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    Nonempty (IsPolyT (slpEM ev)) :=
  ⟨{ enc := inferInstanceAs (Enc ESt)
     carried := inferInstanceAs (Carried ESt)
     init := EPolyT_init
     step := EPolyT_step ev hev
     out := EPolyT_out }⟩

/-! ### Extraction -/

private theorem EPolyT_ePost : PolyT ePost := by
  have hK : Unary fun q : EPrep × ℕ => q.1.K := EPolyT_Kunary.comp (by fun_prop)
  have hD : PolyT fun q : EPrep × ℕ => q.1.D := by
    unfold EPrep.D EPrep.deg; fun_prop
  have hDu : Unary fun q : EPrep × ℕ => q.1.D + 1 := by
    unfold EPrep.D EPrep.deg; exact Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)
  have ha : PolyT fun q : EPrep × ℕ => q.1.a0 := by unfold EPrep.a0; fun_prop
  have hF : PolyT fun q : EPrep × ℕ => q.1.F := by unfold EPrep.F; fun_prop
  have hDa : Unary fun q : EPrep × ℕ => q.1.D - q.1.a0 + 1 :=
    Unary.of_le hDu (add (sub hD ha) (const 1)) fun q => by omega
  have hdig : PolyT fun q : EPrep × ℕ => digitsK q.1.K (q.1.D - q.1.a0) q.2 := by
    unfold digitsK
    refine map (f := fun (q : EPrep × ℕ) (e : ℕ) => q.2 / 2 ^ (q.1.K * e) % 2 ^ q.1.K) ?_ (range hDa)
    exact mod (div_pow (by fun_prop) (const 2) (mul (hK.poly.comp (by fun_prop)) (by fun_prop)))
      (two_pow (hK.comp (by fun_prop)))
  unfold ePost
  refine map (f := fun (q : EPrep × ℕ) (e : ℕ) => if q.1.a0 ≤ e then
      q.1.F * (digitsK q.1.K (q.1.D - q.1.a0) q.2).getD (e - q.1.a0) 0 else 0) ?_ (range hDu)
  exact ite' (decide_le (ha.comp (by fun_prop)) (by fun_prop))
    (mul (hF.comp (by fun_prop)) (getD (hdig.comp (by fun_prop))
      (sub (by fun_prop) (ha.comp (by fun_prop))) (const 0))) (const 0)

/-- **E05.** -/
theorem engM_isPolyT (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
    (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    Nonempty (IsPolyT (engM c1 cp x0 ev)) := by
  obtain ⟨hU⟩ := UM_isPolyT c1 cp x0 htab
  obtain ⟨hS⟩ := EPolyT_slpEM ev hev
  have : IsPolyT (UM c1 cp x0) := hU
  have : IsPolyT (slpEM ev) := hS
  have : IsPolyT (Stepped.mapIn eWord (UM c1 cp x0)) := IsPolyT.mapIn EPolyT_eWord
  have : IsPolyT (engCore c1 cp x0 ev) := by
    unfold engCore
    exact IsPolyT.bind
  have : IsPolyT (Stepped.ofFun ePost) := IsPolyT.ofFun EPolyT_ePost
  have : IsPolyT (Stepped.bind (engCore c1 cp x0 ev) (Stepped.ofFun ePost)) := IsPolyT.bind
  have : IsPolyT (Stepped.ofFun (id : List ℕ → List ℕ)) := IsPolyT.ofFun PolyT.id'
  unfold engM
  exact ⟨IsPolyT.branch (EPolyT_eSel ev hev)⟩

end RingCSP.Cont
