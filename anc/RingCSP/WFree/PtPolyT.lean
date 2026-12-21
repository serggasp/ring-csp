module

public import RingCSP.WFree.PowMod
public import RingCSP.WFree.Prime
public import RingCSP.ContSp.EngSegPolyT

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

section P4Priv

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Value RingCSP.Alg Groundwork.PolyT

variable {α : Type} [Enc α]

private theorem P4_prodN {l : α → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => (len_mul_le e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem P4_optSum_eq (l : List (Option ℕ)) :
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

private theorem P4_optSum {l : α → List (Option ℕ)} (hl : PolyT l) :
    PolyT fun x => optSum (l x) := by
  have h : PolyT fun x => if (l x).all (·.isSome) = true then some ((l x).map (·.getD 0)).sum
      else none := by
    refine ite' (decide_eq_true (all (f := fun _ (o : Option ℕ) => o.isSome) (by fun_prop) hl))
      (some' (sum (map (f := fun _ (o : Option ℕ) => o.getD 0) (by fun_prop) hl))) (const none)
  exact h.congr fun x => by rw [P4_optSum_eq]

private theorem P4_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

private theorem P4_ofRep {g : α → SData} (h : PolyT fun x => (g x).rep) : PolyT g :=
  PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

private theorem P4_dom {g : α → SData} (h : PolyT g) : PolyT fun x => (g x).dom :=
  ((fst (snd (snd P4_rep))).congr fun _ => rfl).comp h

private theorem P4_KV {g : α → SData} (h : PolyT g) : PolyT fun x => KV (g x) := by
  unfold KV
  exact add (sum (map (f := fun _ (x : ℕ) => Nat.size x) (size' (by fun_prop)) (P4_dom h)))
    (const 1)

private theorem P4_KV_unary {g : α → SData} (h : PolyT g) : Unary fun x => KV (g x) := by
  have hl : Unary fun x => ((g x).dom.flatMap Nat.bits).length :=
    Unary.of_length (flatMap (f := fun _ (d : ℕ) => Nat.bits d) (bits (by fun_prop))
      (P4_dom h))
  refine Unary.of_le (Unary.add hl (Unary.const 1)) (P4_KV h) fun x => ?_
  unfold KV
  rw [List.length_flatMap]
  simp [Nat.size_eq_bits_len]

private theorem P4_effSc {d s : α → List ℕ} (hd : PolyT d) (hs : PolyT s) :
    PolyT fun x => effSc (d x) (s x) := by
  unfold effSc
  exact filter (f := fun x (y : ℕ) => decide (2 ≤ (d x).getD y 1))
    (decide_le (const 2) (getD (hd.comp (by fun_prop)) (by fun_prop) (const 1))) hs

private theorem P4_keptC : PolyT fun b : BCsp => keptC b := by
  unfold keptC BCsp.m BCsp.scope BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (k : ℕ) => !(effSc b.2.1 (b.2.2.1.getD k [])).isEmpty)
    (not' (isEmpty (P4_effSc (by fun_prop) (by fun_prop))))
    (range (Unary.of_length (by fun_prop)))

private theorem P4_constC : PolyT fun b : BCsp => constC b := by
  unfold constC BCsp.m BCsp.scope BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (k : ℕ) => (effSc b.2.1 (b.2.2.1.getD k [])).isEmpty)
    (isEmpty (P4_effSc (by fun_prop) (by fun_prop)))
    (range (Unary.of_length (by fun_prop)))

private theorem P4_a0 (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT fun b : BCsp => a0 ev b := by
  unfold a0
  refine P4_optSum (map (f := fun (b : BCsp) (k : ℕ) => ev b.dat k ((b.scope k).map fun _ => 0))
    ?_ P4_constC)
  unfold BCsp.dat BCsp.scope BCsp.sc
  exact hev.comp (prodMk (by fun_prop) (prodMk (by fun_prop)
    (map (f := fun _ (_ : ℕ) => (0 : ℕ)) (const 0) (by fun_prop))))

private theorem P4_keptV : PolyT fun b : BCsp => keptV b := by
  unfold keptV BCsp.n BCsp.domAt BCsp.dom BCsp.sc
  refine filter (f := fun (b : BCsp) (x : ℕ) =>
      decide (2 ≤ b.2.1.getD x 1) && b.2.2.1.any fun s => s.contains x)
    (and' (decide_le (const 2) (by fun_prop))
      (any (f := fun (p : BCsp × ℕ) (s : List ℕ) => s.contains p.2)
        (contains (by fun_prop) (by fun_prop)) (by fun_prop)))
    (range (Unary.of_length (by fun_prop)))

private theorem P4_freeF : PolyT fun b : BCsp => freeF b := by
  unfold freeF
  refine P4_prodN (map (f := fun (b : BCsp) (x : ℕ) => b.domAt x) ?_ ?_)
  · unfold BCsp.domAt BCsp.dom; fun_prop
  · refine filter (f := fun (b : BCsp) (x : ℕ) => !(keptV b).contains x)
      (not' (contains (by fun_prop) (P4_keptV.comp (by fun_prop)))) ?_
    unfold BCsp.n BCsp.dom
    exact range (Unary.of_length (by fun_prop))

private theorem P4_redSD : PolyT fun b : BCsp => redSD b := by
  have hX := P4_keptV
  have hC := P4_keptC
  have hsc : PolyT fun b : BCsp => (keptC b).map fun k =>
      (List.range (keptV b).length).filter fun i => (b.scope k).contains ((keptV b).getD i 0) := by
    refine map (f := fun (b : BCsp) (k : ℕ) =>
      (List.range (keptV b).length).filter fun i => (b.scope k).contains ((keptV b).getD i 0)) ?_ hC
    have hX' : PolyT fun p : BCsp × ℕ => keptV p.1 := hX.comp (fst id')
    refine filter (f := fun (p : BCsp × ℕ) (i : ℕ) => (p.1.scope p.2).contains ((keptV p.1).getD i 0))
      ?_ (range (Unary.of_length hX'))
    unfold BCsp.scope BCsp.sc
    exact contains (getD (hX'.comp (by fun_prop)) (by fun_prop) (const 0)) (by fun_prop)
  refine P4_ofRep ?_
  unfold redSD SData.rep
  refine prodMk (length hX) (prodMk (length hC) (prodMk ?_ hsc))
  refine map (f := fun (b : BCsp) (x : ℕ) => b.domAt x) ?_ hX
  unfold BCsp.domAt BCsp.dom; fun_prop

private theorem P4_encNats : PolyT encNats := by
  have h1 : PolyT encNat := by
    unfold encNat
    exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) (bits id'))
      (by fun_prop)
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)

private theorem P4_sdNats : PolyT sdNats := by
  have h : PolyT fun r : SDataRep =>
      [r.1, r.2.1] ++ r.2.2.1 ++ (r.2.2.2.map fun s => s.length :: s).flatten :=
    append (append (cons' (by fun_prop) (cons' (by fun_prop) (const []))) (by fun_prop))
      (flatten (map (f := fun _ (s : List ℕ) => s.length :: s) (cons' (length (by fun_prop))
        (by fun_prop)) (by fun_prop)))
  exact (h.comp P4_rep).congr fun _ => rfl

private theorem P4_eWord : PolyT eWord := by
  unfold eWord EPrep.sd
  exact P4_encNats.comp (P4_sdNats.comp (by fun_prop))

private theorem P4_Kunary : Unary fun p : EPrep => p.K := by
  have hKV : Unary fun p : EPrep => KV p.1 := P4_KV_unary (by fun_prop)
  refine Unary.of_le hKV ?_ fun p => min_le_right _ _
  unfold EPrep.K EPrep.sd
  exact min' (by fun_prop) hKV.poly

private theorem P4_qVals : PolyT fun z : EPrep × UO => qVals z.1 z.2 := by
  unfold qVals EPrep.sc EPrep.kc EPrep.dom
  have hs : PolyT fun z : EPrep × UO => z.1.2.2.2.1.getD (z.1.2.2.2.2.1.getD z.2.1 0) [] := by
    fun_prop
  refine map (f := fun (z : EPrep × UO) (x : ℕ) => if 2 ≤ z.1.2.2.1.getD x 1 then
      z.2.2.getD ((effSc z.1.2.2.1 (z.1.2.2.2.1.getD (z.1.2.2.2.2.1.getD z.2.1 0) [])).countP
        (· < x)) 0 else 0) ?_ hs
  refine ite' (decide_le (const 2) (by fun_prop)) (getD (by fun_prop) ?_ (const 0)) (const 0)
  exact countP (f := fun (p : (EPrep × UO) × ℕ) (y : ℕ) => decide (y < p.2))
    (decide_lt (by fun_prop) (by fun_prop)) (P4_effSc (by fun_prop) (hs.comp (by fun_prop)))

private theorem P4_redEv (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT fun z : EPrep × UO => redEv ev z.1 z.2 := by
  unfold redEv
  refine hev.comp (prodMk ?_ (prodMk ?_ P4_qVals))
  · fun_prop
  · exact getD (by unfold EPrep.kc; fun_prop) (by fun_prop) (const 0)

private theorem P4_max1 {m : α → ℕ} (hm : PolyT m) : PolyT fun a => max 1 (m a) :=
  (ite' (decide_le (const 1) hm) hm (const 1)).congr fun a => (max_def _ _).symm

/-- The Teichmüller point, polynomial-time (clamped modulus; `q = 0` has exponent `≤ 1`). -/
private theorem P4_teich {q K x : α → ℕ} (hq : PolyT q) (hx : PolyT x) (hK : Unary K) :
    PolyT fun a => teich (q a) (K a) (x a) := by
  have hE : PolyT fun a => q a ^ (K a - 1) :=
    pow_unary hq (Unary.of_le hK (sub hK.poly (const 1)) fun c => Nat.sub_le _ _)
  have hM : PolyT fun a => q a ^ K a := pow_unary hq hK
  have hP : PolyT fun a => powMod (x a) (q a ^ (K a - 1)) (max 1 (q a ^ K a)) :=
    powMod_polyT.comp (g := fun a => (x a, q a ^ (K a - 1), q a ^ K a))
      (prodMk hx (prodMk hE hM))
  have hT0 : PolyT fun a => if K a = 1 then x a else if K a = 0 then 0 else 1 :=
    ite' (decide_eq hK.poly (const 1)) hx
      (ite' (decide_eq hK.poly (const 0)) (const 0) (const 1))
  have h : PolyT fun a => if q a = 0 then (if K a = 1 then x a else if K a = 0 then 0 else 1)
      else powMod (x a) (q a ^ (K a - 1)) (max 1 (q a ^ K a)) :=
    ite' (decide_eq hq (const 0)) hT0 hP
  refine h.congr fun a => ?_
  by_cases h0 : q a = 0
  · rw [if_pos h0]
    unfold teich
    rw [h0, powMod_eq]
    generalize K a = k
    rcases k with _ | _ | k <;> simp [Nat.mod_one]
  · rw [if_neg h0]
    have hpos : 1 ≤ q a ^ K a := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero h0)
    unfold teich
    rw [powMod_eq, powMod_eq, max_eq_right hpos]

/-! ### The selector -/

private theorem P4_ptSel (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT (ptSel ev) := by
  have hsd : PolyT fun b : BCsp => redSD b := P4_redSD
  have hK : PolyT fun b : BCsp => KV (redSD b) := P4_KV hsd
  have hdat : PolyT fun b : BCsp => b.dat := by unfold BCsp.dat; fun_prop
  have hdom : PolyT fun b : BCsp => b.dom := by unfold BCsp.dom; fun_prop
  have hsc : PolyT fun b : BCsp => b.sc := by unfold BCsp.sc; fun_prop
  have hf : PolyT fun p : (BCsp × ℕ) × ℕ =>
      if p.1.2 < p.2 then (Sum.inl 0 : ℕ ⊕ (EPrep × ℕ))
      else if (keptC p.1.1).isEmpty then Sum.inl (if p.1.2 = p.2 then freeF p.1.1 else 0)
      else Sum.inr ((redSD p.1.1, p.1.1.dat, p.1.1.dom, p.1.1.sc, keptC p.1.1, KV (redSD p.1.1),
        0, ([] : List Unit), p.2, freeF p.1.1), p.1.2 - p.2) := by
    refine ite' (decide_lt (snd (fst id')) (snd id')) (inl' (const 0)) ?_
    refine ite' (decide_eq_true (isEmpty (P4_keptC.comp (fst (fst id')))))
      (inl' (ite' (decide_eq (snd (fst id')) (snd id')) (P4_freeF.comp (fst (fst id'))) (const 0)))
      ?_
    refine inr' (prodMk ?_ (sub (snd (fst id')) (snd id')))
    exact prodMk (hsd.comp (fst (fst id'))) (prodMk (hdat.comp (fst (fst id')))
      (prodMk (hdom.comp (fst (fst id'))) (prodMk (hsc.comp (fst (fst id')))
      (prodMk (P4_keptC.comp (fst (fst id'))) (prodMk (hK.comp (fst (fst id')))
      (prodMk (const 0) (prodMk (const ([] : List Unit)) (prodMk (snd id')
        (P4_freeF.comp (fst (fst id')))))))))))
  have h : PolyT fun z : BCsp × ℕ => (a0 ev z.1).elim (Sum.inl 0 : ℕ ⊕ (EPrep × ℕ))
      (fun a => if z.2 < a then Sum.inl 0 else if (keptC z.1).isEmpty then
        Sum.inl (if z.2 = a then freeF z.1 else 0) else
        Sum.inr ((redSD z.1, z.1.dat, z.1.dom, z.1.sc, keptC z.1, KV (redSD z.1), 0,
          ([] : List Unit), a, freeF z.1), z.2 - a)) :=
    optionElim (o := fun z : BCsp × ℕ => a0 ev z.1) (f := fun z a => _)
      ((P4_a0 ev hev).comp (fst id')) (inl' (const 0)) hf
  refine h.congr fun z => ?_
  obtain ⟨b, e⟩ := z
  unfold ptSel
  dsimp only
  rcases hab : a0 ev b with _ | a
  · simp only [Option.elim_none]
  · simp only [Option.elim_some]
    by_cases h1 : e < a <;> by_cases h2 : keptC b = [] <;> simp [h1, h2]

end P4Priv

/-! ### The oracle, the environment, the sum, the coefficient -/

section P4Priv2
open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Value RingCSP.Alg Groundwork.PolyT

private theorem P4_ptLf (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    PolyT fun p : PtEnv × UO => ptLf ev p.1 p.2 := by
  have hr : PolyT fun p : PtEnv × UO => redEv ev p.1.1 p.2 :=
    (P4_redEv ev hev).comp (g := fun p : PtEnv × UO => (p.1.1, p.2))
      (prodMk (fst (fst id')) (snd id'))
  have hpow : PolyT fun p : (PtEnv × UO) × ℕ =>
      powMod p.1.1.2.2.1 p.2 (max 1 p.1.1.2.2.2) :=
    powMod_polyT.comp (g := fun p : (PtEnv × UO) × ℕ =>
      (p.1.1.2.2.1, p.2, p.1.1.2.2.2))
      (prodMk (by fun_prop) (prodMk (snd id') (by fun_prop)))
  have hf : PolyT fun p : (PtEnv × UO) × ℕ =>
      if p.2 ≤ p.1.1.2.1 then powMod p.1.1.2.2.1 p.2 (max 1 p.1.1.2.2.2) else 0 :=
    ite' (decide_le (snd id') (by fun_prop)) hpow (const 0)
  have hn : PolyT fun p : PtEnv × UO => (redEv ev p.1.1 p.2).elim 0
      (fun a => if a ≤ p.1.2.1 then powMod p.1.2.2.1 a (max 1 p.1.2.2.2) else 0) :=
    optionElim (o := fun p : PtEnv × UO => redEv ev p.1.1 p.2)
      (f := fun p a => if a ≤ p.1.2.1 then powMod p.1.2.2.1 a (max 1 p.1.2.2.2) else 0)
      hr (const 0) hf
  refine (PolyT.natCast hn).congr fun p => ?_
  unfold ptLf
  rcases redEv ev p.1.1 p.2 with _ | a
  · simp
  · simp only [Option.elim_some]
    split_ifs <;> simp

private theorem P4_ptEnvAt : PolyT ptEnvAt := by
  have hK : Unary fun z : PtData × ℕ => z.1.1.K := P4_Kunary.comp (by fun_prop)
  have hT : PolyT fun z : PtData × ℕ => teich z.1.2.2.1 z.1.1.K (z.2 + 1) :=
    P4_teich (q := fun z : PtData × ℕ => z.1.2.2.1) (K := fun z : PtData × ℕ => z.1.1.K)
      (x := fun z : PtData × ℕ => z.2 + 1) (by fun_prop) (by fun_prop) hK
  show PolyT fun z : PtData × ℕ => (z.1.1, z.1.2.1, teich z.1.2.2.1 z.1.1.K (z.2 + 1), z.1.2.2.2)
  exact prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hT (by fun_prop)))

private theorem P4_ptTerm : PolyT ptTerm := by
  have hK : Unary fun z : (PtData × ℕ) × ℕ => z.1.1.1.K :=
    P4_Kunary.comp (h := fun z : (PtData × ℕ) × ℕ => z.1.1.1) (by fun_prop)
  have hT : PolyT fun z : (PtData × ℕ) × ℕ => teich z.1.1.2.2.1 z.1.1.1.K (z.1.2 + 1) :=
    P4_teich (q := fun z : (PtData × ℕ) × ℕ => z.1.1.2.2.1)
      (K := fun z : (PtData × ℕ) × ℕ => z.1.1.1.K) (x := fun z : (PtData × ℕ) × ℕ => z.1.2 + 1)
      (by fun_prop) (by fun_prop) hK
  have hE : PolyT fun z : (PtData × ℕ) × ℕ => (z.1.1.2.2.1 - 2) * z.1.1.2.1 :=
    mul (sub (by fun_prop) (const 2)) (by fun_prop)
  have hpow : PolyT fun z : (PtData × ℕ) × ℕ =>
      powMod (teich z.1.1.2.2.1 z.1.1.1.K (z.1.2 + 1)) ((z.1.1.2.2.1 - 2) * z.1.1.2.1)
        (max 1 z.1.1.2.2.2) :=
    powMod_polyT.comp (g := fun z : (PtData × ℕ) × ℕ =>
      (teich z.1.1.2.2.1 z.1.1.1.K (z.1.2 + 1), (z.1.1.2.2.1 - 2) * z.1.1.2.1,
        z.1.1.2.2.2))
      (prodMk hT (prodMk hE (by fun_prop)))
  exact mod (mul hpow (snd id')) (by unfold PtData.M; fun_prop)

private theorem P4_ptSumM (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
    (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    Nonempty (IsPolyT (ptSumM c1 cp x0 ev)) := by
  have hw : PolyT ptWord := P4_eWord.comp (fst id')
  have hmd : PolyT ptMod := snd (snd (snd id'))
  obtain ⟨hE⟩ := segEvalM_isPolyT c1 cp x0 hx htab ptWord hw ptMod hmd (ptLf ev) (P4_ptLf ev hev)
  have : IsPolyT (ptEvalM c1 cp x0 ev) := hE
  have : IsPolyT (Stepped.mapIn ptEnvAt (ptEvalM c1 cp x0 ev)) := IsPolyT.mapIn P4_ptEnvAt
  have : IsPolyT (Stepped.ofFun ptTerm) := IsPolyT.ofFun P4_ptTerm
  have : IsPolyT (Stepped.bind (Stepped.mapIn ptEnvAt (ptEvalM c1 cp x0 ev))
      (Stepped.ofFun ptTerm)) := IsPolyT.bind
  unfold ptSumM
  exact ⟨IsPolyT.foldRange (by unfold PtData.q; fun_prop) (by fun_prop) (by fun_prop)⟩

private theorem P4_ptCoefCore (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
    (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    Nonempty (IsPolyT (ptCoefCore c1 cp x0 ev)) := by
  obtain ⟨hP⟩ := primeFromM_isPolyT
  have : IsPolyT primeFromM := hP
  obtain ⟨hSum⟩ := P4_ptSumM c1 cp x0 hx htab ev hev
  have : IsPolyT (ptSumM c1 cp x0 ev) := hSum
  have hFin : PolyT ptFin := by
    have hQK : PolyT fun z : PtData × ℕ => z.1.2.2.1 ^ z.1.1.K :=
      pow_unary (by fun_prop) (P4_Kunary.comp (h := fun z : PtData × ℕ => z.1.1) (by fun_prop))
    have hinv : PolyT fun z : PtData × ℕ => invQm1 z.1.2.2.1 z.1.1.K :=
      sub hQK (div (sub hQK (const 1)) (sub (by fun_prop) (const 1)))
    exact mod (mul hinv (snd id')) (by unfold PtData.M; fun_prop)
  have hData : PolyT ptData := by
    have hKu : Unary fun z : (EPrep × ℕ) × ℕ => z.1.1.K :=
      P4_Kunary.comp (h := fun z : (EPrep × ℕ) × ℕ => z.1.1) (by fun_prop)
    exact prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
      (pow_unary (by fun_prop) hKu)))
  have hLow : PolyT ptLow := by
    unfold ptLow EPrep.kc
    fun_prop
  have : IsPolyT (Stepped.mapIn ptLow primeFromM) := IsPolyT.mapIn hLow
  have : IsPolyT (Stepped.ofFun ptFin) := IsPolyT.ofFun hFin
  have : IsPolyT (Stepped.bind (ptSumM c1 cp x0 ev) (Stepped.ofFun ptFin)) := IsPolyT.bind
  have : IsPolyT (Stepped.mapIn ptData
      (Stepped.bind (ptSumM c1 cp x0 ev) (Stepped.ofFun ptFin))) := IsPolyT.mapIn hData
  unfold ptCoefCore
  exact ⟨IsPolyT.bind⟩

/-- **P4.** The W-free engine is `IsPolyT` (hypotheses as `engSegM_isPolyT`). -/
theorem engPtM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default)
    (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (hev : PolyT fun q : List ℕ × ℕ × List ℕ => ev q.1 q.2.1 q.2.2) :
    Nonempty (IsPolyT (engPtM c1 cp x0 ev)) := by
  obtain ⟨hC⟩ := P4_ptCoefCore c1 cp x0 hx htab ev hev
  have hS := P4_ptSel ev hev
  have h1 : IsPolyT (Stepped.ofFun (id : ℕ → ℕ)) := IsPolyT.ofFun PolyT.id'
  have hF : PolyT fun z : (EPrep × ℕ) × ℕ => z.1.1.F * z.2 :=
    mul (by unfold EPrep.F; fun_prop) (snd id')
  have : IsPolyT (Stepped.ofFun fun z : (EPrep × ℕ) × ℕ => z.1.1.F * z.2) := IsPolyT.ofFun hF
  have : IsPolyT (Stepped.bind (ptCoefCore c1 cp x0 ev)
      (Stepped.ofFun fun z : (EPrep × ℕ) × ℕ => z.1.1.F * z.2)) := IsPolyT.bind
  unfold engPtM
  exact ⟨IsPolyT.branch hS⟩

end P4Priv2

end RingCSP.WFree
