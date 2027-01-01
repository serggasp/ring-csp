module

public import RingCSP.Sparse3.HMPolySet
public import RingCSP.Sparse3.HMDefs

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork Groundwork.PolyT RingCSP.Sparse2

/-! ### Composition forms of the used rules -/

section Helpers

variable {α : Type} [Enc α]

@[fun_prop] theorem HMPolyRule_hcPad' {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcPad (f x) := by unfold hcPad; fun_prop
@[fun_prop] theorem HMPolyRule_hcN' {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcN (f x) := by unfold hcN; fun_prop
@[fun_prop] theorem HMPolyRule_hcK' {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcK (f x) := by unfold hcK; fun_prop
@[fun_prop] theorem HMPolyRule_hcD' {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcD (f x) := by unfold hcD; fun_prop
@[fun_prop] theorem HMPolyRule_hcC' {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcC (f x) := by unfold hcC; fun_prop

@[fun_prop] theorem HMPolyRule_powP' {a : α → List Unit} {b e : α → ℕ} (ha : PolyT a)
    (hb : PolyT b) (he : PolyT e) : PolyT fun x => powP (a x) (b x) (e x) :=
  (Groundwork.PolyT.comp HMPolySet_powP (prodMk ha (prodMk hb he))).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_rangeP' {a : α → List Unit} {n : α → ℕ} (ha : PolyT a)
    (hn : PolyT n) : PolyT fun x => rangeP (a x) (n x) :=
  (Groundwork.PolyT.comp HMPolySet_rangeP (prodMk ha hn)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_lins' {a : α → ℕ} {b : α → List ℕ} (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => lins (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_lins (prodMk ha hb)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_lunion' {a b : α → List ℕ} (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => lunion (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_lunion (prodMk ha hb)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_lsub' {a b : α → List ℕ} (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => lsub (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_lsub (prodMk ha hb)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_hins' {a : α → List ℕ} {b : α → List (List ℕ)}
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => hins (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_hins (prodMk ha hb)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_hunion' {a b : α → List (List ℕ)} (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => hunion (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_hunion (prodMk ha hb)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_hmin' {a : α → List (List ℕ)} (ha : PolyT a) :
    PolyT fun x => hmin (a x) :=
  (Groundwork.PolyT.comp HMPolySet_hmin ha).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_hbig' {a : α → List (List ℕ)} (ha : PolyT a) :
    PolyT fun x => hbig (a x) :=
  (Groundwork.PolyT.comp HMPolySet_hbig ha).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_vertsL' {a : α → List (List ℕ)} (ha : PolyT a) :
    PolyT fun x => vertsL (a x) :=
  (Groundwork.PolyT.comp HMPolySet_vertsL ha).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_candOfR' {a : α → List ℕ} (ha : PolyT a) :
    PolyT fun x => candOfR (a x) :=
  (Groundwork.PolyT.comp HMPolySet_candOfR ha).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_hlink' {a : α → List ℕ} {b : α → List (List ℕ)}
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => hlink (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_hlink (prodMk ha hb)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_hslink' {a : α → List ℕ} {b : α → List (List ℕ)}
    {c : α → ℕ} (ha : PolyT a) (hb : PolyT b) (hc : PolyT c) :
    PolyT fun x => hslink (a x) (b x) (c x) :=
  (Groundwork.PolyT.comp HMPolySet_hslink (prodMk ha (prodMk hb hc))).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_hcsetCard' {a : α → ℕ} {b : α → List (List ℕ)}
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => hcsetCard (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_hcsetCard (prodMk ha hb)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_degL' {a : α → ℕ} {b : α → List (List ℕ)}
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => degL (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_degL (prodMk ha hb)).congr fun _ => rfl
@[fun_prop] theorem HMPolyRule_combNextR' {a b : α → ℕ} {c : α → List ℕ}
    (ha : PolyT a) (hb : PolyT b) (hc : PolyT c) :
    PolyT fun x => combNextR (a x) (b x) (c x) :=
  (Groundwork.PolyT.comp LPolyT_combNextR (prodMk (prodMk ha hb) hc)).congr fun _ => rfl

end Helpers

theorem HMPolyRule_wN : PolyT fun p : HCtx × List (List ℕ) => wN p.1 p.2 := by
  unfold wN; fun_prop

@[fun_prop] theorem HMPolyRule_wN' {α : Type} [Enc α] {a : α → HCtx}
    {b : α → List (List ℕ)} (ha : PolyT a) (hb : PolyT b) : PolyT fun x => wN (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolyRule_wN (prodMk ha hb)).congr fun _ => rfl

theorem HMPolyRule_csStop : PolyT fun p : HCtx × List (List ℕ) => csStop p.1 p.2 := by
  unfold csStop; fun_prop

theorem HMPolyRule_goodL :
    PolyT fun p : (HCtx × List (List ℕ)) × ℕ × List ℕ => goodL p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h1 : PolyT fun p : (HCtx × List (List ℕ)) × ℕ × List ℕ => decide (2 ≤ p.2.1) :=
    decide_le (const 2) (fst (snd id'))
  have h2 : PolyT fun p : (HCtx × List (List ℕ)) × ℕ × List ℕ => decide (p.2.1 ≤ hcK p.1.1) :=
    decide_le (fst (snd id')) (HMPolyRule_hcK' (fst (fst id')))
  have h3 : PolyT fun p : (HCtx × List (List ℕ)) × ℕ × List ℕ => !p.2.2.isEmpty :=
    not' (isEmpty (snd (snd id')))
  have h4 : PolyT fun p : (HCtx × List (List ℕ)) × ℕ × List ℕ => !p.1.2.contains p.2.2 :=
    not' (contains (snd (snd id')) (snd (fst id')))
  have h5 : PolyT fun p : (HCtx × List (List ℕ)) × ℕ × List ℕ =>
      decide (powP (hcPad p.1.1) (hcD p.1.1) (hcK p.1.1) <
        4 * hcK p.1.1 * wN p.1.1 (hslink p.2.2 p.1.2 p.2.1)) := by
    have ha : PolyT fun p : (HCtx × List (List ℕ)) × ℕ × List ℕ =>
        powP (hcPad p.1.1) (hcD p.1.1) (hcK p.1.1) := by fun_prop
    have hb : PolyT fun p : (HCtx × List (List ℕ)) × ℕ × List ℕ =>
        4 * hcK p.1.1 * wN p.1.1 (hslink p.2.2 p.1.2 p.2.1) := by fun_prop
    exact decide_lt ha hb
  exact (and' (and' (and' (and' h1 h2) h3) h4) h5).congr fun _ => rfl

@[fun_prop] theorem HMPolyRule_goodL' {α : Type} [Enc α] {a : α → HCtx}
    {b : α → List (List ℕ)} {c : α → ℕ} {d : α → List ℕ} (ha : PolyT a) (hb : PolyT b)
    (hc : PolyT c) (hd : PolyT d) : PolyT fun x => goodL (a x) (b x) (c x) (d x) :=
  (Groundwork.PolyT.comp HMPolyRule_goodL (prodMk (prodMk ha hb) (prodMk hc hd))).congr fun _ => rfl

theorem HMPolyRule_sOfL : PolyT fun p : (HCtx × List (List ℕ)) × List ℕ => sOfL p.1.1 p.1.2 p.2 := by
  unfold sOfL; fun_prop

@[fun_prop] theorem HMPolyRule_sOfL' {α : Type} [Enc α] {a : α → HCtx}
    {b : α → List (List ℕ)} {d : α → List ℕ} (ha : PolyT a) (hb : PolyT b)
    (hd : PolyT d) : PolyT fun x => sOfL (a x) (b x) (d x) :=
  (Groundwork.PolyT.comp HMPolyRule_sOfL (prodMk (prodMk ha hb) hd)).congr fun _ => rfl

theorem HMPolyRule_csUpd :
    PolyT fun p : (HCtx × List (List ℕ)) × Option (ℕ × List ℕ) × List ℕ =>
      csUpd p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h : PolyT fun p : (HCtx × List (List ℕ)) × Option (ℕ × List ℕ) × List ℕ =>
      (sOfL p.1.1 p.1.2 p.2.2).elim p.2.1 fun s => p.2.1.elim (some (s, p.2.2)) fun q =>
        if s < q.1 ∨ (s = q.1 ∧ q.2.length < p.2.2.length) then some (s, p.2.2) else p.2.1 := by
    fun_prop
  refine h.congr fun p => ?_
  unfold csUpd
  rcases sOfL p.1.1 p.1.2 p.2.2 with _ | s <;> rcases p.2.1 with _ | ⟨s0, l0⟩ <;> rfl

theorem HMPolyRule_rule1Sel : PolyT rule1Sel := by
  unfold rule1Sel; fun_prop

theorem HMPolyRule_rule1Next : PolyT rule1Next := by
  unfold rule1Next; fun_prop

theorem HMPolyRule_rule1Fin : PolyT rule1Fin := by
  unfold rule1Fin; fun_prop

theorem HMPolyRule_run1Upd : PolyT run1Upd := by
  have h : PolyT fun p : Run1St × RuleOut =>
      p.2.elim (Sum.inr p.1.2.2) fun qf => Sum.inl (p.1.1, p.1.2.1,
        if lsub qf.1 p.1.2.1 then (lunion p.1.2.2.1 qf.1, hmin (hunion p.1.2.2.2 qf.2))
        else (p.1.2.2.1, hmin (hins qf.1 p.1.2.2.2))) := by
    fun_prop
  refine h.congr fun p => ?_
  unfold run1Upd
  rcases p.2 with _ | ⟨q, f⟩ <;> rfl

theorem HMPolyRule_degRuleL :
    PolyT fun p : ℕ × List ℕ × List (List ℕ) => degRuleL p.1 p.2.1 p.2.2 := by
  unfold degRuleL; fun_prop

@[fun_prop] theorem HMPolyRule_degRuleL' {α : Type} [Enc α] {a : α → ℕ}
    {b : α → List ℕ} {c : α → List (List ℕ)} (ha : PolyT a) (hb : PolyT b) (hc : PolyT c) :
    PolyT fun x => degRuleL (a x) (b x) (c x) :=
  (Groundwork.PolyT.comp HMPolyRule_degRuleL (prodMk ha (prodMk hb hc))).congr fun _ => rfl

theorem HMPolyRule_run2StepL :
    PolyT fun p : ℕ × List ℕ × (List ℕ × List (List ℕ)) => run2StepL p.1 p.2.1 p.2.2 := by
  have h : PolyT fun p : ℕ × List ℕ × (List ℕ × List (List ℕ)) =>
      (degRuleL p.1 p.2.2.1 p.2.2.2).elim p.2.2 fun v =>
        if p.2.1.contains v then (lins v p.2.2.1, hmin (hunion p.2.2.2 (hlink [v] p.2.2.2)))
        else (p.2.2.1, hmin (hins [v] p.2.2.2)) := by
    fun_prop
  refine h.congr fun p => ?_
  unfold run2StepL
  rcases degRuleL p.1 p.2.2.1 p.2.2.2 with _ | v <;> rfl

@[fun_prop] theorem HMPolyRule_run2StepL' {α : Type} [Enc α] {a : α → ℕ}
    {b : α → List ℕ} {c : α → List ℕ × List (List ℕ)} (ha : PolyT a) (hb : PolyT b)
    (hc : PolyT c) : PolyT fun x => run2StepL (a x) (b x) (c x) :=
  (Groundwork.PolyT.comp HMPolyRule_run2StepL (prodMk ha (prodMk hb hc))).congr fun _ => rfl

theorem HMPolyRule_run2Body : PolyT run2Body := by
  have h : PolyT fun z : Run2St =>
      (degRuleL z.1 z.2.2.1 z.2.2.2).elim (Sum.inr z.2.2) fun _ =>
        Sum.inl (z.1, z.2.1, run2StepL z.1 z.2.1 z.2.2) := by
    fun_prop
  refine h.congr fun z => ?_
  unfold run2Body
  rcases degRuleL z.1 z.2.2.1 z.2.2.2 with _ | v <;> rfl

end RingCSP.Sparse3
