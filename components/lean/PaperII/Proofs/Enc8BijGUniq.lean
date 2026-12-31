import PaperII.Proofs.Enc8BijGLen

/-! `enc:bijection` (Part G): **the instruction lists are determined** (`enc:paths` (iii), last
sentence). Given the transcripts at the position cells and the array fields, (L5) determines the
first-segment and junction lists (from the instructions received on *base* links) and then the
second-segment lists (from the junction lists of the tasks whose junction is the task). -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- A bounded word is determined by its list. -/
lemma bw_ext {M : ℕ} {w w' : Batch7.PF.BW M} (h : w.toL = w'.toL) : w = w' := by
  obtain ⟨⟨l, hl⟩, f⟩ := w
  obtain ⟨⟨l', hl'⟩, f'⟩ := w'
  have e := List.ofFn_inj'.1 h
  simp only [Sigma.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  cases e2
  rfl

lemma payTask_junc_congr {m : ℕ} {c c' : TaskCore x C} (h1 : c.af = c'.af) (h2 : c.ljn = c'.ljn)
    (s : Side) (w v : Fin (keyData x C).n) :
    payTask b (m := m) (.junc s w v) c = payTask b (m := m) (.junc s w v) c' := by
  obtain ⟨sl, af, as, lf, ljn, ls⟩ := c
  obtain ⟨sl', af', as', lf', ljn', ls'⟩ := c'
  simp only at h1 h2
  subst h1 h2
  rfl

variable {m : ℕ} {cr cr' : Fin (keyData x C).n → TaskCore x C} {pv : Fin (M0 (params x) b) → PosV x C}

/-- **The lists that pass (L5) are unique**, given the transcripts (`pv`) and the array fields. -/
theorem lists_unique {rdv rdv' : Fin (keyData x C).n → RL x C b m → Option (List Bool)}
    (H : ∀ v, RdRest b cr pv v (rdv v)) (H' : ∀ v, RdRest b cr' pv v (rdv' v))
    (hr : ∀ v, RestChk b m v (cr v) (rdv v)) (hr' : ∀ v, RestChk b m v (cr' v) (rdv' v))
    (haf : ∀ v, (cr v).af = (cr' v).af) :
    ∀ v, (cr v).lf = (cr' v).lf ∧ (cr v).ljn = (cr' v).ljn ∧ (cr v).ls = (cr' v).ls := by
  have hbase : ∀ v s, baseInsF b (rdv v) s = baseInsF b (rdv' v) s := by
    intro v s
    unfold baseInsF
    congr 1
    funext q
    rw [(H v).1 s q, (H' v).1 s q]
  have hlf : ∀ v, (cr v).lf = (cr' v).lf := by
    intro v; funext s k
    apply bw_ext
    have e1 := (hr v).2.2.2.2.2.2.2.2.2.2.2.1 s k
    have e2 := (hr' v).2.2.2.2.2.2.2.2.2.2.2.1 s k
    rw [e1, e2]
    exact congrArg (fun l => insListWord (List.filter _ l)) (hbase v s)
  have hljn : ∀ v, (cr v).ljn = (cr' v).ljn := by
    intro v; funext s
    apply bw_ext
    have e1 := (hr v).2.2.2.2.2.2.2.2.2.2.2.2.1 s
    have e2 := (hr' v).2.2.2.2.2.2.2.2.2.2.2.2.1 s
    rw [e1, e2]
    exact congrArg (fun l => insListWord (List.filter _ l)) (hbase v s)
  have hj : ∀ v s, jInsF b (cr v) v (rdv v) s = jInsF b (cr' v) v (rdv' v) s := by
    intro v s
    unfold jInsF
    have ej : jtgt (cr v) v s = jtgt (cr' v) v s := by simp only [jtgt, haf v]
    rw [ej, hljn v]
    congr 1
    congr 1
    funext w
    rw [(H v).2.1 s w, (H' v).2.1 s w, payTask_junc_congr (haf w) (hljn w)]
  refine fun v => ⟨hlf v, hljn v, ?_⟩
  funext s k
  apply bw_ext
  have e1 := (hr v).2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k
  have e2 := (hr' v).2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k
  rw [e1, e2]
  exact congrArg (fun l => insListWord (List.filter _ l)) (hj v s)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.lists_unique
