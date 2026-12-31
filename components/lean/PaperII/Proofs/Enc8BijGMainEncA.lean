import PaperII.Proofs.Enc8BijGMainRows
import PaperII.Proofs.Enc8BijGTrBij

/-! `enc:bijection` (Part G): **a term of `ℒ_{𝔟,F,𝔛}` as a trial term and a vertex part.** A term
of `ℒ_{𝔟,F,𝔛}` is the pair of the trial term of its task cores, rows and position values
(`toTr`) and of its *vertex part* (`vpOf`: the vertex slots of the task cells, the values of the
port cells and the relations `oc_u` of the test cells). The checks of the kinds that the trial
system keeps read only the trial term, so a term of `ℒ_{𝔟,F,𝔛}` is locally valid exactly if its
trial term is a locally valid trial term and its vertex checks hold (`VOk`: `VertChk` at the task
cells, the checks of the port, constraint and test cells). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

variable (b) in
/-- **The vertex part** of a term of `ℒ_{𝔟,F,𝔛}`: the vertex slots of the task cells, the values of
the port cells and the relations of the test cells. -/
abbrev VP := ((v : Fin (keyData x C).n) → VS b v) × ((p : Fin (2 * (keyData x C).r')) → PX b p) ×
  (Fin x.U.card → Batch7.PF.Rel)

/-- The trial term of a term of `ℒ_{𝔟,F,𝔛}`: task cores, rows and position values. -/
def toTr (t : (Lsys b S X).Term) : (Ltr b S).Term := fun δ =>
  match δ with
  | .inl v => (t (.inl v)).1
  | .inr (.inl _) => ()
  | .inr (.inr (.inl _)) => ()
  | .inr (.inr (.inr (.inl _))) => ()
  | .inr (.inr (.inr (.inr (.inl ς)))) => t (.inr (.inr (.inr (.inr (.inl ς)))))
  | .inr (.inr (.inr (.inr (.inr q)))) => t (.inr (.inr (.inr (.inr (.inr q)))))

/-- The vertex part of a term of `ℒ_{𝔟,F,𝔛}`. -/
def vpOf (t : (Lsys b S X).Term) : VP b :=
  (fun v => (t (.inl v)).2, fun p => t (.inr (.inl p)), fun u => t (.inr (.inr (.inr (.inl u)))))

/-- The term of `ℒ_{𝔟,F,𝔛}` with a given trial term and vertex part. -/
def asmM (X : Expo.Cand (nPV x C b)) (t0 : (Ltr b S).Term) (vp : VP b) : (Lsys b S X).Term := fun δ =>
  match δ with
  | .inl v => (t0 (.inl v), vp.1 v)
  | .inr (.inl p) => vp.2.1 p
  | .inr (.inr (.inl _)) => ()
  | .inr (.inr (.inr (.inl u))) => vp.2.2 u
  | .inr (.inr (.inr (.inr (.inl ς)))) => t0 (.inr (.inr (.inr (.inr (.inl ς)))))
  | .inr (.inr (.inr (.inr (.inr q)))) => t0 (.inr (.inr (.inr (.inr (.inr q)))))

lemma toTr_asmM (t0 : (Ltr b S).Term) (vp : VP b) : toTr (asmM X t0 vp) = t0 := by
  funext δ
  rcases δ with v | p | c | u | ς | q
  · rfl
  · exact Subsingleton.elim (α := Unit) _ _
  · exact Subsingleton.elim (α := Unit) _ _
  · exact Subsingleton.elim (α := Unit) _ _
  · rfl
  · rfl

lemma vpOf_asmM (t0 : (Ltr b S).Term) (vp : VP b) : vpOf (asmM X t0 vp) = vp := rfl

lemma asmM_eta (t : (Lsys b S X).Term) : asmM X (toTr t) (vpOf t) = t := by
  funext δ
  rcases δ with v | p | c | u | ς | q
  · rfl
  · rfl
  · exact Subsingleton.elim (α := Unit) _ _
  · rfl
  · rfl
  · rfl

lemma asmM_inj {t0 t0' : (Ltr b S).Term} {vp vp' : VP b}
    (e : asmM X t0 vp = asmM X t0' vp') : t0 = t0' ∧ vp = vp' := by
  have h1 := congrArg toTr e
  rw [toTr_asmM, toTr_asmM] at h1
  exact ⟨h1, congrArg vpOf e⟩

/-! ### The trial kinds read the trial term -/

lemma rcvM_trial (t : (Lsys b S X).Term) (δ : GCell x C b S.length) {l : RL x C b S.length}
    (hl : TrialKind l) : rcvM t δ l = rcvT (toTr t) δ l := by
  unfold rcvM rcvT
  by_cases hc : OKm S l ∧ rcvR l = δ
  · rw [dif_pos hc, dif_pos ⟨⟨hc.1, hl⟩, hc.2⟩]
    cases l
    all_goals first | (exfalso; exact hl) | rfl
  · rw [dif_neg hc, dif_neg fun h => hc ⟨h.1.1, h.2⟩]

lemma coreChk_congr {m : ℕ} {v : Fin (keyData x C).n} {core : TaskCore x C}
    {rd rd' : RL x C b m → Option (List Bool)} (h : ∀ l, TrialKind l → rd l = rd' l) :
    CoreChk b m v core rd ↔ CoreChk b m v core rd' := by
  have h1 : ∀ i w u, rd (.notice i w u) = rd' (.notice i w u) := fun _ _ _ => h _ trivial
  have h2 : ∀ i w u, rd (.copyL i w u) = rd' (.copyL i w u) := fun _ _ _ => h _ trivial
  have h3 : ∀ i w u, rd (.copyW i w u) = rd' (.copyW i w u) := fun _ _ _ => h _ trivial
  have h4 : ∀ i kd u j r y, rd (.cert i kd u j r y) = rd' (.cert i kd u j r y) :=
    fun _ _ _ _ _ _ => h _ trivial
  have h5 : ∀ s q, rd (.base s q) = rd' (.base s q) := fun _ _ => h _ trivial
  have h6 : ∀ s j w u, rd (.arrF s j w u) = rd' (.arrF s j w u) := fun _ _ _ _ => h _ trivial
  have h7 : ∀ s j w u, rd (.arrS s j w u) = rd' (.arrS s j w u) := fun _ _ _ _ => h _ trivial
  have h8 : ∀ s w u, rd (.junc s w u) = rd' (.junc s w u) := fun _ _ _ => h _ trivial
  simp only [CoreChk, h1, h2, h3, h4, h5, h6, h7, h8]

lemma posChk_congr {m : ℕ} {q : Fin (M0 (params x) b)} {pv : PosV x C}
    {rd rd' : RL x C b m → Option (List Bool)} (h : ∀ l, TrialKind l → rd l = rd' l) :
    PosChk b m q pv rd ↔ PosChk b m q pv rd' := by
  have h1 : ∀ ς q, rd (.request ς q) = rd' (.request ς q) := fun _ _ => h _ trivial
  simp only [PosChk, h1]

variable (X) in
/-- **The vertex checks** of a term of `ℒ_{𝔟,F,𝔛}`: `VertChk` at the task cells and the checks of
the port, constraint and test cells. -/
def VOk (t : (Lsys b S X).Term) : Prop :=
  (∀ v, VertChk b S.length X v (t (.inl v)).1 (t (.inl v)).2 (rcvM t (.inl v))) ∧
  (∀ p, ChkM b S X (.inr (.inl p)) (t (.inr (.inl p))) (rcvM t (.inr (.inl p)))) ∧
  (∀ c, ChkM b S X (.inr (.inr (.inl c))) (t (.inr (.inr (.inl c)))) (rcvM t (.inr (.inr (.inl c))))) ∧
  ∀ u, ChkM b S X (.inr (.inr (.inr (.inl u)))) (t (.inr (.inr (.inr (.inl u)))))
    (rcvM t (.inr (.inr (.inr (.inl u)))))

/-- **A term of `ℒ_{𝔟,F,𝔛}` is locally valid exactly if its trial term is and its vertex checks
hold.** -/
theorem validM_iff_tr (t : (Lsys b S X).Term) :
    (Lsys b S X).Valid t ↔ (Ltr b S).Valid (toTr t) ∧ VOk X t := by
  rw [validM_iff, validT_iff]
  have hc : ∀ δ, ∀ l, TrialKind l → rcvM t δ l = rcvT (toTr t) δ l := fun δ l hl => rcvM_trial t δ hl
  constructor
  · intro H
    refine ⟨?_, fun v => (H (.inl v)).2, fun p => H _, fun c => H _, fun u => H _⟩
    rintro (v | p | c | u | ς | q)
    · exact (coreChk_congr (hc _)).1 (H (.inl v)).1
    · trivial
    · trivial
    · trivial
    · exact H (.inr (.inr (.inr (.inr (.inl ς)))))
    · exact (posChk_congr (hc _)).1 (H (.inr (.inr (.inr (.inr (.inr q))))))
  · rintro ⟨H, hV, hP, hC, hU⟩
    rintro (v | p | c | u | ς | q)
    · exact ⟨(coreChk_congr (hc _)).2 (H (.inl v)), hV v⟩
    · exact hP p
    · exact hC c
    · exact hU u
    · exact H (.inr (.inr (.inr (.inr (.inl ς)))))
    · exact (posChk_congr (hc _)).2 (H (.inr (.inr (.inr (.inr (.inr q))))))

/-! ### Totals of the additive quantities -/

/-- The totals of the additive quantities of a vertex part (coordinates `0`-`3`). -/
def vTot (vp : VP b) (i : Fin 11) : ℤ :=
  ∑ v : Fin (keyData x C).n, ∑ a : AtTask b v, (match vp.1 v a with
    | some val => vAdd val i
    | none => 0) +
  ∑ p : Fin (2 * (keyData x C).r'), (match portV (b := b) p with
    | some zz => vAdd (vp.2.1 p zz) i
    | none => 0)

lemma vAdd_high' {z : PV x C b} (val : VValG b z) (i : Fin 11) (hi : 4 ≤ (i : ℕ)) : vAdd val i = 0 := by
  unfold vAdd
  split <;> simp_all

lemma vTot_high (vp : VP b) (i : Fin 11) (hi : 4 ≤ (i : ℕ)) : vTot vp i = 0 := by
  unfold vTot
  refine (add_eq_zero_iff_of_nonneg ?_ ?_).2 ⟨?_, ?_⟩ <;>
  first
  | (refine Finset.sum_nonneg fun _ _ => ?_; first
      | (refine Finset.sum_nonneg fun _ _ => ?_; split <;> simp [vAdd_high' _ i hi])
      | (split <;> simp [vAdd_high' _ i hi]))
  | (refine Finset.sum_eq_zero fun _ _ => ?_; first
      | (refine Finset.sum_eq_zero fun _ _ => ?_; split <;> simp [vAdd_high' _ i hi])
      | (split <;> simp [vAdd_high' _ i hi]))

/-- **The totals of a term of `ℒ_{𝔟,F,𝔛}`**: those of its vertex part and of its trial term. -/
theorem subtot_split (t : (Lsys b S X).Term) (i : Fin 11) :
    ∑ g, ((Lsys b S X).outer t).sub g i = vTot (vpOf t) i + ∑ g, ((Ltr b S).outer (toTr t)).sub g i := by
  rw [subtot_eq (Lsys b S X) t i, subtot_eq (Ltr b S) (toTr t) i]
  change ∑ δ : GCell x C b S.length, addM b S.length δ (t δ) i =
    _ + ∑ δ : GCell x C b S.length, addT b S.length δ (toTr t δ) i
  simp only [Fintype.sum_sum_type]
  simp only [addM, addT, vTot, vpOf, Finset.sum_const_zero, zero_add, add_zero]
  rw [← add_assoc]
  rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.validM_iff_tr
#print axioms PaperII.Batch8.G.BijG.subtot_split
