module

public import RingCSP.Group3W.WideDefs
public import CountKSat.Walk

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.Sparsify RingCSP.Front

private def OSem_U (U : List (ℕ × Bool)) (β : ℕ → Bool) : Prop := ∀ l ∈ U, β l.1 = l.2

private theorem OSem_lookup (U : List (ℕ × Bool)) (a : ℕ) (b : Bool)
    (h : List.lookup a U = some b) : (a, b) ∈ U := by
  induction U with
  | nil => simp [List.lookup] at h
  | cons p U ih =>
    obtain ⟨x, c⟩ := p
    by_cases hx : a = x
    · subst hx
      simp [List.lookup] at h
      simp [h]
    · have : (a == x) = false := by simpa using hx
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem OSem_clause (U : List (ℕ × Bool)) (β : ℕ → Bool) (hU : OSem_U U β)
    (cl : List (ℕ × Bool)) :
    RCNF.clauseEval cl β = true ↔ ∀ c, simpCl U cl = some c → RCNF.clauseEval c β = true := by
  unfold simpCl
  by_cases h1 : (cl.any (litTrue U) || cl.any (fun l => cl.contains (l.1, !l.2))) = true
  · simp only [h1, Bool.cond_true]
    simp only [reduceCtorEq, false_implies, implies_true, iff_true]
    simp only [Bool.or_eq_true, List.any_eq_true] at h1
    simp only [RCNF.clauseEval, List.any_eq_true, beq_iff_eq]
    rcases h1 with ⟨l, hl, ht⟩ | ⟨l, hl, hc⟩
    · refine ⟨l, hl, ?_⟩
      have := OSem_lookup U l.1 l.2 (by simpa [litTrue] using ht)
      exact hU _ this
    · have hc' : (l.1, !l.2) ∈ cl := by simpa using hc
      by_cases hb : β l.1 = l.2
      · exact ⟨l, hl, hb⟩
      · exact ⟨_, hc', by revert hb; cases β l.1 <;> cases l.2 <;> simp⟩
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.cond_false, Option.some.injEq, forall_eq']
    simp only [RCNF.clauseEval, List.any_eq_true, beq_iff_eq, List.mem_dedup, List.mem_filter]
    constructor
    · rintro ⟨l, hl, hb⟩
      refine ⟨l, ⟨hl, ?_⟩, hb⟩
      cases hf : litFixed U l
      · rfl
      · exfalso
        simp only [litFixed, Option.isSome_iff_exists] at hf
        obtain ⟨b, hb'⟩ := hf
        have hm := hU _ (OSem_lookup U l.1 b hb')
        have e : b = l.2 := (show β l.1 = b from hm).symm.trans hb
        have : litTrue U l = true := by simp [litTrue, hb', e]
        simp only [Bool.or_eq_false_iff, List.any_eq_false] at h1
        exact h1.1 l hl this
    · rintro ⟨l, ⟨hl, _⟩, hb⟩
      exact ⟨l, hl, hb⟩

private theorem OSem_eval_filterMap (U : List (ℕ × Bool)) (β : ℕ → Bool) (hU : OSem_U U β)
    (G : RCNF) : RCNF.eval (G.filterMap (simpCl U)) β = RCNF.eval G β := by
  rw [Bool.eq_iff_iff]
  simp only [RCNF.eval, List.all_eq_true, List.mem_filterMap]
  constructor
  · intro h cl hcl
    exact (OSem_clause U β hU cl).2 fun c hc => h c ⟨cl, hcl, hc⟩
  · rintro h c ⟨cl, hcl, hc⟩
    exact (OSem_clause U β hU cl).1 (h cl hcl) c hc

private def OSem_T (β : ℕ → Bool) (y : ONd) : Bool :=
  (y.2.2.all fun l => β l.1 == l.2) && RCNF.eval y.2.1 β && RCNF.eval y.1 β

private theorem OSem_U_iff (U : List (ℕ × Bool)) (β : ℕ → Bool) :
    (U.all fun l => β l.1 == l.2) = true ↔ OSem_U U β := by
  simp [OSem_U, List.all_eq_true]

private theorem OSem_eval_append (G H : RCNF) (β : ℕ → Bool) :
    RCNF.eval (G ++ H) β = (RCNF.eval G β && RCNF.eval H β) := by
  simp [RCNF.eval, List.all_append]

private theorem OSem_eval_filter (G : RCNF) (p : List (ℕ × Bool) → Bool) (β : ℕ → Bool) :
    (RCNF.eval (G.filter p) β && RCNF.eval (G.filter fun c => !p c) β) = RCNF.eval G β := by
  induction G with
  | nil => simp [RCNF.eval]
  | cons c G ih =>
    simp only [RCNF.eval] at ih ⊢
    cases hp : p c <;> simp [hp, ← ih] <;> cases RCNF.clauseEval c β <;> simp

private theorem OSem_settle (k' : ℕ) (β : ℕ → Bool) (y : ONd) :
    OSem_T β (oSettle k' y) = OSem_T β y := by
  obtain ⟨L, S, U⟩ := y
  simp only [OSem_T, oSettle]
  by_cases hU : OSem_U U β
  · have hU' := (OSem_U_iff U β).2 hU
    rw [hU', OSem_eval_append, ← OSem_eval_filterMap U β hU L,
      ← OSem_eval_filter (L.filterMap (simpCl U)) (fun c => decide (c.length ≤ k')) β]
    have : (fun c : List (ℕ × Bool) => !decide (c.length ≤ k')) = fun c => decide (k' < c.length) := by
      funext c; by_cases hc : c.length ≤ k' <;> simp [hc]; omega
    rw [this]
    cases RCNF.eval S β <;> cases RCNF.eval ((L.filterMap (simpCl U)).filter fun c => decide (c.length ≤ k')) β <;> simp
  · have : (U.all fun l => β l.1 == l.2) = false := by
      cases h : (U.all fun l => β l.1 == l.2)
      · rfl
      · exact absurd ((OSem_U_iff U β).1 h) hU
    simp [this]

private theorem OSem_negL (U P : List (ℕ × Bool)) (β : ℕ → Bool) :
    ((U ++ negL P).all fun l => β l.1 == l.2) =
      ((U.all fun l => β l.1 == l.2) && !RCNF.clauseEval P β) := by
  simp only [List.all_append, negL, RCNF.clauseEval]
  congr 1
  induction P with
  | nil => simp
  | cons l P ih =>
    simp only [List.map_cons, List.all_cons, List.any_cons, ih, Bool.not_or]
    congr 1
    cases β l.1 <;> cases l.2 <;> rfl

private theorem OSem_clause_split (x : List (ℕ × Bool)) (k' : ℕ) (β : ℕ → Bool) :
    RCNF.clauseEval x β = (RCNF.clauseEval (x.take k') β || RCNF.clauseEval (x.drop k') β) := by
  simp only [RCNF.clauseEval]
  rw [← List.any_append, List.take_append_drop]

private theorem OSem_bool (u s r t d : Bool) :
    (if ((u && s) && ((t || d) && r)) = true then 1 else 0) =
      (if (u && (t && s) && r) = true then 1 else 0) +
        (if ((u && !t && s) && (d && r)) = true then 1 else 0) := by
  revert u s r t d; decide

private theorem OSem_step (k' : ℕ) (β : ℕ → Bool) (y l h : ONd) (hs : oStepN k' y = some (l, h)) :
    (if OSem_T β y then 1 else 0) = (if OSem_T β l then 1 else 0) + (if OSem_T β h then 1 else 0) := by
  obtain ⟨L, S, U⟩ := y
  cases L with
  | nil => simp [oStepN] at hs
  | cons x R =>
    simp only [oStepN, List.isEmpty_cons, Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    rw [OSem_settle]
    simp only [OSem_T, List.headD_cons, List.tail_cons, OSem_negL, RCNF.eval, List.all_cons]
    simp only [OSem_clause_split x k' β]
    exact OSem_bool _ _ _ _ _

private theorem OSem_leaf (k' : ℕ) (β : ℕ → Bool) (y : ONd) (h : oStepN k' y = none) :
    OSem_T β y = RCNF.eval (oLeafF y) β := by
  obtain ⟨L, S, U⟩ := y
  cases L with
  | cons x R => simp [oStepN] at h
  | nil =>
    simp only [OSem_T, oLeafF, OSem_eval_append]
    simp [RCNF.eval, RCNF.clauseEval, List.all_map, Function.comp_def]

/-- **The outer leaves partition the models**: if the cut at depth `d` leaves only true leaves,
every assignment satisfying `F` satisfies exactly one leaf formula, and no other does. -/
theorem oSum_leaves (k' d : ℕ) (F : RCNF) (β : ℕ → Bool)
    (hd : ∀ x ∈ leaves (oStepN k') d (oSettle k' (F, [], [])), oStepN k' x = none) :
    ((leaves (oStepN k') d (oSettle k' (F, [], []))).map fun y =>
        if RCNF.eval (oLeafF y) β then 1 else 0).sum =
      if RCNF.eval F β then 1 else 0 := by
  have hsum := CountKSat.sum_leaves (step := oStepN k') (G := fun _ _ _ => True) (q := 0)
    (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun y => if OSem_T β y then 1 else 0)
    (fun s _ _ l h _ hs => OSem_step k' β s l h hs) d (oSettle k' (F, [], [])) 0 0 trivial
  have hroot : OSem_T β (oSettle k' (F, [], [])) = RCNF.eval F β := by
    rw [OSem_settle]; simp [OSem_T, RCNF.eval]
  rw [hroot] at hsum
  rw [hsum]
  congr 1
  apply List.map_congr_left
  intro y hy
  rw [OSem_leaf k' β y (hd y hy)]

end RingCSP.Group3W
