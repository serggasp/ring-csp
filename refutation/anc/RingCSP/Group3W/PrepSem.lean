module

public import RingCSP.Group3W.WMachDefs
public import RingCSP.Group3W.ItemDecode

@[expose] public section

namespace RingCSP.Group3W

open RingCSPSpecGroup3 RingCSP.Front

private theorem PrepSem_extB_snoc_lt {n : ℕ} (φ : Fin n → Bool) (b : Bool) (x : ℕ) (hx : x < n) :
    extB (Fin.snoc (α := fun _ => Bool) φ b) x = extB φ x := by
  simp [extB, hx, Nat.lt_succ_of_lt hx, Fin.snoc]

private theorem PrepSem_extB_snoc_n {n : ℕ} (φ : Fin n → Bool) (b : Bool) :
    extB (Fin.snoc (α := fun _ => Bool) φ b) n = b := by
  simp [extB, Fin.snoc]

private theorem PrepSem_eval_congr (F : RCNF) (γ δ : ℕ → Bool)
    (h : ∀ cl ∈ F, ∀ l ∈ cl, γ l.1 = δ l.1) : RCNF.eval F γ = RCNF.eval F δ := by
  unfold RCNF.eval RCNF.clauseEval
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.any_eq_true]
  constructor
  · intro H cl hcl
    obtain ⟨l, hl, e⟩ := H cl hcl
    exact ⟨l, hl, by rw [← h cl hcl l hl]; exact e⟩
  · intro H cl hcl
    obtain ⟨l, hl, e⟩ := H cl hcl
    exact ⟨l, hl, by rw [h cl hcl l hl]; exact e⟩

private theorem PrepSem_val_congr (c : WConstr) (γ δ : ℕ → Bool) (h : ∀ x ∈ c.scope, γ x = δ x) :
    c.val γ = c.val δ := by
  unfold WConstr.val
  congr 2
  exact List.map_congr_left fun x hx => by rw [h x hx]

private theorem PrepSem_prod_C (C : List WConstr) (γ : ℕ → Bool) :
    (C.map fun c => c.val γ).prod = kapOf (C.map fun c => (c.scope, c.table)) *
      ((C.filter fun c => !c.scope.isEmpty).map fun c => c.val γ).prod := by
  induction C with
  | nil => simp [kapOf]
  | cons c C ih =>
    simp only [kapOf] at ih ⊢
    simp only [List.map_cons, List.filter_cons, List.prod_cons, ih]
    cases hs : c.scope with
    | nil =>
      simp [hs, WConstr.val]
      ring
    | cons x s =>
      simp
      ring

private theorem PrepSem_prod_ct (n : ℕ) (C : List WConstr) (hC : ∀ c ∈ C, c.scope.Nodup)
    (γ : ℕ → Bool) :
    ((ctOf n (C.map fun c => (c.scope, c.table))).map fun it => itemVal it γ).prod =
      ((C.filter fun c => !c.scope.isEmpty).map fun c => c.val γ).prod *
        (if γ n then 0 else kapOf (C.map fun c => (c.scope, c.table))) := by
  unfold ctOf
  simp only [List.map_append, List.prod_append, List.filter_map, List.map_map]
  have h1 : ((C.filter ((fun c : WCon => !c.1.isEmpty) ∘ fun c => (c.scope, c.table))).map
      ((fun it => itemVal it γ) ∘ (fun c : WCon => wEnc c.1 c.2) ∘ fun c => (c.scope, c.table))) =
      (C.filter fun c => !c.scope.isEmpty).map fun c => c.val γ := by
    apply List.map_congr_left
    intro c hc
    have hc' := List.mem_filter.mp hc
    have hne : c.scope ≠ [] := by
      intro h; simp [h] at hc'
    simp only [Function.comp_apply]
    rw [itemVal_wEnc _ _ hne (hC c hc'.1)]
    rfl
  rw [h1]
  have h2 : ((List.range n).map ((fun it => itemVal it γ) ∘ fun x => wEnc [x] [1, 1])).prod = 1 := by
    apply List.prod_eq_one
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    simp only [Function.comp_apply]
    rw [itemVal_wEnc _ _ (by simp) (by simp)]
    rcases Bool.eq_false_or_eq_true (γ x) with e | e <;> simp [yOf, e]
  rw [h2]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [itemVal_wEnc _ _ (by simp) (by simp)]
  rcases Bool.eq_false_or_eq_true (γ n) with e | e <;> simp [yOf, e]

/-- **`Z_C(F)` as the internal sum** over `n + 1` variables with the constraint items. -/
theorem wZ_eq (I : WInst) (hI : I.WellFormed) :
    I.Z = ∑ a : Fin (I.n + 1) → Bool,
      if RCNF.eval I.F (extB a) then ((ctOf I.n (toWT I).2.2).map fun it => itemVal it (extB a)).prod
      else 0 := by
  classical
  have hND : ∀ c ∈ I.C, c.scope.Nodup := fun c hc => (hI.2 c hc).2.1
  unfold WInst.Z
  rw [← (Fin.snocEquiv (fun _ : Fin (I.n + 1) => Bool)).sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro φ _
  rw [Fintype.sum_bool]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
  have hag : ∀ b : Bool, ∀ x < I.n,
      extB (Fin.snoc (α := fun _ => Bool) φ b) x = I.asgn φ x := fun b x hx =>
    PrepSem_extB_snoc_lt φ b x hx
  have hev : ∀ b : Bool, RCNF.eval I.F (extB (Fin.snoc (α := fun _ => Bool) φ b)) =
      RCNF.eval I.F (I.asgn φ) := fun b =>
    PrepSem_eval_congr _ _ _ fun cl hcl l hl => hag b _ (hI.1 cl hcl l hl)
  have hval : ∀ b : Bool, ((I.C.filter fun c => !c.scope.isEmpty).map
      fun c => c.val (extB (Fin.snoc (α := fun _ => Bool) φ b))) =
      (I.C.filter fun c => !c.scope.isEmpty).map fun c => c.val (I.asgn φ) := fun b =>
    List.map_congr_left fun c hc =>
      PrepSem_val_congr _ _ _ fun x hx => hag b x ((hI.2 c (List.mem_filter.mp hc).1).1 x hx)
  have hsat : I.Sat (I.asgn φ) ↔ RCNF.eval I.F (I.asgn φ) = true := by
    unfold WInst.Sat RCNF.eval RCNF.clauseEval
    simp [List.all_eq_true, List.any_eq_true, beq_iff_eq]
  simp only [toWT, hev, PrepSem_prod_ct I.n I.C hND, PrepSem_extB_snoc_n, hval,
    PrepSem_prod_C I.C (I.asgn φ)]
  by_cases h : RCNF.eval I.F (I.asgn φ) = true
  · simp [h, hsat.mpr h]
    ring
  · simp [h, mt hsat.mp h]

end RingCSP.Group3W
