module

public import RingCSP.Front.Count
public import RingCSP.Alg.RTBridge

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT RingCSP.Alg

namespace RCNF

private theorem CNFShape_mem_scope (n : ℕ) (sc : List (List ℕ)) (c : Fin (shapeOf n sc).m)
    (x : Fin (shapeOf n sc).n) : x ∈ (shapeOf n sc).scope c ↔ x.val ∈ scopeL sc c := by
  have key : ∀ y : Fin n, y ∈ ((scopeL sc c.1).filterMap fun x =>
      if h : x < n then some (⟨x, h⟩ : Fin n) else none).toFinset ↔ y.val ∈ scopeL sc c := by
    intro y
    rw [List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨k, hk, he⟩
      split_ifs at he with h
      obtain rfl := Option.some.inj he
      exact hk
    · intro hx
      exact ⟨y.val, hx, by simp [y.2]⟩
  exact key x

theorem scopes_length (G : RCNF) : G.scopes.length = G.length := by
  simp [scopes]

theorem scopeL_scopes (G : RCNF) (c : ℕ) :
    scopeL G.scopes c = ((G.getD c []).map Prod.fst).dedup := by
  unfold scopeL scopes
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases G[c]? <;> simp

theorem scopesOK (n : ℕ) (G : RCNF) (hwf : G.WF n) : ScopesOK n G.scopes := by
  intro c hc
  have hc' : c < G.length := by rw [scopes_length] at hc; exact hc
  have hsc : G.scopes.getD c [] = ((G.getD c []).map Prod.fst).dedup := scopeL_scopes G c
  have hmem : G.getD c [] ∈ G := by
    rw [List.getD_eq_getElem _ _ hc']; exact List.getElem_mem _
  rw [hsc]
  refine ⟨List.nodup_dedup _, fun x hx => ?_⟩
  rw [List.mem_dedup, List.mem_map] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  exact hwf _ hmem l hl

theorem covers_scopeL (n : ℕ) (G : RCNF) (hcov : G.Covers n) :
    ∀ x < n, ∃ c < G.scopes.length, x ∈ scopeL G.scopes c := by
  intro x hx
  obtain ⟨cl, hcl, l, hl, rfl⟩ := hcov x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hcl
  refine ⟨c, by rw [scopes_length]; exact hc, ?_⟩
  rw [scopeL_scopes, List.getD_eq_getElem _ _ hc, List.mem_dedup]
  exact List.mem_map_of_mem hl

theorem scopeL_length_le (G : RCNF) (c : ℕ) :
    (scopeL G.scopes c).length ≤ (G.getD c []).length := by
  rw [scopeL_scopes]
  exact (List.dedup_sublist _).length_le.trans (List.length_map _).le

/-- Total width `L ≤ k m` for clauses of width `≤ k`. -/
theorem totalLen_le (G : RCNF) (k : ℕ) (hk : ∀ cl ∈ G, cl.length ≤ k) :
    totalLen G.scopes ≤ k * G.length := by
  unfold totalLen scopes
  rw [List.map_map, mul_comm]
  have h := List.sum_le_length_nsmul (G.map (List.length ∘ fun cl => (cl.map Prod.fst).dedup)) k
    (by
      intro x hx
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hx
      exact ((List.dedup_sublist _).length_le.trans (List.length_map _).le).trans (hk cl hcl))
  simpa using h

private theorem CNFShape_testBit_sum (L : ℕ) : ∀ (b : ℕ → Bool) (j : ℕ),
    (∑ i ∈ Finset.range L, (if b i then 1 else 0) * 2 ^ i).testBit j = (decide (j < L) && b j) := by
  induction L with
  | zero => intro b j; simp
  | succ L ih =>
    intro b j
    rw [Finset.sum_range_succ']
    have h2 : ∑ i ∈ Finset.range L, (if b (i + 1) then 1 else 0) * 2 ^ (i + 1) =
        2 * ∑ i ∈ Finset.range L, (if b (i + 1) then 1 else 0) * 2 ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [h2]
    set S := ∑ i ∈ Finset.range L, (if b (i + 1) then 1 else 0) * 2 ^ i with hS
    have ihS := ih (fun i => b (i + 1))
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases b 0 <;> simp
    | succ j =>
      rw [Nat.testBit_add_one]
      have : (2 * S + (if b 0 then 1 else 0) * 2 ^ 0) / 2 = S := by
        cases b 0 <;> simp; omega
      rw [this, ihS j]
      simp

private theorem CNFShape_fin2 (q : Fin 2) : q.val = if finTwoEquiv q then 1 else 0 := by
  fin_cases q <;> rfl

variable {R : Type} [CommRing R]

private theorem CNFShape_env (n : ℕ) (G : RCNF) (hwf : G.WF n)
    (φ : (shapeOf n G.scopes).FullAssign) (c : Fin (shapeOf n G.scopes).m) :
    rtEnvOf n G.scopes (G.fn (R := R)) ⟨c, fun x => φ x⟩ =
      if clauseEval (G.getD c []) (fun v => if h : v < n then finTwoEquiv (φ ⟨v, h⟩) else false)
      then 1 else 0 := by
  set a' : ℕ → Bool := fun v => if h : v < n then finTwoEquiv (φ ⟨v, h⟩) else false with ha'
  set s := scopeL G.scopes c with hs
  have hsOK := scopesOK n G hwf c c.2
  have hslt : ∀ k ∈ s, k < n := hsOK.2
  unfold rtEnvOf fn
  refine if_congr ?_ rfl rfl
  rw [Finset.sum_congr rfl (g := fun i => (if a' (s.getD i 0) then 1 else 0) * 2 ^ i) ?_]
  swap
  · intro i hi
    rw [Finset.mem_range] at hi
    have hmem : s.getD i 0 ∈ s := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have hlt : s.getD i 0 < n := hslt _ hmem
    have hsc : (⟨s.getD i 0, hlt⟩ : Fin (shapeOf n G.scopes).n) ∈ (shapeOf n G.scopes).scope c :=
      (CNFShape_mem_scope n G.scopes c _).2 hmem
    rw [dite_eq_left hlt, dite_eq_left hsc]
    show (φ ⟨s.getD i 0, hlt⟩).val * 2 ^ i = _
    congr 1
    refine (CNFShape_fin2 (φ ⟨s.getD i 0, hlt⟩)).trans ?_
    simp only [ha', dite_eq_left hlt]
  unfold clauseVal clauseEval
  have hcl : ∀ l ∈ G.getD c [], l.1 ∈ s := by
    intro l hl; rw [hs, scopeL_scopes, List.mem_dedup]; exact List.mem_map_of_mem hl
  rw [List.any_eq_true, List.any_eq_true]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  have hidx : s.idxOf l.1 < s.length := List.idxOf_lt_length_iff.2 (hcl l hl)
  have hget : s.getD (s.idxOf l.1) 0 = l.1 := by
    rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
  have hb := CNFShape_testBit_sum s.length (fun i => a' (s.getD i 0)) (s.idxOf l.1)
  show ((∑ i ∈ Finset.range s.length, (if a' (s.getD i 0) then 1 else 0) * 2 ^ i).testBit
    (s.idxOf l.1) == l.2) = true ↔ _
  rw [hb, hget]
  simp [hidx]

/-- **W01.** The partition function of the Boolean shape at the clause indicators is the
count. -/
theorem partitionFn_fn (n : ℕ) (G : RCNF) (hwf : G.WF n) :
    RingCSPSpec.partitionFn (shapeOf n G.scopes) R
      (fun c y => rtEnvOf n G.scopes (G.fn (R := R)) ⟨c, y⟩) = (G.numSat n : R) := by
  classical
  unfold RingCSPSpec.partitionFn numSat
  rw [Finset.natCast_card_filter]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv) _ _
    (fun φ => ?_)
  simp only [CNFShape_env n G hwf φ]
  set a' : ℕ → Bool := fun v => if h : v < n then finTwoEquiv (φ ⟨v, h⟩) else false
  have hPQ : (∀ c : Fin (shapeOf n G.scopes).m, clauseEval (G.getD c []) a' = true) ↔
      G.eval a' = true := by
    simp only [eval, List.all_eq_true]
    constructor
    · intro h cl hcl
      obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hcl
      have := h ⟨c, lt_of_lt_of_eq hc (scopes_length G).symm⟩
      rw [List.getD_eq_getElem _ _ hc] at this
      exact this
    · intro h c
      have hc : c.val < G.length := lt_of_lt_of_eq c.2 (scopes_length G)
      rw [List.getD_eq_getElem _ _ hc]
      exact h _ (List.getElem_mem hc)
  simp only [Finset.prod_boole, Finset.mem_univ, true_implies]
  by_cases hq : G.eval a' = true
  · exact (ite_eq_left_of_eq_true _ _ (eq_true (hPQ.2 hq))).trans (ite_eq_left_of_eq_true _ _ (eq_true hq)).symm
  · exact (ite_eq_right_of_eq_false _ _ (eq_false (mt hPQ.1 hq))).trans
      (ite_eq_right_of_eq_false _ _ (eq_false hq)).symm

/-- **W01.** The read-twice instance of the algorithm layer computes the count (when every
variable `< n` occurs; otherwise compress first, `Front/Compress.lean`). -/
theorem CG_rt_fn_Z (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n) :
    (CG_rt G.scopes (G.fn (R := R))).Z = (G.numSat n : R) := by
  rw [CG_rt_Z_eq_partitionFn n G.scopes (scopesOK n G hwf) (covers_scopeL n G hcov)]
  exact partitionFn_fn n G hwf

theorem CG_rt_nil_Z (f : ℕ → ℕ → R) : (CG_rt [] f).Z = 1 := by
  have : IsEmpty (Fin (CG_rt [] f).N) := by show IsEmpty (Fin 0); infer_instance
  unfold CG.Z
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  simp

/-- The shape is `Reduced` (as needed by the Part A size bounds) when there is at least one
clause, no clause is empty and every variable occurs. -/
theorem shapeOf_reduced (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n)
    (hne : ∀ cl ∈ G, cl ≠ []) (hm : G ≠ []) : (shapeOf n G.scopes).Reduced := by
  refine ⟨?_, ?_, fun _ => le_rfl, ?_⟩
  · show 0 < G.scopes.length
    rw [scopes_length]; exact List.length_pos_iff.2 hm
  · intro c
    have hc : c.val < G.length := lt_of_lt_of_eq c.2 (scopes_length G)
    have hcl : G[c.val] ≠ [] := hne _ (List.getElem_mem _)
    obtain ⟨l, t, ht⟩ := List.exists_cons_of_ne_nil hcl
    have hl : l.1 < n := hwf _ (List.getElem_mem hc) l (by rw [ht]; exact List.mem_cons_self)
    refine ⟨⟨l.1, hl⟩, (CNFShape_mem_scope n G.scopes c ⟨l.1, hl⟩).2 ?_⟩
    show l.1 ∈ scopeL G.scopes c.1
    rw [scopeL_scopes, List.getD_eq_getElem _ _ hc, ht, List.mem_dedup]
    exact List.mem_map_of_mem List.mem_cons_self
  · intro x
    obtain ⟨c, hc, hx⟩ := covers_scopeL n G hcov x.val x.2
    exact ⟨⟨c, hc⟩, (CNFShape_mem_scope n G.scopes ⟨c, hc⟩ x).2 hx⟩

end RCNF

/-! ### Recovery modulo `2^{n+1}` -/

theorem natCast_zmod_val (n c : ℕ) (h : c ≤ 2 ^ n) : ((c : ZMod (2 ^ (n + 1))).val) = c := by
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n))

theorem intCast_zmod_val (n : ℕ) (c : ℤ) (h0 : 0 ≤ c) (h : c ≤ 2 ^ n) :
    (((c : ZMod (2 ^ (n + 1))).val : ℤ)) = c := by
  lift c to ℕ using h0
  rw [Int.cast_natCast, natCast_zmod_val n c (by exact_mod_cast h)]

theorem RCNF.numSat_eq_val (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n) :
    G.numSat n = ((CG_rt G.scopes (G.fn (R := ZMod (2 ^ (n + 1))))).Z).val := by
  rw [RCNF.CG_rt_fn_Z n G hwf hcov, natCast_zmod_val n _ (numSat_le n G)]

/-! ### The front-end chain -/

theorem countSat_eq_CG_rt {R : Type} [CommRing R] (F : RingCSPSpec.Formula) :
    (RingCSPSpec.countSat F : R) = (CG_rt (ren F).scopes ((ren F).fn (R := R))).Z := by
  rw [RCNF.CG_rt_fn_Z (nVars F) (ren F) (ren_WF F) (ren_covers F), countSat_eq_numSat]

/-- The count is recovered from the algorithm layer's value modulo `2^{n+1}`,
`n = nVars F = |vars F|`. -/
theorem countSat_eq_val (F : RingCSPSpec.Formula) :
    RingCSPSpec.countSat F =
      ((CG_rt (ren F).scopes ((ren F).fn (R := ZMod (2 ^ (nVars F + 1))))).Z).val := by
  rw [countSat_eq_numSat]
  exact RCNF.numSat_eq_val (nVars F) (ren F) (ren_WF F) (ren_covers F)

theorem front_reduced (F : RingCSPSpec.Formula) (hF : hasEmpty F = false) (hm : F ≠ []) :
    (shapeOf (nVars F) (ren F).scopes).Reduced := by
  refine RCNF.shapeOf_reduced (nVars F) (ren F) (ren_WF F) (ren_covers F) ?_ ?_
  · rintro cl hcl rfl
    rw [nil_mem_ren_iff] at hcl
    rw [hcl] at hF; exact Bool.noConfusion hF
  · intro h; exact hm ((ren_eq_nil_iff F).1 h)

end RingCSP.Front
