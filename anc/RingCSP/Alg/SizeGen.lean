module

public import RingCSP.Alg.SizeComb
public import RingCSP.Alg.RTBridge
public import RingCSP.Alg.CMergeZ
public import RingCSP.Rcsp.Blocks
public import RingCSP.Front.CNFShape

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

/-! ### Helpers -/

private theorem SizeGen_le_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (SizeGen_le_foldr_max l x h).trans (le_max_right _ _)

private theorem SizeGen_prod_pow (f : ℕ × ℕ → ℕ) :
    ∀ l : List (ℕ × ℕ), (l.map fun e => 2 ^ f e).prod = 2 ^ (l.map f).sum
  | [] => by simp
  | e :: l => by simp [SizeGen_prod_pow f l, pow_add]

private theorem SizeGen_filter_sum {α : Type} (Q : α → Prop) [DecidablePred Q] (f : α → ℕ) :
    ∀ l : List α, ((l.filter Q).map f).sum = (l.map fun x => if Q x then f x else 0).sum
  | [] => by simp
  | x :: l => by
    by_cases h : Q x <;> simp [h, SizeGen_filter_sum Q f l]

private theorem SizeGen_range_sum (N : ℕ) (h : ℕ → ℕ) :
    ((List.range N).map h).sum = ∑ i ∈ Finset.range N, h i := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem SizeGen_flatMap_sum {α β : Type} (g : α → List β) (f : β → ℕ) :
    ∀ l : List α, ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, SizeGen_flatMap_sum g f l]

private theorem SizeGen_pairs_sum (N : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] (f : ℕ × ℕ → ℕ) :
    (((pairs N).filter P).map f).sum =
      ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N, if c < c' ∧ P (c, c') then f (c, c') else 0 := by
  rw [SizeGen_filter_sum, pairs, SizeGen_flatMap_sum, ← SizeGen_range_sum]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [List.map_map, SizeGen_filter_sum, SizeGen_range_sum]
  apply Finset.sum_congr rfl
  intro c' _
  by_cases h1 : c < c' <;> by_cases h2 : P (c, c') <;> simp [h1, h2]

/-- The exponent of a line size of a gen frame. -/
private def SizeGen_SG (sc : List (List ℕ)) (μ : ℕ → ℕ) (A B : ℕ) : ℕ :=
  ∑ c ∈ Finset.range sc.length, ∑ c' ∈ Finset.range sc.length,
    if c < c' ∧ ((μ c = A ∧ μ c' = B) ∨ (μ c = B ∧ μ c' = A)) then (linked sc c c').length else 0

private theorem SizeGen_lineD_eq (G : RCNF) (K : ℕ) (pi : List ℕ) (A B : ℕ) :
    (Frame.gen G K pi).lineD A B = 2 ^ SizeGen_SG G.scopes (blockNat pi.length G.scopes) A B := by
  show (((pairs G.scopes.length).filter fun e => decide
      ((blockNat pi.length G.scopes e.1 = A ∧ blockNat pi.length G.scopes e.2 = B) ∨
        (blockNat pi.length G.scopes e.1 = B ∧ blockNat pi.length G.scopes e.2 = A))).map
      fun e => 2 ^ (linkedN G.scopes e.1 e.2).length).prod = _
  rw [SizeGen_prod_pow (fun e => (linkedN G.scopes e.1 e.2).length), SizeGen_pairs_sum,
    SizeGen_SG]
  congr 1
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro c' _
  by_cases h : c < c'
  · simp [h, linkedN, min_eq_left h.le, max_eq_right h.le]
  · simp [h]

/-- `x` is copied on the pair `c < c'`. -/
private def SizeGen_lkI (sc : List (List ℕ)) (c c' x : ℕ) : Prop :=
  x ∈ scopeL sc c ∧ x ∈ scopeL sc c' ∧ ∀ c'' < c', c < c'' → x ∉ scopeL sc c''

private instance (sc : List (List ℕ)) (c c' x : ℕ) : Decidable (SizeGen_lkI sc c c' x) := by
  unfold SizeGen_lkI; infer_instance

private theorem SizeGen_scope_ok (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (c : ℕ) :
    (scopeL sc c).Nodup ∧ ∀ x ∈ scopeL sc c, x < n := by
  by_cases hc : c < sc.length
  · exact hsc c hc
  · have : scopeL sc c = [] := by simp [scopeL, List.getElem?_eq_none (not_lt.1 hc)]
    simp [this]

private theorem SizeGen_len (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (c c' : ℕ) :
    (linked sc c c').length =
      ∑ x ∈ Finset.range n, if SizeGen_lkI sc c c' x then 1 else 0 := by
  obtain ⟨hnd, hlt⟩ := SizeGen_scope_ok n sc hsc c
  rw [linked, ← List.toFinset_card_of_nodup (hnd.filter _), ← Finset.card_filter]
  congr 1
  ext x
  rw [List.mem_toFinset, Finset.mem_filter, List.mem_filter, Finset.mem_range]
  simp only [SizeGen_lkI, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨hlt x h1, h1, h2⟩
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩

private theorem SizeGen_card_scope (n : ℕ) (sc : List (List ℕ)) (c : ℕ) :
    (∑ x ∈ Finset.range n, if x ∈ scopeL sc c then 1 else 0) ≤ (scopeL sc c).length := by
  rw [← Finset.card_filter]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro x; simp

private theorem SizeGen_fwd (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (N c : ℕ) :
    (∑ c' ∈ Finset.range N, if c < c' then (linked sc c c').length else 0) ≤
      (scopeL sc c).length := by
  have h1 : (∑ c' ∈ Finset.range N, if c < c' then (linked sc c c').length else 0) =
      ∑ x ∈ Finset.range n, ∑ c' ∈ Finset.range N,
        if c < c' ∧ SizeGen_lkI sc c c' x then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c' _
    rw [SizeGen_len n sc hsc]
    by_cases h : c < c' <;> simp [h]
  rw [h1]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (SizeGen_card_scope n sc c)
  by_cases hx : x ∈ scopeL sc c
  · rw [if_pos hx, ← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro c1 hm1 c2 hm2
    rw [Finset.mem_filter] at hm1 hm2
    simp only [SizeGen_lkI] at hm1 hm2
    obtain ⟨_, hc1, -, hx1, hl1⟩ := hm1
    obtain ⟨_, hc2, -, hx2, hl2⟩ := hm2
    rcases lt_trichotomy c1 c2 with h | h | h
    · exact absurd hx1 (hl2 c1 h hc1)
    · exact h
    · exact absurd hx2 (hl1 c2 h hc2)
  · rw [if_neg hx]
    apply le_of_eq
    apply Finset.sum_eq_zero; intro c' _
    rw [if_neg]; rintro ⟨_, h, _⟩; exact hx h

private theorem SizeGen_bwd (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (N c' : ℕ) :
    (∑ c ∈ Finset.range N, if c < c' then (linked sc c c').length else 0) ≤
      (scopeL sc c').length := by
  have h1 : (∑ c ∈ Finset.range N, if c < c' then (linked sc c c').length else 0) =
      ∑ x ∈ Finset.range n, ∑ c ∈ Finset.range N,
        if c < c' ∧ SizeGen_lkI sc c c' x then 1 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [SizeGen_len n sc hsc]
    by_cases h : c < c' <;> simp [h]
  rw [h1]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (SizeGen_card_scope n sc c')
  by_cases hx : x ∈ scopeL sc c'
  · rw [if_pos hx, ← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro c1 hm1 c2 hm2
    rw [Finset.mem_filter] at hm1 hm2
    simp only [SizeGen_lkI] at hm1 hm2
    obtain ⟨_, hc1, hx1, -, hl1⟩ := hm1
    obtain ⟨_, hc2, hx2, -, hl2⟩ := hm2
    rcases lt_trichotomy c1 c2 with h | h | h
    · exact absurd hx2 (hl1 c2 hc2 h)
    · exact h
    · exact absurd hx1 (hl2 c1 hc1 h)
  · rw [if_neg hx]
    apply le_of_eq
    apply Finset.sum_eq_zero; intro c _
    rw [if_neg]; rintro ⟨_, _, h, _⟩; exact hx h

theorem gen_lineD_pos (G : RCNF) (K : ℕ) (pi : List ℕ) (a b : ℕ) :
    1 ≤ (Frame.gen G K pi).lineD a b := by
  rw [SizeGen_lineD_eq]; exact Nat.one_le_two_pow

theorem gen_members_le (G : RCNF) (K : ℕ) (pi : List ℕ) (a : ℕ) :
    (members (Frame.gen G K pi).bN (Frame.gen G K pi).mu a).length ≤ G.length := by
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_range]
  exact (RCNF.scopes_length G).le

theorem scopeL_length_le_maxLen (G : RCNF) (c : ℕ) :
    (scopeL G.scopes c).length ≤ maxLen G.scopes := by
  unfold scopeL maxLen
  by_cases hc : c < G.scopes.length
  · rw [List.getD_eq_getElem _ _ hc]
    exact SizeGen_le_foldr_max _ _ (List.mem_map.2 ⟨_, List.getElem_mem hc, rfl⟩)
  · simp [List.getElem?_eq_none (not_lt.1 hc)]

private theorem SizeGen_block (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n)
    (hne : ∀ cl ∈ G, cl ≠ []) (hm : G ≠ []) (g : ℕ) (hg : 0 < g) (a : ℕ) (ha : a < g) :
    (((∑ c ∈ Finset.range G.scopes.length,
        if blockNat g G.scopes c = a then (scopeL G.scopes c).length else 0 : ℕ)) : ℝ) ≤
      tau (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) g := by
  have hsc := RCNF.scopesOK n G hwf
  have hS := RCNF.shapeOf_reduced n G hwf hcov hne hm
  have h := RT.sum_cwidth_block_le (shapeOf n G.scopes) g hg hS ⟨a, ha⟩
  rw [totalWidth_shapeOf n _ hsc, Finset.sum_filter] at h
  have hmax : (shapeOf n G.scopes).maxWidth ≤ (maxLen G.scopes : ℝ) := by
    have : Nonempty (Fin (shapeOf n G.scopes).m) := ⟨⟨0, hS.1⟩⟩
    refine ciSup_le fun c => ?_
    rw [cwidth_shapeOf n _ hsc]
    exact_mod_cast scopeL_length_le_maxLen G c
  have hL : (∑ i : Fin (shapeOf n G.scopes).m,
      if RT.blockOf (shapeOf n G.scopes) g hg i = ⟨a, ha⟩ then (shapeOf n G.scopes).cwidth i
      else 0) = (((∑ c ∈ Finset.range G.scopes.length,
        if blockNat g G.scopes c = a then (scopeL G.scopes c).length else 0 : ℕ)) : ℝ) := by
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun c => if blockNat g G.scopes c = a then
      ((scopeL G.scopes c).length : ℝ) else 0) G.scopes.length]
    apply Finset.sum_congr rfl
    intro i _
    rw [cwidth_shapeOf n _ hsc]
    have hiff : RT.blockOf (shapeOf n G.scopes) g hg i = ⟨a, ha⟩ ↔
        blockNat g G.scopes i = a := by
      rw [Fin.ext_iff, blockOf_eq_blockNat n _ hsc g hg i]
    exact if_congr hiff rfl rfl
  rw [hL] at h
  refine h.trans ?_
  unfold tau
  linarith

private theorem SizeGen_totalLen : ∀ sc : List (List ℕ),
    totalLen sc = ∑ c ∈ Finset.range sc.length, (scopeL sc c).length
  | [] => by simp [totalLen]
  | x :: sc => by
    rw [List.length_cons, Finset.sum_range_succ']
    have ih := SizeGen_totalLen sc
    simp only [totalLen, scopeL] at ih ⊢
    simp [ih, add_comm]

private theorem SizeGen_SG_comm (sc : List (List ℕ)) (μ : ℕ → ℕ) (A B : ℕ) :
    SizeGen_SG sc μ A B = SizeGen_SG sc μ B A := by
  unfold SizeGen_SG
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro c' _
  exact if_congr (and_congr_right fun _ => or_comm) rfl rfl

private theorem SizeGen_SG_minmax (sc : List (List ℕ)) (μ : ℕ → ℕ) (a b : ℕ) :
    SizeGen_SG sc μ (min a b) (max a b) = SizeGen_SG sc μ a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, SizeGen_SG_comm]

private theorem SizeGen_pt (c c' A B v : ℕ) (μ : ℕ → ℕ) :
    (if c < c' ∧ ((μ c = A ∧ μ c' = B) ∨ (μ c = B ∧ μ c' = A)) then v else 0) ≤
      (if μ c = A ∧ μ c' = B then (if c < c' then v else 0) else 0) +
        (if μ c = B ∧ μ c' = A then (if c < c' then v else 0) else 0) := by
  split_ifs <;> omega

private theorem SizeGen_SG_le (sc : List (List ℕ)) (μ : ℕ → ℕ) (A B : ℕ) :
    SizeGen_SG sc μ A B ≤ ∑ c ∈ Finset.range sc.length, ∑ c' ∈ Finset.range sc.length,
      ((if μ c = A ∧ μ c' = B then (if c < c' then (linked sc c c').length else 0) else 0) +
        (if μ c = B ∧ μ c' = A then (if c < c' then (linked sc c c').length else 0) else 0)) :=
  Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => SizeGen_pt c c' A B _ μ

private theorem SizeGen_one1 (s : Finset ℕ) (x y A : ℕ) (v : ℕ) :
    (∑ b ∈ s, if x = A ∧ y = b then v else 0) ≤ if x = A then v else 0 := by
  by_cases hx : x = A
  · simp only [hx, true_and, if_true]
    rw [Finset.sum_ite_eq]; split_ifs <;> omega
  · simp [hx]

private theorem SizeGen_one2 (s : Finset ℕ) (x y A : ℕ) (v : ℕ) :
    (∑ b ∈ s, if x = b ∧ y = A then v else 0) ≤ if y = A then v else 0 := by
  have : ∀ b, (if x = b ∧ y = A then v else 0) = if y = A ∧ x = b then v else 0 :=
    fun b => if_congr and_comm rfl rfl
  simp only [this]
  exact SizeGen_one1 s y x A v

/-- The ordered-pair sum of the line exponents is at most `2L`. -/
private theorem SizeGen_W_nat (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (μ : ℕ → ℕ)
    (g : ℕ) :
    ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a, SizeGen_SG sc μ (min a b) (max a b) ≤
      2 * totalLen sc := by
  set N := sc.length
  set E : ℕ → ℕ → ℕ := fun c c' => if c < c' then (linked sc c c').length else 0 with hE
  calc ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a,
        SizeGen_SG sc μ (min a b) (max a b)
      ≤ ∑ a ∈ Finset.range g, ∑ b ∈ Finset.range g, ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N,
          ((if μ c = a ∧ μ c' = b then E c c' else 0) +
            (if μ c = b ∧ μ c' = a then E c c' else 0)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset a _)) ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [SizeGen_SG_minmax]
        exact SizeGen_SG_le sc μ a b
    _ = ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N, ∑ a ∈ Finset.range g,
          ∑ b ∈ Finset.range g, ((if μ c = a ∧ μ c' = b then E c c' else 0) +
            (if μ c = b ∧ μ c' = a then E c c' else 0)) := by
        have e1 : ∀ a, (∑ b ∈ Finset.range g, ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N,
            ((if μ c = a ∧ μ c' = b then E c c' else 0) +
              (if μ c = b ∧ μ c' = a then E c c' else 0))) =
            ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N, ∑ b ∈ Finset.range g,
            ((if μ c = a ∧ μ c' = b then E c c' else 0) +
              (if μ c = b ∧ μ c' = a then E c c' else 0)) := fun a => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
        simp only [e1]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ ≤ ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N, 2 * E c c' := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
        simp only [Finset.sum_add_distrib]
        have h1 : (∑ a ∈ Finset.range g, ∑ b ∈ Finset.range g,
            if μ c = a ∧ μ c' = b then E c c' else 0) ≤ E c c' := by
          refine le_trans (Finset.sum_le_sum fun a _ => SizeGen_one1 _ (μ c) (μ c') a (E c c')) ?_
          rw [Finset.sum_ite_eq]; split_ifs <;> omega
        have h2 : (∑ a ∈ Finset.range g, ∑ b ∈ Finset.range g,
            if μ c = b ∧ μ c' = a then E c c' else 0) ≤ E c c' := by
          refine le_trans (Finset.sum_le_sum fun a _ => SizeGen_one2 _ (μ c) (μ c') a (E c c')) ?_
          rw [Finset.sum_ite_eq]; split_ifs <;> omega
        omega
    _ ≤ 2 * totalLen sc := by
        rw [SizeGen_totalLen, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left 2 (SizeGen_fwd n sc hsc N c)

/-- The exponents of the lines at one block. -/
private theorem SizeGen_P_nat (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (μ : ℕ → ℕ)
    (g a : ℕ) :
    ∑ b ∈ (Finset.range g).erase a, SizeGen_SG sc μ (min a b) (max a b) ≤
      2 * ∑ c ∈ Finset.range sc.length, if μ c = a then (scopeL sc c).length else 0 := by
  set N := sc.length
  set E : ℕ → ℕ → ℕ := fun c c' => if c < c' then (linked sc c c').length else 0 with hE
  calc ∑ b ∈ (Finset.range g).erase a, SizeGen_SG sc μ (min a b) (max a b)
      ≤ ∑ b ∈ (Finset.range g).erase a, ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N,
          ((if μ c = a ∧ μ c' = b then E c c' else 0) +
            (if μ c = b ∧ μ c' = a then E c c' else 0)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [SizeGen_SG_minmax]
        exact SizeGen_SG_le sc μ a b
    _ = ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N, ∑ b ∈ (Finset.range g).erase a,
          ((if μ c = a ∧ μ c' = b then E c c' else 0) +
            (if μ c = b ∧ μ c' = a then E c c' else 0)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ ≤ ∑ c ∈ Finset.range N, ∑ c' ∈ Finset.range N,
          ((if μ c = a then E c c' else 0) + (if μ c' = a then E c c' else 0)) := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add (SizeGen_one1 _ _ _ _ _) (SizeGen_one2 _ _ _ _ _)
    _ = (∑ c ∈ Finset.range N, if μ c = a then ∑ c' ∈ Finset.range N, E c c' else 0) +
          ∑ c' ∈ Finset.range N, if μ c' = a then ∑ c ∈ Finset.range N, E c c' else 0 := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> simp [*]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c' _ => ?_
          split_ifs <;> simp [*]
    _ ≤ 2 * ∑ c ∈ Finset.range N, if μ c = a then (scopeL sc c).length else 0 := by
        rw [two_mul]
        refine Nat.add_le_add (Finset.sum_le_sum fun c _ => ?_) (Finset.sum_le_sum fun c _ => ?_)
        · split_ifs
          · exact SizeGen_fwd n sc hsc N c
          · exact le_rfl
        · split_ifs
          · exact SizeGen_bwd n sc hsc N c
          · exact le_rfl

/-- The exponent of the inner edges of one block. -/
private theorem SizeGen_D_nat (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (μ : ℕ → ℕ)
    (a : ℕ) :
    SizeGen_SG sc μ a a ≤
      ∑ c ∈ Finset.range sc.length, if μ c = a then (scopeL sc c).length else 0 := by
  unfold SizeGen_SG
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases h : μ c = a
  · rw [if_pos h]
    refine le_trans (Finset.sum_le_sum fun c' _ => ?_) (SizeGen_fwd n sc hsc sc.length c)
    split_ifs <;> omega
  · rw [if_neg h]
    apply le_of_eq
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [if_neg]; omega

private theorem SizeGen_logb (G : RCNF) (K : ℕ) (pi : List ℕ) (A B : ℕ) :
    Real.logb 2 ((Frame.gen G K pi).lineD A B : ℝ) =
      (SizeGen_SG G.scopes (blockNat pi.length G.scopes) A B : ℝ) := by
  rw [SizeGen_lineD_eq]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

section GenFrame

variable (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n) (hne : ∀ cl ∈ G, cl ≠ [])
  (hm : G ≠ []) (K : ℕ) (pi : List ℕ) (hg : 0 < pi.length)
include hwf hcov hne hm hg

theorem gen_W :
    ∑ a ∈ Finset.range pi.length, ∑ b ∈ (Finset.range pi.length).erase a,
        Real.logb 2 ((Frame.gen G K pi).lineD (min a b) (max a b)) ≤
      2 * (totalLen G.scopes : ℝ) := by
  have hsc := RCNF.scopesOK n G hwf
  simp only [SizeGen_logb]
  exact_mod_cast SizeGen_W_nat n _ hsc (blockNat pi.length G.scopes) pi.length

theorem gen_P (a : ℕ) (ha : a < pi.length) :
    ∑ b ∈ (Finset.range pi.length).erase a,
        Real.logb 2 ((Frame.gen G K pi).lineD (min a b) (max a b)) ≤
      2 * tau (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) pi.length := by
  have hsc := RCNF.scopesOK n G hwf
  simp only [SizeGen_logb]
  have h1 := SizeGen_P_nat n _ hsc (blockNat pi.length G.scopes) pi.length a
  have h2 := SizeGen_block n G hwf hcov hne hm pi.length hg a ha
  calc (∑ b ∈ (Finset.range pi.length).erase a,
        (SizeGen_SG G.scopes (blockNat pi.length G.scopes) (min a b) (max a b) : ℝ))
      ≤ 2 * (((∑ c ∈ Finset.range G.scopes.length,
        if blockNat pi.length G.scopes c = a then (scopeL G.scopes c).length else 0 : ℕ)) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := by linarith

theorem gen_lineD_diag_le (a : ℕ) (ha : a < pi.length) :
    (Frame.gen G K pi).lineD a a ≤
      ⌈(2 : ℝ) ^ tau (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) pi.length⌉₊ := by
  have hsc := RCNF.scopesOK n G hwf
  have h1 := SizeGen_D_nat n _ hsc (blockNat pi.length G.scopes) a
  have h2 := SizeGen_block n G hwf hcov hne hm pi.length hg a ha
  have h3 : (SizeGen_SG G.scopes (blockNat pi.length G.scopes) a a : ℝ) ≤
      tau (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) pi.length :=
    le_trans (by exact_mod_cast h1) h2
  rw [SizeGen_lineD_eq]
  have h4 : ((2 ^ SizeGen_SG G.scopes (blockNat pi.length G.scopes) a a : ℕ) : ℝ) ≤
      (2 : ℝ) ^ tau (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) pi.length := by
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  exact Nat.cast_le.mp (h4.trans (Nat.le_ceil _))

/-- A block node has size at most Part A's block cost `t2 L B g m`. -/
theorem gen_lineSum_le (ctx : Ctx) (a : ℕ) (ha : a < pi.length) (w : List ℕ) :
    tsz (Node.lineSum (Frame.gen G K pi) ctx a w) ≤
      t2 (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) pi.length G.length := by
  have hv : ∀ v w', v ∈ members (Frame.gen G K pi).bN (Frame.gen G K pi).mu a →
      tsz (Node.vertexNode (Frame.gen G K pi) ctx v w') ≤ 1 + 2 ^ maxLen G.scopes := by
    intro v w' _
    rw [tsz_vertexNode_gen]
    have := scopeL_length_le_maxLen G v
    have : 2 ^ (scopeL G.scopes v).length ≤ 2 ^ maxLen G.scopes :=
      Nat.pow_le_pow_right (by norm_num) this
    omega
  refine (tsz_lineSum_le _ ctx a w _ hv).trans ?_
  have hd := gen_lineD_diag_le n G hwf hcov hne hm K pi hg a ha
  have hmem := gen_members_le G K pi a
  have hB : 2 ^ maxLen G.scopes ≤ ⌈(2 : ℝ) ^ (maxLen G.scopes : ℝ)⌉₊ := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_ceil ((2 : ℝ) ^ maxLen G.scopes)
  unfold t2 t1
  set D := (Frame.gen G K pi).lineD a a
  set M := (members (Frame.gen G K pi).bN (Frame.gen G K pi).mu a).length
  set C := ⌈(2 : ℝ) ^ tau (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) pi.length⌉₊
  set C' := ⌈(2 : ℝ) ^ (maxLen G.scopes : ℝ)⌉₊
  set m := G.length
  have h5 : 1 + M * (1 + 2 ^ maxLen G.scopes) ≤ m * (2 * C' + 1 + 1) + 2 := by
    have : M * (1 + 2 ^ maxLen G.scopes) ≤ m * (1 + C') :=
      Nat.mul_le_mul hmem (by omega)
    nlinarith
  have h6 : D * (1 + M * (1 + 2 ^ maxLen G.scopes)) ≤ C * (m * (2 * C' + 1 + 1) + 2) :=
    Nat.mul_le_mul hd h5
  omega

end GenFrame

end RingCSP.Alg
