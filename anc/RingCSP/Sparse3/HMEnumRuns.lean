module

public import RingCSP.Sparse3.HMRun1Runs
public import RingCSP.Sparse3.HMRun2Runs
public import RingCSP.Sparse3.HSpec
public import RingCSP.Sparse3.HMSize
public import RingCSP.Sparse3.HBSubs
public import RingCSP.Sparse3.HBHyp
public import RingCSP.ContSp.WhileRuns

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSP.Sparse2

/-! ## Helpers -/

/-- The entries of the first-stage candidate `S`. -/
def HMEnumRuns_F (hc : HCtx) (hP : List (List ℕ)) (S : List ℕ) : List (List ℕ × List (List ℕ)) :=
  match row1L hc hP S with
  | none => []
  | some g => ((List.range (2 ^ (hsHiL (hcDl hc) g).length)).map
      (subOfIdx (hsHiL (hcDl hc) g))).filterMap (row2L hc S g)

/-- The entries of the element `R` of `combList`. -/
def HMEnumRuns_ent (hc : HCtx) (hP : List (List ℕ)) (R : List ℕ) : List (List ℕ × List (List ℕ)) :=
  if R.length ≤ hcM hc then HMEnumRuns_F hc hP (candOfR R) else []

/-- The step budget of the element `R` of `combList`. -/
def HMEnumRuns_cost (hc : HCtx) (hP : List (List ℕ)) (R : List ℕ) : ℕ :=
  (if R.length ≤ hcM hc then rowCost hc hP (candOfR R) else 0) + 1

theorem HMEnumRuns_list (hc : HCtx) (hP : List (List ℕ)) :
    hsListC hc hP = (combList (hcC hc) (max 1 (min (hcM hc) (hcC hc)))).flatMap
      (HMEnumRuns_ent hc hP) := by
  unfold hsListC sCandL
  generalize combList (hcC hc) (max 1 (min (hcM hc) (hcC hc))) = L
  induction L with
  | nil => rfl
  | cons R L ih =>
    by_cases h : R.length ≤ hcM hc
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, List.flatMap_cons, ih,
        HMEnumRuns_ent, HMEnumRuns_F]
      rfl
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false, List.flatMap_cons,
        ih, HMEnumRuns_ent, List.nil_append]

theorem HMEnumRuns_sum (hc : HCtx) (hP : List (List ℕ)) :
    ((combList (hcC hc) (max 1 (min (hcM hc) (hcC hc)))).map (HMEnumRuns_cost hc hP)).sum =
      ((sCandL (hcC hc) (hcM hc)).map (rowCost hc hP)).sum +
        (combList (hcC hc) (max 1 (min (hcM hc) (hcC hc)))).length := by
  unfold sCandL
  generalize combList (hcC hc) (max 1 (min (hcM hc) (hcC hc))) = L
  induction L with
  | nil => rfl
  | cons R L ih =>
    by_cases h : R.length ≤ hcM hc
    · simp only [List.filter_cons, h, decide_true, ite_true, List.map_cons, List.sum_cons, ih,
        HMEnumRuns_cost, List.length_cons]
      omega
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ite_false, List.map_cons,
        List.sum_cons, ih, HMEnumRuns_cost, List.length_cons]
      omega

theorem HMEnumRuns_foldl_pickG (f : ℕ → Option (List ℕ × List (List ℕ))) :
    ∀ (l : List ℕ) (acc : PickAcc),
      l.foldl (fun c y => pickG c y (f y)) acc = (l.filterMap f).foldl pickUpd acc
  | [], _ => rfl
  | y :: l, acc => by
    cases h : f y with
    | none =>
      rw [List.foldl_cons, List.filterMap_cons, h]
      exact HMEnumRuns_foldl_pickG f l _
    | some e =>
      rw [List.foldl_cons, List.filterMap_cons, h]
      exact HMEnumRuns_foldl_pickG f l _

theorem HMEnumRuns_foldl_pick :
    ∀ (l : List (List ℕ × List (List ℕ))) (i n : ℕ) (o : Option (List ℕ × List (List ℕ))),
      ∃ o', l.foldl pickUpd (i, n, o) = (i, n + l.length, o') ∧ (o' = o ∨ ∃ e ∈ l, o' = some e)
  | [], i, n, o => ⟨o, by simp⟩
  | e :: l, i, n, o => by
    obtain ⟨o', h1, h2⟩ := HMEnumRuns_foldl_pick l i (n + 1) (if n = i then some e else o)
    refine ⟨o', ?_, ?_⟩
    · simp only [List.foldl_cons, pickUpd]
      rw [h1]
      simp only [List.length_cons, Prod.mk.injEq, true_and, and_true]
      omega
    · rcases h2 with h2 | ⟨e', he', h2⟩
      · by_cases hn : n = i
        · right; exact ⟨e, List.mem_cons_self, by simp [h2, hn]⟩
        · left; simp [h2, hn]
      · right; exact ⟨e', List.mem_cons_of_mem _ he', h2⟩

theorem HMEnumRuns_acc_size (L : List (List ℕ × List (List ℕ))) (i B : ℕ)
    (hB : ∀ e ∈ L, size e ≤ B) (hL : size L.length ≤ B) (l : List (List ℕ × List (List ℕ)))
    (hl : l.Sublist L) : size (l.foldl pickUpd (i, 0, none)) ≤ size i + 2 * B + 1 := by
  obtain ⟨o', h1, h2⟩ := HMEnumRuns_foldl_pick l i 0 none
  rw [h1]
  have hlen : size (0 + l.length) ≤ B := by
    refine le_trans ?_ hL
    simp only [size_nat, zero_add]
    have := Nat.size_le_size hl.length_le
    omega
  have ho : size o' ≤ B + 1 := by
    rcases h2 with rfl | ⟨e, he, rfl⟩
    · simp only [size_none]; omega
    · simp only [size_some]; have := hB e (hl.subset he); omega
  simp only [size_prod]
  omega

theorem HMEnumRuns_len_le (l : List ℕ) : l.length ≤ size l := by
  simp only [size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem HMEnumRuns_size_rev (l : List ℕ) : size l.reverse = size l := by
  simp only [size_list, List.map_reverse, List.sum_reverse]

theorem HMEnumRuns_R (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (R : List ℕ) (hR : R ∈ combList c a) :
    size R ≤ 4 * (c + 2) ^ 2 ∧ (candOfR R).length = R.length ∧ size (candOfR R) ≤ (c + 2) ^ 2 := by
  obtain ⟨_, hp, he⟩ := (LComb_mem c a ha hac R).1 hR
  refine ⟨?_, by simp [candOfR], ?_⟩
  · have h := HMSize_set (c + 1) R.reverse (List.pairwise_reverse.2 hp)
      (fun v hv => by have := he v (List.mem_reverse.1 hv); omega)
    rw [HMEnumRuns_size_rev] at h
    nlinarith
  · refine HMSize_set c _ (List.pairwise_reverse.2 ?_) ?_
    · rw [List.pairwise_map]
      refine hp.imp_of_mem fun {x y} hx hy hxy => ?_
      have := he x hx; have := he y hy; omega
    · intro v hv
      simp only [candOfR, List.mem_reverse, List.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      have := he x hx; omega

/-- The accumulator before the elements `pre` of `combList` have been processed. -/
def HMEnumRuns_acc (hc : HCtx) (hP : List (List ℕ)) (i : ℕ) (pre : List (List ℕ)) : PickAcc :=
  ((pre.flatMap (HMEnumRuns_ent hc hP)).foldl pickUpd (i, 0, none))

/-- One candidate. -/
theorem HMEnumRuns_cand (C1 C2 : ℕ)
    (hC1 : ∀ (hc : HCtx) (h₀ : List (List ℕ)) (x : List ℕ) (T₀ B : ℕ),
      1 ≤ hcC hc → 1 ≤ hcK hc → csRuleL hc (run1L hc h₀ x T₀).2 = none →
      (∀ t ≤ T₀, size (run1L hc h₀ x t) ≤ B) →
      ∃ T S : ℕ, run1M.Runs (hc, x, ([], h₀)) T S (run1L hc h₀ x T₀) ∧
        T ≤ C1 * (T₀ + 1) * ((combList (hcC hc) (min (hcK hc) (hcC hc))).length + 2) ∧
        S ≤ C1 * (size hc + size x + B + (hcK hc + 1) * (size (hcC hc) + 1) + 1))
    (hC2 : ∀ (Δ : ℕ) (g : List (List ℕ)) (x : List ℕ) (T₀ B : ℕ),
      degRuleL Δ (run2L Δ g x T₀).1 (run2L Δ g x T₀).2 = none →
      (∀ t ≤ T₀, size (run2L Δ g x t) ≤ B) →
      ∃ T S : ℕ, run2M.Runs (Δ, x, ([], g)) T S (run2L Δ g x T₀) ∧
        T ≤ C2 * (T₀ + 1) ∧ S ≤ C2 * (size Δ + size x + B + 1))
    (hc : HCtx) (hP : List (List ℕ)) (i B W : ℕ)
    (hW : W = size hc + size hP + size i + B + (hcC hc + 2) ^ 2 +
        (hcK hc + 1) * (size (hcC hc) + 1))
    (hc1 : 1 ≤ hcC hc) (hk1 : 1 ≤ hcK hc)
    (h1 : ∀ S ∈ sCandL (hcC hc) (hcM hc),
      csRuleL hc (run1L hc hP S (t1N (hcN hc) (hcK hc))).2 = none ∧
      ∀ t ≤ t1N (hcN hc) (hcK hc), size (run1L hc hP S t) ≤ B)
    (h2 : ∀ S ∈ sCandL (hcC hc) (hcM hc), ∀ g, row1L hc hP S = some g →
      ∀ j < 2 ^ (hsHiL (hcDl hc) g).length,
        degRuleL (hcDl hc) (run2L (hcDl hc) g (subOfIdx (hsHiL (hcDl hc) g) j) (hcN hc)).1
          (run2L (hcDl hc) g (subOfIdx (hsHiL (hcDl hc) g) j) (hcN hc)).2 = none ∧
        ∀ t ≤ hcN hc, size (run2L (hcDl hc) g (subOfIdx (hsHiL (hcDl hc) g) j) t) ≤ B)
    (hE : ∀ e ∈ hsListC hc hP, size e ≤ B) (hLen : size (hsListC hc hP).length ≤ B)
    (pre : List (List ℕ)) (R : List ℕ) (rest : List (List ℕ))
    (hL : combList (hcC hc) (max 1 (min (hcM hc) (hcC hc))) = pre ++ R :: rest) :
    ∃ T S : ℕ, candM.Runs (hc, hP, R, HMEnumRuns_acc hc hP i pre) T S
        ((HMEnumRuns_ent hc hP R).foldl pickUpd (HMEnumRuns_acc hc hP i pre)) ∧
      T + 3 ≤ (100 + 4 * C1 + 4 * C2) * HMEnumRuns_cost hc hP R ∧
      S ≤ 40 * W + C1 * W + C2 * W := by
  have ha1 : 1 ≤ max 1 (min (hcM hc) (hcC hc)) := le_max_left _ _
  have hac : max 1 (min (hcM hc) (hcC hc)) ≤ hcC hc := max_le hc1 (min_le_right _ _)
  have hNc : hcN hc ≤ hcC hc := by unfold hcC; omega
  have hRL : R ∈ combList (hcC hc) (max 1 (min (hcM hc) (hcC hc))) := by rw [hL]; simp
  obtain ⟨hRs, hlenR, hSs⟩ := HMEnumRuns_R _ _ ha1 hac R hRL
  obtain ⟨P, hPd⟩ : ∃ P, P = (hcC hc + 2) ^ 2 := ⟨_, rfl⟩
  rw [← hPd] at hW hRs hSs
  have hP9 : 9 ≤ P := by rw [hPd]; nlinarith
  have hQ : 1 ≤ (hcK hc + 1) * (size (hcC hc) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hsi : 1 ≤ size i := by simp
  have hsHP : 1 ≤ size hP := by simp
  -- the accumulators
  have hlist := HMEnumRuns_list hc hP
  rw [hL] at hlist
  have hsub : ∀ l, l.Sublist (HMEnumRuns_ent hc hP R) →
      size (((pre.flatMap (HMEnumRuns_ent hc hP)) ++ l).foldl pickUpd (i, 0, none)) ≤
        size i + 2 * B + 1 := by
    intro l hl
    refine HMEnumRuns_acc_size _ i B hE hLen _ ?_
    rw [hlist, List.flatMap_append, List.flatMap_cons]
    exact List.Sublist.append_left (hl.trans (List.sublist_append_left _ _)) _
  have hentmem : ∀ e ∈ HMEnumRuns_ent hc hP R, e ∈ hsListC hc hP := by
    intro e he; rw [hlist]; simp only [List.mem_flatMap, List.mem_append, List.mem_cons]
    exact ⟨R, Or.inr (Or.inl rfl), he⟩
  set acc := HMEnumRuns_acc hc hP i pre with hacc
  have hsacc : size acc ≤ size i + 2 * B + 1 := by
    have := hsub [] (List.nil_sublist _); rw [List.append_nil] at this; exact this
  have hsz : size ((hc, hP, R, acc) : EnSt) ≤ size hc + size hP + 4 * P + (size i + 2 * B + 1) := by
    change size hc + (size hP + (size R + size acc)) ≤ _; omega
  have hres : ((HMEnumRuns_ent hc hP R).foldl pickUpd acc) =
      ((pre.flatMap (HMEnumRuns_ent hc hP)) ++ HMEnumRuns_ent hc hP R).foldl pickUpd (i, 0, none) := by
    rw [List.foldl_append]; rfl
  have hsres : size ((HMEnumRuns_ent hc hP R).foldl pickUpd acc) ≤ size i + 2 * B + 1 := by
    rw [hres]; exact hsub _ (List.Sublist.refl _)
  by_cases hm : R.length ≤ hcM hc
  · -- a candidate of size `≤ m₁`
    set S := candOfR R with hSd
    have hS : S ∈ sCandL (hcC hc) (hcM hc) :=
      List.mem_map.2 ⟨R, List.mem_filter.2 ⟨hRL, by simpa using hm⟩, rfl⟩
    have hsel : enSel (hc, hP, R, acc) = .inl (hc, hP, R, acc) := by
      unfold enSel enS
      split_ifs with h
      · rfl
      · exact absurd (by rw [show (candOfR R).length = R.length from hlenR]; exact hm) h
    obtain ⟨T1, S1, hr1, hT1, hS1⟩ := hC1 hc hP S (t1N (hcN hc) (hcK hc)) B hc1 hk1 (h1 S hS).1
      (h1 S hS).2
    have hS1' : S1 ≤ C1 * W := le_trans hS1 (Nat.mul_le_mul_left _ (by omega))
    have hr1' : (Stepped.mapIn row1In run1M).Runs (hc, hP, R, acc) T1 S1
        (run1L hc hP S (t1N (hcN hc) (hcK hc))) := Stepped.mapIn_runs hr1
    set r1 := run1L hc hP S (t1N (hcN hc) (hcK hc)) with hr1d
    obtain ⟨X1, hX1⟩ : ∃ X1, X1 = (t1N (hcN hc) (hcK hc) + 1) *
        ((combList (hcC hc) (min (hcK hc) (hcC hc))).length + 3) := ⟨_, rfl⟩
    have hT1' : T1 ≤ C1 * X1 := by
      rw [hX1]; refine le_trans hT1 ?_
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have hX1p : 1 ≤ X1 := by rw [hX1]; exact Nat.mul_pos (by omega) (by omega)
    have hC0X : C1 * X1 ≤ (100 + 4 * C1 + 4 * C2) * X1 := Nat.mul_le_mul_right _ (by omega)
    have hC0X' : X1 ≤ (100 + 4 * C1 + 4 * C2) * X1 := Nat.le_mul_of_pos_left _ (by omega)
    by_cases hcond : r1.1 = S ∧ [] ∉ hsGL (hcN hc) r1 S
    · set g := hsGL (hcN hc) r1 S with hgd
      have hrow1 : row1L hc hP S = some g := by
        unfold row1L; show (if r1.1 = S ∧ [] ∉ hsGL (hcN hc) r1 S then _ else _) = _
        split_ifs <;> rfl
      have hsel1 : row1Sel ((hc, hP, R, acc), r1) = .inl ((hc, hP, R, acc), g) := by
        unfold row1Sel
        show (if r1.1 = S ∧ [] ∉ hsGL (hcN hc) r1 S then _ else _) = _
        split_ifs <;> rfl
      set hi := hsHiL (hcDl hc) g with hhid
      obtain ⟨n, hnd⟩ : ∃ n, n = 2 ^ hi.length := ⟨_, rfl⟩
      have hn1 : 0 < n := by rw [hnd]; positivity
      set v : ℕ → Option (List ℕ × List (List ℕ)) := fun j => row2L hc S g (subOfIdx hi j) with hvd
      have hfm : (List.range n).filterMap v = HMEnumRuns_ent hc hP R := by
        simp only [HMEnumRuns_ent, hm, ite_true, HMEnumRuns_F, ← hSd, hrow1, ← hhid, ← hnd,
          List.filterMap_map]
        rfl
      have hcost : HMEnumRuns_cost hc hP R = X1 + n * (hcN hc + 3) + 1 := by
        simp only [HMEnumRuns_cost, hm, ite_true, rowCost, ← hSd, hrow1, hX1, ← hhid, ← hnd]
      -- sizes in stage 2
      have hsg : size g ≤ B := by
        have := (h2 S hS g hrow1 0 (by positivity)).2 0 (Nat.zero_le _)
        change size ([] : List ℕ) + size g ≤ B at this
        omega
      have hip : hi.Pairwise (· < ·) := (HBSet_vertsL g).1.filter _
      have hiv : ∀ x ∈ hi, x < hcC hc := by
        intro x hx
        rw [hhid, hsHiL, List.mem_filter] at hx
        obtain ⟨e, he, hxe⟩ := ((HBSet_vertsL g).2 x).1 hx.1
        rw [hgd, hsGL, (HBHyp_hdedup _).2, List.mem_map] at he
        obtain ⟨e', _, rfl⟩ := he
        simp only [ldiff, List.mem_filter] at hxe
        have := (of_decide_eq_true hxe.1.2)
        omega
      have hhi : size hi ≤ P := hPd ▸ HMSize_set _ hi hip hiv
      have hhil : hi.length ≤ P := (HMEnumRuns_len_le hi).trans hhi
      have hxs : ∀ j < n, size (subOfIdx hi j) ≤ P := by
        intro j hj
        have hsub : (subOfIdx hi j).Sublist hi := ((HBSubs_subOfIdx hi hip).2 _).1
          (List.mem_map.2 ⟨j, List.mem_range.2 (hnd ▸ hj), rfl⟩)
        exact hPd ▸ HMSize_set _ _ (hip.sublist hsub) fun x hx => hiv x (hsub.subset hx)
      have hDl : size (hcDl hc) ≤ size hc := by
        change _ ≤ size hc.1 + (size hc.2.1 + (size hc.2.2.1 + (size hc.2.2.2.1 + size hc.2.2.2.2)))
        unfold hcDl; omega
      have hvs : ∀ j < n, size (v j) ≤ B + 1 := by
        intro j hj
        cases hv : v j with
        | none => simp only [size_none]; omega
        | some e =>
          have he : e ∈ HMEnumRuns_ent hc hP R := by
            rw [← hfm, List.mem_filterMap]; exact ⟨j, List.mem_range.2 hj, hv⟩
          have := hE e (hentmem e he)
          simp only [size_some]; omega
      -- the second-stage runs
      have hM : ∀ j, ∃ t, j < n → row2M.Runs (((hc, hP, R, acc), g), j) t
          (20 * W + C2 * W) (v j) ∧ t ≤ C2 * (hcN hc + 1) + 2 := by
        intro j
        by_cases hj : j < n
        · have hj' : j < 2 ^ (hsHiL (hcDl hc) g).length := hnd ▸ hj
          obtain ⟨T2, S2, hr2, hT2, hS2⟩ := hC2 (hcDl hc) g (subOfIdx hi j) (hcN hc) B
            (h2 S hS g hrow1 j hj').1 (h2 S hS g hrow1 j hj').2
          have hS2' : S2 ≤ C2 * W := le_trans hS2 (Nat.mul_le_mul_left _ (by
            have := hxs j hj; omega))
          have hsr2 : size (run2L (hcDl hc) g (subOfIdx hi j) (hcN hc)) ≤ B :=
            (h2 S hS g hrow1 j hj').2 _ le_rfl
          have hb := Stepped.bind_runs
            (Stepped.mapIn_runs (f := row2In) (a := (((hc, hP, R, acc), g), j)) hr2)
            (Stepped.ofFun_runs row2Fin ((((hc, hP, R, acc), g), j),
              run2L (hcDl hc) g (subOfIdx hi j) (hcN hc)))
          refine ⟨T2 + 1 + 1, fun _ => ⟨?_, by omega⟩⟩
          have hsj : size j ≤ P + 1 := by
            have := Nat.size_le.2 (hnd ▸ hj : j < 2 ^ hi.length)
            simp only [size_nat]; omega
          have hvj := hvs j hj
          refine hb.mono le_rfl ?_
          change max (size hc + (size hP + (size R + size acc)) + size g + size j + S2)
            (max (size hc + (size hP + (size R + size acc)) + size g + size j +
              size (run2L (hcDl hc) g (subOfIdx hi j) (hcN hc))) (size (v j)) + 1) + 1 ≤ _
          omega
        · exact ⟨0, fun h => absurd h hj⟩
      choose t ht using hM
      have hcc : ∀ k ≤ n, size ((List.range k).foldl (fun c y => pickG c y (v y)) acc) ≤
          size i + 2 * B + 1 := by
        intro k hk
        rw [HMEnumRuns_foldl_pickG, hacc, HMEnumRuns_acc, ← List.foldl_append]
        refine hsub _ ?_
        rw [← hfm]
        exact (List.range_sublist.2 hk).filterMap v
      have hfr : innerM.Runs ((hc, hP, R, acc), g) (∑ y ∈ Finset.range n, (t y + 1))
          (size ((hc, hP, R, acc), g) + size n + ((size i + 2 * B + 1) + (20 * W + C2 * W)) + 1)
          ((List.range n).foldl (fun c y => pickG c y (v y)) acc) := by
        have := Stepped.foldRange_runs
          (N := fun w : EnSt × List (List ℕ) => 2 ^ (hsHiL (hcDl w.1.1) w.2).length) (M := row2M)
          (g := pickG) (c₀ := fun w : EnSt × List (List ℕ) => w.1.2.2.2)
          (a := ((hc, hP, R, acc), g)) t v (size i + 2 * B + 1) (20 * W + C2 * W)
          (fun y hy => (ht y (hnd ▸ hy)).1) (fun k hk => hcc k (hnd ▸ hk))
        rw [hnd]; exact this
      have hT : ∑ y ∈ Finset.range n, (t y + 1) ≤ (C2 + 3) * (n * (hcN hc + 3)) := by
        calc ∑ y ∈ Finset.range n, (t y + 1) ≤ ∑ y ∈ Finset.range n, (C2 * (hcN hc + 1) + 3) :=
              Finset.sum_le_sum fun y hy => by
                have := (ht y (Finset.mem_range.1 hy)).2; omega
          _ = n * (C2 * (hcN hc + 1) + 3) := by simp
          _ ≤ n * ((C2 + 3) * (hcN hc + 3)) := Nat.mul_le_mul_left _ (by
                rw [show (C2 + 3) * (hcN hc + 3) = C2 * (hcN hc + 1) + (2 * C2 + 3 * (hcN hc + 3))
                  by ring]
                omega)
          _ = (C2 + 3) * (n * (hcN hc + 3)) := by ring
      have hb := Stepped.branch_runs_inl (M₂ := Stepped.ofFun id) hsel1 hfr
      have hrow := Stepped.bind_runs hr1' hb
      have hcm := Stepped.branch_runs_inl (M₂ := Stepped.ofFun fun z : EnSt => z.2.2.2) hsel hrow
      have hres2 : (List.range n).foldl (fun c y => pickG c y (v y)) acc =
          (HMEnumRuns_ent hc hP R).foldl pickUpd acc := by
        rw [HMEnumRuns_foldl_pickG, hfm]
      rw [hres2] at hcm
      refine ⟨_, _, hcm, ?_, ?_⟩
      · rw [hcost]
        have h3 : (C2 + 3) * (n * (hcN hc + 3)) ≤ (100 + 4 * C1 + 4 * C2) * (n * (hcN hc + 3)) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_add, Nat.mul_add]
        omega
      · have hsn : size n ≤ P + 2 := by
          rw [hnd]; simp only [size_nat, Nat.size_pow]; omega
        change max (size hc + (size hP + (size R + size acc)) + S1)
          (size hc + (size hP + (size R + size acc)) + size g + size n +
            ((size i + 2 * B + 1) + (20 * W + C2 * W)) + 1 + 1) + 1 + 1 ≤ _
        omega
    · have hrow1 : row1L hc hP S = none := by
        unfold row1L; show (if r1.1 = S ∧ [] ∉ hsGL (hcN hc) r1 S then _ else _) = _
        simp only [hcond, ↓reduceIte]
      have hsel1 : row1Sel ((hc, hP, R, acc), r1) = .inr acc := by
        unfold row1Sel
        show (if r1.1 = S ∧ [] ∉ hsGL (hcN hc) r1 S then _ else _) = _
        simp only [hcond, ↓reduceIte]
      have hent : HMEnumRuns_ent hc hP R = [] := by
        simp only [HMEnumRuns_ent, hm, ite_true, HMEnumRuns_F, ← hSd, hrow1]
      have hcost : HMEnumRuns_cost hc hP R = X1 + 1 := by
        simp only [HMEnumRuns_cost, hm, ite_true, rowCost, ← hSd, hrow1, hX1]
      have hb := Stepped.branch_runs_inr (M₁ := innerM) hsel1 (Stepped.ofFun_runs id acc)
      have hrow := Stepped.bind_runs hr1' hb
      have hcm := Stepped.branch_runs_inl (M₂ := Stepped.ofFun fun z : EnSt => z.2.2.2) hsel hrow
      rw [hent]
      refine ⟨_, _, hcm, ?_, ?_⟩
      · rw [hcost, Nat.mul_add]; omega
      · change max (size hc + (size hP + (size R + size acc)) + S1)
          (max (size acc) (size acc) + 1 + 1) + 1 + 1 ≤ _
        omega
  · -- skipped candidate
    have hsel : enSel (hc, hP, R, acc) = .inr (hc, hP, R, acc) := by
      simp [enSel, enS, hlenR, hm]
    have hent : HMEnumRuns_ent hc hP R = [] := by simp [HMEnumRuns_ent, hm]
    have hcost : HMEnumRuns_cost hc hP R = 1 := by simp [HMEnumRuns_cost, hm]
    have hr := Stepped.branch_runs_inr (M₁ := rowM) hsel
      (Stepped.ofFun_runs (fun z : EnSt => z.2.2.2) (hc, hP, R, acc))
    rw [hent]
    refine ⟨_, _, hr, ?_, ?_⟩
    · rw [hcost]; omega
    · change max (size hc + (size hP + (size R + size acc))) (size acc) + 1 + 1 ≤ _
      omega

theorem HMEnumRuns_main : ∃ C : ℕ, ∀ (hc : HCtx) (hP : List (List ℕ)) (i B : ℕ),
    1 ≤ hcC hc → 1 ≤ hcK hc →
    (∀ S ∈ sCandL (hcC hc) (hcM hc),
      csRuleL hc (run1L hc hP S (t1N (hcN hc) (hcK hc))).2 = none ∧
      ∀ t ≤ t1N (hcN hc) (hcK hc), size (run1L hc hP S t) ≤ B) →
    (∀ S ∈ sCandL (hcC hc) (hcM hc), ∀ g, row1L hc hP S = some g →
      ∀ j < 2 ^ (hsHiL (hcDl hc) g).length,
        degRuleL (hcDl hc) (run2L (hcDl hc) g (subOfIdx (hsHiL (hcDl hc) g) j) (hcN hc)).1
          (run2L (hcDl hc) g (subOfIdx (hsHiL (hcDl hc) g) j) (hcN hc)).2 = none ∧
        ∀ t ≤ hcN hc, size (run2L (hcDl hc) g (subOfIdx (hsHiL (hcDl hc) g) j) t) ≤ B) →
    (∀ e ∈ hsListC hc hP, size e ≤ B) → size (hsListC hc hP).length ≤ B →
    ∃ T S : ℕ, enumM.Runs (hc, hP, [], (i, 0, none)) T S ((hsListC hc hP).foldl pickUpd (i, 0, none)) ∧
      T ≤ C * ((sCandL (hcC hc) (hcM hc)).map (rowCost hc hP)).sum +
        C * ((combList (hcC hc) (max 1 (min (hcM hc) (hcC hc)))).length + 1) ∧
      S ≤ C * (size hc + size hP + size i + B + (hcC hc + 2) ^ 2 +
        (hcK hc + 1) * (size (hcC hc) + 1)) := by
  obtain ⟨C1, hC1⟩ := HMRun1Runs_main
  obtain ⟨C2, hC2⟩ := HMRun2Runs_main
  refine ⟨100 + 4 * C1 + 4 * C2, ?_⟩
  intro hc hP i B hc1 hk1 h1 h2 hE hLen
  obtain ⟨W, hW⟩ : ∃ W, W = size hc + size hP + size i + B + (hcC hc + 2) ^ 2 +
      (hcK hc + 1) * (size (hcC hc) + 1) := ⟨_, rfl⟩
  have ha1 : 1 ≤ max 1 (min (hcM hc) (hcC hc)) := le_max_left _ _
  have hac : max 1 (min (hcM hc) (hcC hc)) ≤ hcC hc := max_le hc1 (min_le_right _ _)
  have horb := LComb_orbit _ _ ha1 hac
  obtain ⟨L, hLd⟩ : ∃ L, combList (hcC hc) (max 1 (min (hcM hc) (hcC hc))) = L := ⟨_, rfl⟩
  have hlist := HMEnumRuns_list hc hP
  rw [hLd] at horb hlist
  have hP9 : 9 ≤ (hcC hc + 2) ^ 2 := by nlinarith
  have hsi : 1 ≤ size i := by simp
  -- the loop
  have hloop : ∀ o xs, Stepped.Orbit (combNextR (hcC hc) (max 1 (min (hcM hc) (hcC hc)))) o xs →
      ∀ pre R, o = some R → L = pre ++ xs →
      ∃ T S : ℕ, enumM.Runs (hc, hP, R, HMEnumRuns_acc hc hP i pre) T S
          ((hsListC hc hP).foldl pickUpd (i, 0, none)) ∧
        T ≤ (100 + 4 * C1 + 4 * C2) * (xs.map (HMEnumRuns_cost hc hP)).sum ∧
        S ≤ 50 * W + C1 * W + C2 * W := by
    intro o xs ho
    induction ho with
    | nil => intro pre R h; cases h
    | @cons x xs ho' ih =>
      intro pre R hR hL
      have hxR : x = R := Option.some.inj hR
      subst x
      obtain ⟨Tc, Sc, hcm, hTc, hSc⟩ := HMEnumRuns_cand C1 C2 hC1 hC2 hc hP i B W hW hc1 hk1
        h1 h2 hE hLen pre R xs (hLd.trans hL)
      have hRL : R ∈ combList (hcC hc) (max 1 (min (hcM hc) (hcC hc))) := by
        rw [hLd, hL]; simp
      obtain ⟨hRs, -, -⟩ := HMEnumRuns_R _ _ ha1 hac R hRL
      set acc' := (HMEnumRuns_ent hc hP R).foldl pickUpd (HMEnumRuns_acc hc hP i pre) with hacc'
      have hacc'2 : acc' = HMEnumRuns_acc hc hP i (pre ++ [R]) := by
        rw [hacc', HMEnumRuns_acc, HMEnumRuns_acc, List.flatMap_append, List.foldl_append]
        simp
      have hsub : ∀ pre' rest', L = pre' ++ rest' →
          size (HMEnumRuns_acc hc hP i pre') ≤ size i + 2 * B + 1 := by
        intro pre' rest' h
        refine HMEnumRuns_acc_size _ i B hE hLen _ ?_
        rw [hlist, h, List.flatMap_append]
        exact List.sublist_append_left _ _
      have hsacc := hsub pre (R :: xs) hL
      have hsacc' : size acc' ≤ size i + 2 * B + 1 :=
        hacc'2 ▸ hsub (pre ++ [R]) xs (by rw [hL]; simp)
      have hb := Stepped.bind_runs hcm (Stepped.ofFun_runs enAdv
        ((hc, hP, R, HMEnumRuns_acc hc hP i pre), acc'))
      cases hn : combNextR (hcC hc) (max 1 (min (hcM hc) (hcC hc))) R with
      | none =>
        rw [hn] at ho'
        cases ho'
        have he : enAdv ((hc, hP, R, HMEnumRuns_acc hc hP i pre), acc') = .inr acc' := by
          unfold enAdv; rw [hn]
        rw [he] at hb
        have hst := RingCSP.ContSp.whileM_stop _ hb
        have hfin : acc' = (hsListC hc hP).foldl pickUpd (i, 0, none) := by
          rw [hacc'2, HMEnumRuns_acc, hlist, hL]
        rw [hfin] at hst
        refine ⟨_, _, hst, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        · rw [← hfin]
          change max (max (size hc + (size hP + (size R + size (HMEnumRuns_acc hc hP i pre))) + Sc)
            (max (size hc + (size hP + (size R + size (HMEnumRuns_acc hc hP i pre))) + size acc')
              (size acc' + 1) + 1) + 1) (size acc') + 1 ≤ _
          omega
      | some y =>
        have he : enAdv ((hc, hP, R, HMEnumRuns_acc hc hP i pre), acc') =
            .inl (hc, hP, y, acc') := by
          unfold enAdv; rw [hn]
        rw [he] at hb
        obtain ⟨T', S', hr', hT', hS'⟩ := ih (pre ++ [R]) y hn (by rw [hL]; simp)
        rw [← hacc'2] at hr'
        have hyL : y ∈ combList (hcC hc) (max 1 (min (hcM hc) (hcC hc))) := by
          rw [hLd, hL]
          rw [hn] at ho'
          cases ho'
          simp
        obtain ⟨hys, -, -⟩ := HMEnumRuns_R _ _ ha1 hac y hyL
        refine ⟨_, _, RingCSP.ContSp.whileM_cont _ hb hr', ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          omega
        · change max (max (size hc + (size hP + (size R + size (HMEnumRuns_acc hc hP i pre))) + Sc)
            (max (size hc + (size hP + (size R + size (HMEnumRuns_acc hc hP i pre))) + size acc')
              (size hc + (size hP + (size y + size acc')) + 1) + 1) + 1 + 1) S' ≤ _
          omega
  obtain ⟨T, S, hr, hT, hS⟩ := hloop _ _ horb [] [] rfl rfl
  refine ⟨T, S, hr, ?_, ?_⟩
  · have hsum := HMEnumRuns_sum hc hP
    rw [hLd] at hsum
    rw [hsum, Nat.mul_add] at hT
    rw [hLd]
    have := Nat.mul_le_mul_left (100 + 4 * C1 + 4 * C2) (Nat.le_add_right L.length 1)
    omega
  · rw [← hW]
    have : (100 + 4 * C1 + 4 * C2) * W = 100 * W + 4 * (C1 * W) + 4 * (C2 * W) := by ring
    omega

end RingCSP.Sparse3
