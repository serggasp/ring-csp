module

public import RingCSP.WFree.PtRuns
public import RingCSP.WFree.PtSel
public import RingCSP.WFree.WCountVal
public import RingCSP.ContSp.TCountSp

@[expose] public section

namespace RingCSP.WFree

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

private inductive T1_Ch {τ : Type} (nxt : τ → Option τ) : Option τ → List τ → Option τ → Prop
  | nil (o : Option τ) : T1_Ch nxt o [] o
  | cons {x : τ} {xs : List τ} {o : Option τ} : T1_Ch nxt (nxt x) xs o → T1_Ch nxt (some x) (x :: xs) o

private theorem T1_Ch.append {τ : Type} {nxt : τ → Option τ} {o o1 o2 : Option τ} {L L' : List τ}
    (h : T1_Ch nxt o L o1) (h' : T1_Ch nxt o1 L' o2) : T1_Ch nxt o (L ++ L') o2 := by
  induction h with
  | nil => simpa
  | cons _ ih => exact .cons (ih h')

private theorem T1_Ch.orbit {τ : Type} {nxt : τ → Option τ} {o : Option τ} {L : List τ}
    (h : T1_Ch nxt o L none) : Stepped.Orbit nxt o L := by
  generalize hn : (none : Option τ) = e at h
  induction h with
  | nil o => subst hn; exact .nil
  | cons _ ih => exact .cons (ih hn)

private theorem T1_ch_lift (b : ℕ) (bs : List ℕ) (x : ℕ) : ∀ (M : List (List ℕ)) (t : List ℕ),
    T1_Ch (SC.nextBL bs) (some t) M none →
    T1_Ch (SC.nextBL (b :: bs)) (some (x :: t)) (M.map (x :: ·))
      (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) := by
  intro M
  induction M with
  | nil => intro t h; cases h
  | cons y M ih =>
    intro t h
    cases h with
    | cons h' =>
      cases hn : SC.nextBL bs y with
      | none =>
        rw [hn] at h'
        cases h'
        refine .cons ?_
        have : SC.nextBL (b :: bs) (x :: y) =
            (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) := by
          simp [SC.nextBL, hn]
        rw [this]; exact .nil _
      | some t' =>
        rw [hn] at h'
        refine .cons ?_
        have : SC.nextBL (b :: bs) (x :: y) = some (x :: t') := by
          simp [SC.nextBL, hn]
        rw [this]; exact ih t' h'

private theorem T1_ch_BL : ∀ bs : List ℕ,
    T1_Ch (SC.nextBL bs) (some (bs.map fun _ => 0)) (SC.boundedLists bs) none
  | [] => by
    simp only [SC.boundedLists, List.map_nil]
    exact .cons (by simp only [SC.nextBL]; exact .nil _)
  | b :: bs => by
    have ih := T1_ch_BL bs
    have key : ∀ k x, x + k = b → T1_Ch (SC.nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
        ((List.range' x (k + 1)).flatMap fun y => (SC.boundedLists bs).map (y :: ·)) none := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have h := T1_ch_lift b bs x _ _ ih
        rw [if_neg (by omega)] at h
        simpa [List.range'] using h
      | succ k ihk =>
        intro x hx
        rw [List.range'_succ, List.flatMap_cons]
        have h := T1_ch_lift b bs x _ _ ih
        rw [if_pos (by omega)] at h
        exact h.append (ihk (x + 1) (by omega))
    simpa [SC.boundedLists, List.range_eq_range'] using key b 0 (by omega)

private theorem T1_BL_append : ∀ A B : List ℕ, SC.boundedLists (A ++ B) =
    (SC.boundedLists A).flatMap fun c => (SC.boundedLists B).map (c ++ ·)
  | [], B => by simp [SC.boundedLists]
  | a :: A, B => by
    simp only [List.cons_append, SC.boundedLists, T1_BL_append A B, List.flatMap_assoc,
      List.map_flatMap, List.flatMap_map, List.map_map]
    rfl

private theorem T1_BL_replicate (B : ℕ) : ∀ k : ℕ, SC.boundedLists (List.replicate k B) = allLists k B
  | 0 => rfl
  | k + 1 => by simp only [List.replicate_succ, SC.boundedLists, allLists, T1_BL_replicate B k]

private theorem T1_BL_choice (O : ℕ → List ℕ) : ∀ Vs : List ℕ, (∀ v ∈ Vs, O v ≠ []) →
    (SC.boundedLists (Vs.map fun v => (O v).length - 1)).map
      (fun c => (Vs.zip c).map fun p => (O p.1).getD p.2 0) = choiceLists (Vs.map O)
  | [], _ => by simp [SC.boundedLists, choiceLists]
  | v :: Vs, h => by
    have ih := T1_BL_choice O Vs (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hv : O v ≠ [] := h v List.mem_cons_self
    have hlen : (O v).length - 1 + 1 = (O v).length := by
      have := List.length_pos_iff.2 hv; omega
    have hO : O v = (List.range (O v).length).map fun x => (O v).getD x 0 := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [List.getElem?_eq_getElem h1]
    simp only [List.map_cons, SC.boundedLists, hlen, choiceLists, ← ih, List.map_flatMap,
      List.map_map]
    conv_rhs => rw [hO]
    rw [List.flatMap_map]
    rfl

private theorem T1_BL_sum_append (F : List ℕ → ℕ) (A B : List ℕ) :
    ((SC.boundedLists (A ++ B)).map F).sum =
      ((SC.boundedLists A).map fun c => ((SC.boundedLists B).map fun r => F (c ++ r)).sum).sum := by
  rw [T1_BL_append]
  induction SC.boundedLists A with
  | nil => simp
  | cons c L ih => simp [List.flatMap_cons, ih, List.map_map]; rfl

private theorem T1_mem_BL : ∀ bs c : List ℕ, c ∈ SC.boundedLists bs →
    c.length = bs.length ∧ ∀ i, c.getD i 0 ≤ bs.getD i 0
  | [], c, h => by simp [SC.boundedLists] at h; subst h; simp
  | b :: bs, c, h => by
    simp only [SC.boundedLists, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨x, hx, t, ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := T1_mem_BL bs t ht
    refine ⟨by simp [h1], fun i => ?_⟩
    cases i with
    | zero => simp; omega
    | succ i => simpa using h2 i

private theorem T1_mem_BL_le (bs c : List ℕ) (h : c ∈ SC.boundedLists bs) (B : ℕ) (hB : ∀ b ∈ bs, b ≤ B) :
    ∀ x ∈ c, x ≤ B := by
  intro x hx
  obtain ⟨h1, h2⟩ := T1_mem_BL bs c h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h2 i
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h1 ▸ hi)] at this
  exact this.trans (hB _ (List.getElem_mem _))

private theorem T1_size_nat_le (k : ℕ) : size k ≤ k + 1 := by
  rw [size_nat]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := k)); omega

private theorem T1_size_list_le {α : Type} [HasSize α] (l : List α) (K : ℕ) (h : ∀ x ∈ l, size x ≤ K) :
    size l ≤ l.length * (K + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    nlinarith

private theorem T1_size_natlist_le (l : List ℕ) (K : ℕ) (h : ∀ x ∈ l, x ≤ K) :
    size l ≤ l.length * (K + 2) + 1 :=
  T1_size_list_le l (K + 1) fun x hx => (T1_size_nat_le x).trans (by have := h x hx; omega)

private theorem T1_pow_add_le (a b E : ℕ) (hE : 1 ≤ E) : a ^ E + b ^ E ≤ (a + b) ^ E := by
  obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
  rw [pow_succ, pow_succ, pow_succ, mul_add]
  have h1 : a ^ E ≤ (a + b) ^ E := Nat.pow_le_pow_left (by omega) _
  have h2 : b ^ E ≤ (a + b) ^ E := Nat.pow_le_pow_left (by omega) _
  have := Nat.mul_le_mul h1 (le_refl a)
  have := Nat.mul_le_mul h2 (le_refl b)
  nlinarith

private theorem T1_sum_pow_le (l : List ℕ) (E : ℕ) (hE : 1 ≤ E) : (l.map (· ^ E)).sum ≤ l.sum ^ E := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (T1_pow_add_le _ _ _ hE)

private theorem T1_hamCount_le (G : Digraph) (a : ℕ) : G.hamCount a ≤ G.n ^ G.n := by
  classical
  unfold Digraph.hamCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp

private theorem T1_hamCount_zero (G : Digraph) (h : G.arcs.length < G.n) (a : ℕ) : G.hamCount a = 0 := by
  classical
  unfold Digraph.hamCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  have hA : ∀ v : Fin G.n, ∃ i : Fin G.arcs.length, (G.arcs[i]).1 = v := by
    intro v
    obtain ⟨w, hw⟩ := hs.1.1 v
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hw
    exact ⟨⟨i, hi⟩, by simp [he]⟩
  choose f hf using hA
  have hinj : Function.Injective f := by
    intro v w hvw
    apply Fin.ext
    rw [← hf v, ← hf w, hvw]
  have := Fintype.card_le_of_injective f hinj
  simp at this
  omega

private theorem T1_tZ_le (n : ℕ) : tZ n ≤ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simp
  | some z =>
    have := List.mem_of_find?_eq_some h
    simp at this ⊢; omega

private theorem T1_tDelta_le (n : ℕ) (hn : 1 ≤ n) : tDelta n ≤ n := by
  unfold tDelta
  refine max_le hn ?_
  refine (Nat.clog_le_of_le_pow ?_).trans (Nat.sub_le n 1)
  exact (Nat.lt_two_pow_self).le

private theorem T1_Ch.map {τ τ' : Type} {nxt : τ → Option τ} {nxt' : τ' → Option τ'} (g : τ → τ')
    (hg : ∀ x, nxt' (g x) = (nxt x).map g) {o e : Option τ} {L : List τ} (h : T1_Ch nxt o L e) :
    T1_Ch nxt' (o.map g) (L.map g) (e.map g) := by
  induction h with
  | nil o => exact .nil _
  | cons _ ih => exact .cons (by rw [hg]; exact ih)

private theorem T1_tBranches_eq (P : Digraph) :
    tBranches P = (SC.boundedLists ((highV P).map fun v => (outIdx P v).length - 1)).map
      (branchSet P) := by
  have hne : ∀ v ∈ highV P, outIdx P v ≠ [] := by
    intro v hv
    simp only [highV, List.mem_filter, decide_eq_true_eq] at hv
    intro h; rw [h] at hv; simp at hv
  unfold tBranches
  rw [← T1_BL_choice (outIdx P) (highV P) hne, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, branchSet]
  congr 1
  ext i; simp

private theorem T1_sum_states (P : Digraph) (Φ : Finset ℕ → List ℕ → ℕ) :
    ((SC.boundedLists (cBounds P)).map fun v =>
        Φ (branchSet P (v.take (highV P).length)) (v.drop (highV P).length)).sum =
      ((tBranches P).map fun A =>
        ((allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).map (Φ A)).sum).sum := by
  unfold cBounds
  rw [T1_BL_sum_append, T1_tBranches_eq, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have hl : c.length = (highV P).length := by simpa using (T1_mem_BL _ c hc).1
  simp only [Function.comp, List.take_left' hl, List.drop_left' hl, T1_BL_replicate]

private theorem T1_mem_states (P : Digraph) (v : List ℕ) (hv : v ∈ SC.boundedLists (cBounds P)) :
    branchSet P (v.take (highV P).length) ∈ tBranches P ∧
      v.drop (highV P).length ∈ allLists (tDelta P.n * tZ P.n * tZ P.n) P.n := by
  unfold cBounds at hv
  rw [T1_BL_append] at hv
  obtain ⟨c, hc, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  have hl : c.length = (highV P).length := by simpa using (T1_mem_BL _ c hc).1
  rw [List.take_left' hl, List.drop_left' hl, T1_tBranches_eq]
  exact ⟨List.mem_map_of_mem hc, by rwa [T1_BL_replicate] at hr⟩

private theorem T1_sum_ite_and (l : List (List ℕ)) (p : Prop) [Decidable p] (q : List ℕ → Prop)
    [DecidablePred q] (g : List ℕ → ℕ) :
    (l.map fun r => if p ∧ q r then g r else 0).sum =
      if p then ((l.filter fun r => decide (q r)).map g).sum else 0 := by
  by_cases hp : p
  · simp only [hp, true_and, if_true]
    induction l with
    | nil => simp
    | cons a l ih => by_cases hq : q a <;> simp [hq, ih]
  · simp [hp]

private theorem T1_logb_le (y : ℝ) (hy : 0 < y) : Real.logb 2 y ≤ 2 * y := by
  have h1 := Real.log_le_sub_one_of_pos hy
  have h2 := Real.log_two_gt_d9
  unfold Real.logb
  rcases le_or_gt (Real.log y) 0 with h | h
  · have : Real.log y / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

private theorem T1_tNv_nat (a₁ : ℝ) (N T : ℕ)
    (h : (T : ℝ) ≤ a₁ * N * Real.logb 2 (Real.logb 2 (N + 4)) ^ 2) :
    T ≤ (16 * ⌈a₁⌉₊ + 1) * (N + 4) ^ 3 := by
  set Y1 := Real.logb 2 ((N : ℝ) + 4)
  have hY1 : 1 ≤ Y1 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ N := by positivity
    norm_num; linarith
  set X := Real.logb 2 Y1
  have hX0 : 0 ≤ X := Real.logb_nonneg (by norm_num) hY1
  have hX1 : X ≤ 2 * Y1 := T1_logb_le Y1 (by linarith)
  have hY2 : Y1 ≤ 2 * ((N : ℝ) + 4) := T1_logb_le _ (by positivity)
  have hX2 : X ^ 2 ≤ 16 * ((N : ℝ) + 4) ^ 2 := by nlinarith
  have ha : a₁ ≤ (⌈a₁⌉₊ : ℝ) := Nat.le_ceil a₁
  have hc0 : (0 : ℝ) ≤ ⌈a₁⌉₊ := by positivity
  have hN : (0 : ℝ) ≤ N := by positivity
  have h3 : (T : ℝ) ≤ (⌈a₁⌉₊ : ℝ) * N * (16 * ((N : ℝ) + 4) ^ 2) := by
    refine h.trans ?_
    have hNX : 0 ≤ (N : ℝ) * X ^ 2 := by positivity
    calc a₁ * N * X ^ 2 = a₁ * (N * X ^ 2) := by ring
      _ ≤ (⌈a₁⌉₊ : ℝ) * (N * X ^ 2) := mul_le_mul_of_nonneg_right ha hNX
      _ ≤ (⌈a₁⌉₊ : ℝ) * (N * (16 * ((N : ℝ) + 4) ^ 2)) := by gcongr
      _ = _ := by ring
  have h4 : (T : ℝ) ≤ ((16 * ⌈a₁⌉₊ + 1) * (N + 4) ^ 3 : ℕ) := by
    push_cast
    refine h3.trans ?_
    have : (N : ℝ) ≤ N + 4 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ ⌈a₁⌉₊ * (16 * ((N : ℝ) + 4) ^ 2)),
      pow_pos (by positivity : (0:ℝ) < N + 4) 3]
  exact_mod_cast h4

private theorem T1_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

private theorem T1_size_append_le {α : Type} [HasSize α] (l l' : List α) : size l ≤ size (l ++ l') := by
  simp only [size_list, List.map_append, List.sum_append]; omega

private theorem T1_size_take_le {α : Type} [HasSize α] (l : List α) (k : ℕ) : size (l.take k) ≤ size l := by
  conv_rhs => rw [← List.take_append_drop k l]
  exact T1_size_append_le _ _

private theorem T1_sum_prefix_le {β : Type} (f : β → ℕ) {l xs : List β} (h : l <+: xs) :
    (l.map f).sum ≤ (xs.map f).sum := by
  obtain ⟨l', rfl⟩ := h
  simp

private theorem T1_engLam_pos (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) : 1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.ceil_pos.2 (by unfold TsqU; positivity)

private def T1_cnd (P : Digraph) (A : Finset ℕ) (r : List ℕ) : Prop :=
  P.n ≤ (restrictG P A).arcs.length ∧ GuessOK P.n (tDelta P.n) (tZ P.n) r

private instance (P : Digraph) (A : Finset ℕ) (r : List ℕ) : Decidable (T1_cnd P A r) := by
  unfold T1_cnd; infer_instance

private theorem T1_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem T1_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem T1_foldl_add {β : Type} (f : β → ℕ) (l : List β) : ∀ init : ℕ,
    l.foldl (fun c x => c + f x) init = init + (l.map f).sum := by
  induction l with
  | nil => intro init; simp
  | cons x l ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private theorem T1_BL_length : ∀ bs : List ℕ,
    (SC.boundedLists bs).length = (bs.map (· + 1)).prod
  | [] => by simp [SC.boundedLists]
  | b :: bs => by
    simp [SC.boundedLists, List.length_flatMap, T1_BL_length bs]

private theorem T1_BL_length_ge (bs : List ℕ) (b : ℕ) (hb : b ∈ bs) :
    b + 1 ≤ (SC.boundedLists bs).length := by
  rw [T1_BL_length]
  have hd : b + 1 ∣ (bs.map (· + 1)).prod := List.dvd_prod (List.mem_map_of_mem hb)
  have hp : 0 < (bs.map (· + 1)).prod := List.prod_pos (fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; omega)
  exact Nat.le_of_dvd hp hd

private theorem T1_tZ_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ tZ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simpa using hn
  | some z =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    simp only [Option.getD_some]
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at this; omega
    · exact hz

private theorem T1_gfCoef_congr (ev ev' : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp)
    (h : ev b.dat = ev' b.dat) (e : ℕ) : gfCoef ev b e = gfCoef ev' b e := by
  unfold gfCoef bWt; simp only [h]

private theorem T1_engLam_congr (c : ℝ) (ev ev' : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp)
    (h : ev b.dat = ev' b.dat) : engLam c ev b = engLam c ev' b := by
  simp only [engLam, eSel, a0, h]

private theorem T1_tEv (Q : Digraph) (r : List ℕ) (hn : Q.n ≤ Q.arcs.length) :
    tEvG (tBCsp Q r).dat = tEvE (tBCsp Q r).dat := by
  funext k vals
  simp [tEvG, BCsp.dat, tBCsp, TGen.digRest, toDig, hn]

private theorem T1_ptLam_eq (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (Q : Digraph)
    (r : List ℕ) (e : ℕ) : ptLam c ev (tBCspW Q r) e = ptLam c ev (tBCsp Q r) e := rfl

private theorem T1_size_tBCspW (Q : Digraph) (r : List ℕ) (T : ℕ) (hn : Q.n ≤ T)
    (harcs : Q.arcs.length ≤ T) (hx : ∀ x ∈ Q.nats ++ r, size x ≤ T) (hrl : r.length ≤ T ^ 3)
    (hT : tNv Q r ≤ T) (h1 : 2 ≤ T) : size (tBCspW Q r) + 1 ≤ 40 * T ^ 4 := by
  have hdat : size (Q.nats ++ r) ≤ (3 + 3 * T + T ^ 3) * (T + 1) + 1 := by
    refine (T1_size_list_le _ T hx).trans ?_
    have : (Q.nats ++ r).length = 3 + 3 * Q.arcs.length + r.length := by
      simp [Digraph.nats, List.length_flatten, List.map_map, Function.comp_def]; omega
    rw [this]
    gcongr
  have hdom : size (List.replicate (tNv Q r) 2) ≤ T * (T + 2) + 1 := by
    refine (T1_size_natlist_le _ T (fun x hx => by rw [List.eq_of_mem_replicate hx]; omega)).trans ?_
    simp only [List.length_replicate]; gcongr
  have hsc1 : ∀ h, size (tScope Q r h) ≤ T * (T + 2) + 1 := by
    intro h
    refine (T1_size_natlist_le _ T (fun x hx => (tScope_lt Q r h x hx).le.trans hT)).trans ?_
    have hl : (tScope Q r h).length ≤ T := by
      have hsub : (tScope Q r h).toFinset ⊆ Finset.range (tNv Q r) := by
        intro x hx; simp only [List.mem_toFinset] at hx
        simpa using tScope_lt Q r h x hx
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (tScope_nodup Q r h)] at this
      simp at this; omega
    gcongr
  have hsc : size ((List.range (tZ Q.n)).map (tScope Q r)) ≤ T * (T * (T + 2) + 2) + 1 := by
    refine (T1_size_list_le _ (T * (T + 2) + 1) (fun l hl => ?_)).trans ?_
    · obtain ⟨h, _, rfl⟩ := List.mem_map.1 hl; exact hsc1 h
    · simp only [List.length_map, List.length_range]
      have := (T1_tZ_le Q.n).trans hn
      gcongr
  have hdeg : size ([] : List Unit) ≤ 1 := by simp [size_list]
  have hs : size (tBCspW Q r) = size (Q.nats ++ r) + (size (List.replicate (tNv Q r) 2) +
      (size ((List.range (tZ Q.n)).map (tScope Q r)) + size ([] : List Unit))) := rfl
  rw [hs]
  have h4 : T ^ 3 * T = T ^ 4 := by ring
  nlinarith [Nat.pow_le_pow_left h1 3, Nat.pow_le_pow_right (by omega : 0 < T) (by omega : 3 ≤ 4)]

set_option maxHeartbeats 800000 in
/-- **T1.** The coefficient of degree `d ≤ n W`: the number of Hamiltonian cycles of weight
`d`; time as the old counting core (with the unary factor of `d`), space without `W`. -/
theorem countCoefW_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∀ d ≤ t.1 * t.2.1,
      ∃ T S : ℕ, (countCoefW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), d) T S
          ((toDig t).hamCount d) ∧
        T ≤ c * (tCountLam c' (padG (toDig t)) * (size t + t.1 * t.2.1 + 2)) ^ e ∧
        S ≤ c * (size t + t.1 + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', e', hE⟩ := engPtM_runs c1 hc1 cp
  obtain ⟨a₁, ha₁⟩ := tNv_le
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℕ, K1 = 16 * ⌈a₁⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 40 * (125 * K1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = 13 * (e' + 1) := ⟨_, rfl⟩
  refine ⟨x0, hx0, c', hc', (2 * (M0 + 1) ^ (e' + 1) + 50) * 2 ^ E, E,
    fun t hwf hn2 d hd => ?_⟩
  obtain ⟨hPwf, hPn, hPpad, hle, hlt, hPW, hPlen⟩ := padG_spec (toDig t) hwf hn2
  obtain ⟨G, hG⟩ : ∃ G, G = toDig t := ⟨_, rfl⟩
  rw [← hG] at hPwf hPn hPpad hle hlt hPW hPlen hwf ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = padG G := ⟨_, rfl⟩
  rw [← hP] at hPwf hPn hPpad hPW hPlen ⊢
  have hGn : G.n = t.1 := by rw [hG]; rfl
  have hGW : G.W = t.2.1 := by rw [hG]; rfl
  obtain ⟨pad, hpad⟩ : ∃ pad : List Unit, pad = List.replicate (wPadLen t) () := ⟨_, rfl⟩
  rw [← hpad]
  have hpadlen : pad.length = 2 * t.1 + 2 := by rw [hpad, List.length_replicate]; rfl
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = size t + t.1 + 2 := ⟨_, rfl⟩
  rw [← hB0]
  obtain ⟨Yt, hYt⟩ : ∃ Yt, Yt = size t + t.1 * t.2.1 + 2 := ⟨_, rfl⟩
  rw [← hYt]
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = 2 * B0 := ⟨_, rfl⟩
  -- basic bounds
  have hst : size t = size t.1 + (size t.2.1 + size t.2.2) := rfl
  have hs1 : 1 ≤ size t.1 := by simp
  have hs2 : 1 ≤ size t.2.1 := by simp
  have hs3 : 1 ≤ size t.2.2 := by simp [size_list]
  have hGa : G.arcs.length ≤ size t := by
    have h1 := T1_length_le_size t.2.2
    have h3 : G.arcs = t.2.2 := by rw [hG]; rfl
    rw [h3]; omega
  have hdG : d ≤ G.n * G.W := by rw [hGn, hGW]; exact hd
  have hdP : d ≤ P.n * P.W := by
    rw [hPn, hPW]; exact hdG.trans (Nat.mul_le_mul_right _ hle)
  have hsW : size P.W ≤ size t := by rw [hPW, hGW]; omega
  have hsd : size d ≤ size t := by
    have := (T1_size_mono hd).trans (T1_size_mul t.1 t.2.1)
    omega
  have hNY : P.n + 1 ≤ Y0 := by rw [hY0, hB0, hPn]; omega
  have hPa : P.arcs.length ≤ Y0 := by rw [hPlen, hY0, hB0]; omega
  have hY14 : 14 ≤ Y0 := by rw [hY0, hB0]; omega
  have hpY : pad.length ≤ Y0 := by rw [hpadlen, hY0, hB0]; omega
  have hsY : size t ≤ Y0 := by rw [hY0, hB0]; omega
  -- the context and the loop
  obtain ⟨ctx, hctx⟩ : ∃ ctx : TC, ctx = (ofDig P, pad) := ⟨_, rfl⟩
  have hctxP : toDig ctx.1 = P := by rw [hctx]; rfl
  have hctx2 : ctx.2 = pad := by rw [hctx]
  have hnOK0 : nOK (t, pad) = true := by
    simp only [nOK, decide_eq_true_eq, hpadlen, ← hG]; omega
  have hnOK : nOK ctx = true := by
    simp only [nOK, decide_eq_true_eq, hctxP, hctx2, hpadlen]; omega
  have hbnd : cBoundsS ctx = cBounds P := by simp only [cBoundsS, hnOK, if_true, hctxP]
  obtain ⟨k, hk⟩ : ∃ k, k = (highV P).length := ⟨_, rfl⟩
  obtain ⟨VS, hVS⟩ : ∃ VS, VS = SC.boundedLists (cBounds P) := ⟨_, rfl⟩
  obtain ⟨xs, hxs⟩ : ∃ xs : List (CSt × ℕ), xs = VS.map fun v => ((ctx, v), d) := ⟨_, rfl⟩
  have hstart : cStart (t, pad) = some (ctx, (cBounds P).map fun _ => 0) := by
    simp only [cStart, hnOK0, if_true, ← hG, ← hP]
    rw [← hbnd, hctx]
  have horb : Stepped.Orbit (fun s : CSt × ℕ => (cNext s.1).map fun s' => (s', s.2))
      ((fun z : TC × ℕ => (cStart z.1).map fun s => (s, z.2)) ((t, pad), d)) xs := by
    simp only [hstart, Option.map_some]
    rw [hxs, hVS]
    exact ((T1_ch_BL (cBounds P)).map (nxt' := fun s : CSt × ℕ => (cNext s.1).map fun s' => (s', s.2))
      (fun v => ((ctx, v), d))
      (fun v => by simp only [cNext, hbnd, Option.map_map]; rfl)).orbit
  -- the states
  have hQn : ∀ A, (restrictG P A).n = P.n := fun A => rfl
  have hQW : ∀ A, (restrictG P A).W = P.W := fun A => rfl
  have hst : ∀ v ∈ VS, (cOK (ctx, v) = true ↔ T1_cnd P (branchSet P (v.take k)) (v.drop k)) ∧
      cGraph (ctx, v) = restrictG P (branchSet P (v.take k)) ∧ cGuess (ctx, v) = v.drop k ∧
      cInstW (ctx, v) = if cOK (ctx, v) then tBCspW (restrictG P (branchSet P (v.take k)))
        (v.drop k) else ([], [], [], []) := by
    intro v _
    have hg : cGraph (ctx, v) = restrictG P (branchSet P (v.take k)) := by
      simp only [cGraph, hnOK, if_true, hctxP, hk]
    have hq : cGuess (ctx, v) = v.drop k := by simp only [cGuess, hnOK, if_true, hctxP, hk]
    refine ⟨?_, hg, hq, ?_⟩
    · simp only [cOK, hnOK, if_true, decide_eq_true_eq, hg, hq, hctxP, T1_cnd]; rfl
    · simp only [cInstW, hg, hq]
  -- outputs and measures of the states
  obtain ⟨vout, hvout⟩ : ∃ vout : CSt × ℕ → ℕ,
      vout = fun s => if cOK s.1 then gfCoef tEvG (cInstW s.1) s.2 else 0 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : CSt × ℕ → ℕ,
      μ = fun s => if cOK s.1 then engLam c' tEvE (tBCsp (cGraph s.1) (cGuess s.1)) else 1 :=
    ⟨_, rfl⟩
  have hvμ : ∀ v ∈ VS,
      vout ((ctx, v), d) = (if T1_cnd P (branchSet P (v.take k)) (v.drop k) then
        tCount (restrictG P (branchSet P (v.take k))) (v.drop k) d else 0) ∧
      μ ((ctx, v), d) = (if T1_cnd P (branchSet P (v.take k)) (v.drop k) then
        engLam c' tEvE (tBCsp (restrictG P (branchSet P (v.take k))) (v.drop k)) else 1) := by
    intro v hv
    obtain ⟨hiff, hg, hq, hci⟩ := hst v hv
    by_cases hc : T1_cnd P (branchSet P (v.take k)) (v.drop k)
    · have hok := hiff.2 hc
      rw [hok, if_pos rfl] at hci
      have hn' : (restrictG P (branchSet P (v.take k))).n ≤
          (restrictG P (branchSet P (v.take k))).arcs.length := by rw [hQn]; exact hc.1
      have hgc : gfCoef tEvG (cInstW (ctx, v)) d =
          tCount (restrictG P (branchSet P (v.take k))) (v.drop k) d := by
        rw [hci, gfCoef_tBCspW, T1_gfCoef_congr _ _ _ (T1_tEv _ _ hn'), gfCoef_tBCsp]
      simp only [hvout, hμ, hok, if_true, if_pos hc, hgc, hg, hq, and_self]
    · have hok : cOK (ctx, v) = false := by
        cases h : cOK (ctx, v)
        · rfl
        · exact absurd (hiff.1 h) hc
      simp only [hvout, hμ, hok, if_neg hc]
      simp
  -- the sum over the states
  have hsum_xs : ∀ (f : CSt × ℕ → ℕ) (Φ : Finset ℕ → List ℕ → ℕ),
      (∀ v ∈ VS, f ((ctx, v), d) = Φ (branchSet P (v.take k)) (v.drop k)) →
      (xs.map f).sum = ((tBranches P).map fun A =>
        ((allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).map (Φ A)).sum).sum := by
    intro f Φ hf
    rw [hxs, List.map_map, ← T1_sum_states P Φ, ← hVS, ← hk]
    exact congrArg List.sum (List.map_congr_left fun v hv => hf v hv)
  have hμsum : (xs.map μ).sum = tCountLam c' P := by
    rw [hsum_xs μ (fun A r => if T1_cnd P A r then engLam c' tEvE (tBCsp (restrictG P A) r) else 1)
      fun v hv => (hvμ v hv).2]
    unfold tCountLam
    simp only [T1_cnd]
  have hinner : ∀ A ∈ tBranches P,
      ((allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).map fun r =>
        if T1_cnd P A r then tCount (restrictG P A) r d else 0).sum = (restrictG P A).hamCount d := by
    intro A hA
    have hQwf := (restrictG_wellFormed P hPwf A).1
    have h1 := T1_sum_ite_and (allLists (tDelta P.n * tZ P.n * tZ P.n) P.n)
      (P.n ≤ (restrictG P A).arcs.length) (fun r => GuessOK P.n (tDelta P.n) (tZ P.n) r)
      (fun r => tCount (restrictG P A) r d)
    simp only [T1_cnd]
    rw [h1]
    have hTG : (allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).filter
        (fun r => decide (GuessOK P.n (tDelta P.n) (tZ P.n) r)) = tGuesses (restrictG P A) := rfl
    rw [hTG]
    split_ifs with hp
    · exact sum_tCount (restrictG P A) hQwf hPpad d
    · exact (T1_hamCount_zero _ (by rw [hQn]; omega) d).symm
  have hentry : (xs.map vout).sum = P.hamCount d := by
    rw [hsum_xs vout
      (fun A r => if T1_cnd P A r then tCount (restrictG P A) r d else 0)
      (fun v hv => (hvμ v hv).1)]
    rw [List.map_congr_left (fun A hA => hinner A hA)]
    exact branch_hamCount P hPwf d
  have hn2' : 2 ≤ G.n := by rw [hGn]; exact hn2
  have hout : xs.foldl (fun acc s => acc + vout s) 0 = G.hamCount d := by
    rw [T1_foldl_add, zero_add, hentry, hP, hamCount_padG G hwf hn2' d]
  -- sizes of the states
  have hVSle : ∀ v ∈ VS, ∀ x ∈ v, x ≤ Y0 := by
    intro v hv
    rw [hVS] at hv
    refine T1_mem_BL_le _ v hv Y0 fun b hb => ?_
    simp only [cBounds, List.mem_append, List.mem_map, List.mem_replicate] at hb
    rcases hb with ⟨w, _, rfl⟩ | ⟨_, rfl⟩
    · have : (outIdx P w).length ≤ P.arcs.length := by
        simp only [outIdx]; exact (List.length_filter_le _ _).trans (by simp)
      omega
    · omega
  have hPn1 : 1 ≤ P.n := by omega
  have hdz : tDelta P.n * tZ P.n * tZ P.n ≤ P.n ^ 3 := by
    have h1 := T1_tDelta_le P.n hPn1
    have h2 := T1_tZ_le P.n
    calc tDelta P.n * tZ P.n * tZ P.n ≤ P.n * P.n * P.n := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
      _ = P.n ^ 3 := by ring
  have hNY' : P.n ≤ Y0 := by omega
  have hVSlen : ∀ v ∈ VS, v.length ≤ Y0 + Y0 ^ 3 := by
    intro v hv
    rw [hVS] at hv
    rw [(T1_mem_BL _ v hv).1]
    simp only [cBounds, List.length_append, List.length_map, List.length_replicate]
    have : (highV P).length ≤ P.n := by
      simp only [highV]; exact (List.length_filter_le _ _).trans (by simp)
    have := Nat.pow_le_pow_left hNY' 3
    omega
  have hpadsize : size pad ≤ 2 * Y0 + 1 := by
    have := T1_size_list_le pad 1 (fun x _ => by simp)
    omega
  have hctxsize : size ctx ≤ 5 * Y0 ^ 2 + 1 := by
    have harcs : size P.arcs ≤ P.arcs.length * (3 * Y0 + 1) + 1 := by
      refine T1_size_list_le _ _ fun x hx => ?_
      obtain ⟨h1, h2, -, h4⟩ := hPwf.1 x hx
      have h1' := T1_size_nat_le x.1
      have h2' := T1_size_nat_le x.2.1
      have h3' := T1_size_mono h4
      have : size x = size x.1 + (size x.2.1 + size x.2.2) := rfl
      omega
    have h1 := T1_size_nat_le P.n
    have hs : size ctx = size P.n + (size P.W + size P.arcs) + size pad := by rw [hctx]; rfl
    rw [hs]
    have := Nat.mul_le_mul_right (3 * Y0 + 1) hPa
    have e1 : Y0 * (3 * Y0 + 1) = 3 * Y0 ^ 2 + Y0 := by ring
    have e2 : 14 * Y0 ≤ Y0 ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right Y0 hY14
    linarith
  obtain ⟨Sx, hSx⟩ : ∃ Sx, Sx = 20 * Y0 ^ 4 := ⟨_, rfl⟩
  have hxsize : ∀ s ∈ xs, size s ≤ Sx := by
    intro s hs
    rw [hxs] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    have h1 := T1_size_natlist_le v Y0 (hVSle v hv)
    have h2 := Nat.mul_le_mul_right (Y0 + 2) (hVSlen v hv)
    have hs : size ((ctx, v), d) = size ctx + size v + size d := rfl
    rw [hs, hSx]
    have h3 : (Y0 + Y0 ^ 3) * (Y0 + 2) = Y0 ^ 4 + 2 * Y0 ^ 3 + Y0 ^ 2 + 2 * Y0 := by ring
    have h4 : Y0 ^ 2 ≤ Y0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : Y0 ^ 3 ≤ Y0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : Y0 ≤ Y0 ^ 4 := Nat.le_self_pow (by omega) _
    have h7 : 1 ≤ Y0 ^ 4 := Nat.one_le_pow _ _ (by omega)
    linarith
  -- sizes of the partial sums
  obtain ⟨Sc, hSc⟩ : ∃ Sc, Sc = Y0 ^ 2 + 1 := ⟨_, rfl⟩
  have hpart : ∀ l, l <+: xs → size (l.foldl (fun acc s => acc + vout s) 0) ≤ Sc := by
    intro l hl
    rw [T1_foldl_add, zero_add]
    have h1 := T1_sum_prefix_le vout hl
    rw [hentry] at h1
    have h2 := h1.trans (T1_hamCount_le P d)
    rw [size_nat, hSc]
    have : (l.map vout).sum < 2 ^ (P.n * P.n) := by
      calc (l.map vout).sum ≤ P.n ^ P.n := h2
        _ < (2 ^ P.n) ^ P.n := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
        _ = 2 ^ (P.n * P.n) := by rw [← pow_mul]
    have := Nat.size_le.2 this
    have := Nat.mul_le_mul hNY' hNY'
    rw [pow_two]; omega
  -- sizes of the engine instances
  obtain ⟨Tm, hTm⟩ : ∃ Tm, Tm = K1 * (Y0 + 4) ^ 3 := ⟨_, rfl⟩
  have hK1p : 1 ≤ K1 := by omega
  have hYTm : Y0 ≤ Tm := by
    rw [hTm]
    calc Y0 ≤ (Y0 + 4) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      _ ≤ K1 * (Y0 + 4) ^ 3 := Nat.le_mul_of_pos_left _ hK1p
  obtain ⟨Ycap, hYcap⟩ : ∃ Ycap, Ycap = 40 * Tm ^ 4 := ⟨_, rfl⟩
  have hinst : ∀ v ∈ VS, T1_cnd P (branchSet P (v.take k)) (v.drop k) →
      size (tBCspW (restrictG P (branchSet P (v.take k))) (v.drop k)) + 1 ≤ Ycap := by
    intro v hv hc
    obtain ⟨hA, hr⟩ := T1_mem_states P v (hVS ▸ hv)
    rw [← hk] at hA hr
    set A := branchSet P (v.take k)
    set r := v.drop k
    obtain ⟨hQwf, hQlen⟩ := restrictG_wellFormed P hPwf A
    have hQa : (restrictG P A).arcs.length ≤ P.arcs.length := by
      rw [hQlen]
      exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hrent : ∀ x ∈ r, x ≤ P.n := by
      rw [← T1_BL_replicate] at hr
      exact T1_mem_BL_le _ r hr _ fun b hb => (List.eq_of_mem_replicate hb).le
    have hrlen : r.length = tDelta P.n * tZ P.n * tZ P.n := by
      rw [← T1_BL_replicate] at hr
      simpa using (T1_mem_BL _ r hr).1
    have hrG : r ∈ tGuesses (restrictG P A) := by
      simp only [tGuesses, List.mem_filter, decide_eq_true_eq]
      exact ⟨hr, hc.2⟩
    have hdeg := branch_deg P hPwf A hA
    have hnv := T1_tNv_nat a₁ P.n _ (ha₁ (restrictG P A) hQwf hPpad hdeg r hrG)
    rw [← hK1] at hnv
    have hnv' : tNv (restrictG P A) r ≤ Tm := by
      rw [hTm]
      exact hnv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hx : ∀ x ∈ (restrictG P A).nats ++ r, size x ≤ Tm := by
      intro x hx
      simp only [Digraph.nats, List.mem_append, List.mem_cons, List.mem_flatten,
        List.mem_map] at hx
      rcases hx with ((rfl | rfl | rfl | hx) | ⟨l, ⟨a, ha, rfl⟩, hx⟩) | hx
      · rw [hQn]; have := T1_size_nat_le P.n; omega
      · rw [hQW]; omega
      · have := T1_size_nat_le (restrictG P A).arcs.length; omega
      · simp at hx
      · obtain ⟨h1, h2, -, h4⟩ := hQwf.1 a ha
        rw [hQn] at h1 h2
        rw [hQW] at h4
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have h1' := T1_size_nat_le a.1
        have h2' := T1_size_nat_le a.2.1
        have h3' := T1_size_mono h4
        rcases hx with rfl | rfl | rfl <;> omega
      · have := T1_size_nat_le x; have := hrent x hx; omega
    rw [hYcap]
    refine T1_size_tBCspW (restrictG P A) r Tm (by rw [hQn]; omega) (by omega) hx ?_ hnv' (by omega)
    rw [hrlen]
    exact hdz.trans (Nat.pow_le_pow_left (by omega) _)
  -- the runs of the body
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = tCountLam c' P := ⟨_, rfl⟩
  have hμle : ∀ s ∈ xs, μ s ≤ Λ := fun s hs => by
    rw [hΛ, ← hμsum]; exact List.le_sum_of_mem (List.mem_map_of_mem hs)
  have hμpos : ∀ s, 1 ≤ μ s := by
    intro s; simp only [hμ]; split_ifs
    · exact T1_engLam_pos _ _ _
    · exact le_rfl
  have hYc1 : 1 ≤ Ycap := by rw [hYcap]; have := Nat.one_le_pow 4 Tm (by omega); omega
  obtain ⟨Wc, hWc⟩ : ∃ Wc, Wc = Ycap + Yt := ⟨_, rfl⟩
  have hWc1 : 1 ≤ Wc := by omega
  have hdYt : d + 1 ≤ Yt := by rw [hYt]; omega
  have hpw : ∀ X : ℕ, 1 ≤ X → X ^ e' + 1 ≤ 2 * X ^ (e' + 1) := by
    intro X hX
    have := Nat.pow_le_pow_right hX (by omega : e' ≤ e' + 1)
    have := Nat.one_le_pow (e' + 1) X hX
    omega
  obtain ⟨Sm, hSm⟩ : ∃ Sm, Sm = (Ycap + Y0) ^ e' + Sx + 3 := ⟨_, rfl⟩
  have hrun : ∀ s ∈ xs, ∃ T' : ℕ,
      (Stepped.branch (fun s : CSt × ℕ => if cOK s.1 then Sum.inl s else Sum.inr s)
        (Stepped.mapIn (fun s : CSt × ℕ => (cInstW s.1, s.2)) (engPtM c1 cp x0 tEvG))
        (Stepped.ofFun fun _ : CSt × ℕ => (0 : ℕ))).Runs s T' Sm (vout s) ∧
      T' + 1 ≤ 2 * (μ s * Wc) ^ (e' + 1) := by
    intro s hs
    have hsx := hxsize s hs
    rw [hxs] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hiff, hg, hq, hci⟩ := hst v hv
    cases hok : cOK (ctx, v) with
    | false =>
      have hvo : vout ((ctx, v), d) = 0 := by simp [hvout, hok]
      have hmo : μ ((ctx, v), d) = 1 := by simp [hμ, hok]
      refine ⟨1, ?_, ?_⟩
      · rw [hvo]
        refine (Stepped.branch_runs_inr (by simp [hok])
          (Stepped.ofFun_runs (fun _ : CSt × ℕ => (0 : ℕ)) ((ctx, v), d))).mono le_rfl ?_
        have : size (0 : ℕ) = 1 := rfl
        rw [hSm]; omega
      · rw [hmo, one_mul]
        have := Nat.one_le_pow (e' + 1) Wc hWc1
        omega
    | true =>
      have hc := hiff.1 hok
      rw [hok, if_pos rfl] at hci
      have hn' : (restrictG P (branchSet P (v.take k))).n ≤
          (restrictG P (branchSet P (v.take k))).arcs.length := by rw [hQn]; exact hc.1
      have hwfb : (cInstW (ctx, v)).WF := by
        rw [hci]; exact tBCsp_wf _ _
      obtain ⟨T0, Sz, hT0, hSz, hR⟩ := hE tEvG (cInstW (ctx, v)) hwfb d
      have hvo : vout ((ctx, v), d) = gfCoef tEvG (cInstW (ctx, v)) d := by simp [hvout, hok]
      have hmo : μ ((ctx, v), d) =
          engLam c' tEvE (tBCsp (restrictG P (branchSet P (v.take k))) (v.drop k)) := by
        rw [(hvμ v hv).2, if_pos hc]
      have hlam : ptLam c' tEvG (cInstW (ctx, v)) d ≤ μ ((ctx, v), d) := by
        rw [hci, T1_ptLam_eq, hmo]
        refine (ptLam_le c' tEvG _ (tBCsp_wf _ _) d ?_).trans ?_
        · show d ≤ (List.replicate (_ * _) ()).length
          rw [List.length_replicate, hQn, hQW]; exact hdP
        · rw [T1_engLam_congr _ _ _ _ (T1_tEv _ _ hn')]
          exact max_le (T1_engLam_pos _ _ _) le_rfl
      have hsz : size (cInstW (ctx, v)) + 1 ≤ Ycap := by rw [hci]; exact hinst v hv hc
      refine ⟨T0, ?_, ?_⟩
      · rw [hvo]
        refine (Stepped.branch_runs_inl
          (M₂ := Stepped.ofFun fun _ : CSt × ℕ => (0 : ℕ))
          (sel := fun s : CSt × ℕ => if cOK s.1 then Sum.inl s else Sum.inr s)
          (a := ((ctx, v), d)) (x := ((ctx, v), d)) (by simp only [hok, if_true])
          (Stepped.mapIn_runs (f := fun s : CSt × ℕ => (cInstW s.1, s.2)) (a := ((ctx, v), d))
            hR)).mono le_rfl ?_
        have : (size (cInstW (ctx, v)) + size d + 1) ^ e' ≤ (Ycap + Y0) ^ e' :=
          Nat.pow_le_pow_left (by omega) _
        rw [hSm]; omega
      · have hb1 : ptLam c' tEvG (cInstW (ctx, v)) d * (size (cInstW (ctx, v)) + d + 2) ≤
            μ ((ctx, v), d) * Wc := Nat.mul_le_mul hlam (by omega)
        have h1 := Nat.pow_le_pow_left hb1 e'
        have h2 := hpw (μ ((ctx, v), d) * Wc) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
          (by have := hμpos ((ctx, v), d); omega) (by omega)))
        omega
  choose! tf htf using hrun
  -- the loop
  have hcore : (countCoefW c1 cp x0).Runs ((t, pad), d) ((xs.map fun s => tf s + 1).sum)
      (Sx + (Sc + Sm) + 1) (xs.foldl (fun acc s => acc + vout s) 0) :=
    Stepped.foldWhile_runs (start := fun z : TC × ℕ => (cStart z.1).map fun s => (s, z.2))
      (g := fun acc _ v => acc + v) (c₀ := fun _ => 0) (a := ((t, pad), d)) horb tf vout Sx Sc Sm (fun s hs => (htf s hs).1) hxsize hpart
  rw [hout] at hcore
  -- final bounds
  have hlenΛ : xs.length ≤ Λ := by
    rw [hΛ, ← hμsum]
    have := List.length_le_sum_of_one_le (xs.map μ) (fun i hi => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hi; exact hμpos s)
    simpa using this
  have hmemN : P.n ∈ cBounds P := by
    refine List.mem_append_right _ (List.mem_replicate.2 ⟨?_, rfl⟩)
    have h1 : 1 ≤ tDelta P.n := le_max_left _ _
    have h2 := T1_tZ_pos P.n hPn1
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
    omega
  have hΛn : P.n + 1 ≤ Λ := by
    have := T1_BL_length_ge _ _ hmemN
    rw [← hVS] at this
    have hl : xs.length = VS.length := by rw [hxs, List.length_map]
    omega
  have hΛ1 : 1 ≤ Λ := by omega
  have ht1 : t.1 + 1 ≤ Λ := by rw [← hGn]; omega
  have hYt2 : size t + 2 ≤ Yt := by rw [hYt]; omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * (Λ * Yt) := ⟨_, rfl⟩
  have hZY : Y0 ≤ Z := by
    rw [hZ, hY0, hB0]
    have h1 := Nat.mul_le_mul ht1 hYt2
    have h2 : (t.1 + 1) * (size t + 2) = t.1 * size t + 2 * t.1 + size t + 2 := by ring
    omega
  have hΛZ : Λ ≤ Z := by
    rw [hZ]; have := Nat.le_mul_of_pos_right Λ (by omega : 0 < Yt); omega
  have hYtZ : Λ * Yt ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hTm5 : Tm ≤ 125 * K1 * Y0 ^ 3 := by
    rw [hTm]
    have : (Y0 + 4) ^ 3 ≤ (5 * Y0) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc K1 * (Y0 + 4) ^ 3 ≤ K1 * (5 * Y0) ^ 3 := Nat.mul_le_mul_left _ this
      _ = 125 * K1 * Y0 ^ 3 := by ring
  have hYc : Ycap ≤ M0 * Y0 ^ 12 := by
    rw [hYcap, hM0]
    calc 40 * Tm ^ 4 ≤ 40 * (125 * K1 * Y0 ^ 3) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTm5 4)
      _ = 40 * (125 * K1) ^ 4 * Y0 ^ 12 := by ring
  have hZ12 : Y0 ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left hZY 12
  have hZ13 : Z ≤ Z ^ 13 := Nat.le_self_pow (by omega) Z
  have hLW : Λ * Wc ≤ (M0 + 1) * Z ^ 13 := by
    have h1 : Λ * Ycap ≤ Z * (M0 * Z ^ 12) :=
      Nat.mul_le_mul hΛZ (hYc.trans (Nat.mul_le_mul_left _ hZ12))
    have h2 : Z * (M0 * Z ^ 12) = M0 * Z ^ 13 := by ring
    have h3 : (M0 + 1) * Z ^ 13 = M0 * Z ^ 13 + Z ^ 13 := by ring
    rw [hWc, mul_add]
    linarith
  have hLWE : (Λ * Wc) ^ (e' + 1) ≤ (M0 + 1) ^ (e' + 1) * Z ^ E := by
    calc (Λ * Wc) ^ (e' + 1) ≤ ((M0 + 1) * Z ^ 13) ^ (e' + 1) := Nat.pow_le_pow_left hLW _
      _ = (M0 + 1) ^ (e' + 1) * Z ^ E := by rw [hEd, mul_pow, ← pow_mul]
  have hZE : Z ^ E = 2 ^ E * (Λ * Yt) ^ E := by rw [hZ, mul_pow]
  have hTc : (xs.map fun s => tf s + 1).sum ≤ 2 * (Λ * Wc) ^ (e' + 1) := by
    calc (xs.map fun s => tf s + 1).sum ≤ (xs.map fun s => 2 * (μ s * Wc) ^ (e' + 1)).sum :=
          List.sum_le_sum fun s hs => (htf s hs).2
      _ = 2 * ((xs.map fun s => μ s * Wc).map (· ^ (e' + 1))).sum := by
          rw [List.sum_map_mul_left, List.map_map]; rfl
      _ ≤ 2 * (xs.map fun s => μ s * Wc).sum ^ (e' + 1) :=
          Nat.mul_le_mul_left _ (T1_sum_pow_le _ _ (by omega))
      _ = 2 * (Λ * Wc) ^ (e' + 1) := by rw [List.sum_map_mul_right, hμsum, hΛ]
  refine ⟨_, _, hcore, ?_, ?_⟩
  · rw [← hΛ]
    calc (xs.map fun s => tf s + 1).sum ≤ 2 * ((M0 + 1) ^ (e' + 1) * (2 ^ E * (Λ * Yt) ^ E)) := by
          rw [← hZE]; omega
      _ ≤ (2 * (M0 + 1) ^ (e' + 1) + 50) * 2 ^ E * (Λ * Yt) ^ E := by
          have : 2 * ((M0 + 1) ^ (e' + 1) * (2 ^ E * (Λ * Yt) ^ E)) =
              2 * (M0 + 1) ^ (e' + 1) * 2 ^ E * (Λ * Yt) ^ E := by ring
          rw [this]
          gcongr
          omega
  · have hY1 : 1 ≤ Y0 := by omega
    have hEe : 12 * e' ≤ E := by omega
    have hYE4 : Y0 ^ 4 ≤ Y0 ^ E := Nat.pow_le_pow_right hY1 (by omega)
    have hYE2 : Y0 ^ 2 ≤ Y0 ^ E := Nat.pow_le_pow_right hY1 (by omega)
    have hYE1 : 1 ≤ Y0 ^ E := Nat.one_le_pow _ _ hY1
    have hYcY : Ycap + Y0 ≤ (M0 + 1) * Y0 ^ 12 := by
      have : Y0 ≤ Y0 ^ 12 := Nat.le_self_pow (by omega) Y0
      have : (M0 + 1) * Y0 ^ 12 = M0 * Y0 ^ 12 + Y0 ^ 12 := by ring
      linarith
    have hYcE : (Ycap + Y0) ^ e' ≤ (M0 + 1) ^ (e' + 1) * Y0 ^ E := by
      calc (Ycap + Y0) ^ e' ≤ ((M0 + 1) * Y0 ^ 12) ^ e' := Nat.pow_le_pow_left hYcY _
        _ = (M0 + 1) ^ e' * Y0 ^ (12 * e') := by rw [mul_pow, ← pow_mul]
        _ ≤ (M0 + 1) ^ (e' + 1) * Y0 ^ E :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right hY1 hEe)
    have hYB : Y0 ^ E = 2 ^ E * B0 ^ E := by rw [hY0, mul_pow]
    have hS : Sx + (Sc + Sm) + 1 ≤ ((M0 + 1) ^ (e' + 1) + 50) * Y0 ^ E := by
      rw [hSm, hSx, hSc]
      have : ((M0 + 1) ^ (e' + 1) + 50) * Y0 ^ E = (M0 + 1) ^ (e' + 1) * Y0 ^ E + 50 * Y0 ^ E := by
        ring
      linarith
    calc Sx + (Sc + Sm) + 1 ≤ ((M0 + 1) ^ (e' + 1) + 50) * (2 ^ E * B0 ^ E) := by rw [← hYB]; exact hS
      _ ≤ (2 * (M0 + 1) ^ (e' + 1) + 50) * 2 ^ E * B0 ^ E := by
          rw [← mul_assoc]
          gcongr
          omega

end RingCSP.WFree
