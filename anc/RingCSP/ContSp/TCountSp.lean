module

public import RingCSP.ContSp.EngSegRuns
public import RingCSP.ContSp.AppSDefs
public import RingCSP.Cont.TMCountRuns

@[expose] public section

namespace RingCSP.ContSp

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif Groundwork

namespace TMCR

private inductive TS1_Ch {τ : Type} (nxt : τ → Option τ) : Option τ → List τ → Option τ → Prop
  | nil (o : Option τ) : TS1_Ch nxt o [] o
  | cons {x : τ} {xs : List τ} {o : Option τ} : TS1_Ch nxt (nxt x) xs o → TS1_Ch nxt (some x) (x :: xs) o

private theorem TS1_Ch.append {τ : Type} {nxt : τ → Option τ} {o o1 o2 : Option τ} {L L' : List τ}
    (h : TS1_Ch nxt o L o1) (h' : TS1_Ch nxt o1 L' o2) : TS1_Ch nxt o (L ++ L') o2 := by
  induction h with
  | nil => simpa
  | cons _ ih => exact .cons (ih h')

private theorem TS1_Ch.orbit {τ : Type} {nxt : τ → Option τ} {o : Option τ} {L : List τ}
    (h : TS1_Ch nxt o L none) : Stepped.Orbit nxt o L := by
  generalize hn : (none : Option τ) = e at h
  induction h with
  | nil o => subst hn; exact .nil
  | cons _ ih => exact .cons (ih hn)

private theorem TS1_ch_lift (b : ℕ) (bs : List ℕ) (x : ℕ) : ∀ (M : List (List ℕ)) (t : List ℕ),
    TS1_Ch (SC.nextBL bs) (some t) M none →
    TS1_Ch (SC.nextBL (b :: bs)) (some (x :: t)) (M.map (x :: ·))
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

private theorem TS1_ch_BL : ∀ bs : List ℕ,
    TS1_Ch (SC.nextBL bs) (some (bs.map fun _ => 0)) (SC.boundedLists bs) none
  | [] => by
    simp only [SC.boundedLists, List.map_nil]
    exact .cons (by simp only [SC.nextBL]; exact .nil _)
  | b :: bs => by
    have ih := TS1_ch_BL bs
    have key : ∀ k x, x + k = b → TS1_Ch (SC.nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
        ((List.range' x (k + 1)).flatMap fun y => (SC.boundedLists bs).map (y :: ·)) none := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have h := TS1_ch_lift b bs x _ _ ih
        rw [if_neg (by omega)] at h
        simpa [List.range'] using h
      | succ k ihk =>
        intro x hx
        rw [List.range'_succ, List.flatMap_cons]
        have h := TS1_ch_lift b bs x _ _ ih
        rw [if_pos (by omega)] at h
        exact h.append (ihk (x + 1) (by omega))
    simpa [SC.boundedLists, List.range_eq_range'] using key b 0 (by omega)

private theorem TS1_BL_append : ∀ A B : List ℕ, SC.boundedLists (A ++ B) =
    (SC.boundedLists A).flatMap fun c => (SC.boundedLists B).map (c ++ ·)
  | [], B => by simp [SC.boundedLists]
  | a :: A, B => by
    simp only [List.cons_append, SC.boundedLists, TS1_BL_append A B, List.flatMap_assoc,
      List.map_flatMap, List.flatMap_map, List.map_map]
    rfl

private theorem TS1_BL_replicate (B : ℕ) : ∀ k : ℕ, SC.boundedLists (List.replicate k B) = allLists k B
  | 0 => rfl
  | k + 1 => by simp only [List.replicate_succ, SC.boundedLists, allLists, TS1_BL_replicate B k]

private theorem TS1_BL_choice (O : ℕ → List ℕ) : ∀ Vs : List ℕ, (∀ v ∈ Vs, O v ≠ []) →
    (SC.boundedLists (Vs.map fun v => (O v).length - 1)).map
      (fun c => (Vs.zip c).map fun p => (O p.1).getD p.2 0) = choiceLists (Vs.map O)
  | [], _ => by simp [SC.boundedLists, choiceLists]
  | v :: Vs, h => by
    have ih := TS1_BL_choice O Vs (fun w hw => h w (List.mem_cons_of_mem _ hw))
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

private theorem TS1_BL_sum_append (F : List ℕ → ℕ) (A B : List ℕ) :
    ((SC.boundedLists (A ++ B)).map F).sum =
      ((SC.boundedLists A).map fun c => ((SC.boundedLists B).map fun r => F (c ++ r)).sum).sum := by
  rw [TS1_BL_append]
  induction SC.boundedLists A with
  | nil => simp
  | cons c L ih => simp [List.flatMap_cons, ih, List.map_map]; rfl

private theorem TS1_mem_BL : ∀ bs c : List ℕ, c ∈ SC.boundedLists bs →
    c.length = bs.length ∧ ∀ i, c.getD i 0 ≤ bs.getD i 0
  | [], c, h => by simp [SC.boundedLists] at h; subst h; simp
  | b :: bs, c, h => by
    simp only [SC.boundedLists, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨x, hx, t, ht, rfl⟩ := h
    obtain ⟨h1, h2⟩ := TS1_mem_BL bs t ht
    refine ⟨by simp [h1], fun i => ?_⟩
    cases i with
    | zero => simp; omega
    | succ i => simpa using h2 i

private theorem TS1_mem_BL_le (bs c : List ℕ) (h : c ∈ SC.boundedLists bs) (B : ℕ) (hB : ∀ b ∈ bs, b ≤ B) :
    ∀ x ∈ c, x ≤ B := by
  intro x hx
  obtain ⟨h1, h2⟩ := TS1_mem_BL bs c h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h2 i
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h1 ▸ hi)] at this
  exact this.trans (hB _ (List.getElem_mem _))

private theorem TS1_size_nat_le (k : ℕ) : size k ≤ k + 1 := by
  rw [size_nat]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := k)); omega

private theorem TS1_size_list_le {α : Type} [HasSize α] (l : List α) (K : ℕ) (h : ∀ x ∈ l, size x ≤ K) :
    size l ≤ l.length * (K + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    nlinarith

private theorem TS1_size_natlist_le (l : List ℕ) (K : ℕ) (h : ∀ x ∈ l, x ≤ K) :
    size l ≤ l.length * (K + 2) + 1 :=
  TS1_size_list_le l (K + 1) fun x hx => (TS1_size_nat_le x).trans (by have := h x hx; omega)

private theorem TS1_pow_add_le (a b E : ℕ) (hE : 1 ≤ E) : a ^ E + b ^ E ≤ (a + b) ^ E := by
  obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
  rw [pow_succ, pow_succ, pow_succ, mul_add]
  have h1 : a ^ E ≤ (a + b) ^ E := Nat.pow_le_pow_left (by omega) _
  have h2 : b ^ E ≤ (a + b) ^ E := Nat.pow_le_pow_left (by omega) _
  have := Nat.mul_le_mul h1 (le_refl a)
  have := Nat.mul_le_mul h2 (le_refl b)
  nlinarith

private theorem TS1_sum_pow_le (l : List ℕ) (E : ℕ) (hE : 1 ≤ E) : (l.map (· ^ E)).sum ≤ l.sum ^ E := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (TS1_pow_add_le _ _ _ hE)

private theorem TS1_hamCount_le (G : Digraph) (a : ℕ) : G.hamCount a ≤ G.n ^ G.n := by
  classical
  unfold Digraph.hamCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp

private theorem TS1_hamCount_zero (G : Digraph) (h : G.arcs.length < G.n) (a : ℕ) : G.hamCount a = 0 := by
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

private theorem TS1_tZ_le (n : ℕ) : tZ n ≤ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simp
  | some z =>
    have := List.mem_of_find?_eq_some h
    simp at this ⊢; omega

private theorem TS1_tDelta_le (n : ℕ) (hn : 1 ≤ n) : tDelta n ≤ n := by
  unfold tDelta
  refine max_le hn ?_
  refine (Nat.clog_le_of_le_pow ?_).trans (Nat.sub_le n 1)
  exact (Nat.lt_two_pow_self).le

private theorem TS1_Ch.map {τ τ' : Type} {nxt : τ → Option τ} {nxt' : τ' → Option τ'} (g : τ → τ')
    (hg : ∀ x, nxt' (g x) = (nxt x).map g) {o e : Option τ} {L : List τ} (h : TS1_Ch nxt o L e) :
    TS1_Ch nxt' (o.map g) (L.map g) (e.map g) := by
  induction h with
  | nil o => exact .nil _
  | cons _ ih => exact .cons (by rw [hg]; exact ih)

private theorem TS1_tBranches_eq (P : Digraph) :
    tBranches P = (SC.boundedLists ((highV P).map fun v => (outIdx P v).length - 1)).map
      (branchSet P) := by
  have hne : ∀ v ∈ highV P, outIdx P v ≠ [] := by
    intro v hv
    simp only [highV, List.mem_filter, decide_eq_true_eq] at hv
    intro h; rw [h] at hv; simp at hv
  unfold tBranches
  rw [← TS1_BL_choice (outIdx P) (highV P) hne, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, branchSet]
  congr 1
  ext i; simp

private theorem TS1_sum_states (P : Digraph) (Φ : Finset ℕ → List ℕ → ℕ) :
    ((SC.boundedLists (cBounds P)).map fun v =>
        Φ (branchSet P (v.take (highV P).length)) (v.drop (highV P).length)).sum =
      ((tBranches P).map fun A =>
        ((allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).map (Φ A)).sum).sum := by
  unfold cBounds
  rw [TS1_BL_sum_append, TS1_tBranches_eq, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have hl : c.length = (highV P).length := by simpa using (TS1_mem_BL _ c hc).1
  simp only [Function.comp, List.take_left' hl, List.drop_left' hl, TS1_BL_replicate]

private theorem TS1_mem_states (P : Digraph) (v : List ℕ) (hv : v ∈ SC.boundedLists (cBounds P)) :
    branchSet P (v.take (highV P).length) ∈ tBranches P ∧
      v.drop (highV P).length ∈ allLists (tDelta P.n * tZ P.n * tZ P.n) P.n := by
  unfold cBounds at hv
  rw [TS1_BL_append] at hv
  obtain ⟨c, hc, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  have hl : c.length = (highV P).length := by simpa using (TS1_mem_BL _ c hc).1
  rw [List.take_left' hl, List.drop_left' hl, TS1_tBranches_eq]
  exact ⟨List.mem_map_of_mem hc, by rwa [TS1_BL_replicate] at hr⟩

private theorem TS1_sum_ite_and (l : List (List ℕ)) (p : Prop) [Decidable p] (q : List ℕ → Prop)
    [DecidablePred q] (g : List ℕ → ℕ) :
    (l.map fun r => if p ∧ q r then g r else 0).sum =
      if p then ((l.filter fun r => decide (q r)).map g).sum else 0 := by
  by_cases hp : p
  · simp only [hp, true_and, if_true]
    induction l with
    | nil => simp
    | cons a l ih => by_cases hq : q a <;> simp [hq, ih]
  · simp [hp]

private theorem TS1_foldl_vecAdd_getD {β : Type} (f : β → List ℕ) (l : List β) : ∀ (init : List ℕ) (a : ℕ),
    (l.foldl (fun acc s => vecAdd acc (f s)) init).getD a 0 =
      init.getD a 0 + (l.map fun s => (f s).getD a 0).sum := by
  induction l with
  | nil => intro init a; simp
  | cons x l ih =>
    intro init a
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, vecAdd_getD]; ring

private theorem TS1_foldl_vecAdd_length {β : Type} (f : β → List ℕ) (l : List β) (m : ℕ)
    (hl : ∀ s ∈ l, (f s).length ≤ m) : ∀ (init : List ℕ), init.length = m →
    (l.foldl (fun acc s => vecAdd acc (f s)) init).length = m := by
  induction l with
  | nil => intro init h; simpa using h
  | cons x l ih =>
    intro init h
    simp only [List.foldl_cons]
    refine ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) _ ?_
    rw [vecAdd_length, h]
    have := hl x List.mem_cons_self
    omega

private theorem TS1_logb_le (y : ℝ) (hy : 0 < y) : Real.logb 2 y ≤ 2 * y := by
  have h1 := Real.log_le_sub_one_of_pos hy
  have h2 := Real.log_two_gt_d9
  unfold Real.logb
  rcases le_or_gt (Real.log y) 0 with h | h
  · have : Real.log y / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

private theorem TS1_tNv_nat (a₁ : ℝ) (N T : ℕ)
    (h : (T : ℝ) ≤ a₁ * N * Real.logb 2 (Real.logb 2 (N + 4)) ^ 2) :
    T ≤ (16 * ⌈a₁⌉₊ + 1) * (N + 4) ^ 3 := by
  set Y1 := Real.logb 2 ((N : ℝ) + 4)
  have hY1 : 1 ≤ Y1 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ N := by positivity
    norm_num; linarith
  set X := Real.logb 2 Y1
  have hX0 : 0 ≤ X := Real.logb_nonneg (by norm_num) hY1
  have hX1 : X ≤ 2 * Y1 := TS1_logb_le Y1 (by linarith)
  have hY2 : Y1 ≤ 2 * ((N : ℝ) + 4) := TS1_logb_le _ (by positivity)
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

private theorem TS1_size_tBCsp (Q : Digraph) (r : List ℕ) (hQ : Q.WellFormed) (T : ℕ) (hn : Q.n ≤ T)
    (hW : Q.W ≤ T) (harcs : Q.arcs.length ≤ T) (hr : ∀ x ∈ r, x ≤ T) (hrl : r.length ≤ T ^ 3)
    (hT : tNv Q r ≤ T) (h1 : 2 ≤ T) : size (tBCsp Q r) + 1 ≤ 40 * T ^ 4 := by
  have hdat : size (Q.nats ++ r) ≤ (3 + 3 * T + T ^ 3) * (T + 2) + 1 := by
    refine (TS1_size_natlist_le _ T ?_).trans ?_
    · intro x hx
      simp only [Digraph.nats, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map] at hx
      rcases hx with ((rfl | rfl | rfl | hx) | ⟨l, ⟨a, ha, rfl⟩, hx⟩) | hx
      · exact hn
      · exact hW
      · exact harcs
      · simp at hx
      · have := hQ.1 a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega
      · exact hr x hx
    · have : (Q.nats ++ r).length = 3 + 3 * Q.arcs.length + r.length := by
        simp [Digraph.nats, List.length_flatten, List.map_map, Function.comp_def]; omega
      rw [this]
      gcongr
  have hdom : size (List.replicate (tNv Q r) 2) ≤ T * (T + 2) + 1 := by
    refine (TS1_size_natlist_le _ T (fun x hx => by rw [List.eq_of_mem_replicate hx]; omega)).trans ?_
    simp only [List.length_replicate]; gcongr
  have hsc1 : ∀ h, size (tScope Q r h) ≤ T * (T + 2) + 1 := by
    intro h
    refine (TS1_size_natlist_le _ T (fun x hx => (tScope_lt Q r h x hx).le.trans hT)).trans ?_
    have hl : (tScope Q r h).length ≤ T := by
      have hsub : (tScope Q r h).toFinset ⊆ Finset.range (tNv Q r) := by
        intro x hx; simp only [List.mem_toFinset] at hx
        simpa using tScope_lt Q r h x hx
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (tScope_nodup Q r h)] at this
      simp at this; omega
    gcongr
  have hsc : size ((List.range (tZ Q.n)).map (tScope Q r)) ≤ T * (T * (T + 2) + 2) + 1 := by
    refine (TS1_size_list_le _ (T * (T + 2) + 1) (fun l hl => ?_)).trans ?_
    · obtain ⟨h, _, rfl⟩ := List.mem_map.1 hl; exact hsc1 h
    · simp only [List.length_map, List.length_range]
      have := (TS1_tZ_le Q.n).trans hn
      gcongr
  have hdeg : size (List.replicate (Q.n * Q.W) ()) ≤ T * T * 2 + 1 := by
    refine (TS1_size_list_le _ 1 (fun x _ => by simp)).trans ?_
    simp only [List.length_replicate]
    have := Nat.mul_le_mul hn hW
    omega
  have hs : size (tBCsp Q r) = size (Q.nats ++ r) + (size (List.replicate (tNv Q r) 2) +
      (size ((List.range (tZ Q.n)).map (tScope Q r)) + size (List.replicate (Q.n * Q.W) ()))) := rfl
  rw [hs]
  have h4 : T ^ 3 * T = T ^ 4 := by ring
  nlinarith [Nat.pow_le_pow_left h1 3, Nat.pow_le_pow_right (by omega : 0 < T) (by omega : 3 ≤ 4)]

private theorem TS1_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

private theorem TS1_size_append_le {α : Type} [HasSize α] (l l' : List α) : size l ≤ size (l ++ l') := by
  simp only [size_list, List.map_append, List.sum_append]; omega

private theorem TS1_size_take_le {α : Type} [HasSize α] (l : List α) (k : ℕ) : size (l.take k) ≤ size l := by
  conv_rhs => rw [← List.take_append_drop k l]
  exact TS1_size_append_le _ _

private theorem TS1_sum_prefix_le {β : Type} (f : β → ℕ) {l xs : List β} (h : l <+: xs) :
    (l.map f).sum ≤ (xs.map f).sum := by
  obtain ⟨l', rfl⟩ := h
  simp

private theorem TS1_engLam_pos (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) : 1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.ceil_pos.2 (by unfold TsqU; positivity)

private theorem TS1_tBCspP_eq (P : Digraph) (pad : List Unit) (r : List ℕ) (hpad : P.n * P.W ≤ pad.length) :
    tBCspP P pad r = tBCsp P r := by
  simp only [tBCspP, tBCsp]
  congr
  exact List.eq_replicate_iff.2 ⟨by simp; omega, fun _ _ => rfl⟩

private def TS1_cnd (P : Digraph) (A : Finset ℕ) (r : List ℕ) : Prop :=
  P.n ≤ (restrictG P A).arcs.length ∧ GuessOK P.n (tDelta P.n) (tZ P.n) r

private instance (P : Digraph) (A : Finset ℕ) (r : List ℕ) : Decidable (TS1_cnd P A r) := by
  unfold TS1_cnd; infer_instance

private theorem TS1_ev_congr (c : ℝ) (ev ev' : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp)
    (h : ev b.dat = ev' b.dat) : gf ev b = gf ev' b ∧ engLam c ev b = engLam c ev' b := by
  constructor
  · unfold gf; congr 1; funext e; unfold gfCoef bWt; simp only [h]
  · simp only [engLam, eSel, a0, h]

end TMCR

set_option maxHeartbeats 800000 in
open TMCR in
/-- **T-S1.** `countM_runs` for `countSM`, with polynomial space. -/
theorem countSM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (RingCSP.ContSp.countSM c1 cp x0).Runs (t, List.replicate (tPadLen t) ()) T S
          (tspCountL (toDig t)) ∧
        T ≤ c * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ e ∧
        S ≤ c * (size t + tPadLen t + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', e', hE⟩ := engSegM_runs c1 hc1 cp
  obtain ⟨a₁, ha₁⟩ := tNv_le
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℕ, K1 = 16 * ⌈a₁⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 40 * (125 * K1) ^ 4 := ⟨_, rfl⟩
  refine ⟨x0, hx0, c', hc', 2 * M0 ^ (e' + 1) + 200, 12 * (e' + 1), fun t hwf hn2 => ?_⟩
  obtain ⟨hPwf, hPn, hPpad, hle, hlt, hPW, hPlen⟩ := padG_spec (toDig t) hwf hn2
  obtain ⟨G, hG⟩ : ∃ G, G = toDig t := ⟨_, rfl⟩
  rw [← hG] at hPwf hPn hPpad hle hlt hPW hPlen hwf ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = padG G := ⟨_, rfl⟩
  rw [← hP] at hPwf hPn hPpad hPW hPlen ⊢
  have hGn : G.n = t.1 := by rw [hG]; rfl
  have hGW : G.W = t.2.1 := by rw [hG]; rfl
  obtain ⟨L, hLd⟩ : ∃ L, L = tPadLen t := ⟨_, rfl⟩
  rw [← hLd]
  have hL : L = (2 * G.n + 2) * (G.W + 1) := by rw [hLd, hGn, hGW]; rfl
  obtain ⟨pad, hpad⟩ : ∃ pad : List Unit, pad = List.replicate L () := ⟨_, rfl⟩
  rw [← hpad]
  have hpadlen : pad.length = L := by rw [hpad, List.length_replicate]
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = size t + L + 2 := ⟨_, rfl⟩
  rw [← hY0]
  -- basic bounds
  have hNL : P.n + 1 ≤ L := by rw [hL, hPn]; nlinarith
  have hNWL : P.n * P.W + 1 ≤ L := by rw [hL, hPn, hPW]; nlinarith
  have hWL : P.W ≤ L := by rw [hL, hPW]; nlinarith
  have hGa : G.arcs.length ≤ size t := by
    have h1 := TS1_length_le_size t.2.2
    have h2 : size t = size t.1 + (size t.2.1 + size t.2.2) := rfl
    have h3 : G.arcs = t.2.2 := by rw [hG]; rfl
    rw [h3]; omega
  have hPa : P.arcs.length ≤ Y0 := by rw [hPlen, hY0]; omega
  have hNY : P.n ≤ Y0 := by omega
  have hWY : P.W ≤ Y0 := by omega
  have hLY : L ≤ Y0 := by omega
  have hY2 : 2 ≤ Y0 := by omega
  have hY8 : 8 ≤ Y0 := by
    have : 6 ≤ L := by rw [hL]; nlinarith
    omega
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
  obtain ⟨xs, hxs⟩ : ∃ xs : List CSt, xs = VS.map fun v => (ctx, v) := ⟨_, rfl⟩
  have hstart : cStart (t, pad) = some (ctx, (cBounds P).map fun _ => 0) := by
    simp only [cStart, hnOK0, if_true, ← hG, ← hP]
    rw [← hbnd, hctx]
  have horb : Stepped.Orbit cNext (cStart (t, pad)) xs := by
    rw [hstart, hxs, hVS]
    exact ((TS1_ch_BL (cBounds P)).map (nxt' := cNext) (fun v => (ctx, v))
      (fun v => by simp only [cNext, hbnd])).orbit
  -- the states
  have hst : ∀ v ∈ VS, (cOK (ctx, v) = true ↔ TS1_cnd P (branchSet P (v.take k)) (v.drop k)) ∧
      cInst (ctx, v) = if cOK (ctx, v) then tBCspP (restrictG P (branchSet P (v.take k))) pad
        (v.drop k) else ([], [], [], []) := by
    intro v _
    have hg : cGraph (ctx, v) = restrictG P (branchSet P (v.take k)) := by
      simp only [cGraph, hnOK, if_true, hctxP, hk]
    have hq : cGuess (ctx, v) = v.drop k := by simp only [cGuess, hnOK, if_true, hctxP, hk]
    refine ⟨?_, ?_⟩
    · simp only [cOK, hnOK, if_true, decide_eq_true_eq, hg, hq, hctxP, TS1_cnd]; rfl
    · simp only [cInst, hg, hq, hctx2]
  -- outputs and measures of the states
  obtain ⟨vout, hvout⟩ : ∃ vout : CSt → List ℕ,
      vout = fun s => if cOK s then gf tEvG (cInst s) else [] := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : CSt → ℕ,
      μ = fun s => if cOK s then engLam c' tEvG (cInst s) else 1 := ⟨_, rfl⟩
  have hQn : ∀ A, (restrictG P A).n = P.n := fun A => rfl
  have hQW : ∀ A, (restrictG P A).W = P.W := fun A => rfl
  have hvμ : ∀ v ∈ VS,
      vout (ctx, v) = (if TS1_cnd P (branchSet P (v.take k)) (v.drop k) then
        gf tEvE (tBCsp (restrictG P (branchSet P (v.take k))) (v.drop k)) else []) ∧
      μ (ctx, v) = (if TS1_cnd P (branchSet P (v.take k)) (v.drop k) then
        engLam c' tEvE (tBCsp (restrictG P (branchSet P (v.take k))) (v.drop k)) else 1) := by
    intro v hv
    obtain ⟨hiff, hci⟩ := hst v hv
    by_cases hc : TS1_cnd P (branchSet P (v.take k)) (v.drop k)
    · have hok := hiff.2 hc
      rw [hok, if_pos rfl] at hci
      have hgc := gf_cInst c' (restrictG P (branchSet P (v.take k))) pad (v.drop k)
        (by rw [hQn, hQW, hpadlen]; omega) hc.1
      simp only [hvout, hμ, hok, if_true, hci, if_pos hc, hgc, and_self]
    · have hok : cOK (ctx, v) = false := by
        cases h : cOK (ctx, v)
        · rfl
        · exact absurd (hiff.1 h) hc
      simp only [hvout, hμ, hok, if_neg hc]
      simp
  -- the sum of the measures
  have hsum_xs : ∀ (f : CSt → ℕ) (Φ : Finset ℕ → List ℕ → ℕ),
      (∀ v ∈ VS, f (ctx, v) = Φ (branchSet P (v.take k)) (v.drop k)) →
      (xs.map f).sum = ((tBranches P).map fun A =>
        ((allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).map (Φ A)).sum).sum := by
    intro f Φ hf
    rw [hxs, List.map_map, ← TS1_sum_states P Φ, ← hVS, ← hk]
    exact congrArg List.sum (List.map_congr_left fun v hv => hf v hv)
  have hμsum : (xs.map μ).sum = tCountLam c' P := by
    rw [hsum_xs μ (fun A r => if TS1_cnd P A r then engLam c' tEvE (tBCsp (restrictG P A) r) else 1)
      fun v hv => (hvμ v hv).2]
    unfold tCountLam
    simp only [TS1_cnd]
  -- the entries of the fold
  have hgfD : ∀ (A : Finset ℕ) (r : List ℕ) (a : ℕ),
      (gf tEvE (tBCsp (restrictG P A) r)).getD a 0 =
        if a ≤ P.n * P.W then tCount (restrictG P A) r a else 0 := by
    intro A r a
    split_ifs with ha
    · rw [List.getD_eq_getElem _ _ (by simp [gf, BCsp.D, BCsp.deg, tBCsp, hQn, hQW]; omega)]
      simp [gf, gfCoef_tBCsp]
    · rw [List.getD_eq_default _ _ (by simp [gf, BCsp.D, BCsp.deg, tBCsp, hQn, hQW]; omega)]
  have hinner : ∀ A ∈ tBranches P, ∀ a,
      ((allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).map fun r =>
        if TS1_cnd P A r then (gf tEvE (tBCsp (restrictG P A) r)).getD a 0 else 0).sum =
      if a ≤ P.n * P.W then (restrictG P A).hamCount a else 0 := by
    intro A hA a
    have hQwf := (restrictG_wellFormed P hPwf A).1
    have h1 := TS1_sum_ite_and (allLists (tDelta P.n * tZ P.n * tZ P.n) P.n)
      (P.n ≤ (restrictG P A).arcs.length) (fun r => GuessOK P.n (tDelta P.n) (tZ P.n) r)
      (fun r => (gf tEvE (tBCsp (restrictG P A) r)).getD a 0)
    simp only [TS1_cnd]
    rw [h1]
    have hTG : (allLists (tDelta P.n * tZ P.n * tZ P.n) P.n).filter
        (fun r => decide (GuessOK P.n (tDelta P.n) (tZ P.n) r)) = tGuesses (restrictG P A) := rfl
    rw [hTG]
    split_ifs with hp ha ha
    · rw [List.map_congr_left (fun r _ => by rw [hgfD, if_pos ha])]
      exact sum_tCount (restrictG P A) hQwf hPpad a
    · rw [List.map_congr_left (fun r _ => by rw [hgfD, if_neg ha])]
      simp
    · exact (TS1_hamCount_zero _ (by rw [hQn]; omega) a).symm
    · rfl
  have hentry : ∀ a, (xs.map fun s => (vout s).getD a 0).sum =
      if a ≤ P.n * P.W then P.hamCount a else 0 := by
    intro a
    rw [hsum_xs (fun s => (vout s).getD a 0)
      (fun A r => if TS1_cnd P A r then (gf tEvE (tBCsp (restrictG P A) r)).getD a 0 else 0)
      (fun v hv => by rw [(hvμ v hv).1]; split_ifs <;> simp)]
    rw [List.map_congr_left (fun A hA => hinner A hA a)]
    split_ifs with ha
    · exact branch_hamCount P hPwf a
    · simp
  -- the fold
  have hcz : cZero (t, pad) = List.replicate (P.n * P.W + 1) 0 := by
    have hm : padN t.1 * t.2.1 + 1 = P.n * P.W + 1 := by rw [hPn, hPW, hGn, hGW]
    apply List.eq_replicate_iff.2
    simp only [cZero, List.length_map, List.length_take, hm, hpadlen]
    refine ⟨by omega, fun b hb => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; rfl
  obtain ⟨fold, hfold⟩ : ∃ fold : List ℕ,
      fold = xs.foldl (fun acc s => vecAdd acc (vout s)) (cZero (t, pad)) := ⟨_, rfl⟩
  have hfoldD : ∀ a, fold.getD a 0 = if a ≤ P.n * P.W then P.hamCount a else 0 := by
    intro a
    rw [hfold, TS1_foldl_vecAdd_getD, hentry, hcz]
    simp
  have hvlen : ∀ s ∈ xs, (vout s).length ≤ P.n * P.W + 1 := by
    intro s hs
    rw [hxs] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    rw [(hvμ v hv).1]
    split_ifs
    · simp [gf, BCsp.D, BCsp.deg, tBCsp, hQn, hQW]
    · simp
  have hflen : fold.length = P.n * P.W + 1 := by
    rw [hfold]
    exact TS1_foldl_vecAdd_length _ _ _ hvlen _ (by rw [hcz, List.length_replicate])
  have hn2' : 2 ≤ G.n := by rw [hGn]; exact hn2
  have hout : fold.take (t.1 * t.2.1 + 1) = tspCountL G := by
    rw [tspCountL_eq G hwf hn2', ← hGn, ← hGW]
    have hnw : G.n * G.W ≤ P.n * P.W := by rw [hPW, hPn]; exact Nat.mul_le_mul_right _ hle
    unfold Digraph.hamCounts
    refine List.ext_getElem (by simp [hflen]; omega) fun i h1 h2 => ?_
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h2
    rw [← List.getD_eq_getElem _ 0, hfoldD, if_pos (by omega), hP, hamCount_padG G hwf hn2' i]
  -- sizes of the states
  have hVSle : ∀ v ∈ VS, ∀ x ∈ v, x ≤ Y0 := by
    intro v hv
    rw [hVS] at hv
    refine TS1_mem_BL_le _ v hv Y0 fun b hb => ?_
    simp only [cBounds, List.mem_append, List.mem_map, List.mem_replicate] at hb
    rcases hb with ⟨w, _, rfl⟩ | ⟨_, rfl⟩
    · have : (outIdx P w).length ≤ P.arcs.length := by
        simp only [outIdx]; exact (List.length_filter_le _ _).trans (by simp)
      omega
    · exact hNY
  have hPn1 : 1 ≤ P.n := by omega
  have hdz : tDelta P.n * tZ P.n * tZ P.n ≤ P.n ^ 3 := by
    have h1 := TS1_tDelta_le P.n hPn1
    have h2 := TS1_tZ_le P.n
    calc tDelta P.n * tZ P.n * tZ P.n ≤ P.n * P.n * P.n := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
      _ = P.n ^ 3 := by ring
  have hVSlen : ∀ v ∈ VS, v.length ≤ Y0 + Y0 ^ 3 := by
    intro v hv
    rw [hVS] at hv
    rw [(TS1_mem_BL _ v hv).1]
    simp only [cBounds, List.length_append, List.length_map, List.length_replicate]
    have : (highV P).length ≤ P.n := by
      simp only [highV]; exact (List.length_filter_le _ _).trans (by simp)
    have := Nat.pow_le_pow_left hNY 3
    omega
  have hpadsize : size pad ≤ 2 * Y0 + 1 := by
    have := TS1_size_list_le pad 1 (fun x _ => by simp)
    rw [hpadlen] at this; omega
  have hctxsize : size ctx ≤ 5 * Y0 ^ 2 + 1 := by
    have harcs : size P.arcs ≤ P.arcs.length * (3 * Y0 + 4) + 1 := by
      refine TS1_size_list_le _ _ fun x hx => ?_
      have := hPwf.1 x hx
      have h1 := TS1_size_nat_le x.1
      have h2 := TS1_size_nat_le x.2.1
      have h3 := TS1_size_nat_le x.2.2
      have : size x = size x.1 + (size x.2.1 + size x.2.2) := rfl
      omega
    have h1 := TS1_size_nat_le P.n
    have h2 := TS1_size_nat_le P.W
    have hs : size ctx = size P.n + (size P.W + size P.arcs) + size pad := by rw [hctx]; rfl
    rw [hs]
    have := Nat.mul_le_mul_right (3 * Y0 + 4) hPa
    have e1 : Y0 * (3 * Y0 + 4) = 3 * Y0 ^ 2 + 4 * Y0 := by ring
    have e2 : 8 * Y0 ≤ Y0 ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right Y0 hY8
    linarith
  obtain ⟨Sx, hSx⟩ : ∃ Sx, Sx = 20 * Y0 ^ 4 := ⟨_, rfl⟩
  have hxsize : ∀ s ∈ xs, size s ≤ Sx := by
    intro s hs
    rw [hxs] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    have h1 := TS1_size_natlist_le v Y0 (hVSle v hv)
    have h2 := Nat.mul_le_mul_right (Y0 + 2) (hVSlen v hv)
    have hs : size (ctx, v) = size ctx + size v := rfl
    rw [hs, hSx]
    have h3 : (Y0 + Y0 ^ 3) * (Y0 + 2) = Y0 ^ 4 + 2 * Y0 ^ 3 + Y0 ^ 2 + 2 * Y0 := by ring
    have h4 : Y0 ^ 2 ≤ Y0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : Y0 ^ 3 ≤ Y0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : Y0 ≤ Y0 ^ 4 := Nat.le_self_pow (by omega) _
    have h7 : 1 ≤ Y0 ^ 4 := Nat.one_le_pow _ _ (by omega)
    linarith
  -- sizes of the partial folds
  have hnn : ∀ x : ℕ, x ≤ P.n ^ P.n → size x ≤ P.n * P.n + 1 := by
    intro x hx
    rw [size_nat]
    have : x < 2 ^ (P.n * P.n) := by
      calc x ≤ P.n ^ P.n := hx
        _ < (2 ^ P.n) ^ P.n := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
        _ = 2 ^ (P.n * P.n) := by rw [← pow_mul]
    have := Nat.size_le.2 this
    omega
  obtain ⟨Sc, hSc⟩ : ∃ Sc, Sc = 7 * Y0 ^ 4 := ⟨_, rfl⟩
  have hpart : ∀ l, l <+: xs →
      size (l.foldl (fun acc s => vecAdd acc (vout s)) (cZero (t, pad))) ≤ Sc := by
    intro l hl
    have hlen : (l.foldl (fun acc s => vecAdd acc (vout s)) (cZero (t, pad))).length =
        P.n * P.W + 1 :=
      TS1_foldl_vecAdd_length _ _ _ (fun s hs => hvlen s (hl.sublist.subset hs)) _
        (by rw [hcz, List.length_replicate])
    have hent : ∀ x ∈ l.foldl (fun acc s => vecAdd acc (vout s)) (cZero (t, pad)),
        x ≤ P.n ^ P.n := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [← List.getD_eq_getElem _ 0, TS1_foldl_vecAdd_getD, hcz]
      have h1 := TS1_sum_prefix_le (fun s => (vout s).getD i 0) hl
      rw [hentry] at h1
      have h2 : (List.replicate (P.n * P.W + 1) 0).getD i 0 = 0 := by simp
      rw [h2, zero_add]
      refine h1.trans ?_
      split_ifs
      · exact TS1_hamCount_le P i
      · exact Nat.zero_le _
    refine (TS1_size_list_le _ _ fun x hx => hnn x (hent x hx)).trans ?_
    rw [hlen, hSc]
    have h1 : (P.n * P.W + 1) * (P.n * P.n + 1 + 1) ≤ (Y0 * Y0 + 1) * (Y0 * Y0 + 2) := by
      have := Nat.mul_le_mul hNY hWY
      have := Nat.mul_le_mul hNY hNY
      exact Nat.mul_le_mul (by omega) (by omega)
    have h3 : (Y0 * Y0 + 1) * (Y0 * Y0 + 2) = Y0 ^ 4 + 3 * Y0 ^ 2 + 2 := by ring
    have h4 : Y0 ^ 2 ≤ Y0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 1 ≤ Y0 ^ 4 := Nat.one_le_pow _ _ (by omega)
    linarith
  -- sizes of the engine instances
  obtain ⟨Tm, hTm⟩ : ∃ Tm, Tm = K1 * (Y0 + 4) ^ 3 := ⟨_, rfl⟩
  have hK1p : 1 ≤ K1 := by omega
  have hYTm : Y0 ≤ Tm := by
    rw [hTm]
    calc Y0 ≤ (Y0 + 4) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      _ ≤ K1 * (Y0 + 4) ^ 3 := Nat.le_mul_of_pos_left _ hK1p
  obtain ⟨Ycap, hYcap⟩ : ∃ Ycap, Ycap = 40 * Tm ^ 4 := ⟨_, rfl⟩
  have hinst : ∀ v ∈ VS, TS1_cnd P (branchSet P (v.take k)) (v.drop k) →
      size (tBCsp (restrictG P (branchSet P (v.take k))) (v.drop k)) + 1 ≤ Ycap := by
    intro v hv hc
    obtain ⟨hA, hr⟩ := TS1_mem_states P v (hVS ▸ hv)
    rw [← hk] at hA hr
    set A := branchSet P (v.take k)
    set r := v.drop k
    obtain ⟨hQwf, hQlen⟩ := restrictG_wellFormed P hPwf A
    have hQa : (restrictG P A).arcs.length ≤ P.arcs.length := by
      rw [hQlen]
      exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hrent : ∀ x ∈ r, x ≤ P.n := by
      rw [← TS1_BL_replicate] at hr
      exact TS1_mem_BL_le _ r hr _ fun b hb => (List.eq_of_mem_replicate hb).le
    have hrlen : r.length = tDelta P.n * tZ P.n * tZ P.n := by
      rw [← TS1_BL_replicate] at hr
      simpa using (TS1_mem_BL _ r hr).1
    have hrG : r ∈ tGuesses (restrictG P A) := by
      simp only [tGuesses, List.mem_filter, decide_eq_true_eq]
      exact ⟨hr, hc.2⟩
    have hdeg := branch_deg P hPwf A hA
    have hnv := TS1_tNv_nat a₁ P.n _ (ha₁ (restrictG P A) hQwf hPpad hdeg r hrG)
    rw [← hK1] at hnv
    have hnv' : tNv (restrictG P A) r ≤ Tm := by
      rw [hTm]
      exact hnv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    rw [hYcap]
    refine TS1_size_tBCsp (restrictG P A) r hQwf Tm (by rw [hQn]; omega) (by rw [hQW]; omega)
      (by omega) (fun x hx => by have := hrent x hx; omega) ?_ hnv' (by omega)
    rw [hrlen]
    exact hdz.trans (Nat.pow_le_pow_left (by omega) _)
  -- the runs of the body
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = tCountLam c' P := ⟨_, rfl⟩
  have hμle : ∀ s ∈ xs, μ s ≤ Λ := fun s hs => by
    rw [hΛ, ← hμsum]; exact List.le_sum_of_mem (List.mem_map_of_mem hs)
  have hμpos : ∀ s, 1 ≤ μ s := by
    intro s; simp only [hμ]; split_ifs
    · exact TS1_engLam_pos _ _ _
    · exact le_rfl
  have hYc1 : 1 ≤ Ycap := by rw [hYcap]; have := Nat.one_le_pow 4 Tm (by omega); omega
  have hpw : ∀ X : ℕ, 1 ≤ X → X ^ e' + 1 ≤ 2 * X ^ (e' + 1) := by
    intro X hX
    have := Nat.pow_le_pow_right hX (by omega : e' ≤ e' + 1)
    have := Nat.one_le_pow (e' + 1) X hX
    omega
  obtain ⟨Sm, hSm⟩ : ∃ Sm, Sm = Ycap ^ e' + Sx + 3 := ⟨_, rfl⟩
  have hrun : ∀ s ∈ xs, ∃ T' : ℕ,
      (Stepped.branch (fun s : CSt => if cOK s then Sum.inl s else Sum.inr s)
        (Stepped.mapIn cInst (engSegM c1 cp x0 tEvG))
        (Stepped.ofFun fun _ : CSt => ([] : List ℕ))).Runs s T' Sm (vout s) ∧
      T' + 1 ≤ 2 * (μ s * Ycap) ^ (e' + 1) := by
    intro s hs
    have hsx := hxsize s hs
    have hμs := hμle s hs
    rw [hxs] at hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hiff, hci⟩ := hst v hv
    cases hok : cOK (ctx, v) with
    | false =>
      have hvo : vout (ctx, v) = [] := by simp [hvout, hok]
      have hmo : μ (ctx, v) = 1 := by simp [hμ, hok]
      refine ⟨1, ?_, ?_⟩
      · rw [hvo]
        refine (Stepped.branch_runs_inr (by simp [hok])
          (Stepped.ofFun_runs (fun _ : CSt => ([] : List ℕ)) (ctx, v))).mono le_rfl ?_
        have : size ([] : List ℕ) = 1 := rfl
        rw [hSm]; omega
      · rw [hmo, one_mul]
        have := Nat.one_le_pow (e' + 1) Ycap hYc1
        omega
    | true =>
      have hc := hiff.1 hok
      rw [hok, if_pos rfl, TS1_tBCspP_eq _ _ _ (by rw [hQn, hQW, hpadlen]; omega)] at hci
      have hwfb : (cInst (ctx, v)).WF := by
        rw [hci]; exact tBCsp_wf _ _
      obtain ⟨T0, Sz, hT0, hSz, hR⟩ := hE tEvG (cInst (ctx, v)) hwfb
      have hvo : vout (ctx, v) = gf tEvG (cInst (ctx, v)) := by simp [hvout, hok]
      have hmo : μ (ctx, v) = engLam c' tEvG (cInst (ctx, v)) := by simp [hμ, hok]
      have hsz : size (cInst (ctx, v)) + 1 ≤ Ycap := by rw [hci]; exact hinst v hv hc
      have hb1 : engLam c' tEvG (cInst (ctx, v)) * (size (cInst (ctx, v)) + 1) ≤
          μ (ctx, v) * Ycap := by rw [hmo]; exact Nat.mul_le_mul_left _ hsz
      refine ⟨T0, ?_, ?_⟩
      · rw [hvo]
        refine (Stepped.branch_runs_inl (M₂ := Stepped.ofFun fun _ : CSt => ([] : List ℕ))
          (sel := fun s : CSt => if cOK s then Sum.inl s else Sum.inr s) (a := (ctx, v))
          (x := (ctx, v)) (by simp only [hok, if_true])
          (Stepped.mapIn_runs (f := cInst) (a := (ctx, v)) hR)).mono le_rfl ?_
        have : (size (cInst (ctx, v)) + 1) ^ e' ≤ Ycap ^ e' := Nat.pow_le_pow_left hsz _
        rw [hSm]; omega
      · have h1 := Nat.pow_le_pow_left hb1 e'
        have h2 := hpw (μ (ctx, v) * Ycap) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
          (by have := hμpos (ctx, v); omega) (by omega)))
        omega
  choose! tf htf using hrun
  -- the loop
  have hcore : (countCoreSM c1 cp x0).Runs (t, pad) ((xs.map fun s => tf s + 1).sum)
      (Sx + (Sc + Sm) + 1) fold := by
    rw [hfold]
    exact Stepped.foldWhile_runs horb tf vout Sx Sc Sm (fun s hs => (htf s hs).1) hxsize hpart
  have hrunM := Stepped.bind_runs hcore
    (Stepped.ofFun_runs (fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1)) ((t, pad), fold))
  have hrunM' : (RingCSP.ContSp.countSM c1 cp x0).Runs (t, pad) ((xs.map fun s => tf s + 1).sum + 1 + 1)
      (max (size (t, pad) + (Sx + (Sc + Sm) + 1))
        (max (size ((t, pad), fold)) (size (fold.take (t.1 * t.2.1 + 1))) + 1) + 1)
      (tspCountL G) := by
    rw [← hout]; exact hrunM
  -- final bounds
  have hΛ1 : 1 ≤ Λ := by
    have hc := TS1_ch_BL (cBounds P)
    rw [← hVS] at hc
    cases hc with
    | cons _ =>
      rename_i ys
      exact (hμpos _).trans (hμle (ctx, (cBounds P).map fun _ => 0) (by simp [hxs]))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Λ * Y0 := ⟨_, rfl⟩
  have hZY : Y0 ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_left _ hΛ1
  have hZ1 : 1 ≤ Z := by omega
  obtain ⟨E, hEd⟩ : ∃ E, E = 12 * (e' + 1) := ⟨_, rfl⟩
  rw [← hEd]
  have hZE1 : 1 ≤ Z ^ E := Nat.one_le_pow _ _ hZ1
  have hZE4 : Y0 ^ 4 ≤ Z ^ E :=
    (Nat.pow_le_pow_left hZY 4).trans (Nat.pow_le_pow_right hZ1 (by omega))
  have hZE0 : Y0 ≤ Z ^ E := (Nat.le_self_pow (by omega) Y0).trans hZE4
  have hTm5 : Tm ≤ 125 * K1 * Y0 ^ 3 := by
    rw [hTm]
    have : (Y0 + 4) ^ 3 ≤ (5 * Y0) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc K1 * (Y0 + 4) ^ 3 ≤ K1 * (5 * Y0) ^ 3 := Nat.mul_le_mul_left _ this
      _ = 125 * K1 * Y0 ^ 3 := by ring
  have hYc : Ycap ≤ M0 * Y0 ^ 12 := by
    rw [hYcap, hM0]
    calc 40 * Tm ^ 4 ≤ 40 * (125 * K1 * Y0 ^ 3) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTm5 4)
      _ = 40 * (125 * K1) ^ 4 * Y0 ^ 12 := by ring
  have hLY : Λ * Ycap ≤ M0 * Z ^ 12 := by
    have : Λ ≤ Λ ^ 12 := Nat.le_self_pow (by omega) Λ
    calc Λ * Ycap ≤ Λ ^ 12 * (M0 * Y0 ^ 12) := Nat.mul_le_mul this hYc
      _ = M0 * Z ^ 12 := by rw [hZ]; ring
  have hLYE : (Λ * Ycap) ^ (e' + 1) ≤ M0 ^ (e' + 1) * Z ^ E := by
    calc (Λ * Ycap) ^ (e' + 1) ≤ (M0 * Z ^ 12) ^ (e' + 1) := Nat.pow_le_pow_left hLY _
      _ = M0 ^ (e' + 1) * Z ^ E := by rw [hEd, mul_pow, ← pow_mul]
  have hLY1 : 1 ≤ Λ * Ycap := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hLYe : (Λ * Ycap) ^ e' ≤ (Λ * Ycap) ^ (e' + 1) := Nat.pow_le_pow_right hLY1 (by omega)
  have hTc : (xs.map fun s => tf s + 1).sum ≤ 2 * (Λ * Ycap) ^ (e' + 1) := by
    calc (xs.map fun s => tf s + 1).sum ≤ (xs.map fun s => 2 * (μ s * Ycap) ^ (e' + 1)).sum :=
          List.sum_le_sum fun s hs => (htf s hs).2
      _ = 2 * ((xs.map fun s => μ s * Ycap).map (· ^ (e' + 1))).sum := by
          rw [List.sum_map_mul_left, List.map_map]; rfl
      _ ≤ 2 * (xs.map fun s => μ s * Ycap).sum ^ (e' + 1) :=
          Nat.mul_le_mul_left _ (TS1_sum_pow_le _ _ (by omega))
      _ = 2 * (Λ * Ycap) ^ (e' + 1) := by rw [List.sum_map_mul_right, hμsum, hΛ]
  have hfs : size fold ≤ Sc := by rw [hfold]; exact hpart xs (List.prefix_refl xs)
  have hos := TS1_size_take_le fold (t.1 * t.2.1 + 1)
  have htp : size (t, pad) ≤ 3 * Y0 + 1 := by
    have : size (t, pad) = size t + size pad := rfl
    omega
  have htpf : size ((t, pad), fold) = size (t, pad) + size fold := rfl
  have hexp : ∀ X : ℕ, (2 * M0 ^ (e' + 1) + 200) * X = 2 * (M0 ^ (e' + 1) * X) + 200 * X := by
    intro X; ring
  refine ⟨_, _, hrunM', ?_, ?_⟩
  · rw [← hΛ, ← hZ, hexp]
    linarith
  · rw [hexp]
    have hY1 : 1 ≤ Y0 := by omega
    have hYE4 : Y0 ^ 4 ≤ Y0 ^ E := Nat.pow_le_pow_right hY1 (by omega)
    have hYE1 : 1 ≤ Y0 ^ E := Nat.one_le_pow _ _ hY1
    have hYE0 : Y0 ≤ Y0 ^ E := (Nat.le_self_pow (by omega) Y0).trans hYE4
    have hYcE : Ycap ^ e' ≤ M0 ^ (e' + 1) * Y0 ^ E := by
      calc Ycap ^ e' ≤ (M0 * Y0 ^ 12) ^ e' := Nat.pow_le_pow_left hYc _
        _ = M0 ^ e' * Y0 ^ (12 * e') := by rw [mul_pow, ← pow_mul]
        _ ≤ M0 ^ (e' + 1) * Y0 ^ E := by
          have hM1 : 1 ≤ M0 := by rw [hM0]; have := Nat.one_le_pow 4 (125 * K1) (by omega); omega
          exact Nat.mul_le_mul (Nat.pow_le_pow_right hM1 (by omega))
            (Nat.pow_le_pow_right hY1 (by omega))
    have h1 : max (size (t, pad) + (Sx + (Sc + Sm) + 1))
        (max (size ((t, pad), fold)) (size (fold.take (t.1 * t.2.1 + 1))) + 1) + 1 ≤
        size (t, pad) + (Sx + (Sc + Sm) + 1) + size (t, pad) + size fold +
          size (fold.take (t.1 * t.2.1 + 1)) + 2 := by
      omega
    rw [hSm, hSx, hSc] at h1 ⊢
    rw [hSc] at hfs
    linarith

end RingCSP.ContSp
