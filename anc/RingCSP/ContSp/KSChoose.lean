module

public import RingCSP.ContSp.KSCnt
public import RingCSP.ContSp.KSAct

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSP.Cont

/-- The fold of the choice over the candidates `L` (increasing), from the best `b` so far. -/
private def K4_best (dg : ℕ → ℕ) : List ℕ → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | [], b => b
  | v :: L, b => K4_best dg L (chBest v (dg v) b)

private theorem K4_ins_fin (v : ℕ) (F : List ℕ) :
    (F.orderedInsert (· ≤ ·) v).toFinset = insert v F.toFinset := by
  ext y
  simp only [List.mem_toFinset, Finset.mem_insert]
  rw [(List.perm_orderedInsert (· ≤ ·) v F).mem_iff, List.mem_cons]

private theorem K4_size_ins (v : ℕ) (F : List ℕ) :
    size (F.orderedInsert (· ≤ ·) v) = size F + size v + 1 := by
  have hp := ((List.perm_orderedInsert (· ≤ ·) v F).map (fun y : ℕ => size y + 1)).sum_eq
  simp only [size_list, List.map_cons, List.sum_cons] at hp ⊢
  omega

private theorem K4_size_list (u : ℕ) : ∀ L : List ℕ, (∀ v ∈ L, v < u) →
    size L ≤ L.length * (size u + 1) + 1 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a L ih =>
    intro h
    have ha : size a + 1 ≤ size u + 1 := by
      have := Nat.size_le_size (le_of_lt (h a List.mem_cons_self))
      simp only [size_nat]
      omega
    have ih' := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
    nlinarith

private theorem K4_size_b (u D : ℕ) (b : Option (ℕ × ℕ))
    (hb : ∀ w d, b = some (w, d) → w < u ∧ d ≤ D) : size b ≤ size u + size D + 1 := by
  rcases b with _ | ⟨w, d⟩
  · simp only [size_none]
    omega
  · obtain ⟨h1, h2⟩ := hb w d rfl
    simp only [size_some, size_prod, size_nat]
    have := Nat.size_le_size h1.le
    have := Nat.size_le_size h2
    omega

private theorem K4_size_state {C : Type} [HasSize C] (x : C) (u ℓ D : ℕ) (F R L : List ℕ)
    (b : Option (ℕ × ℕ)) (hL : ∀ v ∈ L, v < u) (hlen : L.length ≤ u)
    (hb : ∀ w d, b = some (w, d) → w < u ∧ d ≤ D) :
    size (x, (((u, ℓ), F, R), L, b)) ≤
      size x + size F + size R + size D + (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) := by
  have hL' := K4_size_list u L hL
  have hb' := K4_size_b u D b hb
  have hlen' : L.length * (size u + 1) ≤ u * (size u + 1) := Nat.mul_le_mul_right _ hlen
  have hW : (u + 3) * (size u + size ℓ + 2) ≤ (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  simp only [size_prod]
  nlinarith

private theorem K4_deg_le (u ℓ : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem)
    (st : FGState) (v : ℕ) : degFR u ℓ mem st v ≤ (dfsList u ℓ mem).length := by
  have h1 := List.toFinset_card_le (dfsList u ℓ mem)
  rw [dfsList_toFinset u ℓ mem hdc] at h1
  exact le_trans (Finset.card_filter_le _ _) h1

private theorem K4_chBest_bd (u D v dgv : ℕ) (b : Option (ℕ × ℕ)) (hv : v < u) (hd : dgv ≤ D)
    (hb : ∀ w d, b = some (w, d) → w < u ∧ d ≤ D) :
    ∀ w d, chBest v dgv b = some (w, d) → w < u ∧ d ≤ D := by
  intro w d h
  rcases b with _ | ⟨w0, d0⟩
  · simp only [chBest, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hv, hd⟩
  · simp only [chBest] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hv, hd⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hb _ _ rfl

private theorem K4_fold (dg : ℕ → ℕ) : ∀ (L : List ℕ) (w d : ℕ), L.Pairwise (· < ·) →
    (∀ y ∈ L, w < y) → d = dg w →
    ∃ w' d' : ℕ, K4_best dg L (some (w, d)) = some (w', d') ∧ d' = dg w' ∧
      (w' = w ∨ w' ∈ L) ∧ ∀ y ∈ w :: L, d' ≤ dg y ∧ (y < w' → d' < dg y) := by
  intro L
  induction L with
  | nil =>
    intro w d _ _ hd
    exact ⟨w, d, rfl, hd, Or.inl rfl, by simp [hd]⟩
  | cons v L ih =>
    intro w d hs hw hd
    rw [List.pairwise_cons] at hs
    have hwv : w < v := hw v List.mem_cons_self
    have hL : ∀ y ∈ L, v < y := hs.1
    have hsL := hs.2
    by_cases h : dg v < d
    · have e : chBest v (dg v) (some (w, d)) = some (v, dg v) := by simp [chBest, h]
      obtain ⟨w', d', hK, hd', hm, ha⟩ := ih v (dg v) hsL hL rfl
      refine ⟨w', d', ?_, hd', ?_, ?_⟩
      · show K4_best dg L (chBest v (dg v) (some (w, d))) = _
        rw [e]
        exact hK
      · rcases hm with h1 | h1
        · exact Or.inr (by rw [h1]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · have hdv := (ha v List.mem_cons_self).1
          exact ⟨by omega, fun _ => by omega⟩
        · exact ha y hy'
    · have e : chBest v (dg v) (some (w, d)) = some (w, d) := by simp [chBest, h]
      have hw' : ∀ y ∈ L, w < y := fun y hy => lt_trans hwv (hL y hy)
      obtain ⟨w', d', hK, hd', hm, ha⟩ := ih w d hsL hw' hd
      have h2 : d ≤ dg v := not_lt.1 h
      refine ⟨w', d', ?_, hd', ?_, ?_⟩
      · show K4_best dg L (chBest v (dg v) (some (w, d))) = _
        rw [e]
        exact hK
      · rcases hm with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact ha _ List.mem_cons_self
        · rcases List.mem_cons.1 hy' with rfl | hy''
          · have h1 := (ha _ List.mem_cons_self).1
            refine ⟨by omega, fun hvw => ?_⟩
            have hwL : w' ∈ L := by
              rcases hm with h3 | h3
              · rw [h3] at hvw
                omega
              · exact h3
            have hww := (ha _ List.mem_cons_self).2 (hw' w' hwL)
            omega
          · exact ha y (List.mem_cons_of_mem _ hy'')

private theorem K4_fm_unique (dg : ℕ → ℕ) (Q : ℕ → Prop) {v v' : ℕ} (hv : Q v) (hv' : Q v')
    (h1 : ∀ y, Q y → dg v ≤ dg y ∧ (y < v → dg v < dg y))
    (h2 : ∀ y, Q y → dg v' ≤ dg y ∧ (y < v' → dg v' < dg y)) : v = v' := by
  rcases lt_trichotomy v v' with h | h | h
  · have a := (h2 v hv).2 h
    have b := (h1 v' hv').1
    omega
  · exact h
  · have a := (h1 v' hv').2 h
    have b := (h2 v hv).1
    omega

private theorem K4_find_spec (p : ℕ → Bool) : ∀ n w : ℕ, (List.range n).find? p = some w →
    w < n ∧ p w = true ∧ ∀ x, x < w → p x = false := by
  intro n
  induction n with
  | zero => intro w h; simp at h
  | succ n ih =>
    intro w h
    rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.find?_append]
      at h
    rcases hr : (List.range n).find? p with _ | w0
    · rw [hr, Option.none_or] at h
      have hall : ∀ x ∈ List.range n, p x = false := by
        intro x hx
        have := (List.find?_eq_none.1 hr) x hx
        simpa using this
      cases hpn : p n
      · simp [hpn] at h
      · simp [hpn] at h
        subst h
        exact ⟨Nat.lt_succ_self _, hpn, fun x hx => hall x (List.mem_range.2 hx)⟩
    · rw [hr, Option.some_or] at h
      obtain ⟨h1, h2, h3⟩ := ih _ hr
      have e := Option.some.inj h
      subst e
      exact ⟨by omega, h2, h3⟩

private theorem K4_final (dg : ℕ → ℕ) (u : ℕ) (A : Finset ℕ) (hlt : ∀ x ∈ A, x < u) :
    (K4_best dg (sortL A) none).map Prod.fst =
      (List.range u).find? (fun v => decide (v ∈ A ∧ ∀ x ∈ A, dg v ≤ dg x)) := by
  have hpw : (sortL A).Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort A (· ≤ ·)
    have h2 := Finset.sort_nodup A (· ≤ ·)
    exact (h1.and h2).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hmem : ∀ y, y ∈ sortL A ↔ y ∈ A := fun y => Finset.mem_sort _
  rcases hs : sortL A with _ | ⟨v, L⟩
  · have hA : ∀ y, y ∉ A := fun y hy => by
      have := (hmem y).2 hy
      rw [hs] at this
      simp at this
    have hnone : (List.range u).find? (fun v => decide (v ∈ A ∧ ∀ x ∈ A, dg v ≤ dg x)) = none := by
      apply List.find?_eq_none.2
      intro y _ h
      simp only [decide_eq_true_eq] at h
      exact hA y h.1
    rw [hnone]
    rfl
  · have hpw' := hpw
    rw [hs] at hpw'
    have hL : ∀ y ∈ L, v < y := (List.pairwise_cons.1 hpw').1
    have hLpw : L.Pairwise (· < ·) := (List.pairwise_cons.1 hpw').2
    have hmemL : ∀ y, y ∈ v :: L ↔ y ∈ A := fun y => by rw [← hs]; exact hmem y
    have hvA : v ∈ A := (hmemL v).1 List.mem_cons_self
    obtain ⟨w', d', hK, hd', hm, ha⟩ := K4_fold dg L v (dg v) hLpw hL rfl
    have hw'A : w' ∈ A := (hmemL w').1 (by
      rcases hm with h1 | h1
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h1)
    have hex : (List.range u).find? (fun v => decide (v ∈ A ∧ ∀ x ∈ A, dg v ≤ dg x)) ≠ none := by
      intro hn
      have := List.find?_eq_none.1 hn w' (List.mem_range.2 (hlt w' hw'A))
      apply this
      apply decide_eq_true
      refine ⟨hw'A, fun x hx => ?_⟩
      have hx' := (ha x ((hmemL x).2 hx)).1
      rw [hd'] at hx'
      exact hx'
    obtain ⟨vs, hvs⟩ := Option.ne_none_iff_exists'.1 hex
    rw [hvs]
    have hP := K4_find_spec _ u vs hvs
    have hPv : vs ∈ A ∧ ∀ x ∈ A, dg vs ≤ dg x := by
      have := hP.2.1
      simpa using this
    have hvsA : vs ∈ A := hPv.1
    have hvsFm : ∀ y, y ∈ A → dg vs ≤ dg y ∧ (y < vs → dg vs < dg y) := by
      intro y hy
      refine ⟨hPv.2 y hy, fun hlt' => ?_⟩
      by_contra hc
      have heq : dg y = dg vs := by
        have := hPv.2 y hy
        omega
      have hb := hP.2.2 y hlt'
      have htrue : decide (y ∈ A ∧ ∀ x ∈ A, dg y ≤ dg x) = true :=
        decide_eq_true ⟨hy, fun x hx => by rw [heq]; exact hPv.2 x hx⟩
      rw [htrue] at hb
      cases hb
    have hw'Fm : ∀ y, y ∈ A → dg w' ≤ dg y ∧ (y < w' → dg w' < dg y) := by
      intro y hy
      have hy' := ha y ((hmemL y).2 hy)
      rw [hd'] at hy'
      exact hy'
    have e0 : K4_best dg (v :: L) none = K4_best dg L (some (v, dg v)) := rfl
    rw [e0, hK, K4_fm_unique dg (· ∈ A) hw'A hvsA hw'Fm hvsFm]
    rfl

private theorem K4_body_step {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (x : C)
    (u ℓ : ℕ) (F R L : List ℕ) (v : ℕ) (b : Option (ℕ × ℕ)) (T1 S1 d B : ℕ)
    (hr : (cntM O).Runs (x, ((u, ℓ), (F.orderedInsert (· ≤ ·) v, R))) T1 S1 d)
    (hB : max (size (x, (((u, ℓ), F, R), v :: L, b)) + S1)
        (max (size (x, (((u, ℓ), F, R), v :: L, b)) + size d)
          (size (x, (((u, ℓ), F, R), L, chBest v d b)) + 1) + 1) + 2 ≤ B) :
    (chBody O).Runs (x, (((u, ℓ), F, R), v :: L, b)) (T1 + 2) B
      (Sum.inl (x, (((u, ℓ), F, R), L, chBest v d b))) := by
  have hcntr : (Stepped.mapIn chCnt (cntM O)).Runs (x, (((u, ℓ), F, R), v :: L, b)) T1 S1 d :=
    Stepped.mapIn_runs (a := (x, (((u, ℓ), F, R), v :: L, b))) (f := chCnt) hr
  have hup := Stepped.ofFun_runs (chUpd (C := C)) ((x, (((u, ℓ), F, R), v :: L, b)), d)
  have hbind := Stepped.bind_runs hcntr hup
  have hbr := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (Sum.inr : Option (ℕ × ℕ) → CS C ⊕ Option (ℕ × ℕ)))
    (rfl : chSel (x, (((u, ℓ), F, R), v :: L, b)) = Sum.inr (x, (((u, ℓ), F, R), v :: L, b))) hbind
  have ech : chUpd ((x, (((u, ℓ), F, R), v :: L, b)), d) =
      Sum.inl (x, (((u, ℓ), F, R), L, chBest v d b)) := rfl
  refine hbr.mono (by omega) ?_
  rw [ech]
  simp only [size_prod, size_inl] at hB ⊢
  omega

private theorem K4_body_nil {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (x : C)
    (u ℓ : ℕ) (F R : List ℕ) (b : Option (ℕ × ℕ)) (B : ℕ) (hB : size b + 3 ≤ B) :
    (chBody O).Runs (x, (((u, ℓ), F, R), [], b)) 1 B (Sum.inr b) := by
  have h := Stepped.branch_runs_inl (sel := chSel) (a := (x, (((u, ℓ), F, R), [], b))) (x := b)
    (M₁ := Stepped.ofFun (Sum.inr : Option (ℕ × ℕ) → CS C ⊕ Option (ℕ × ℕ)))
    (M₂ := Stepped.bind (Stepped.mapIn chCnt (cntM O)) (Stepped.ofFun chUpd))
    rfl (Stepped.ofFun_runs (Sum.inr : Option (ℕ × ℕ) → CS C ⊕ Option (ℕ × ℕ)) b)
  refine h.mono le_rfl ?_
  simp only [size_inr] at hB ⊢
  omega

/-- **K4.** The choice of Algorithm 1: `chooseV` on the state `(F, R)`. -/
theorem chooseM_runs : ∃ c : ℕ, ∀ {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool)
    (x : C) (u ℓ : ℕ) (mem : Finset ℕ → Bool) (F R : List ℕ) (tO SO : ℕ), DownClosed u mem →
    (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
    ∃ T S : ℕ, (chooseM O).Runs (x, (((u, ℓ), F, R), sortL (active u mem ⟨F.toFinset, R.toFinset⟩)))
        T S (chooseV u ℓ mem ⟨F.toFinset, R.toFinset⟩) ∧
      T ≤ c * (u + 2) * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) ∧
      S ≤ c * (size x + SO + size F + size R + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) := by
  obtain ⟨c2, hc2⟩ := cntM_runs
  refine ⟨2 * c2 + 10, ?_⟩
  intro C _ O x u ℓ mem F R tO SO hdc hO
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (dfsList u ℓ mem).length := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = size x + SO + size F + size R + size D +
      (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = c2 * (D + 1) * (u + 2) * (tO + 2) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) := ⟨_, rfl⟩
  have hWu : (u + 3) * (size u + size ℓ + 2) ≤ W := by
    rw [hW]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hKW : (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2) ≤ W := by
    rw [hW]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have hZW : Z = size x + SO + size F + size R + size D + W := by rw [hZ, hW]
  have hZ1 : 1 ≤ Z := by nlinarith
  have hsu1 : size u + 1 ≤ Z := by nlinarith
  -- the count of one candidate
  have hcnt : ∀ v, v < u → ∃ T S : ℕ,
      (cntM O).Runs (x, ((u, ℓ), (F.orderedInsert (· ≤ ·) v, R))) T S
        (degFR u ℓ mem ⟨F.toFinset, R.toFinset⟩ v) ∧ T ≤ Q ∧
      S ≤ c2 * (size x + SO + size F + size u + 1 + size R + size D + (ℓ + 2) * (ℓ + 2) *
        (size u + size ℓ + 2)) := by
    intro v hv
    obtain ⟨T, S, hr, hT, hS⟩ := hc2 O x u ℓ mem (F.orderedInsert (· ≤ ·) v) R tO SO hdc hO
    refine ⟨T, S, ?_, ?_, ?_⟩
    · simp only [K4_ins_fin] at hr
      exact hr
    · rw [hQ, hD]
      exact hT
    · refine le_trans hS (Nat.mul_le_mul_left _ ?_)
      rw [K4_size_ins, hD]
      have hvu : size v ≤ size u := by
        have := Nat.size_le_size hv.le
        simp only [size_nat]
        omega
      omega
  have hW3 : 3 * (size u + 2) ≤ W := le_trans (Nat.mul_le_mul (by omega) (by omega)) hWu
  have hZbig : size u + size D + 4 ≤ Z := by omega
  have hZmul : Z ≤ (2 * c2 + 10) * Z := Nat.le_mul_of_pos_left Z (by omega)
  have e10 : (2 * c2 + 10) * Z = 2 * (c2 * Z) + 10 * Z := by ring
  have loop : ∀ (L : List ℕ) (b : Option (ℕ × ℕ)), (∀ v ∈ L, v < u) → L.length ≤ u →
      (∀ w d, b = some (w, d) → w < u ∧ d ≤ D) →
      ∃ T S : ℕ, (whileM (chBody O)).Runs (x, (((u, ℓ), F, R), L, b)) T S
          (K4_best (degFR u ℓ mem ⟨F.toFinset, R.toFinset⟩) L b) ∧
        T ≤ (L.length + 1) * (Q + 3) ∧ S ≤ (2 * c2 + 10) * Z := by
    intro L
    induction L with
    | nil =>
      intro b _ _ hb
      have hbnd := K4_size_b u D b hb
      have hrun := K4_body_nil O x u ℓ F R b ((2 * c2 + 10) * Z - 1) (by omega)
      have h2 := whileM_stop (chBody O) hrun
      refine ⟨1 + 1, (2 * c2 + 10) * Z, h2.mono le_rfl ?_, ?_, le_rfl⟩
      · omega
      · simp only [List.length_nil, zero_add, one_mul]
        omega
    | cons v L ih =>
      intro b hvL hlen hb
      have hv : v < u := hvL v List.mem_cons_self
      have hL : ∀ y ∈ L, y < u := fun y hy => hvL y (List.mem_cons_of_mem _ hy)
      have hlenL : L.length ≤ u := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨T1, S1, hr1, hT1, hS1⟩ := hcnt v hv
      have hdD : degFR u ℓ mem ⟨F.toFinset, R.toFinset⟩ v ≤ D := by
        rw [hD]
        exact K4_deg_le u ℓ mem hdc _ v
      have hb' := K4_chBest_bd u D v _ b hv hdD hb
      have hsA := K4_size_state x u ℓ D F R (v :: L) b hvL hlen hb
      have hsO := K4_size_state x u ℓ D F R L (chBest v (degFR u ℓ mem ⟨F.toFinset, R.toFinset⟩ v) b)
        hL hlenL hb'
      have hdsz : size (degFR u ℓ mem ⟨F.toFinset, R.toFinset⟩ v) ≤ size D := by
        have := Nat.size_le_size hdD
        simp only [size_nat] at this ⊢
        omega
      have hin : size x + SO + size F + size u + 1 + size R + size D +
          (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2) ≤ 2 * Z := by omega
      have hS1' : S1 ≤ 2 * (c2 * Z) := by
        calc S1 ≤ c2 * (size x + SO + size F + size u + 1 + size R + size D +
              (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2)) := hS1
          _ ≤ c2 * (2 * Z) := Nat.mul_le_mul_left _ hin
          _ = 2 * (c2 * Z) := by ring
      have hbodyRun := K4_body_step O x u ℓ F R L v b T1 S1 _ ((2 * c2 + 10) * Z - 1) hr1 (by
        simp only [size_prod] at hsA hsO ⊢
        omega)
      obtain ⟨T', S', hrun', hT', hS'⟩ := ih (chBest v (degFR u ℓ mem ⟨F.toFinset, R.toFinset⟩ v) b)
        hL hlenL hb'
      have hrun := whileM_cont (chBody O) hbodyRun hrun'
      have eq1 : (L.length + 1 + 1) * (Q + 3) = (L.length + 1) * (Q + 3) + (Q + 3) := by ring
      refine ⟨_, _, hrun, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [eq1]
        omega
      · omega
  have hlt : ∀ y ∈ active u mem ⟨F.toFinset, R.toFinset⟩, y < u := by
    intro y hy
    unfold active at hy
    exact Finset.mem_range.1 (Finset.mem_filter.1 hy).1
  have hLen : (sortL (active u mem ⟨F.toFinset, R.toFinset⟩)).length ≤ u := by
    have h1 : (sortL (active u mem ⟨F.toFinset, R.toFinset⟩)).length =
        (active u mem ⟨F.toFinset, R.toFinset⟩).card := Finset.length_sort _
    rw [h1]
    calc (active u mem ⟨F.toFinset, R.toFinset⟩).card ≤ (Finset.range u).card :=
          Finset.card_le_card (fun y hy => Finset.mem_range.2 (hlt y hy))
      _ = u := Finset.card_range u
  have hLmem : ∀ y ∈ sortL (active u mem ⟨F.toFinset, R.toFinset⟩), y < u := by
    intro y hy
    have hmem' : y ∈ active u mem ⟨F.toFinset, R.toFinset⟩ := (Finset.mem_sort _).1 hy
    exact hlt y hmem'
  obtain ⟨T, S, hrun, hT, hS⟩ := loop _ none hLmem hLen (fun w d h => by cases h)
  have hfin := K4_final (degFR u ℓ mem ⟨F.toFinset, R.toFinset⟩) u
    (active u mem ⟨F.toFinset, R.toFinset⟩) hlt
  have hch : chooseV u ℓ mem ⟨F.toFinset, R.toFinset⟩ =
      Option.map Prod.fst (K4_best (degFR u ℓ mem ⟨F.toFinset, R.toFinset⟩)
        (sortL (active u mem ⟨F.toFinset, R.toFinset⟩)) none) := by
    rw [hfin]
    rfl
  refine ⟨T, S, ?_, ?_, ?_⟩
  · rw [hch]
    have hrunI := Stepped.mapIn_runs
      (a := (x, (((u, ℓ), F, R), sortL (active u mem ⟨F.toFinset, R.toFinset⟩))))
      (f := fun a : C × (((ℕ × ℕ) × List ℕ × List ℕ) × List ℕ) => (a.1, (a.2.1, a.2.2, none)))
      hrun
    exact Stepped.mapOut_runs hrunI
  · rw [← hD] at *
    have hG : 1 ≤ (D + 1) * (u + 2) * (tO + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hQG : Q = c2 * ((D + 1) * (u + 2) * (tO + 2)) := by rw [hQ]; ring
    have hlen' : (sortL (active u mem ⟨F.toFinset, R.toFinset⟩)).length + 1 ≤ u + 1 := by omega
    have key : (u + 1) * (Q + 3) ≤ (2 * c2 + 10) * (u + 2) * ((D + 1) * (u + 2) * (tO + 2)) := by
      rw [hQG]
      nlinarith [hG, Nat.zero_le (c2 * u * ((D + 1) * (u + 2) * (tO + 2))),
        Nat.zero_le (c2 * ((D + 1) * (u + 2) * (tO + 2)))]
    calc T ≤ ((sortL (active u mem ⟨F.toFinset, R.toFinset⟩)).length + 1) * (Q + 3) := hT
      _ ≤ (u + 1) * (Q + 3) := Nat.mul_le_mul_right _ hlen'
      _ ≤ (2 * c2 + 10) * (u + 2) * ((D + 1) * (u + 2) * (tO + 2)) := key
      _ = (2 * c2 + 10) * (u + 2) * (D + 1) * (u + 2) * (tO + 2) := by ring
  · rw [← hD, ← hZ]
    exact hS

end RingCSP.ContSp
