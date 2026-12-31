module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.FinShape
public import RingCSP.Space4.SWSpace

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

theorem DSDeg_filterMap_length_le {α β : Type} (f : α → Option β) (q : α → Bool)
    (l : List α) (hf : ∀ e, f e ≠ none → q e = true) :
    (l.filterMap f).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rcases hfe : f e with _ | b
    · simp only [List.filterMap_cons, hfe, List.filter_cons]
      split_ifs <;> simp_all; omega
    · have hq : q e = true := hf e (by simp [hfe])
      simp only [List.filterMap_cons, hfe, List.filter_cons, hq, ite_true, List.length_cons]
      have := ih
      omega

/-- The closed neighbourhood has at most `edgeDeg + 1` elements. -/
theorem DSDeg_closedNbhd_card {n : ℕ} (E : List (Fin n × Fin n)) (v : Fin n) :
    (closedNbhd E v).card ≤ edgeDeg E v + 1 := by
  unfold closedNbhd edgeDeg
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := List.toFinset_card_le (E.filterMap fun e =>
    if e.1 = v then some e.2 else if e.2 = v then some e.1 else none)
  have h2 := DSDeg_filterMap_length_le (fun e : Fin n × Fin n =>
    if e.1 = v then some e.2 else if e.2 = v then some e.1 else none)
    (fun e => decide (e.1 = v ∨ e.2 = v)) E (by
      intro e he
      simp only [decide_eq_true_eq]
      split_ifs at he with h1 h2
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd rfl he)
  omega

/-- The closed neighbourhood relation is symmetric. -/
theorem DSDeg_closedNbhd_symm {n : ℕ} {E : List (Fin n × Fin n)} {u v : Fin n}
    (h : u ∈ closedNbhd E v) : v ∈ closedNbhd E u := by
  unfold closedNbhd at *
  rw [Finset.mem_insert, List.mem_toFinset, List.mem_filterMap] at h
  rcases h with rfl | ⟨e, he, hfe⟩
  · exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [List.mem_toFinset, List.mem_filterMap]
    refine ⟨e, he, ?_⟩
    split_ifs at hfe with h1 h2
    · obtain rfl := Option.some.inj hfe
      subst h1
      split_ifs with h3 <;> simp_all
    · obtain rfl := Option.some.inj hfe
      subst h2
      split_ifs with h3 <;> simp_all

/-- Each scope of the dominating set encoding is a singleton or a closed neighbourhood. -/
theorem DSDeg_mem_dsScopes {n : ℕ} (E : List (Fin n × Fin n)) (s : Finset (Fin n))
    (hs : s ∈ dsScopes E) : (∃ v, s = {v}) ∨ ∃ v, s = closedNbhd E v := by
  unfold dsScopes at hs
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs
  rcases hs with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, rfl⟩

theorem DSDeg_scope_card {n : ℕ} (E : List (Fin n × Fin n)) (Δ : ℕ) (hdeg : ∀ v, edgeDeg E v ≤ Δ)
    (s : Finset (Fin n)) (hs : s ∈ dsScopes E) : s.card ≤ Δ + 1 := by
  rcases DSDeg_mem_dsScopes E s hs with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · simp
  · have := DSDeg_closedNbhd_card E v
    have := hdeg v
    omega

theorem DSDeg_nonempty_scope {n : ℕ} (E : List (Fin n × Fin n)) (s : Finset (Fin n))
    (hs : s ∈ dsScopes E) : s.Nonempty := by
  rcases DSDeg_mem_dsScopes E s hs with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact Finset.singleton_nonempty v
  · exact ⟨v, Finset.mem_insert_self _ _⟩

theorem DSDeg_kernel {n : ℕ} (E : List (Fin n × Fin n)) (Δ : ℕ) (hdeg : ∀ v, edgeDeg E v ≤ Δ)
    (X : Finset (Fin n)) (hD : DomIn E X) : n ≤ (Δ + 1) * X.card := by
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ X.biUnion (closedNbhd E) := by
    intro w _
    obtain ⟨u, hu, huX⟩ := hD w
    exact Finset.mem_biUnion.mpr ⟨u, huX, DSDeg_closedNbhd_symm hu⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := X) (t := closedNbhd E)
  have h3 : ∑ u ∈ X, (closedNbhd E u).card ≤ ∑ _u ∈ X, (Δ + 1) :=
    Finset.sum_le_sum fun u _ => by
      have := DSDeg_closedNbhd_card E u
      have := hdeg u
      omega
  have hu : n ≤ (X.biUnion (closedNbhd E)).card := by simpa using h1
  exact hu.trans (h2.trans (h3.trans (le_of_eq (by simp [mul_comm]))))

theorem DSDeg_length {n : ℕ} (E : List (Fin n × Fin n)) : (dsScopes E).length = n + n := by
  simp [dsScopes]

/-- Indexing a concatenation in its left part. -/
theorem DSDeg_get_left {α : Type} (A B L : List α) (hL : L = A ++ B) (j : ℕ) (hj : j < L.length)
    (hjA : j < A.length) : L.get ⟨j, hj⟩ = A.get ⟨j, hjA⟩ := by
  subst hL
  simp [List.getElem_append_left, hjA]

/-- Indexing a concatenation in its right part. -/
theorem DSDeg_get_right {α : Type} (A B L : List α) (hL : L = A ++ B) (j : ℕ) (hj : j < L.length)
    (hjA : A.length ≤ j) (hjB : j - A.length < B.length) :
    L.get ⟨j, hj⟩ = B.get ⟨j - A.length, hjB⟩ := by
  subst hL
  simp [List.getElem_append_right, hjA]

theorem DSDeg_scope_fst {n : ℕ} (E : List (Fin n × Fin n)) (j : ℕ) (hj : j < (dsScopes E).length)
    (hj1 : j < n) : (dsScopes E).get ⟨j, hj⟩ = {⟨j, hj1⟩} := by
  rw [DSDeg_get_left ((List.finRange n).map (fun v => ({v} : Finset (Fin n))))
    ((List.finRange n).map (closedNbhd E)) (dsScopes E) rfl j hj (by simp; omega)]
  simp

theorem DSDeg_scope_snd {n : ℕ} (E : List (Fin n × Fin n)) (j : ℕ) (hj : j < (dsScopes E).length)
    (hj1 : n ≤ j) (hjB : j - n < n) :
    (dsScopes E).get ⟨j, hj⟩ = closedNbhd E ⟨j - n, hjB⟩ := by
  rw [DSDeg_get_right ((List.finRange n).map (fun v => ({v} : Finset (Fin n))))
    ((List.finRange n).map (closedNbhd E)) (dsScopes E) rfl j hj (by simp; omega)
    (by simp; omega)]
  simp

theorem DSDeg_getD_left {α : Type} (A B L : List α) (d : α) (hL : L = A ++ B) (j : ℕ)
    (hjA : j < A.length) : L.getD j d = A.getD j d := by
  subst hL
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hjA]

theorem DSDeg_getD_right {α : Type} (A B L : List α) (d : α) (hL : L = A ++ B) (j : ℕ)
    (hjA : A.length ≤ j) : L.getD j d = B.getD (j - A.length) d := by
  subst hL
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hjA]

theorem DSDeg_getD_fst {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Bool) (v : Fin n) :
    (dsVals E).getD (v : ℕ) (fun _ => 1) x = if x v then Polynomial.X else 1 := by
  rw [DSDeg_getD_left ((List.finRange n).map (fun v (x : Fin n → Bool) => if x v then (Polynomial.X : Polynomial ℤ) else 1))
    ((List.finRange n).map (fun v (x : Fin n → Bool) =>
      if ∃ u ∈ closedNbhd E v, x u = true then (1 : Polynomial ℤ) else 0)) (dsVals E) _ rfl v
    (by simp)]
  simp [List.getD_eq_getElem?_getD]

theorem DSDeg_getD_snd {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Bool) (v : Fin n) :
    (dsVals E).getD (n + (v : ℕ)) (fun _ => 1) x =
      if ∃ u ∈ closedNbhd E v, x u = true then 1 else 0 := by
  rw [DSDeg_getD_right ((List.finRange n).map (fun v (x : Fin n → Bool) => if x v then (Polynomial.X : Polynomial ℤ) else 1))
    ((List.finRange n).map (fun v (x : Fin n → Bool) =>
      if ∃ u ∈ closedNbhd E v, x u = true then (1 : Polynomial ℤ) else 0)) (dsVals E) _ rfl _
    (by simp)]
  simp [List.getD_eq_getElem?_getD]

theorem DSDeg_hloc {n : ℕ} (E : List (Fin n × Fin n)) (j : ℕ) (hj : j < (dsScopes E).length)
    (x x' : Fin n → Bool) (hv : ∀ v ∈ (dsScopes E).get ⟨j, hj⟩, x v = x' v) :
    (dsVals E).getD j (fun _ => 1) x = (dsVals E).getD j (fun _ => 1) x' := by
  rw [DSDeg_length] at hj
  rcases lt_or_ge j n with hj1 | hj1
  · rw [DSDeg_scope_fst E j (by rw [DSDeg_length]; omega) hj1] at hv
    have hx : x ⟨j, hj1⟩ = x' ⟨j, hj1⟩ := hv _ (Finset.mem_singleton_self _)
    have e1 := DSDeg_getD_fst E x ⟨j, hj1⟩
    have e2 := DSDeg_getD_fst E x' ⟨j, hj1⟩
    simp only at e1 e2
    rw [e1, e2, hx]
  · have hjB : j - n < n := by omega
    rw [DSDeg_scope_snd E j (by rw [DSDeg_length]; omega) hj1 hjB] at hv
    have e1 := DSDeg_getD_snd E x ⟨j - n, hjB⟩
    have e2 := DSDeg_getD_snd E x' ⟨j - n, hjB⟩
    rw [show n + ((⟨j - n, hjB⟩ : Fin n) : ℕ) = j by simp; omega] at e1 e2
    have hiff : (∃ u ∈ closedNbhd E ⟨j - n, hjB⟩, x u = true) ↔
        (∃ u ∈ closedNbhd E ⟨j - n, hjB⟩, x' u = true) := by
      constructor
      · rintro ⟨u, hu, h⟩
        exact ⟨u, hu, by rw [← hv u hu]; exact h⟩
      · rintro ⟨u, hu, h⟩
        exact ⟨u, hu, by rw [hv u hu]; exact h⟩
    rw [e1, e2]
    simp only [hiff]

theorem DSDeg_prod {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Bool) :
    ∏ j : Fin (dsScopes E).length, (dsVals E).getD (j : ℕ) (fun _ => 1) x =
      (∏ v : Fin n, (if x v then (Polynomial.X : Polynomial ℤ) else 1)) *
        ∏ v : Fin n, (if ∃ u ∈ closedNbhd E v, x u = true then (1 : Polynomial ℤ) else 0) := by
  have hA : ∏ j ∈ Finset.range n, (dsVals E).getD j (fun _ => 1) x =
      ∏ v : Fin n, (if x v then (Polynomial.X : Polynomial ℤ) else 1) :=
    (Fin.prod_univ_eq_prod_range (fun j => (dsVals E).getD j (fun _ => 1) x) n).symm.trans
      (Finset.prod_congr rfl fun v _ => DSDeg_getD_fst E x v)
  have hB : ∏ j ∈ Finset.range n, (dsVals E).getD (n + j) (fun _ => 1) x =
      ∏ v : Fin n, (if ∃ u ∈ closedNbhd E v, x u = true then (1 : Polynomial ℤ) else 0) :=
    (Fin.prod_univ_eq_prod_range (fun j => (dsVals E).getD (n + j) (fun _ => 1) x) n).symm.trans
      (Finset.prod_congr rfl fun v _ => DSDeg_getD_snd E x v)
  rw [Fin.prod_univ_eq_prod_range (fun j => (dsVals E).getD j (fun _ => 1) x) (dsScopes E).length,
    DSDeg_length, Finset.prod_range_add, hA, hB]

theorem DSDeg_partition {n : ℕ} (E : List (Fin n × Fin n)) :
    partitionFn (finShape n (dsScopes E)) (Polynomial ℤ) (finFns n (dsScopes E) (dsVals E)) =
      ∑ x : Fin n → Bool, if (∀ v, ∃ u ∈ closedNbhd E v, x u = true) then
        (Polynomial.X : Polynomial ℤ) ^ (Finset.univ.filter fun v => x v = true).card else 0 := by
  rw [finShape_partitionFn n (dsScopes E) (dsVals E)
    (fun j hj x x' hv => DSDeg_hloc E j hj x x' hv)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [DSDeg_prod E x]
  have h1 : ∏ v : Fin n, (if x v then (Polynomial.X : Polynomial ℤ) else 1) =
      (Polynomial.X : Polynomial ℤ) ^ (Finset.univ.filter fun v => x v = true).card := by
    simp [Finset.prod_ite, Finset.prod_const]
  have h2 : ∏ v : Fin n, (if ∃ u ∈ closedNbhd E v, x u = true then (1 : Polynomial ℤ) else 0) =
      if (∀ v, ∃ u ∈ closedNbhd E v, x u = true) then 1 else 0 := by
    by_cases hP : (∀ v, ∃ u ∈ closedNbhd E v, x u = true)
    · rw [if_pos hP]
      exact Finset.prod_eq_one fun v _ => if_pos (hP v)
    · rw [if_neg hP]
      obtain ⟨v, hv⟩ := not_forall.mp hP
      exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)
  rw [h1, h2]
  split_ifs <;> simp

theorem DSDeg_coeff_term (P : Prop) [Decidable P] (c k : ℕ) :
    ((if P then (Polynomial.X : Polynomial ℤ) ^ c else 0)).coeff k =
      if (P ∧ c = k) then 1 else 0 := by
  by_cases hP : P <;> by_cases hck : c = k <;>
    simp [hP, hck, Polynomial.coeff_X_pow, eq_comm]

open Classical in
theorem DSDeg_count_eq {n : ℕ} (E : List (Fin n × Fin n)) (k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool =>
      (∀ v, ∃ u ∈ closedNbhd E v, x u = true) ∧
        (Finset.univ.filter fun v => x v = true).card = k).card =
      (Finset.univ.filter fun X : Finset (Fin n) => DomIn E X ∧ X.card = k).card := by
  refine Finset.card_bij' (fun x _ => Finset.univ.filter fun v => x v = true)
    (fun X _ => fun v => decide (v ∈ X)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨fun v => ?_, hx.2⟩
    obtain ⟨u, hu, hxu⟩ := hx.1 v
    exact ⟨u, hu, by simpa using hxu⟩
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    refine ⟨fun v => ?_, ?_⟩
    · obtain ⟨u, hu, huX⟩ := hX.1 v
      exact ⟨u, hu, by simpa using huX⟩
    · have hset : Finset.univ.filter (fun v => decide (v ∈ X) = true) = X := by
        ext v; simp
      rw [hset, hX.2]
  · intro x _
    funext v
    cases h : x v <;> simp [h]
  · intro X _
    ext v
    simp

open Classical in
theorem DSDeg_coeff {n : ℕ} (E : List (Fin n × Fin n)) (k : ℕ) :
    (partitionFn (finShape n (dsScopes E)) (Polynomial ℤ)
      (finFns n (dsScopes E) (dsVals E))).coeff k = (dsCount E k : ℤ) := by
  rw [DSDeg_partition, Polynomial.finsetSum_coeff]
  simp only [DSDeg_coeff_term]
  rw [Finset.sum_boole]
  unfold dsCount
  rw [DSDeg_count_eq E k]

open Classical in
theorem DSDeg_decide {n : ℕ} (E : List (Fin n × Fin n)) (h : ℕ) :
    (∃ X : Finset (Fin n), DomIn E X ∧ X.card ≤ h) ↔ ∃ k, k ≤ h ∧ dsCount E k ≠ 0 := by
  constructor
  · rintro ⟨X, hX, hc⟩
    refine ⟨X.card, hc, ?_⟩
    unfold dsCount
    exact Nat.pos_iff_ne_zero.mp (Finset.card_pos.mpr
      ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX, rfl⟩⟩)
  · rintro ⟨k, hk, hne⟩
    unfold dsCount at hne
    obtain ⟨X, hX⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hX
    exact ⟨X, hX.2.1, by rw [hX.2.2]; exact hk⟩

theorem DSDeg_mono {A : RAlg} {S : Shape} {T Sp T' Sp' : ℝ} (h : RComputesWithin A S T Sp)
    (hT : T ≤ T') (hSp : Sp ≤ Sp') : RComputesWithin A S T' Sp' := by
  unfold RComputesWithin RProgWithin at *
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.trans hT, fun ins hins i hi => lt_of_lt_of_le (h2 ins hins i hi) hSp, h3⟩

theorem DSDeg_time_exp (c' : ℝ) (hc' : 0 < c') (Δ n h : ℕ) (hn : n ≤ (Δ + 1) * h) :
    c' * ((n + n : ℕ) : ℝ) * (((Δ + 1 : ℕ)) : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ) /
        Real.sqrt (Real.logb 2 (2 + ((n + n : ℕ) : ℝ))) ≤
      2 * ((Δ : ℝ) + 1) ^ 2 * c' * (h : ℝ) / Real.sqrt (Real.logb 2 (2 + (h : ℝ))) := by
  have hl : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one (by norm_num)
  have hn' : ((n + n : ℕ) : ℝ) ≤ 2 * ((Δ : ℝ) + 1) * (h : ℝ) := by
    have : (n : ℝ) ≤ ((Δ : ℝ) + 1) * (h : ℝ) := by exact_mod_cast hn
    push_cast
    nlinarith
  have hK := rate_le (2 * ((Δ : ℝ) + 1)) ((n + n : ℕ) : ℝ) (h : ℝ) (by
      have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
      nlinarith) (by positivity) (by positivity) hn'
  have hpos : (0 : ℝ) ≤ c' * ((Δ : ℝ) + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hK hpos
  rw [hl]
  calc c' * ((n + n : ℕ) : ℝ) * (((Δ + 1 : ℕ)) : ℝ) * 1 /
        Real.sqrt (Real.logb 2 (2 + ((n + n : ℕ) : ℝ)))
      = (c' * ((Δ : ℝ) + 1)) * (((n + n : ℕ) : ℝ) /
        Real.sqrt (Real.logb 2 (2 + ((n + n : ℕ) : ℝ)))) := by
        push_cast; ring
    _ ≤ (c' * ((Δ : ℝ) + 1)) * (2 * ((Δ : ℝ) + 1) *
        ((h : ℝ) / Real.sqrt (Real.logb 2 (2 + (h : ℝ))))) := hmul
    _ = 2 * ((Δ : ℝ) + 1) ^ 2 * c' * (h : ℝ) / Real.sqrt (Real.logb 2 (2 + (h : ℝ))) := by
        ring

theorem DSDeg_space (a' : ℝ) (ha : 0 ≤ a') (e Δ n h : ℕ) (E : List (Fin n × Fin n))
    (hdeg : ∀ v, edgeDeg E v ≤ Δ) (hn : n ≤ (Δ + 1) * h) :
    a' * ((finShape n (dsScopes E)).totalWidth + 1) ^ e ≤
      (a' * (2 * ((Δ : ℝ) + 1) ^ 2) ^ e) * ((h : ℝ) + 1) ^ e := by
  rw [finShape_totalWidth]
  have hs : ((dsScopes E).map Finset.card).sum ≤ (dsScopes E).length * (Δ + 1) := by
    have := List.sum_le_length_nsmul ((dsScopes E).map Finset.card) (Δ + 1) (by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact DSDeg_scope_card E Δ hdeg s hs)
    simpa [List.length_map, smul_eq_mul] using this
  rw [DSDeg_length] at hs
  obtain ⟨S, hSdef⟩ : ∃ S, S = ((dsScopes E).map Finset.card).sum := ⟨_, rfl⟩
  rw [← hSdef] at hs ⊢
  have hsR : (S : ℝ) ≤ 2 * (n : ℝ) * ((Δ : ℝ) + 1) := by
    have h5 : (S : ℝ) ≤ (((n + n) * (Δ + 1) : ℕ) : ℝ) := by exact_mod_cast hs
    have h6 : (((n + n) * (Δ + 1) : ℕ) : ℝ) = 2 * (n : ℝ) * ((Δ : ℝ) + 1) := by
      push_cast; ring
    linarith
  have hnR : (n : ℝ) ≤ ((Δ : ℝ) + 1) * (h : ℝ) := by exact_mod_cast hn
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have hK1 : 1 ≤ 2 * ((Δ : ℝ) + 1) ^ 2 := by nlinarith
  have hbase : (S : ℝ) + 1 ≤
      (2 * ((Δ : ℝ) + 1) ^ 2) * ((h : ℝ) + 1) := by
    nlinarith
  have hpow : ((S : ℝ) + 1) ^ e ≤
      ((2 * ((Δ : ℝ) + 1) ^ 2) * ((h : ℝ) + 1)) ^ e :=
    pow_le_pow_left₀ (by positivity) hbase e
  rw [mul_pow] at hpow
  calc a' * ((S : ℝ) + 1) ^ e ≤ a' * ((2 * ((Δ : ℝ) + 1) ^ 2) ^ e * ((h : ℝ) + 1) ^ e) :=
        mul_le_mul_of_nonneg_left hpow ha
    _ = (a' * (2 * ((Δ : ℝ) + 1) ^ 2) ^ e) * ((h : ℝ) + 1) ^ e := by ring

/-- The Dominating Set row of `tab:further` (maximum degree `Δ`). -/
theorem tabFDomSetDegLogW : TabFDomSetDegLogW := by
  intro Δ
  obtain ⟨c', hc', a', e', A, hcor⟩ := RingCSP.Space4.corBoundedSpace
  refine ⟨2 * ((Δ : ℝ) + 1) ^ 2 * c', by positivity, a' * (2 * (Δ + 1) ^ 2) ^ e', e', A, ?_⟩
  intro n E h hh hloop hdeg
  refine ⟨fun hlt X hX => ?_, fun h1 h2 => ?_, fun k => DSDeg_coeff E k, DSDeg_decide E h⟩
  · have hk := DSDeg_kernel E Δ hdeg X hX
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul_left (Δ + 1) hc
    exact absurd (hk.trans this) (not_le.mpr hlt)
  · have hne : dsScopes E ≠ [] := by
      intro h0
      have := DSDeg_length E
      rw [h0] at this
      simp at this
      omega
    have hred : (finShape n (dsScopes E)).Reduced :=
      finShape_reduced n _ hne (fun s hs => DSDeg_nonempty_scope E s hs) (fun v =>
        ⟨{v}, List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩),
          Finset.mem_singleton_self v⟩)
    have hcard : ∀ k, ((finShape n (dsScopes E)).scope k).card ≤ Δ + 1 := fun k =>
      DSDeg_scope_card E Δ hdeg _ (List.get_mem _ _)
    have hdom : ∀ x, (finShape n (dsScopes E)).dom x ≤ 2 := fun x => le_refl 2
    have ht := hcor (Δ + 1) 2 (by omega) (le_refl 2) (finShape n (dsScopes E)) hred hcard hdom
    refine DSDeg_mono ht ?_ ?_
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hm : (finShape n (dsScopes E)).m = n + n := DSDeg_length E
      rw [hm]
      exact DSDeg_time_exp c' hc' Δ n h h2
    · push_cast
      exact DSDeg_space (a' : ℝ) (by positivity) e' Δ n h E hdeg h2

end RingCSP.SpaceLogW3
