module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.FinShape
public import RingCSP.Space4.SWSpace

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

/-! ### Helpers -/

/-- The other endpoints of the edges at `v` (as a finset). -/
private def ISDeg_nbr {n : ℕ} (E : List (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) :=
  (E.filterMap fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none).toFinset

private theorem ISDeg_mem_nbr {n : ℕ} (E : List (Fin n × Fin n)) (v u : Fin n) :
    u ∈ ISDeg_nbr E v ↔ ∃ e ∈ E, (e.1 = v ∧ e.2 = u) ∨ (e.2 = v ∧ e.1 = u) := by
  unfold ISDeg_nbr
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hu⟩
    refine ⟨e, he, ?_⟩
    by_cases h1 : e.1 = v
    · rw [if_pos h1] at hu
      exact Or.inl ⟨h1, Option.some_injective _ hu⟩
    · rw [if_neg h1] at hu
      by_cases h2 : e.2 = v
      · rw [if_pos h2] at hu
        exact Or.inr ⟨h2, Option.some_injective _ hu⟩
      · rw [if_neg h2] at hu
        exact absurd hu (by simp)
  · rintro ⟨e, he, h | h⟩
    · refine ⟨e, he, ?_⟩
      rw [if_pos h.1, h.2]
    · refine ⟨e, he, ?_⟩
      by_cases h1 : e.1 = v
      · rw [if_pos h1]
        exact congrArg some (h.1.trans (h1.symm.trans h.2))
      · rw [if_neg h1, if_pos h.1, h.2]

private theorem ISDeg_len_filterMap {α β : Type} (f : α → Option β) (p : α → Bool)
    (hp : ∀ e, (f e).isSome → p e = true) (E : List α) :
    (E.filterMap f).length ≤ (E.filter p).length := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases hfe : f e with
    | none =>
      dsimp only
      split_ifs <;> (try simp only [List.length_cons]) <;> omega
    | some b =>
      have hpe : p e = true := hp e (by simp [hfe])
      rw [if_pos hpe, List.length_cons, List.length_cons]
      omega

private theorem ISDeg_card_nbr_le {n : ℕ} (E : List (Fin n × Fin n)) (v : Fin n) :
    (ISDeg_nbr E v).card ≤ edgeDeg E v := by
  unfold ISDeg_nbr edgeDeg
  refine le_trans (List.toFinset_card_le _) ?_
  apply ISDeg_len_filterMap
  intro e he
  by_cases h1 : e.1 = v
  · simp [h1]
  · by_cases h2 : e.2 = v
    · simp [h1, h2]
    · simp [h1, h2] at he

/-- Greedy kernel: a set `U` with `(Δ+1) k ≤ |U|` contains an independent set of size `k`. -/
private theorem ISDeg_kernel {n : ℕ} (E : List (Fin n × Fin n)) (hloop : ∀ ed ∈ E, ed.1 ≠ ed.2)
    (Δ : ℕ) (hdeg : ∀ v, edgeDeg E v ≤ Δ) (k : ℕ) :
    ∀ U : Finset (Fin n), (Δ + 1) * k ≤ U.card →
      ∃ X : Finset (Fin n), X ⊆ U ∧ IndepIn E X ∧ X.card = k := by
  induction k with
  | zero =>
    intro U _
    refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    unfold IndepIn
    intro e _ h
    simp at h
  | succ k ih =>
    intro U hU
    have hpos : 0 < U.card := by nlinarith
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hBcard : (insert v (ISDeg_nbr E v)).card ≤ Δ + 1 := by
      have h1 := Finset.card_insert_le v (ISDeg_nbr E v)
      have h2 := ISDeg_card_nbr_le E v
      have h3 := hdeg v
      omega
    have hsd := Finset.card_le_card_sdiff_add_card (s := U) (t := insert v (ISDeg_nbr E v))
    obtain ⟨X', hX'sub, hX'ind, hX'card⟩ :=
      ih (U \ insert v (ISDeg_nbr E v)) (by nlinarith)
    have hvX' : v ∉ X' := fun hm => by
      have := hX'sub hm
      rw [Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_insert_self _ _)
    refine ⟨insert v X', ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · exact (Finset.mem_sdiff.mp (hX'sub hx)).1
    · unfold IndepIn
      intro e he ⟨h1, h2⟩
      rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
        rcases Finset.mem_insert.mp h2 with h2 | h2
      · exact hloop e he (h1.trans h2.symm)
      · have hmem : e.2 ∈ ISDeg_nbr E v :=
          (ISDeg_mem_nbr E v e.2).mpr ⟨e, he, Or.inl ⟨h1, rfl⟩⟩
        exact (Finset.mem_sdiff.mp (hX'sub h2)).2 (Finset.mem_insert_of_mem hmem)
      · have hmem : e.1 ∈ ISDeg_nbr E v :=
          (ISDeg_mem_nbr E v e.1).mpr ⟨e, he, Or.inr ⟨h2, rfl⟩⟩
        exact (Finset.mem_sdiff.mp (hX'sub h1)).2 (Finset.mem_insert_of_mem hmem)
      · exact hX'ind e he ⟨h1, h2⟩
    · rw [Finset.card_insert_of_notMem hvX', hX'card]

private theorem ISDeg_edgeDeg_cons {n : ℕ} (e : Fin n × Fin n) (E : List (Fin n × Fin n))
    (v : Fin n) :
    edgeDeg (e :: E) v = edgeDeg E v + if (e.1 = v ∨ e.2 = v) then 1 else 0 := by
  unfold edgeDeg
  by_cases h1 : e.1 = v ∨ e.2 = v <;> simp [h1]

/-- Handshake count: `Σ_v deg v = 2|E|` for loopless edge lists. -/
private theorem ISDeg_sum_edgeDeg {n : ℕ} (E : List (Fin n × Fin n))
    (hloop : ∀ ed ∈ E, ed.1 ≠ ed.2) :
    ∑ v, edgeDeg E v = 2 * E.length := by
  induction E with
  | nil => simp [edgeDeg]
  | cons e E ih =>
    have ih' := ih (fun ed hed => hloop ed (by simp [hed]))
    simp only [ISDeg_edgeDeg_cons, Finset.sum_add_distrib, ih']
    have hf : (Finset.univ.filter fun v : Fin n => e.1 = v ∨ e.2 = v) = {e.1, e.2} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | h) <;> simp [h]
    rw [Finset.sum_boole, hf, Finset.card_pair (hloop e (by simp))]
    simp only [List.length_cons]
    omega

private theorem ISDeg_sum_le {n : ℕ} (E : List (Fin n × Fin n)) (hloop : ∀ ed ∈ E, ed.1 ≠ ed.2)
    (Δ : ℕ) (hdeg : ∀ v, edgeDeg E v ≤ Δ) : 2 * E.length ≤ Δ * n := by
  have h1 := ISDeg_sum_edgeDeg E hloop
  have h2 : ∑ v, edgeDeg E v ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum (fun v _ => hdeg v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  rw [h1] at h2
  linarith

private theorem ISDeg_scope_mem {n : ℕ} (E : List (Fin n × Fin n)) (s : Finset (Fin n))
    (hs : s ∈ isScopes E) : s.Nonempty ∧ s.card ≤ 2 := by
  unfold isScopes at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    simp
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
    exact ⟨Finset.insert_nonempty _ _, Finset.card_le_two⟩

private theorem ISDeg_singleton_mem {n : ℕ} (E : List (Fin n × Fin n)) (v : Fin n) :
    ({v} : Finset (Fin n)) ∈ isScopes E :=
  List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

private theorem ISDeg_length {n : ℕ} (E : List (Fin n × Fin n)) :
    (isScopes E).length = n + E.length := by
  simp [isScopes]

private theorem ISDeg_tw_le {n : ℕ} (E : List (Fin n × Fin n)) :
    ((isScopes E).map Finset.card).sum ≤ n + 2 * E.length := by
  unfold isScopes
  rw [List.map_append, List.sum_append]
  have h1 : ((((List.finRange n).map fun v => ({v} : Finset (Fin n)))).map Finset.card).sum = n := by
    simp [List.map_map, Function.comp_def]
  have h2 : ((E.map fun e => ({e.1, e.2} : Finset (Fin n))).map Finset.card).sum ≤ 2 * E.length := by
    have := List.sum_le_length_nsmul ((E.map fun e => ({e.1, e.2} : Finset (Fin n))).map Finset.card) 2
      (by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hs
        exact Finset.card_le_two)
    simpa [mul_comm] using this
  omega

/-- The real rate inequality for the program bound. -/
private theorem ISDeg_exp (c0 K c : ℝ) (L h : ℕ) (hc0 : 0 ≤ c0) (hK : 1 ≤ K) (hcK : c = 2 * c0 * K)
    (hxy : (L : ℝ) ≤ K * h) :
    c0 * (L : ℝ) * ((2 : ℕ) : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ) / Real.sqrt (Real.logb 2 (2 + (L : ℝ)))
      ≤ c * (h : ℝ) / Real.sqrt (Real.logb 2 (2 + (h : ℝ))) := by
  have hb : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one (by norm_num)
  rw [hb]
  have key := rate_le K (L : ℝ) (h : ℝ) hK (Nat.cast_nonneg _) (Nat.cast_nonneg _) hxy
  have hc0' : 0 ≤ 2 * c0 := by linarith
  calc c0 * (L : ℝ) * ((2 : ℕ) : ℝ) * 1 / Real.sqrt (Real.logb 2 (2 + (L : ℝ)))
      = (2 * c0) * ((L : ℝ) / Real.sqrt (Real.logb 2 (2 + (L : ℝ)))) := by
        rw [Nat.cast_ofNat]; ring
    _ ≤ (2 * c0) * (K * ((h : ℝ) / Real.sqrt (Real.logb 2 (2 + (h : ℝ))))) :=
        mul_le_mul_of_nonneg_left key hc0'
    _ = c * (h : ℝ) / Real.sqrt (Real.logb 2 (2 + (h : ℝ))) := by rw [hcK]; ring

/-- Monotonicity of `RComputesWithin` in the bounds. -/
private theorem ISDeg_mono {S : Shape} {A : RAlg} {T Sp T' Sp' : ℝ}
    (h : RComputesWithin A S T Sp) (hT : T ≤ T') (hSp : Sp ≤ Sp') :
    RComputesWithin A S T' Sp' := by
  unfold RComputesWithin RProgWithin at *
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨le_trans h1 hT, fun ins hi i hr => lt_of_lt_of_le (h2 ins hi i hr) hSp, h3⟩

/-- Space bound: `(TW+1)^e ≤ ((Δ+1)^2+1)^e (h+1)^e` when `TW ≤ (Δ+1)^2 h`. -/
private theorem ISDeg_space (a e Δ h TW : ℕ) (hTW : TW ≤ (Δ + 1) * ((Δ + 1) * h)) :
    (a : ℝ) * ((TW : ℝ) + 1) ^ e ≤ ((a * ((Δ + 1) ^ 2 + 1) ^ e : ℕ) : ℝ) * ((h : ℝ) + 1) ^ e := by
  have hnat : a * (TW + 1) ^ e ≤ a * ((Δ + 1) ^ 2 + 1) ^ e * (h + 1) ^ e := by
    have h1 : TW + 1 ≤ ((Δ + 1) ^ 2 + 1) * (h + 1) := by nlinarith
    have h2 : (TW + 1) ^ e ≤ (((Δ + 1) ^ 2 + 1) * (h + 1)) ^ e := Nat.pow_le_pow_left h1 e
    rw [mul_pow] at h2
    rw [mul_assoc]
    exact Nat.mul_le_mul_left a h2
  have hR : ((a * (TW + 1) ^ e : ℕ) : ℝ) ≤ ((a * ((Δ + 1) ^ 2 + 1) ^ e * (h + 1) ^ e : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  push_cast at hR ⊢
  linarith

/-! ### Coefficients -/

private theorem ISDeg_hloc_zip {n : ℕ} (E : List (Fin n × Fin n)) :
    ∀ p ∈ (isScopes E).zip (isVals E), ∀ x x' : Fin n → Bool,
      (∀ v ∈ p.1, x v = x' v) → p.2 x = p.2 x' := by
  intro p hp x x' hx
  unfold isScopes isVals at hp
  rw [List.zip_append (by simp), List.zip_map', List.zip_map'] at hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    have hv := hx v (by simp)
    simp only [hv]
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
    have h1 := hx e.1 (by simp)
    have h2 := hx e.2 (by simp)
    simp only [h1, h2]

private theorem ISDeg_hloc {n : ℕ} (E : List (Fin n × Fin n)) :
    ∀ (j : ℕ) (hj : j < (isScopes E).length) (x x' : Fin n → Bool),
      (∀ v ∈ (isScopes E).get ⟨j, hj⟩, x v = x' v) →
      (isVals E).getD j (fun _ => 1) x = (isVals E).getD j (fun _ => 1) x' := by
  intro j hj x x' hx
  have hlen : (isVals E).length = (isScopes E).length := by simp [isVals, isScopes]
  have hjV : j < (isVals E).length := hlen ▸ hj
  have hjZ : j < ((isScopes E).zip (isVals E)).length := by simp [hlen, hj]
  have hmem := List.getElem_mem (l := (isScopes E).zip (isVals E)) hjZ
  have hdep := ISDeg_hloc_zip E _ hmem x x' (by
    intro v hv
    apply hx v
    simpa [List.get_eq_getElem] using hv)
  rw [List.getD_eq_getElem _ _ hjV]
  simpa using hdep

private theorem ISDeg_prod_getD {n : ℕ} {R : Type} [CommRing R] (P : List ((Fin n → Bool) → R))
    (L : ℕ) (hL : P.length = L) (d : (Fin n → Bool) → R) (x : Fin n → Bool) :
    ∏ j : Fin L, P.getD j d x = (P.map fun f => f x).prod := by
  subst hL
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem <;> simp [List.getD_eq_getElem]

private theorem ISDeg_edge_prod {n : ℕ} {R : Type} [CommRing R] (x : Fin n → Bool)
    (E : List (Fin n × Fin n)) :
    (E.map fun e => if (x e.1 && x e.2) = true then (0 : R) else 1).prod =
      if ∀ e ∈ E, ¬ (x e.1 = true ∧ x e.2 = true) then (1 : R) else 0 := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hbad : x e.1 = true ∧ x e.2 = true
    · have hb : (x e.1 && x e.2) = true := by rw [Bool.and_eq_true]; exact hbad
      rw [if_pos hb, zero_mul, if_neg (fun hh => hh e (by simp) hbad)]
    · have hb : ¬ ((x e.1 && x e.2) = true) := by rw [Bool.and_eq_true]; exact hbad
      rw [if_neg hb, one_mul]
      by_cases hE : ∀ e' ∈ E, ¬ (x e'.1 = true ∧ x e'.2 = true)
      · have hall : ∀ e' ∈ e :: E, ¬ (x e'.1 = true ∧ x e'.2 = true) := by
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact hbad
          · exact hE e' he'
        rw [if_pos hE, if_pos hall]
      · rw [if_neg hE, if_neg (fun hh => hE (fun e' he' => hh e' (List.mem_cons_of_mem _ he')))]

/-- Product of the constraint values at an assignment: `X^{|x|}` times the independence
indicator. -/
private theorem ISDeg_term {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Bool) :
    ∏ j : Fin (isScopes E).length, (isVals E).getD j (fun _ => 1) x =
      (Polynomial.X : Polynomial ℤ) ^ (Finset.univ.filter fun v => x v = true).card *
        (if ∀ e ∈ E, ¬ (x e.1 = true ∧ x e.2 = true) then (1 : Polynomial ℤ) else 0) := by
  have hlen : (isScopes E).length = (isVals E).length := by simp [isVals, isScopes]
  rw [ISDeg_prod_getD (isVals E) (isScopes E).length hlen.symm]
  simp only [isVals, List.map_append, List.prod_append, List.map_map, Function.comp_def]
  rw [← Fin.prod_univ_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    ISDeg_edge_prod]

/-- `IndepIn` sets as the Boolean assignments. -/
private def ISDeg_equiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun v => x v = true
  invFun X := fun v => decide (v ∈ X)
  left_inv x := by
    funext v
    simp
  right_inv X := by
    ext v
    simp

private theorem ISDeg_coeff {n : ℕ} (E : List (Fin n × Fin n)) (k : ℕ) :
    (partitionFn (finShape n (isScopes E)) (Polynomial ℤ)
      (finFns n (isScopes E) (isVals E))).coeff k = (isCount E k : ℤ) := by
  classical
  rw [finShape_partitionFn n (isScopes E) (isVals E) (ISDeg_hloc E)]
  have hcs : ∀ (g : (Fin n → Bool) → Polynomial ℤ),
      (∑ x : Fin n → Bool, g x).coeff k = ∑ x : Fin n → Bool, (g x).coeff k :=
    fun g => map_sum (Polynomial.lcoeff ℤ k) g Finset.univ
  rw [Finset.sum_congr rfl (fun x _ => ISDeg_term E x), hcs]
  have hterm : ∀ x : Fin n → Bool,
      ((Polynomial.X : Polynomial ℤ) ^ (Finset.univ.filter fun v => x v = true).card *
        (if ∀ e ∈ E, ¬ (x e.1 = true ∧ x e.2 = true) then (1 : Polynomial ℤ) else 0)).coeff k =
      if (∀ e ∈ E, ¬ (x e.1 = true ∧ x e.2 = true)) ∧
          (Finset.univ.filter fun v => x v = true).card = k then (1 : ℤ) else 0 := by
    intro x
    by_cases hB : ∀ e ∈ E, ¬ (x e.1 = true ∧ x e.2 = true)
    · rw [if_pos hB, mul_one, Polynomial.coeff_X_pow]
      by_cases hc : (Finset.univ.filter fun v => x v = true).card = k
      · rw [if_pos hc.symm, if_pos ⟨hB, hc⟩]
      · rw [if_neg (fun h => hc h.symm), if_neg (fun h => hc h.2)]
    · rw [if_neg hB, mul_zero, Polynomial.coeff_zero, if_neg (fun h => hB h.1)]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  have hsum : ∑ x : Fin n → Bool,
      (if (∀ e ∈ E, ¬ (x e.1 = true ∧ x e.2 = true)) ∧
          (Finset.univ.filter fun v => x v = true).card = k then (1 : ℤ) else 0) =
      ∑ X : Finset (Fin n), (if IndepIn E X ∧ X.card = k then (1 : ℤ) else 0) := by
    refine Fintype.sum_equiv (ISDeg_equiv n) _ _ (fun x => ?_)
    simp [ISDeg_equiv, IndepIn]
  rw [hsum, Finset.sum_boole]
  unfold isCount
  norm_cast

private theorem ISDeg_isCount_ne {n : ℕ} (E : List (Fin n × Fin n)) (X : Finset (Fin n))
    (hI : IndepIn E X) : isCount E X.card ≠ 0 := by
  classical
  unfold isCount
  exact Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI, rfl⟩)

private theorem ISDeg_decision {n : ℕ} (E : List (Fin n × Fin n)) (h : ℕ) :
    (∃ X : Finset (Fin n), IndepIn E X ∧ h ≤ X.card) ↔ ∃ k, h ≤ k ∧ isCount E k ≠ 0 := by
  classical
  constructor
  · rintro ⟨X, hI, hc⟩
    exact ⟨X.card, hc, ISDeg_isCount_ne E X hI⟩
  · rintro ⟨k, hk, hne⟩
    unfold isCount at hne
    obtain ⟨X, hX⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hX
    exact ⟨X, hX.2.1, by rw [hX.2.2]; exact hk⟩

/-! ### The row -/

/-- The Independent Set row of `tab:further` (maximum degree `Δ`). -/
theorem tabFIndSetDegLogW : TabFIndSetDegLogW := by
  have hB : CorBoundedSpace := RingCSP.Space4.corBoundedSpace
  obtain ⟨c0, hc0, a, ex, A, hA⟩ := hB
  intro Δ
  refine ⟨c0 * ((Δ : ℝ) + 1) * ((Δ : ℝ) + 2),
    mul_pos (mul_pos hc0 (by positivity)) (by positivity), a * ((Δ + 1) ^ 2 + 1) ^ ex, ex, A, ?_⟩
  intro n E h _hh hloop hdeg
  refine ⟨?_, ?_, fun k => ISDeg_coeff E k, ISDeg_decision E h⟩
  · intro hn
    obtain ⟨X, _, hI, hc⟩ := ISDeg_kernel E hloop Δ hdeg h Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
    exact ⟨X, hI, hc⟩
  · intro hn1 hnlt
    have hne : isScopes E ≠ [] := List.ne_nil_of_mem (ISDeg_singleton_mem E ⟨0, hn1⟩)
    have hred : (finShape n (isScopes E)).Reduced :=
      finShape_reduced n (isScopes E) hne (fun s hs => (ISDeg_scope_mem E s hs).1)
        (fun v => ⟨{v}, ISDeg_singleton_mem E v, Finset.mem_singleton_self v⟩)
    have hcard : ∀ k, ((finShape n (isScopes E)).scope k).card ≤ 2 :=
      fun k => (ISDeg_scope_mem E _ (List.get_mem _ _)).2
    have hdom : ∀ x, (finShape n (isScopes E)).dom x ≤ 2 := fun _ => le_refl 2
    have hBd := hA 2 2 (by norm_num) (le_refl 2) (finShape n (isScopes E)) hred hcard hdom
    have h2 : n ≤ (Δ + 1) * h := Nat.le_of_lt hnlt
    have hsum := ISDeg_sum_le E hloop Δ hdeg
    have hm2 : 2 * (isScopes E).length ≤ (Δ + 2) * ((Δ + 1) * h) := by
      rw [ISDeg_length]
      nlinarith [Nat.mul_le_mul_left (Δ + 2) h2]
    have hL : ((isScopes E).length : ℝ) ≤ ((Δ : ℝ) + 1) * ((Δ : ℝ) + 2) / 2 * h := by
      have hm2R : (2 : ℝ) * ((isScopes E).length : ℝ) ≤ ((Δ : ℝ) + 2) * (((Δ : ℝ) + 1) * h) := by
        exact_mod_cast hm2
      nlinarith
    have hK : (1 : ℝ) ≤ ((Δ : ℝ) + 1) * ((Δ : ℝ) + 2) / 2 := by
      have : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
      nlinarith
    refine ISDeg_mono hBd ?_ ?_
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact ISDeg_exp c0 (((Δ : ℝ) + 1) * ((Δ : ℝ) + 2) / 2) (c0 * ((Δ : ℝ) + 1) * ((Δ : ℝ) + 2))
        (isScopes E).length h hc0.le hK (by ring) hL
    · have htw : (finShape n (isScopes E)).totalWidth =
          ((((isScopes E).map Finset.card).sum : ℕ) : ℝ) :=
        finShape_totalWidth n (isScopes E)
      rw [htw]
      have hTWn : ((isScopes E).map Finset.card).sum ≤ (Δ + 1) * ((Δ + 1) * h) := by
        have h3 := ISDeg_tw_le E
        nlinarith [Nat.mul_le_mul_left (Δ + 1) h2]
      exact ISDeg_space a ex Δ h _ hTWn

end RingCSP.SpaceLogW3
