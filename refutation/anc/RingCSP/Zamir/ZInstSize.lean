module

public import RingCSP.Zamir.ZInstSets
public import RingCSP.Zamir.ZStateSize
public import RingCSP.Zamir.ZSBounds

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

private theorem ZInstSize_sum_bound {α : Type} (S : List α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ S, f x ≤ k) : (S.map f).sum ≤ S.length * k := by
  have := List.sum_le_length_nsmul (S.map f) k (by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact h x hx)
  simpa [smul_eq_mul] using this

private theorem ZInstSize_encNat_len (x : ℕ) : (encNat x).length = 2 * Nat.size x + 1 := by
  simp [encNat, Nat.size_eq_bits_len]; ring

private theorem ZInstSize_len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp [encNats]
  | cons a l ih =>
    have h1 : (encNats (a :: l)).length = (encNat a).length + (encNats l).length := by
      simp [encNats, List.flatMap_cons]
    have h2 : 1 ≤ (encNat a).length := by rw [ZInstSize_encNat_len]; omega
    simp only [List.length_cons]; omega

private theorem ZInstSize_encNats_len_le (l : List ℕ) (V : ℕ) (h : ∀ y ∈ l, Nat.size y ≤ V) :
    (encNats l).length ≤ l.length * (2 * V + 1) := by
  unfold encNats
  rw [List.length_flatMap]
  have key := ZInstSize_sum_bound l (fun y => (encNat y).length) (2 * V + 1) (by
    intro y hy
    rw [ZInstSize_encNat_len]
    have := h y hy
    omega)
  simpa using key

private theorem ZInstSize_size_add (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  apply Nat.size_le.2
  have ha : a < 2 ^ Nat.size a := Nat.lt_size_self a
  have hb : b < 2 ^ Nat.size b := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (Nat.size a + Nat.size b + 1) = 2 * 2 ^ (Nat.size a + Nat.size b) := by
    rw [pow_succ]; ring
  omega

private theorem ZInstSize_size_le_self (y : ℕ) : Nat.size y ≤ y :=
  Nat.size_le.2 Nat.lt_two_pow_self

private theorem ZInstSize_sum_range {α : Type} (es : List α) (g : α → ℕ) (d : α) :
    ((List.range es.length).map fun i => g (es.getD i d)).sum = (es.map g).sum := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.sum_cons, Function.comp_def, List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]

private theorem ZInstSize_map_sum_le {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem ZInstSize_edges_len (es : List (ℕ × ℕ × List (ℕ × ℕ))) :
    (es.map fun e => e.2.2.length).sum ≤
      ((es.map fun e => [e.1, e.2.1, e.2.2.length] ++
        e.2.2.flatMap fun p => [p.1, p.2]).flatten).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h2 : (e.2.2.flatMap fun p => [p.1, p.2]).length = 2 * e.2.2.length := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil, h2]
    omega

/-- The numbers of the description of an instance. -/
private theorem ZInstSize_nats_eq (t : LECT) (r r' : List ℕ) :
    (zInst t r r').nats = [zN t r, zMw t + zW t, (zAll t r r').length] ++
      ((((zAll t r r').map Prod.fst).map fun F => F.length :: F).flatten ++
        (zAll t r r').map Prod.snd) := by
  simp [zInst, zInstT, toSC, SCInst.nats]

private theorem ZInstSize_nats_mem (t : LECT) (r r' : List ℕ) (y : ℕ)
    (hy : y ∈ (zInst t r r').nats) :
    y = zN t r ∨ y = zMw t + zW t ∨ y = (zAll t r r').length ∨
      ∃ z ∈ zAll t r r', z.1.length = y ∨ y ∈ z.1 ∨ z.2 = y := by
  rw [ZInstSize_nats_eq] at hy
  rcases List.mem_append.1 hy with hy | hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨l, hl, hyl⟩ := List.mem_flatten.1 hy
      obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hl
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hF
      refine Or.inr (Or.inr (Or.inr ⟨z, hz, ?_⟩))
      rcases List.mem_cons.1 hyl with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr rfl)⟩))

private theorem ZInstSize_nats_len (t : LECT) (r r' : List ℕ)
    (hb : ∀ z ∈ zAll t r r', z.1.length ≤ 3) :
    (zInst t r r').nats.length ≤ 3 + 5 * (zAll t r r').length := by
  rw [ZInstSize_nats_eq]
  have hF : ((((zAll t r r').map Prod.fst).map fun F => F.length :: F).flatten).length ≤
      (zAll t r r').length * 4 := by
    rw [List.length_flatten, List.map_map]
    have := ZInstSize_sum_bound (zAll t r r') (fun z => (z.1.length :: z.1).length) 4
      (fun z hz => by simp; have := hb z hz; omega)
    simpa [Function.comp_def] using this
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

private theorem ZInstSize_entries_len (I : LECInst) (r r' : List ℕ) :
    (zEntrySets (ofLEC I) r r').length ≤ (encNats I.nats).length := by
  unfold zEntrySets
  rw [List.length_flatMap]
  refine le_trans (ZInstSize_map_sum_le _ _ (fun i => (zEdge (ofLEC I) i).2.2.length) ?_) ?_
  · intro i _
    exact List.length_filterMap_le _ _
  · have e1 := ZInstSize_sum_range I.edges (fun e => e.2.2.length) (0, 0, [])
    have e2 := ZInstSize_edges_len I.edges
    have e3 := ZInstSize_len_le_enc I.nats
    have e5 : ((I.edges.map fun e => [e.1, e.2.1, e.2.2.length] ++
        e.2.2.flatMap fun p => [p.1, p.2]).flatten).length ≤ I.nats.length := by
      simp only [LECInst.nats, List.length_append, List.length_cons, List.length_nil]
      omega
    exact le_trans (le_of_eq e1) (le_trans e2 (le_trans e5 e3))

private theorem ZInstSize_all_len (t : LECT) (r r' : List ℕ) :
    (zAll t r r').length = (zEntrySets t r r').length + zR t (zEs r) * zS4 t (zEs r) + zPad := by
  unfold zAll zPairSets zPadSets
  simp [List.length_flatMap, List.map_const', List.sum_replicate]
  ring

private theorem ZInstSize_mem_all (I : LECInst) (hI : I.WellFormed) (r r' : List ℕ)
    (hlen : (zEs r).length = zBm (zm (ofLEC I))) :
    ∀ z ∈ zAll (ofLEC I) r r', z.1.length ≤ 3 ∧ (∀ u ∈ z.1, u < zN (ofLEC I) r) ∧
      z.2 ≤ zMw (ofLEC I) + zW (ofLEC I) := by
  intro z hz
  have hzN : zN (ofLEC I) r = zR (ofLEC I) (zEs r) + zm (ofLEC I) + zS4 (ofLEC I) (zEs r) + zPad :=
    rfl
  have hmz : zm (ofLEC I) = I.m := rfl
  have hpad : zPad = 2 ^ 81 := rfl
  unfold zAll at hz
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · unfold zEntrySets at hz
      obtain ⟨i, hi, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨p, hp, hz⟩ := List.mem_filterMap.mp hz
      by_cases hc : zHash (ofLEC I) r r' (Nat.pair (zEdge (ofLEC I) i).1 p.1) =
          zHash (ofLEC I) r r' (Nat.pair (zEdge (ofLEC I) i).2.1 p.1)
      · simp [hc] at hz
      · simp [hc] at hz
        subst hz
        have hi' : i < I.m := List.mem_range.mp hi
        have hedge : zEdge (ofLEC I) i ∈ I.edges := by
          have e : zEdge (ofLEC I) i = I.edges[i] := List.getD_eq_getElem _ _ hi'
          rw [e]
          exact List.getElem_mem _
        have hpW : p.2 ≤ zW (ofLEC I) := (hI _ hedge).2.2.2 p hp
        have hb := (zHash_lt (ofLEC I) r r' hlen (Nat.pair (zEdge (ofLEC I) i).1 p.1)).2
        have hb' := (zHash_lt (ofLEC I) r r' hlen (Nat.pair (zEdge (ofLEC I) i).2.1 p.1)).2
        refine ⟨by simp, ?_, Nat.add_le_add_left hpW _⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · omega
        · omega
        · omega
    · unfold zPairSets at hz
      obtain ⟨j, hj, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨l, hl, hz⟩ := List.mem_map.mp hz
      subst hz
      have hj' : j < zR (ofLEC I) (zEs r) := List.mem_range.mp hj
      have hl' : l < zS4 (ofLEC I) (zEs r) := List.mem_range.mp hl
      refine ⟨by simp, ?_, Nat.le_add_right _ _⟩
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · omega
      · omega
  · unfold zPadSets at hz
    obtain ⟨k, hk, hz⟩ := List.mem_map.mp hz
    subst hz
    have hk' : k < zPad := List.mem_range.mp hk
    refine ⟨by simp, ?_, Nat.zero_le _⟩
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    omega

/-- Arithmetic of the universe size. -/
private theorem ZInstSize_n_arith (m s S4 B L : ℕ) (hs : 1 ≤ s) (hB : B ≤ 2 * m + 1)
    (hL : L = B + 8 * m + 16 * s * m) (hS : S4 ≤ L) :
    2 * m + S4 + m + S4 + 2 ^ 81 ≤ 2 ^ 82 * (m + 1) * s + 2 ^ 82 := by
  subst hL
  have h1 : 1 * m ≤ s * m := Nat.mul_le_mul_right m hs
  have h2 : 0 ≤ s * m := Nat.zero_le _
  linarith

/-- Arithmetic of the budget `Λ`. -/
private theorem ZInstSize_lam_arith (m M s B L : ℕ) (hm : m ≤ M) (hM1 : 1 ≤ M)
    (hs : s ≤ 5 * M) (hB : B ≤ 2 * m + 1) (hL : L = B + 8 * m + 16 * s * m) :
    L ≤ 100 * (M * M) := by
  subst hL
  have h1 : s * m ≤ 5 * M * M := Nat.mul_le_mul hs hm
  have h2 : M ≤ M * M := Nat.le_mul_self M
  linarith

/-- Arithmetic of the set count. -/
private theorem ZInstSize_card_arith (E P M Q : ℕ) (hE : E ≤ M) (hMQ : M ≤ Q) (hQ1 : 1 ≤ Q)
    (hP : P ≤ 10200 * Q) : E + P + 2 ^ 81 ≤ 2 ^ 82 * Q := by
  have h1 : 2 ^ 81 * 1 ≤ 2 ^ 81 * Q := Nat.mul_le_mul_left _ hQ1
  linarith

/-- The instances of kept profiles: universe `O(m s)` and encoding polynomial in `m + |input|`. -/
theorem zInst_size : ∃ C : ℕ, ∀ I : LECInst, I.WellFormed →
    ∀ r ∈ boundedLists (outB (ofLEC I)), zGood (ofLEC I) r = true → ∀ r' : List ℕ,
      (zInst (ofLEC I) r r').n ≤ 2 ^ 82 * (I.m + 1) * zSm I.m + 2 ^ 82 ∧
      (encNats (zInst (ofLEC I) r r').nats).length ≤ C * (I.m + (encNats I.nats).length + 1) ^ C := by
  refine ⟨2 ^ 200, fun I hI r hr hg r' => ?_⟩
  have hlen : (zEs r).length = zBm (zm (ofLEC I)) := (outB_mem _ r hr).2.1
  have hmz : zm (ofLEC I) = I.m := rfl
  have hS4 : zS4 (ofLEC I) (zEs r) ≤ zLamm (zm (ofLEC I)) := by simpa [zGood] using hg
  rw [hmz] at hS4
  have hNz : zN (ofLEC I) r = 2 * I.m + zS4 (ofLEC I) (zEs r) + I.m + zS4 (ofLEC I) (zEs r) + 2 ^ 81 :=
    rfl
  have hsP : 1 ≤ zSm I.m := by have := (zSm_spec I.m).1; omega
  have hsM : zSm I.m ≤ I.m + 5 := by
    have h1 : zSm I.m ≤ zLg I.m + 1 := by
      unfold zSm
      have := List.length_filter_le (fun k => decide (k ^ 4 ≤ zLg I.m))
        (List.range (zLg I.m + 1))
      simpa using this
    have h2 : zLg I.m ≤ I.m + 4 := by
      unfold zLg
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := I.m + 4))
      omega
    omega
  have hBz : zBm I.m ≤ 2 * I.m + 1 := by
    unfold zBm
    have := Nat.div_le_self (2 * I.m) (zSm I.m)
    omega
  have hLz : zLamm I.m = zBm I.m + 8 * I.m + 16 * zSm I.m * I.m := rfl
  have hn : zN (ofLEC I) r ≤ 2 ^ 82 * (I.m + 1) * zSm I.m + 2 ^ 82 :=
    by rw [hNz]; exact ZInstSize_n_arith I.m (zSm I.m) _ _ _ hsP hBz hLz hS4
  refine ⟨by rw [zInst_n]; exact hn, ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (encNats I.nats).length := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = I.m + x + 1 := ⟨_, rfl⟩
  rw [← hx, ← hM]
  have hMm : I.m + 1 ≤ M := by omega
  have hxM : x ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hMM : M ≤ M * M := Nat.le_mul_self M
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = M * M * (M * M) := ⟨_, rfl⟩
  have hMMQ : M * M ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hM1 hM1)
  have hMQ : M ≤ Q := le_trans hMM hMMQ
  have hQ1 : 1 ≤ Q := le_trans hM1 hMQ
  have hsM' : zSm I.m ≤ 5 * M := by omega
  have hS4' : zS4 (ofLEC I) (zEs r) ≤ 100 * (M * M) :=
    le_trans hS4 (ZInstSize_lam_arith I.m M (zSm I.m) (zBm I.m) _ (by omega) hM1 hsM' hBz hLz)
  have hR : zR (ofLEC I) (zEs r) ≤ 102 * (M * M) := by
    have e : zR (ofLEC I) (zEs r) = 2 * I.m + zS4 (ofLEC I) (zEs r) := rfl
    rw [e]; omega
  have hpairs : zR (ofLEC I) (zEs r) * zS4 (ofLEC I) (zEs r) ≤ 10200 * Q := by
    calc zR (ofLEC I) (zEs r) * zS4 (ofLEC I) (zEs r) ≤ (102 * (M * M)) * (100 * (M * M)) :=
          Nat.mul_le_mul hR hS4'
      _ = 10200 * Q := by rw [hQ]; ring
  have hcard : (zAll (ofLEC I) r r').length ≤ 2 ^ 82 * Q := by
    have hE := ZInstSize_entries_len I r r'
    rw [← hx] at hE
    have hpad : zPad = 2 ^ 81 := rfl
    rw [ZInstSize_all_len, hpad]
    exact ZInstSize_card_arith _ _ M Q (le_trans hE hxM) hMQ hQ1 hpairs
  have hms : (I.m + 1) * zSm I.m ≤ 5 * Q := by
    have h1 := Nat.mul_le_mul hMm hsM'
    calc (I.m + 1) * zSm I.m ≤ M * (5 * M) := h1
      _ = 5 * (M * M) := by ring
      _ ≤ 5 * Q := by linarith
  have hzNQ : zN (ofLEC I) r ≤ 2 ^ 85 * Q := by
    have := hn
    linarith
  have hszW : Nat.size (zMw (ofLEC I) + zW (ofLEC I)) ≤ 3 * x + 3 := by
    have h1 := ZInstSize_size_add (zMw (ofLEC I)) (zW (ofLEC I))
    have h2 : Nat.size (zMw (ofLEC I)) ≤ 2 * x + 2 := by rw [hx]; exact size_zMw_le I
    have h3 : Nat.size (zW (ofLEC I)) ≤ x := by rw [hx]; exact size_W_le_enc I
    omega
  have hbound : ∀ z ∈ zAll (ofLEC I) r r', z.1.length ≤ 3 :=
    fun z hz => (ZInstSize_mem_all I hI r r' hlen z hz).1
  have hJlen := ZInstSize_nats_len (ofLEC I) r r' hbound
  have hsz : ∀ y ∈ (zInst (ofLEC I) r r').nats, Nat.size y ≤ 2 ^ 90 * Q := by
    intro y hy
    rcases ZInstSize_nats_mem _ r r' y hy with h | h | h | ⟨z, hz, h⟩
    · rw [h]
      exact le_trans (ZInstSize_size_le_self _) (by linarith)
    · rw [h]
      exact le_trans hszW (by linarith)
    · rw [h]
      exact le_trans (ZInstSize_size_le_self _) (by linarith [hcard])
    · obtain ⟨hl3, hlt, hw⟩ := ZInstSize_mem_all I hI r r' hlen z hz
      rcases h with h | h | h
      · rw [← h]
        exact le_trans (ZInstSize_size_le_self _) (by linarith)
      · exact le_trans (ZInstSize_size_le_self y) (le_trans (le_of_lt (hlt y h)) (by linarith))
      · have hyW : y ≤ zMw (ofLEC I) + zW (ofLEC I) := by rw [← h]; exact hw
        exact le_trans (Nat.size_le_size hyW) (by linarith)
  have henc := ZInstSize_encNats_len_le _ (2 ^ 90 * Q) hsz
  calc (encNats (zInst (ofLEC I) r r').nats).length
      ≤ (zInst (ofLEC I) r r').nats.length * (2 * (2 ^ 90 * Q) + 1) := henc
    _ ≤ (2 ^ 85 * Q) * (2 ^ 92 * Q) := Nat.mul_le_mul (by linarith) (by linarith)
    _ = 2 ^ 177 * M ^ 8 := by rw [hQ]; ring
    _ ≤ 2 ^ 200 * M ^ 2 ^ 200 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hM1 (by norm_num))

end RingCSP.Zamir
