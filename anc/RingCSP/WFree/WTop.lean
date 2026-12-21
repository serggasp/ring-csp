module

public import RingCSP.WFree.WMin
public import RingCSP.ContSp.TTopSp

@[expose] public section

namespace RingCSP.WFree

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

private theorem T3_replicate_foldl (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) [] = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; simp [List.replicate_succ]

private theorem T3_foldl_append (v : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun c y => c ++ [v y]) [] = (List.range k).map v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih, List.map_append]; simp

/-- The pad loop `wPadLoop`: `wPadLen t` steps of two. -/
private theorem T3_padLoop_runs (t : DigT) :
    wPadLoop.Runs t (2 * wPadLen t) (4 * (size t + wPadLen t + 2))
      ((List.range (wPadLen t)).foldl (fun c (_ : ℕ) => (() : Unit) :: c) []) := by
  have hM : ∀ y < wPadLen t,
      (Stepped.ofFun fun _ : DigT × ℕ => ()).Runs (t, y) 1 (size t + wPadLen t + 2) () := by
    intro y hy
    refine Stepped.Runs.mono (Stepped.ofFun_runs (fun _ : DigT × ℕ => ()) (t, y)) le_rfl ?_
    have hy' := size_nat_le' y
    simp only [size_prod, size_unit]
    omega
  have hc : ∀ k ≤ wPadLen t,
      size ((List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) []) ≤ 2 * wPadLen t + 1 := by
    intro k hk
    have hs := size_list_le' (List.replicate k ()) k 1 (by simp)
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
    rw [T3_replicate_foldl]
    omega
  have hr := Stepped.foldRange_runs (N := wPadLen)
    (M := Stepped.ofFun fun _ : DigT × ℕ => ()) (g := fun acc _ _ => () :: acc)
    (c₀ := fun _ => []) (a := t) (fun _ => 1) (fun _ => ())
    (2 * wPadLen t + 1) (size t + wPadLen t + 2) hM hc
  unfold wPadLoop
  refine Stepped.Runs.mono hr ?_ ?_
  · simp [Finset.sum_const, Finset.card_range]
    omega
  · have := size_nat_le' (wPadLen t)
    omega

private theorem T3_choiceLists_ne : ∀ (l : List (List ℕ)), (∀ o ∈ l, o ≠ []) → choiceLists l ≠ []
  | [], _ => by simp [choiceLists]
  | o :: os, h => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h o (List.mem_cons_self))
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
      (T3_choiceLists_ne os (fun p hp => h p (List.mem_cons_of_mem _ hp)))
    intro hne
    have hmem : x :: c ∈ choiceLists (o :: os) := by
      simp only [choiceLists]
      exact List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨c, hc, rfl⟩⟩
    rw [hne] at hmem
    simp at hmem

private theorem T3_allLists_ne : ∀ (k B : ℕ), allLists k B ≠ []
  | 0, _ => by simp [allLists]
  | k + 1, B => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (T3_allLists_ne k B)
    intro hne
    have hmem : 0 :: c ∈ allLists (k + 1) B := by
      simp only [allLists]
      exact List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega), List.mem_map.2 ⟨c, hc, rfl⟩⟩
    rw [hne] at hmem
    simp at hmem

private theorem T3_tBranches_ne (P : Digraph) : tBranches P ≠ [] := by
  have hl : ∀ o ∈ (highV P).map (outIdx P), o ≠ [] := by
    intro o ho
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ho
    unfold highV at hv
    have hv2 := (List.mem_filter.1 hv).2
    simp only [decide_eq_true_eq] at hv2
    intro hnil
    rw [hnil] at hv2
    simp at hv2
  intro h
  apply T3_choiceLists_ne _ hl
  unfold tBranches at h
  exact List.map_eq_nil_iff.1 h

private theorem T3_engLam_ge_one (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.ceil_pos.2 (by unfold TsqU; positivity)

private theorem T3_tCountLam_pos (c : ℝ) (P : Digraph) : 1 ≤ tCountLam c P := by
  obtain ⟨A0, hA0⟩ := List.exists_mem_of_ne_nil _ (T3_tBranches_ne P)
  obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ (T3_allLists_ne (tDelta P.n * tZ P.n * tZ P.n) P.n)
  have hterm : 1 ≤ (if P.n ≤ (restrictG P A0).arcs.length ∧
      GuessOK P.n (tDelta P.n) (tZ P.n) r0 then engLam c tEvE (tBCsp (restrictG P A0) r0) else 1) := by
    split_ifs
    · exact T3_engLam_ge_one _ _ _
    · exact le_refl _
  unfold tCountLam
  refine le_trans hterm (le_trans (List.le_sum_of_mem (List.mem_map.2 ⟨r0, hr0, rfl⟩))
    (List.le_sum_of_mem (List.mem_map.2 ⟨A0, hA0, rfl⟩)))

private theorem T3_tMinLam_pos (c : ℝ) (G : Digraph) : 1 ≤ tMinLam c G := by
  have hpos : 0 < ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    positivity
  unfold tMinLam
  exact le_trans (Nat.succ_le_of_lt hpos) (Nat.le_add_right _ _)

/-- Powers: `(A X)^e ≤ K^e (A Z)^(2e)` when `X ≤ K Z²`, `A ≥ 1`. -/
private theorem T3_pow_absorb (A Z X K e : ℕ) (hA : 1 ≤ A) (hX : X ≤ K * Z ^ 2) :
    (A * X) ^ e ≤ K ^ e * (A * Z) ^ (2 * e) := by
  calc (A * X) ^ e ≤ (A * (K * Z ^ 2)) ^ e := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hX) e
    _ = K ^ e * A ^ e * (Z ^ 2) ^ e := by ring
    _ ≤ K ^ e * A ^ (2 * e) * (Z ^ 2) ^ e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (by omega)))
    _ = K ^ e * (A * Z) ^ (2 * e) := by ring

/-- `X^e ≤ K^e Z^(2e)` when `X ≤ K Z²`. -/
private theorem T3_pow_le (Z X K e : ℕ) (hX : X ≤ K * Z ^ 2) :
    X ^ e ≤ K ^ e * Z ^ (2 * e) := by
  calc X ^ e ≤ (K * Z ^ 2) ^ e := Nat.pow_le_pow_left hX e
    _ = K ^ e * Z ^ (2 * e) := by ring

private theorem T3_flat_len (L : List Bool) : (L.flatMap fun b => [true, b]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [List.flatMap_cons, ih]; omega

private theorem T3_encNat_len (x : ℕ) : (encNat x).length = 2 * (Nat.bits x).length + 1 := by
  unfold encNat
  rw [List.length_append, T3_flat_len]
  simp

private theorem T3_size_le_enc (x : ℕ) : size x ≤ (encNat x).length := by
  rw [T3_encNat_len, size_nat, Nat.size_eq_bits_len]
  omega

private theorem T3_enc_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    (encNat x).length ≤ (encNats l).length := by
  unfold encNats
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)

private theorem T3_size_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    size x ≤ (encNats l).length :=
  (T3_size_le_enc x).trans (T3_enc_mem l x hx)

private theorem T3_len_le (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
    have h1 := T3_encNat_len x
    have h2 : (encNats (x :: l)).length = (encNat x).length + (encNats l).length := by
      simp only [encNats, List.flatMap_cons, List.length_append]
    rw [h2]
    simp only [List.length_cons]
    omega

/-- The decoded digraph has size at most quadratic in the input length. -/
private theorem T3_flat_triples (l : List (ℕ × ℕ × ℕ)) :
    ((l.map fun a => [a.1, a.2.1, a.2.2]).flatten).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih,
      List.length_cons, List.length_nil]; omega

/-- The decoded digraph has size at most quadratic in the input length. -/
private theorem T3_size_t (G : Digraph) (t : DigT) (ht : toDig t = G) :
    size t ≤ 4 * ((encNats G.nats).length + 1) ^ 2 := by
  have hn : t.1 = G.n := congrArg Digraph.n ht
  have hW : t.2.1 = G.W := congrArg Digraph.W ht
  have ha : t.2.2 = G.arcs := congrArg Digraph.arcs ht
  have hst : size t = size t.1 + (size t.2.1 + size t.2.2) := by
    rw [size_prod t, size_prod t.2]
  have hmemn : G.n ∈ G.nats := by unfold Digraph.nats; simp
  have hmemW : G.W ∈ G.nats := by unfold Digraph.nats; simp
  have hmema : ∀ a ∈ G.arcs, a.1 ∈ G.nats ∧ a.2.1 ∈ G.nats ∧ a.2.2 ∈ G.nats := by
    intro a ha'
    unfold Digraph.nats
    refine ⟨?_, ?_, ?_⟩ <;> apply List.mem_append_right <;>
      exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨a, ha', rfl⟩, by simp⟩
  have hlen : G.arcs.length ≤ (encNats G.nats).length := by
    refine le_trans ?_ (T3_len_le G.nats)
    have hnl : G.nats.length = 3 + 3 * G.arcs.length := by
      unfold Digraph.nats
      rw [List.length_append, T3_flat_triples]
      simp
    omega
  have hsa : ∀ a ∈ G.arcs, size a ≤ 3 * (encNats G.nats).length := by
    intro a ha'
    obtain ⟨h1, h2, h3⟩ := hmema a ha'
    have e1 := T3_size_mem _ _ h1
    have e2 := T3_size_mem _ _ h2
    have e3 := T3_size_mem _ _ h3
    rw [size_prod, size_prod]
    omega
  have hsarcs := size_list_le' G.arcs _ _ hlen hsa
  have hm := T3_size_mem _ _ hmemn
  have hw := T3_size_mem _ _ hmemW
  have h3 := Nat.mul_le_mul_right (3 * (encNats G.nats).length + 1) hlen
  rw [hst, hn, hW, ha]
  nlinarith

/-- The count of all degrees: `countAllW` runs on the padded context, `nDeg` steps. -/
private theorem T3_countAll_runs (c1 cp x0 : ℕ) (a : TC) (v : ℕ → ℕ) (Tm Sm Sc : ℕ)
    (hM : ∀ y < nDeg a, ∃ T : ℕ, T ≤ Tm ∧ (countCoefW c1 cp x0).Runs (a, y) T Sm (v y))
    (hc : ∀ k ≤ nDeg a, size ((List.range k).map v) ≤ Sc) :
    ∃ T S : ℕ, (countAllW c1 cp x0).Runs a T S ((List.range (nDeg a)).map v) ∧
      T ≤ nDeg a * (Tm + 1) ∧ S ≤ size a + size (nDeg a) + (Sc + Sm) + 1 := by
  choose! tf htf using hM
  have hr := Stepped.foldRange_runs (N := nDeg) (M := countCoefW c1 cp x0)
    (g := fun acc _ w => acc ++ [w]) (c₀ := fun _ => []) (a := a) tf v Sc Sm
    (fun y hy => (htf y hy).2)
    (fun k hk => by
      show size ((List.range k).foldl (fun c y => c ++ [v y]) []) ≤ Sc
      rw [T3_foldl_append]
      exact hc k hk)
  have hT : ∑ y ∈ Finset.range (nDeg a), (tf y + 1) ≤ nDeg a * (Tm + 1) := by
    calc ∑ y ∈ Finset.range (nDeg a), (tf y + 1)
        ≤ ∑ y ∈ Finset.range (nDeg a), (Tm + 1) :=
          Finset.sum_le_sum (fun y hy => by have := (htf y (Finset.mem_range.1 hy)).1; omega)
      _ = nDeg a * (Tm + 1) := by simp
  refine ⟨∑ y ∈ Finset.range (nDeg a), (tf y + 1), size a + size (nDeg a) + (Sc + Sm) + 1,
    ?_, hT, le_rfl⟩
  unfold countAllW
  rw [← T3_foldl_append v (nDeg a)]
  exact hr

/-- **T3.** `thm:tsp`, counts: the W-free machine outputs the counts; space polynomial in
`n + |input| + |output|`. -/
theorem countTopW_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      ∃ T S : ℕ, (countTopW c1 cp x0).Runs (encNats G.nats) T S (encNats G.hamCounts) ∧
        T ≤ c * (tCountLam c' (padG G) * (G.n + G.W + (encNats G.nats).length + 2)) ^ e ∧
        S ≤ c * (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', cc, ee, hT1⟩ := countCoefW_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', 300 * (cc * 6 ^ ee + 1), 2 * ee + 2, ?_⟩
  intro G hG hn
  obtain ⟨t, ht_def⟩ : ∃ t : DigT, t = decDig (encNats G.nats) := ⟨_, rfl⟩
  have ht : toDig t = G := by rw [ht_def]; exact decDig_enc G
  have hn1 : t.1 = G.n := congrArg Digraph.n ht
  have hW1 : t.2.1 = G.W := congrArg Digraph.W ht
  have hwf : (toDig t).WellFormed := by rw [ht]; exact hG
  have hn2 : 2 ≤ t.1 := by rw [hn1]; exact hn
  have hdeg : ∀ d ≤ t.1 * t.2.1, ∃ T S : ℕ,
      (countCoefW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), d) T S
        ((toDig t).hamCount d) ∧
      T ≤ cc * (tCountLam c' (padG (toDig t)) * (size t + t.1 * t.2.1 + 2)) ^ ee ∧
      S ≤ cc * (size t + t.1 + 2) ^ ee := fun d hd => hT1 t hwf hn2 d hd
  rw [ht] at hdeg
  have hsz := T3_size_t G t ht
  obtain ⟨D, hDdef⟩ : ∃ D, D = G.n * G.W := ⟨_, rfl⟩
  have hnW0 : t.1 * t.2.1 = D := by rw [hn1, hW1, hDdef]
  have hlenH : G.hamCounts.length = D + 1 := by
    unfold Digraph.hamCounts; simp [hDdef]
  have hnd : nDeg (t, List.replicate (wPadLen t) ()) = D + 1 := by
    show t.1 * t.2.1 + 1 = D + 1
    rw [hnW0]
  have hL1 : 1 ≤ tCountLam c' (padG G) := T3_tCountLam_pos c' (padG G)
  set M := (encNats G.nats).length with hMdef
  clear_value M
  set Mh := (encNats G.hamCounts).length with hMhdef
  clear_value Mh
  set L := tCountLam c' (padG G) with hLdef
  clear_value L
  set Zt := G.n + G.W + M + 2 with hZt
  clear_value Zt
  set Zs := G.n + M + Mh + 2 with hZs
  clear_value Zs
  have hMZt : M + 1 ≤ Zt := by omega
  have hnZt : G.n ≤ Zt := by omega
  have hWZt : G.W ≤ Zt := by omega
  have hMZs : M + 1 ≤ Zs := by omega
  have hnZs : G.n ≤ Zs := by omega
  have hMhZs : Mh ≤ Zs := by omega
  have hZt2 : 2 ≤ Zt := by omega
  have hZs2 : 2 ≤ Zs := by omega
  have hZtsq : Zt ≤ Zt ^ 2 := Nat.le_self_pow two_ne_zero Zt
  have hZssq : Zs ≤ Zs ^ 2 := Nat.le_self_pow two_ne_zero Zs
  have hDZt : D ≤ Zt * Zt := by rw [hDdef]; exact Nat.mul_le_mul hnZt hWZt
  have hZZt : Zt * Zt = Zt ^ 2 := by ring
  have hlenH' : D + 1 ≤ Mh := by have := T3_len_le G.hamCounts; omega
  -- time
  have hYt : size t + t.1 * t.2.1 + 2 ≤ 6 * Zt ^ 2 := by
    have h1 : (M + 1) ^ 2 ≤ Zt ^ 2 := Nat.pow_le_pow_left hMZt 2
    rw [hnW0]
    linarith
  have hTm : cc * (L * (size t + t.1 * t.2.1 + 2)) ^ ee ≤ cc * 6 ^ ee * (L * Zt) ^ (2 * ee) := by
    have := T3_pow_absorb L Zt _ 6 ee hL1 hYt
    calc cc * (L * (size t + t.1 * t.2.1 + 2)) ^ ee ≤ cc * (6 ^ ee * (L * Zt) ^ (2 * ee)) :=
          Nat.mul_le_mul_left _ this
      _ = cc * 6 ^ ee * (L * Zt) ^ (2 * ee) := by ring
  have hM : ∀ y < nDeg (t, List.replicate (wPadLen t) ()), ∃ T : ℕ,
      T ≤ cc * (L * (size t + t.1 * t.2.1 + 2)) ^ ee ∧
      (countCoefW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), y) T
        (cc * (size t + t.1 + 2) ^ ee) (G.hamCount y) := by
    intro y hy
    rw [hnd] at hy
    obtain ⟨T, S, hr, hT, hS⟩ := hdeg y (by rw [hnW0]; omega)
    exact ⟨T, hT, Stepped.Runs.mono hr le_rfl hS⟩
  have hc : ∀ k ≤ nDeg (t, List.replicate (wPadLen t) ()),
      size ((List.range k).map G.hamCount) ≤ Mh * (Mh + 1) + 1 := by
    intro k hk
    rw [hnd] at hk
    have hkH : k ≤ Mh := by omega
    have hkEl : ∀ x ∈ (List.range k).map G.hamCount, size x ≤ Mh := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hy' := List.mem_range.1 hy
      have hyH : G.hamCount y ∈ G.hamCounts := by
        unfold Digraph.hamCounts
        exact List.mem_map.2 ⟨y, List.mem_range.2 (by rw [← hDdef]; omega), rfl⟩
      have := T3_size_mem _ _ hyH
      rw [← hMhdef] at this
      exact this
    have hs := size_list_le' ((List.range k).map G.hamCount) k Mh (by simp) hkEl
    have hm : k * (Mh + 1) ≤ Mh * (Mh + 1) := Nat.mul_le_mul_right _ hkH
    linarith
  obtain ⟨Ta, Sa, hra, hTa, hSa⟩ := T3_countAll_runs c1 cp x0 (t, List.replicate (wPadLen t) ())
    G.hamCount (cc * (L * (size t + t.1 * t.2.1 + 2)) ^ ee) (cc * (size t + t.1 + 2) ^ ee)
    (Mh * (Mh + 1) + 1) hM hc
  rw [hnd] at hTa hSa hra
  have hp := T3_padLoop_runs t
  rw [T3_replicate_foldl] at hp
  have hb := Stepped.bind_runs hp hra
  have hout : (List.range (D + 1)).map G.hamCount = G.hamCounts := by
    unfold Digraph.hamCounts; rw [hDdef]
  rw [hout] at hb
  have hb2 : (Stepped.bind wPadLoop (countAllW c1 cp x0)).Runs (decDig (encNats G.nats))
      (2 * wPadLen t + 1 + Ta) (max (size t + 4 * (size t + wPadLen t + 2)) Sa + 1)
      G.hamCounts := by
    rw [← ht_def]; exact hb
  refine ⟨2 * wPadLen t + 1 + Ta, max (size t + 4 * (size t + wPadLen t + 2)) Sa + 1, ?_, ?_, ?_⟩
  · unfold countTopW
    exact Stepped.mapOut_runs (Stepped.mapIn_runs hb2)
  · -- time
    have hP : Zt ≤ L * Zt := Nat.le_mul_of_pos_left Zt hL1
    set P := L * Zt with hPdef
    clear_value P
    have hPE1 : 1 ≤ P ^ (2 * ee) := Nat.one_le_pow _ _ (by omega)
    have hPsq : Zt ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hP 2
    have hD2 : D + 1 ≤ 2 * P ^ 2 := by linarith
    have h2 : cc * (L * (size t + t.1 * t.2.1 + 2)) ^ ee + 1 ≤ (cc * 6 ^ ee + 1) * P ^ (2 * ee) := by
      have e : (cc * 6 ^ ee + 1) * P ^ (2 * ee) = cc * 6 ^ ee * P ^ (2 * ee) + P ^ (2 * ee) := by ring
      rw [e]
      linarith
    have hTa' : Ta ≤ 2 * (cc * 6 ^ ee + 1) * P ^ (2 * ee + 2) := by
      calc Ta ≤ (D + 1) * (cc * (L * (size t + t.1 * t.2.1 + 2)) ^ ee + 1) := hTa
        _ ≤ (2 * P ^ 2) * ((cc * 6 ^ ee + 1) * P ^ (2 * ee)) := Nat.mul_le_mul hD2 h2
        _ = 2 * (cc * 6 ^ ee + 1) * P ^ (2 * ee + 2) := by ring
    have hpad : 2 * wPadLen t + 1 ≤ 9 * P := by
      unfold wPadLen; rw [hn1]; omega
    have hPE : P ≤ P ^ (2 * ee + 2) := Nat.le_self_pow (by omega) P
    calc 2 * wPadLen t + 1 + Ta ≤ 9 * P ^ (2 * ee + 2) + 2 * (cc * 6 ^ ee + 1) * P ^ (2 * ee + 2) :=
          Nat.add_le_add (hpad.trans (Nat.mul_le_mul_left 9 hPE)) hTa'
      _ = (9 + 2 * (cc * 6 ^ ee + 1)) * P ^ (2 * ee + 2) := by ring
      _ ≤ 300 * (cc * 6 ^ ee + 1) * P ^ (2 * ee + 2) :=
          Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (cc * 6 ^ ee)])
  · -- space
    have hX1 : size t + t.1 + 2 ≤ 6 * Zs ^ 2 := by
      have h1 : (M + 1) ^ 2 ≤ Zs ^ 2 := Nat.pow_le_pow_left hMZs 2
      rw [hn1]
      linarith
    have hsz_s : size t ≤ 4 * Zs ^ 2 := by
      have h1 : (M + 1) ^ 2 ≤ Zs ^ 2 := Nat.pow_le_pow_left hMZs 2
      linarith
    have hSm : cc * (size t + t.1 + 2) ^ ee ≤ cc * 6 ^ ee * Zs ^ (2 * ee) := by
      have := T3_pow_le Zs _ 6 ee hX1
      calc cc * (size t + t.1 + 2) ^ ee ≤ cc * (6 ^ ee * Zs ^ (2 * ee)) := Nat.mul_le_mul_left _ this
        _ = cc * 6 ^ ee * Zs ^ (2 * ee) := by ring
    have hSpad : 4 * (size t + wPadLen t + 2) ≤ 40 * Zs ^ 2 := by
      unfold wPadLen; rw [hn1]; linarith
    have hrep : size (List.replicate (wPadLen t) ()) ≤ 9 * Zs ^ 2 := by
      have hs := size_list_le' (List.replicate (wPadLen t) ()) (wPadLen t) 1 (by simp)
        (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
      unfold wPadLen at hs ⊢
      rw [hn1] at hs ⊢
      linarith
    have hnd_s : size (D + 1) ≤ 2 * Zs ^ 2 := by
      have := size_nat_le' (D + 1)
      linarith
    have hSc : Mh * (Mh + 1) + 1 ≤ 3 * Zs ^ 2 := by
      have h1 : Mh * (Mh + 1) ≤ Zs * (Zs + 1) := Nat.mul_le_mul hMhZs (by omega)
      have h2 : Zs * (Zs + 1) = Zs * Zs + Zs := by ring
      have h3 : Zs * Zs = Zs ^ 2 := by ring
      linarith
    have hsizeA : size (t, List.replicate (wPadLen t) ()) = size t + size (List.replicate (wPadLen t) ()) :=
      size_prod _
    have hE1 : Zs ^ (2 * ee) ≤ Zs ^ (2 * ee + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hE2 : Zs ^ 2 ≤ Zs ^ (2 * ee + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hE3 : 1 ≤ Zs ^ (2 * ee + 2) := Nat.one_le_pow _ _ (by omega)
    have hKE : cc * 6 ^ ee * Zs ^ (2 * ee) ≤ cc * 6 ^ ee * Zs ^ (2 * ee + 2) :=
      Nat.mul_le_mul_left _ hE1
    rw [hsizeA] at hSa
    have hSa2 : Sa ≤ 19 * Zs ^ 2 + cc * 6 ^ ee * Zs ^ (2 * ee + 2) + 1 := by
      have h1 : cc * (size t + t.1 + 2) ^ ee ≤ cc * 6 ^ ee * Zs ^ (2 * ee + 2) := hSm.trans hKE
      linarith
    have hfin : max (size t + 4 * (size t + wPadLen t + 2)) Sa + 1 ≤
        300 * (cc * 6 ^ ee + 1) * Zs ^ (2 * ee + 2) := by
      have hm1 : size t + 4 * (size t + wPadLen t + 2) ≤ 44 * Zs ^ (2 * ee + 2) := by
        linarith
      have hm2 : Sa ≤ 19 * Zs ^ (2 * ee + 2) + cc * 6 ^ ee * Zs ^ (2 * ee + 2) + 1 := by
        linarith
      have hK0 := Nat.zero_le (cc * 6 ^ ee * Zs ^ (2 * ee + 2))
      have e : 300 * (cc * 6 ^ ee + 1) * Zs ^ (2 * ee + 2) =
          300 * (cc * 6 ^ ee * Zs ^ (2 * ee + 2)) + 300 * Zs ^ (2 * ee + 2) := by ring
      rw [e]
      have hmax : max (size t + 4 * (size t + wPadLen t + 2)) Sa ≤
          44 * Zs ^ (2 * ee + 2) + (19 * Zs ^ (2 * ee + 2) + cc * 6 ^ ee * Zs ^ (2 * ee + 2) + 1) :=
        max_le (by linarith) (by linarith)
      linarith
    exact hfin

/-- **T3.** `thm:tsp`, minimum: the W-free machine outputs `optWord (tspMinL G)`; space
polynomial in `n + |input|`. -/
theorem minTopW_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      ∃ T S : ℕ, (minTopW c1 cp x0).Runs (encNats G.nats) T S (optWord (tspMinL G)) ∧
        T ≤ c * (tMinLam c' G ^ 2 * (G.n + G.W + (encNats G.nats).length + 2)) ^ e ∧
        S ≤ c * (G.n + (encNats G.nats).length + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', cc, ee, hT2⟩ := minCoreW_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', 300 * (cc * 6 ^ ee + 1), 2 * ee + 2, ?_⟩
  intro G hG hn
  obtain ⟨t, ht_def⟩ : ∃ t : DigT, t = decDig (encNats G.nats) := ⟨_, rfl⟩
  have ht : toDig t = G := by rw [ht_def]; exact decDig_enc G
  have hn1 : t.1 = G.n := congrArg Digraph.n ht
  have hW1 : t.2.1 = G.W := congrArg Digraph.W ht
  have hwf : (toDig t).WellFormed := by rw [ht]; exact hG
  have hn2 : 2 ≤ t.1 := by rw [hn1]; exact hn
  obtain ⟨T, S, hr, hT, hS⟩ := hT2 t hwf hn2
  rw [ht] at hr hT
  have hp := T3_padLoop_runs t
  rw [T3_replicate_foldl] at hp
  have hb := Stepped.bind_runs hp hr
  have hb2 : (Stepped.bind wPadLoop (minCoreW c1 cp x0)).Runs (decDig (encNats G.nats))
      (2 * wPadLen t + 1 + T) (max (size t + 4 * (size t + wPadLen t + 2)) S + 1)
      (tspMinL G) := by
    rw [← ht_def]; exact hb
  have hsz := T3_size_t G t ht
  refine ⟨2 * wPadLen t + 1 + T, max (size t + 4 * (size t + wPadLen t + 2)) S + 1, ?_, ?_, ?_⟩
  · unfold minTopW
    exact Stepped.mapOut_runs (Stepped.mapIn_runs hb2)
  · -- time
    obtain ⟨D, hDdef⟩ : ∃ D, D = G.n * G.W := ⟨_, rfl⟩
    have hnW0 : t.1 * t.2.1 = D := by rw [hn1, hW1, hDdef]
    set M := (encNats G.nats).length with hMdef
    clear_value M
    have hA1 : 1 ≤ tMinLam c' G ^ 2 := Nat.one_le_pow _ _ (T3_tMinLam_pos c' G)
    set A := tMinLam c' G ^ 2 with hAdef
    clear_value A
    set Zt := G.n + G.W + M + 2 with hZt
    clear_value Zt
    have hMZt : M + 1 ≤ Zt := by omega
    have hnZt : G.n ≤ Zt := by omega
    have hWZt : G.W ≤ Zt := by omega
    have hZt2 : 2 ≤ Zt := by omega
    have hZtsq : Zt ≤ Zt ^ 2 := Nat.le_self_pow two_ne_zero Zt
    have hDZt : D ≤ Zt * Zt := by rw [hDdef]; exact Nat.mul_le_mul hnZt hWZt
    have hZZt : Zt * Zt = Zt ^ 2 := by ring
    have hYt : size t + t.1 * t.2.1 + 2 ≤ 6 * Zt ^ 2 := by
      have h1 : (M + 1) ^ 2 ≤ Zt ^ 2 := Nat.pow_le_pow_left hMZt 2
      rw [hnW0]
      linarith
    have hTm : cc * (A * (size t + t.1 * t.2.1 + 2)) ^ ee ≤ cc * 6 ^ ee * (A * Zt) ^ (2 * ee) := by
      have := T3_pow_absorb A Zt _ 6 ee hA1 hYt
      calc cc * (A * (size t + t.1 * t.2.1 + 2)) ^ ee ≤ cc * (6 ^ ee * (A * Zt) ^ (2 * ee)) :=
            Nat.mul_le_mul_left _ this
        _ = cc * 6 ^ ee * (A * Zt) ^ (2 * ee) := by ring
    have hP : Zt ≤ A * Zt := Nat.le_mul_of_pos_left Zt hA1
    set P := A * Zt with hPdef
    clear_value P
    have hPE1 : 1 ≤ P ^ (2 * ee) := Nat.one_le_pow _ _ (by omega)
    have hT0 : T ≤ cc * (A * (size t + t.1 * t.2.1 + 2)) ^ ee := hT
    have hT' : T ≤ cc * 6 ^ ee * P ^ (2 * ee) := le_trans hT0 hTm
    have hPE : P ^ (2 * ee) ≤ P ^ (2 * ee + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpad : 2 * wPadLen t + 1 ≤ 9 * P := by
      have hPt : Zt ≤ P := hP
      unfold wPadLen; rw [hn1]; omega
    have hPP : P ≤ P ^ (2 * ee + 2) := Nat.le_self_pow (by omega) P
    calc 2 * wPadLen t + 1 + T ≤ 9 * P ^ (2 * ee + 2) + cc * 6 ^ ee * P ^ (2 * ee + 2) :=
          Nat.add_le_add (hpad.trans (Nat.mul_le_mul_left 9 hPP))
            (hT'.trans (Nat.mul_le_mul_left _ hPE))
      _ = (9 + cc * 6 ^ ee) * P ^ (2 * ee + 2) := by ring
      _ ≤ 300 * (cc * 6 ^ ee + 1) * P ^ (2 * ee + 2) :=
          Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (cc * 6 ^ ee)])
  · -- space
    set M := (encNats G.nats).length with hMdef
    clear_value M
    set Zs := G.n + M + 2 with hZs
    clear_value Zs
    have hMZs : M + 1 ≤ Zs := by omega
    have hnZs : G.n ≤ Zs := by omega
    have hZs2 : 2 ≤ Zs := by omega
    have hZZ : Zs ≤ Zs ^ 2 := Nat.le_self_pow two_ne_zero Zs
    have h1 : (M + 1) ^ 2 ≤ Zs ^ 2 := Nat.pow_le_pow_left hMZs 2
    have hX1 : size t + t.1 + 2 ≤ 6 * Zs ^ 2 := by
      rw [hn1]
      linarith
    have hsz_s : size t ≤ 4 * Zs ^ 2 := by linarith
    have hSm : cc * (size t + t.1 + 2) ^ ee ≤ cc * 6 ^ ee * Zs ^ (2 * ee) := by
      have := T3_pow_le Zs _ 6 ee hX1
      calc cc * (size t + t.1 + 2) ^ ee ≤ cc * (6 ^ ee * Zs ^ (2 * ee)) := Nat.mul_le_mul_left _ this
        _ = cc * 6 ^ ee * Zs ^ (2 * ee) := by ring
    have hSpad : 4 * (size t + wPadLen t + 2) ≤ 40 * Zs ^ 2 := by
      unfold wPadLen; rw [hn1]; linarith
    have hE1 : Zs ^ (2 * ee) ≤ Zs ^ (2 * ee + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hE2 : Zs ^ 2 ≤ Zs ^ (2 * ee + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hE3 : 1 ≤ Zs ^ (2 * ee + 2) := Nat.one_le_pow _ _ (by omega)
    have hKE : cc * 6 ^ ee * Zs ^ (2 * ee) ≤ cc * 6 ^ ee * Zs ^ (2 * ee + 2) :=
      Nat.mul_le_mul_left _ hE1
    have hSb : S ≤ cc * 6 ^ ee * Zs ^ (2 * ee + 2) := hS.trans (hSm.trans hKE)
    have hfin : max (size t + 4 * (size t + wPadLen t + 2)) S + 1 ≤
        300 * (cc * 6 ^ ee + 1) * Zs ^ (2 * ee + 2) := by
      have e : 300 * (cc * 6 ^ ee + 1) * Zs ^ (2 * ee + 2) =
          300 * (cc * 6 ^ ee * Zs ^ (2 * ee + 2)) + 300 * Zs ^ (2 * ee + 2) := by ring
      rw [e]
      have hK0 := Nat.zero_le (cc * 6 ^ ee * Zs ^ (2 * ee + 2))
      have hmax : max (size t + 4 * (size t + wPadLen t + 2)) S ≤
          44 * Zs ^ (2 * ee + 2) + cc * 6 ^ ee * Zs ^ (2 * ee + 2) :=
        max_le (by linarith) (by linarith)
      linarith
    exact hfin

end RingCSP.WFree
