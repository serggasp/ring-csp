module

public import RingCSP.ContSp.TMinSp
public import RingCSP.Cont.TMTopRuns

@[expose] public section

namespace RingCSP.ContSp

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif Groundwork

private theorem TS3_replicate_foldl (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) [] = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; simp [List.replicate_succ]

/-- The pad loop: `tPadLen t` steps of two, the pad of units. -/
private theorem TS3_padLoop_runs (t : DigT) :
    tPadLoop.Runs t (2 * tPadLen t) (4 * (size t + tPadLen t + 2))
      ((List.range (tPadLen t)).foldl (fun c (_ : ℕ) => (() : Unit) :: c) []) := by
  have hM : ∀ y < tPadLen t,
      (Stepped.ofFun fun _ : DigT × ℕ => ()).Runs (t, y) 1 (size t + tPadLen t + 2) () := by
    intro y hy
    refine Stepped.Runs.mono (Stepped.ofFun_runs (fun _ : DigT × ℕ => ()) (t, y)) le_rfl ?_
    have hy' := size_nat_le' y
    simp only [size_prod, size_unit]
    omega
  have hc : ∀ k ≤ tPadLen t,
      size ((List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) []) ≤ 2 * tPadLen t + 1 := by
    intro k hk
    have hs := size_list_le' (List.replicate k ()) k 1 (by simp)
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
    rw [TS3_replicate_foldl]
    omega
  have hr := Stepped.foldRange_runs (N := tPadLen)
    (M := Stepped.ofFun fun _ : DigT × ℕ => ()) (g := fun acc _ _ => () :: acc)
    (c₀ := fun _ => []) (a := t) (fun _ => 1) (fun _ => ())
    (2 * tPadLen t + 1) (size t + tPadLen t + 2) hM hc
  unfold tPadLoop
  refine Stepped.Runs.mono hr ?_ ?_
  · simp [Finset.sum_const, Finset.card_range]
    omega
  · have := size_nat_le' (tPadLen t)
    omega

private theorem TS3_choiceLists_ne : ∀ (l : List (List ℕ)), (∀ o ∈ l, o ≠ []) → choiceLists l ≠ []
  | [], _ => by simp [choiceLists]
  | o :: os, h => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h o (List.mem_cons_self))
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
      (TS3_choiceLists_ne os (fun p hp => h p (List.mem_cons_of_mem _ hp)))
    intro hne
    have hmem : x :: c ∈ choiceLists (o :: os) := by
      simp only [choiceLists]
      exact List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨c, hc, rfl⟩⟩
    rw [hne] at hmem
    simp at hmem

private theorem TS3_allLists_ne : ∀ (k B : ℕ), allLists k B ≠ []
  | 0, _ => by simp [allLists]
  | k + 1, B => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (TS3_allLists_ne k B)
    intro hne
    have hmem : 0 :: c ∈ allLists (k + 1) B := by
      simp only [allLists]
      exact List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega), List.mem_map.2 ⟨c, hc, rfl⟩⟩
    rw [hne] at hmem
    simp at hmem

private theorem TS3_tBranches_ne (P : Digraph) : tBranches P ≠ [] := by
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
  apply TS3_choiceLists_ne _ hl
  unfold tBranches at h
  exact List.map_eq_nil_iff.1 h

private theorem TS3_engLam_ge_one (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.ceil_pos.2 (by unfold TsqU; positivity)

private theorem TS3_tCountLam_pos (c : ℝ) (P : Digraph) : 1 ≤ tCountLam c P := by
  obtain ⟨A0, hA0⟩ := List.exists_mem_of_ne_nil _ (TS3_tBranches_ne P)
  obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ (TS3_allLists_ne (tDelta P.n * tZ P.n * tZ P.n) P.n)
  have hterm : 1 ≤ (if P.n ≤ (restrictG P A0).arcs.length ∧
      GuessOK P.n (tDelta P.n) (tZ P.n) r0 then engLam c tEvE (tBCsp (restrictG P A0) r0) else 1) := by
    split_ifs
    · exact TS3_engLam_ge_one _ _ _
    · exact le_refl _
  unfold tCountLam
  refine le_trans hterm (le_trans (List.le_sum_of_mem (List.mem_map.2 ⟨r0, hr0, rfl⟩))
    (List.le_sum_of_mem (List.mem_map.2 ⟨A0, hA0, rfl⟩)))

private theorem TS3_tMinLam_pos (c : ℝ) (G : Digraph) : 1 ≤ tMinLam c G := by
  have hpos : 0 < ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    positivity
  unfold tMinLam
  exact le_trans (Nat.succ_le_of_lt hpos) (Nat.le_add_right _ _)

private theorem TS3_poly_bound (n W Z : ℕ) (hnZ : n ≤ Z) (hWZ : W ≤ Z) (hZ : 1 ≤ Z) :
    (n + 1) + (W + 1) + (n * n * (3 * (n + W + 1) + 1) + 1) + (2 * n + 2) * (W + 1) + 2 ≤
      30 * Z ^ 3 := by
  have h1 : n * n * (3 * (n + W + 1) + 1) ≤ Z * Z * (3 * (3 * Z + 1) + 1) := by
    apply Nat.mul_le_mul (Nat.mul_le_mul hnZ hnZ)
    omega
  have h2 : (2 * n + 2) * (W + 1) ≤ (2 * Z + 2) * (Z + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : Z * Z * (3 * (3 * Z + 1) + 1) = 9 * Z ^ 3 + 4 * (Z * Z) := by ring
  have h4 : (2 * Z + 2) * (Z + 1) = 2 * (Z * Z) + 4 * Z + 2 := by ring
  have h5 : Z ≤ Z ^ 3 := Nat.le_self_pow (by norm_num) Z
  have h6 : Z * Z ≤ Z ^ 3 := by
    calc Z * Z ≤ Z * Z * Z := Nat.le_mul_of_pos_right _ hZ
      _ = Z ^ 3 := by ring
  have h7 : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
  omega

private theorem TS3_size_dig_bound (G : Digraph) (hG : G.WellFormed) (t : DigT) (ht : toDig t = G)
    (L0 : ℕ) : size t + tPadLen t + 2 ≤ 30 * (G.n + G.W + L0 + 2) ^ 3 := by
  have hn : t.1 = G.n := congrArg Digraph.n ht
  have hW : t.2.1 = G.W := congrArg Digraph.W ht
  have ha : t.2.2 = G.arcs := congrArg Digraph.arcs ht
  have hsz : size t = size t.1 + (size t.2.1 + size t.2.2) := by
    rw [size_prod t, size_prod t.2]
  have hlen : G.arcs.length ≤ G.n * G.n := by
    have hsub : (G.arcs.map fun a => (a.1, a.2.1)).toFinset ⊆ range G.n ×ˢ range G.n := by
      intro p hp
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      have := hG.1 a ha'
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨this.1, this.2.1⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hG.2, Finset.card_product, Finset.card_range] at hcard
    simpa [List.length_map] using hcard
  have harcs : size G.arcs ≤ G.arcs.length * (3 * (G.n + G.W + 1) + 1) + 1 := by
    apply size_list_le'
    · rfl
    · intro a ha'
      have h := hG.1 a ha'
      have e1 := size_nat_le' a.1
      have e2 := size_nat_le' a.2.1
      have e3 := size_nat_le' a.2.2
      rw [size_prod, size_prod]
      omega
  have hlen' : G.arcs.length * (3 * (G.n + G.W + 1) + 1) ≤
      G.n * G.n * (3 * (G.n + G.W + 1) + 1) :=
    Nat.mul_le_mul_right _ hlen
  have hP : tPadLen t = (2 * G.n + 2) * (G.W + 1) := by
    unfold tPadLen; rw [hn, hW]
  have hpoly := TS3_poly_bound G.n G.W (G.n + G.W + L0 + 2) (by omega) (by omega) (by omega)
  have e4 := size_nat_le' G.n
  have e5 := size_nat_le' G.W
  rw [hsz, hn, hW, ha, hP]
  omega

private theorem TS3_pow_absorb (A Z X e : ℕ) (hA : 1 ≤ A) (hX : X ≤ 30 * Z ^ 3) :
    (A * X) ^ e ≤ 30 ^ e * (A * Z) ^ (3 * e) := by
  calc (A * X) ^ e ≤ (A * (30 * Z ^ 3)) ^ e := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hX) e
    _ = 30 ^ e * A ^ e * (Z ^ 3) ^ e := by ring
    _ ≤ 30 ^ e * A ^ (3 * e) * (Z ^ 3) ^ e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (by omega)))
    _ = 30 ^ e * (A * Z) ^ (3 * e) := by ring

private theorem TS3_top_arith (κ ε A Z Zt P T2 S2 sz : ℕ) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hZt : Zt ≤ 30 * Z ^ 3) (hPZ : P + 2 ≤ Zt) (hT2 : T2 ≤ κ * (A * Zt) ^ ε)
    (hS2 : S2 ≤ κ * (A * Zt) ^ ε) (hsz : sz ≤ 5 * Zt) :
    2 * P + 1 + T2 ≤ (200 + κ * 30 ^ ε) * (A * Z) ^ (3 * ε + 3) ∧
      max sz S2 + 1 ≤ (200 + κ * 30 ^ ε) * (A * Z) ^ (3 * ε + 3) := by
  set X := (A * Z) ^ (3 * ε + 3) with hXdef
  have hAZ : 1 ≤ A * Z := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hAZ
  have hZ3 : Z ^ 3 ≤ X := by
    calc Z ^ 3 ≤ (A * Z) ^ 3 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left Z hA) 3
      _ ≤ (A * Z) ^ (3 * ε + 3) := Nat.pow_le_pow_right hAZ (by omega)
  have hAZe : (A * Z) ^ (3 * ε) ≤ X := Nat.pow_le_pow_right hAZ (by omega)
  have habs : (A * Zt) ^ ε ≤ 30 ^ ε * (A * Z) ^ (3 * ε) := TS3_pow_absorb A Z Zt ε hA hZt
  have hK : κ * (A * Zt) ^ ε ≤ κ * 30 ^ ε * X := by
    calc κ * (A * Zt) ^ ε ≤ κ * (30 ^ ε * (A * Z) ^ (3 * ε)) := Nat.mul_le_mul_left _ habs
      _ ≤ κ * (30 ^ ε * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAZe)
      _ = κ * 30 ^ ε * X := by ring
  have hP30 : 2 * P + 1 ≤ 61 * X := by omega
  have hT : 2 * P + 1 + T2 ≤ (200 + κ * 30 ^ ε) * X := by
    have e : (200 + κ * 30 ^ ε) * X = 200 * X + κ * 30 ^ ε * X := by ring
    rw [e]
    have := hT2.trans hK
    omega
  have hS : max sz S2 + 1 ≤ (200 + κ * 30 ^ ε) * X := by
    have e : (200 + κ * 30 ^ ε) * X = 200 * X + κ * 30 ^ ε * X := by ring
    rw [e]
    have h1 : sz ≤ 150 * X := by omega
    have h2 : S2 ≤ κ * 30 ^ ε * X := (hS2.trans hK)
    have h3 : max sz S2 ≤ 150 * X + κ * 30 ^ ε * X := max_le (by omega) (by omega)
    omega
  exact ⟨hT, hS⟩

private theorem TS3_S_arith (κ ε Z Zt S2 sz : ℕ) (hZ : 1 ≤ Z) (hZt : Zt ≤ 30 * Z ^ 3)
    (hS2 : S2 ≤ κ * Zt ^ ε) (hsz : sz ≤ 5 * Zt) :
    max sz S2 + 1 ≤ (200 + κ * 30 ^ ε) * Z ^ (3 * ε + 3) := by
  set X := Z ^ (3 * ε + 3) with hXdef
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ hZ
  have hZ3 : Z ^ 3 ≤ X := Nat.pow_le_pow_right hZ (by omega)
  have hZe : Z ^ (3 * ε) ≤ X := Nat.pow_le_pow_right hZ (by omega)
  have habs : Zt ^ ε ≤ 30 ^ ε * Z ^ (3 * ε) := by
    calc Zt ^ ε ≤ (30 * Z ^ 3) ^ ε := Nat.pow_le_pow_left hZt ε
      _ = 30 ^ ε * Z ^ (3 * ε) := by rw [mul_pow, ← pow_mul]
  have hK : κ * Zt ^ ε ≤ κ * 30 ^ ε * X := by
    calc κ * Zt ^ ε ≤ κ * (30 ^ ε * Z ^ (3 * ε)) := Nat.mul_le_mul_left _ habs
      _ ≤ κ * (30 ^ ε * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZe)
      _ = κ * 30 ^ ε * X := by ring
  have h1 : sz ≤ 150 * X := by omega
  have h2 : S2 ≤ κ * 30 ^ ε * X := hS2.trans hK
  have h3 : max sz S2 ≤ 150 * X + κ * 30 ^ ε * X := max_le (by omega) (by omega)
  have e : (200 + κ * 30 ^ ε) * X = 200 * X + κ * 30 ^ ε * X := by ring
  rw [e]
  omega

/-- **T-S3.** `thm:tsp`, second statement: the machine runs, with polynomial space. -/
theorem countTopSM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      ∃ T S : ℕ, (RingCSP.ContSp.countTopSM c1 cp x0).Runs (encNats G.nats) T S
          (encNats G.hamCounts) ∧
        T ≤ c * (tCountLam c' (padG G) * (G.n + G.W + (encNats G.nats).length + 2)) ^ e ∧
        S ≤ c * (G.n + G.W + (encNats G.nats).length + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', κ, ε, hcnt⟩ := countSM_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', 200 + κ * 30 ^ ε, 3 * ε + 3, ?_⟩
  intro G hG hn
  have ht : toDig (decDig (encNats G.nats)) = G := decDig_enc G
  have hn1 : (decDig (encNats G.nats)).1 = G.n := congrArg Digraph.n ht
  obtain ⟨T2, S2, hr2, hT2, hS2⟩ := hcnt (decDig (encNats G.nats))
    (by rw [ht]; exact hG) (by omega)
  rw [ht] at hT2 hr2
  have hp := TS3_padLoop_runs (decDig (encNats G.nats))
  rw [TS3_replicate_foldl] at hp
  have hb := Stepped.bind_runs hp hr2
  have hout : tspCountL G = G.hamCounts := tspCountL_eq G hG hn
  have hsz := TS3_size_dig_bound G hG (decDig (encNats G.nats)) ht (encNats G.nats).length
  have hA := TS3_tCountLam_pos c' (padG G)
  have hS2m : S2 ≤ κ * (tCountLam c' (padG G) * (size (decDig (encNats G.nats)) + tPadLen (decDig (encNats G.nats)) + 2)) ^ ε :=
    hS2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _))
  have hZ : 1 ≤ G.n + G.W + (encNats G.nats).length + 2 := by omega
  have hT := (TS3_top_arith κ ε (tCountLam c' (padG G))
    (G.n + G.W + (encNats G.nats).length + 2)
    (size (decDig (encNats G.nats)) + tPadLen (decDig (encNats G.nats)) + 2)
    (tPadLen (decDig (encNats G.nats))) T2 S2
    (size (decDig (encNats G.nats)) + 4 * (size (decDig (encNats G.nats)) +
      tPadLen (decDig (encNats G.nats)) + 2))
    hA hZ hsz (by omega) hT2 hS2m (by omega)).1
  have hS := TS3_S_arith κ ε (G.n + G.W + (encNats G.nats).length + 2)
    (size (decDig (encNats G.nats)) + tPadLen (decDig (encNats G.nats)) + 2) S2
    (size (decDig (encNats G.nats)) + 4 * (size (decDig (encNats G.nats)) +
      tPadLen (decDig (encNats G.nats)) + 2)) hZ hsz hS2 (by omega)
  refine ⟨2 * tPadLen (decDig (encNats G.nats)) + 1 + T2, _, ?_, hT, hS⟩
  rw [← hout]
  unfold countTopSM
  exact Stepped.mapOut_runs (Stepped.mapIn_runs hb)

/-- **T-S3.** `thm:tsp`, first statement: the machine runs, with polynomial space. -/
theorem minTopSM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      ∃ T S : ℕ, (RingCSP.ContSp.minTopSM c1 cp x0).Runs (encNats G.nats) T S
          (optWord (tspMinL G)) ∧
        T ≤ c * (tMinLam c' G ^ 2 * (G.n + G.W + (encNats G.nats).length + 2)) ^ e ∧
        S ≤ c * (G.n + G.W + (encNats G.nats).length + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', κ, ε, hmin⟩ := minCoreSM_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', 200 + κ * 30 ^ ε, 3 * ε + 3, ?_⟩
  intro G hG hn
  have ht : toDig (decDig (encNats G.nats)) = G := decDig_enc G
  have hn1 : (decDig (encNats G.nats)).1 = G.n := congrArg Digraph.n ht
  obtain ⟨T2, S2, hr2, hT2, hS2⟩ := hmin (decDig (encNats G.nats))
    (by rw [ht]; exact hG) (by omega)
  rw [ht] at hT2 hr2
  have hp := TS3_padLoop_runs (decDig (encNats G.nats))
  rw [TS3_replicate_foldl] at hp
  have hb := Stepped.bind_runs hp hr2
  have hsz := TS3_size_dig_bound G hG (decDig (encNats G.nats)) ht (encNats G.nats).length
  have hA0 := TS3_tMinLam_pos c' G
  have hA : 1 ≤ tMinLam c' G ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hS2m : S2 ≤ κ * (tMinLam c' G ^ 2 * (size (decDig (encNats G.nats)) + tPadLen (decDig (encNats G.nats)) + 2)) ^ ε :=
    hS2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by nlinarith)) _))
  have hZ : 1 ≤ G.n + G.W + (encNats G.nats).length + 2 := by omega
  have hT := (TS3_top_arith κ ε (tMinLam c' G ^ 2)
    (G.n + G.W + (encNats G.nats).length + 2)
    (size (decDig (encNats G.nats)) + tPadLen (decDig (encNats G.nats)) + 2)
    (tPadLen (decDig (encNats G.nats))) T2 S2
    (size (decDig (encNats G.nats)) + 4 * (size (decDig (encNats G.nats)) +
      tPadLen (decDig (encNats G.nats)) + 2))
    hA hZ hsz (by omega) hT2 hS2m (by omega)).1
  have hS := TS3_S_arith κ ε (G.n + G.W + (encNats G.nats).length + 2)
    (size (decDig (encNats G.nats)) + tPadLen (decDig (encNats G.nats)) + 2) S2
    (size (decDig (encNats G.nats)) + 4 * (size (decDig (encNats G.nats)) +
      tPadLen (decDig (encNats G.nats)) + 2)) hZ hsz hS2 (by omega)
  refine ⟨2 * tPadLen (decDig (encNats G.nats)) + 1 + T2, _, ?_, hT, hS⟩
  exact Stepped.mapOut_runs (Stepped.mapIn_runs hb)

end RingCSP.ContSp
