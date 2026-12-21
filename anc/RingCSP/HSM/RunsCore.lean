module

public import RingCSP.HSM.RunsIn

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

/-! ## Private helpers -/

theorem B15_len_le {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons x l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem B15_size_list_le {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [size_list]
  | cons x l ih =>
    have hx := h x (by simp)
    have ih' := ih fun y hy => h y (by simp [hy])
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
    nlinarith

theorem B15_nat_size_le (x : ℕ) : size x ≤ x + 1 := by
  rw [size_nat]
  have : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem B15_size_le_of_le {m n : ℕ} (h : m ≤ n) : size m ≤ size n := by
  rw [size_nat, size_nat]
  have := Nat.size_le_size h
  omega

theorem B15_hM_le_size (I : HI) : hM I ≤ size I := by
  have := B15_len_le I.2.2
  simp only [size_prod]
  unfold hM
  omega

theorem B15_mC_lt (I : HI) : mC I < 2 ^ (hM I + 1) := by
  unfold mC
  exact lt_of_le_of_lt (Nat.choose_le_two_pow _ _) (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem B15_size_mC (I : HI) : size (mC I) ≤ hM I + 2 := by
  rw [size_nat]
  have := Nat.size_le.2 (B15_mC_lt I)
  omega

theorem B15_candN_spec (I : HI) (c : ℕ) (hc : c < mC I) :
    (candN I c).length = hRc I ∧ ∀ x ∈ candN I c, x < hM I := by
  have h := RingCSP.Cont.SC.unrankSub_spec (hM I) (hRc I) c hc
  exact ⟨h.1, fun x hx => h.2.2 x hx⟩

theorem B15_candN_size (I : HI) (c : ℕ) (hc : c < mC I) :
    size (candN I c) ≤ hM I * (hM I + 1) + 1 := by
  obtain ⟨h1, h2⟩ := B15_candN_spec I c hc
  have h := B15_size_list_le (candN I c) (hM I) fun x hx => by
    have := B15_nat_size_le x
    have := h2 x hx
    omega
  have hR : hRc I ≤ hM I := min_le_right _ _
  rw [h1] at h
  have := Nat.mul_le_mul_right (hM I + 1) hR
  omega

theorem B15_size_snoc (Z : List ℕ) (j : ℕ) : size (Z ++ [j]) = size Z + size j + 1 := by
  simp only [size_list, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

theorem B15_foldl_count (v : ℕ → Bool) (l : List ℕ) (acc : ℕ) :
    l.foldl (fun c y => c + (v y).toNat) acc = acc + l.countP v := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.countP_cons, ih]
    cases v x <;> simp <;> omega

theorem B15_foldl_snoc (v : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun c y => c ++ [v y]) [] = (List.range k).map v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.map_append]
    rfl

theorem B15_final (c1 e1 K : ℕ) (hK : 1 ≤ K) :
    c1 * (2 * K ^ 2) ^ e1 + 9 * K + 1 ≤ (c1 * 2 ^ e1 + 10) * K ^ (2 * e1 + 2) := by
  have hpow : (2 * K ^ 2) ^ e1 = 2 ^ e1 * K ^ (2 * e1) := by
    rw [mul_pow, ← pow_mul]
  have hKK : K ^ (2 * e1) ≤ K ^ (2 * e1 + 2) := Nat.pow_le_pow_right hK (by omega)
  have hKe : K ≤ K ^ (2 * e1 + 2) := Nat.le_self_pow (by omega) K
  have h1 : 1 ≤ K ^ (2 * e1 + 2) := Nat.one_le_pow _ _ hK
  rw [hpow]
  have := Nat.mul_le_mul_left (c1 * 2 ^ e1) hKK
  nlinarith

theorem B15_final2 (cc ec K : ℕ) (hK : 1 ≤ K) :
    cc * (3 * K) ^ ec + 5 * K ^ 2 + 2 * K + 1 ≤ (cc * 3 ^ ec + 12) * K ^ (ec + 2) := by
  have hpow : (3 * K) ^ ec = 3 ^ ec * K ^ ec := mul_pow _ _ _
  have hKe : K ^ ec ≤ K ^ (ec + 2) := Nat.pow_le_pow_right hK (by omega)
  have hK2 : K ^ 2 ≤ K ^ (ec + 2) := Nat.pow_le_pow_right hK (by omega)
  have hK1 : K ≤ K ^ (ec + 2) := Nat.le_self_pow (by omega) K
  have h1 : 1 ≤ K ^ (ec + 2) := Nat.one_le_pow _ _ hK
  rw [hpow]
  have := Nat.mul_le_mul_left (cc * 3 ^ ec) hKe
  nlinarith

theorem B15_counts_bound (s h : ℕ) (hh : h ≤ s) : h * (h + 3) + 1 ≤ 5 * (s + 1) ^ 2 := by
  nlinarith

/-- The body of the loop `cntM` (copied from `cntM`, so that it can be named). -/
def B15_M : Stepped ((HI × List ℕ) × ℕ) Bool :=
  Stepped.ite (fun p : (HI × List ℕ) × ℕ => candOK p.1.1 p.1.2 (candN p.1.1 p.2))
    (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, candN p.1.1 p.2)) inFM)
    (Stepped.const false)

/-- The step bound of one body of `cntM`, with `S` as the size bound. -/
theorem B15_size_pI (I : HI) (Z : List ℕ) (c : ℕ) (hc : c < mC I) :
    size (I, candN I c) + 1 ≤ 2 * (size (I, Z) + 1) ^ 2 := by
  have h1 := B15_candN_size I c hc
  have hMs := B15_hM_le_size I
  have hIs : size I ≤ size (I, Z) := by
    show size I ≤ size I + size Z
    omega
  have hMs' : hM I ≤ size (I, Z) := le_trans hMs hIs
  have e : size (I, candN I c) = size I + size (candN I c) := rfl
  rw [e]
  nlinarith [Nat.mul_le_mul hMs' (Nat.add_le_add_right hMs' 1)]

theorem B15_body (c1 e1 : ℕ)
    (h1 : ∀ (I : HI) (N : List ℕ), ∃ T S, inFM.Runs (I, N) T S (inFB I N) ∧
      T ≤ N.length.factorial * (2 * mC I + 2) ∧ S ≤ c1 * (size (I, N) + 1) ^ e1)
    (I : HI) (Z : List ℕ) (y : ℕ) (hy : y < mC I) :
    ∃ T S, B15_M.Runs ((I, Z), y) T S (candOK I Z (candN I y) && inFB I (candN I y)) ∧
      T ≤ (hRc I).factorial * (2 * mC I + 2) + 1 ∧
      S ≤ c1 * (2 * (size (I, Z) + 1) ^ 2) ^ e1 + 2 * (size (I, Z) + 1) + 2 := by
  unfold B15_M
  obtain ⟨hlen, -⟩ := B15_candN_spec I y hy
  obtain ⟨T, S, hr, hT, hS⟩ := h1 I (candN I y)
  rw [hlen] at hT
  have hsz := B15_size_pI I Z y hy
  have hpow : c1 * (size (I, candN I y) + 1) ^ e1 ≤ c1 * (2 * (size (I, Z) + 1) ^ 2) ^ e1 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz e1)
  have hyz : size y ≤ hM I + 2 := by
    have h2 := Nat.size_le_size hy.le
    have h3 := B15_size_mC I
    rw [size_nat] at h3 ⊢
    omega
  have hMs := B15_hM_le_size I
  have hIs : size I ≤ size (I, Z) := by
    show size I ≤ size I + size Z
    omega
  by_cases hc : candOK I Z (candN I y) = true
  · have hv : (candOK I Z (candN I y) && inFB I (candN I y)) = inFB I (candN I y) := by
      simp [hc]
    refine ⟨T, S + 1, ?_, ?_, ?_⟩
    · rw [hv]
      exact Stepped.ite_runs_true
        (p := fun p : (HI × List ℕ) × ℕ => candOK p.1.1 p.1.2 (candN p.1.1 p.2))
        (a := ((I, Z), y)) hc
        (Stepped.mapIn_runs (f := fun p : (HI × List ℕ) × ℕ => (p.1.1, candN p.1.1 p.2))
          (a := ((I, Z), y)) hr)
    · omega
    · omega
  · have hf : candOK I Z (candN I y) = false := by simpa using hc
    have hv : (candOK I Z (candN I y) && inFB I (candN I y)) = false := by simp [hf]
    have hsa : size ((I, Z), y) = size (I, Z) + size y := rfl
    have hmx : max (size ((I, Z), y)) (size false) ≤ 2 * (size (I, Z) + 1) := by
      rw [size_bool, hsa]
      apply max_le <;> omega
    refine ⟨1, max (size ((I, Z), y)) (size false) + 1 + 1, ?_, ?_, ?_⟩
    · rw [hv]
      exact Stepped.ite_runs_false
        (p := fun p : (HI × List ℕ) × ℕ => candOK p.1.1 p.1.2 (candN p.1.1 p.2))
        (a := ((I, Z), y)) hf
        (Stepped.const_runs false ((I, Z), y))
    · omega
    · have := Nat.zero_le (c1 * (2 * (size (I, Z) + 1) ^ 2) ^ e1)
      omega

theorem cntF_le (I : HI) (Z : List ℕ) : cntF I Z ≤ mC I := by
  unfold cntF
  exact le_of_le_of_eq List.countP_le_length List.length_range

theorem cntM_runs : ∃ c e : ℕ, ∀ (I : HI) (Z : List ℕ),
    ∃ T S, cntM.Runs (I, Z) T S (cntF I Z) ∧ T ≤ t1B I ∧
      S ≤ c * (size (I, Z) + 1) ^ e := by
  obtain ⟨c1, e1, h1⟩ := inFM_runs
  refine ⟨c1 * 2 ^ e1 + 10, 2 * e1 + 2, fun I Z => ?_⟩
  have hy : ∀ y : ℕ, ∃ T : ℕ, y < mC I →
      (T ≤ (hRc I).factorial * (2 * mC I + 2) + 1 ∧
        B15_M.Runs ((I, Z), y) T (c1 * (2 * (size (I, Z) + 1) ^ 2) ^ e1 +
          2 * (size (I, Z) + 1) + 2) (candOK I Z (candN I y) && inFB I (candN I y))) := by
    intro y
    by_cases hyl : y < mC I
    · obtain ⟨T, S, hr, hT, hS⟩ := B15_body c1 e1 h1 I Z y hyl
      exact ⟨T, fun _ => ⟨hT, hr.mono le_rfl hS⟩⟩
    · exact ⟨0, fun h => absurd h hyl⟩
  choose t ht using hy
  have hres : (List.range (mC I)).foldl
      (fun c y => c + (candOK I Z (candN I y) && inFB I (candN I y)).toNat) 0 = cntF I Z := by
    rw [B15_foldl_count (fun y => candOK I Z (candN I y) && inFB I (candN I y)), Nat.zero_add]
    rfl
  have hMs := B15_hM_le_size I
  have hIs : size I ≤ size (I, Z) := by
    show size I ≤ size I + size Z
    omega
  have hbody := Stepped.foldRange_runs (N := fun a : HI × List ℕ => mC a.1) (M := B15_M)
    (g := fun (acc : ℕ) (_ : ℕ) (b : Bool) => acc + b.toNat) (c₀ := fun _ => 0) (a := (I, Z))
    t (fun y => candOK I Z (candN I y) && inFB I (candN I y)) (size (I, Z) + 2)
    (c1 * (2 * (size (I, Z) + 1) ^ 2) ^ e1 + 2 * (size (I, Z) + 1) + 2)
    (fun y hy => (ht y hy).2)
    (fun k hk => by
      have h3 := B15_foldl_count (fun y => candOK I Z (candN I y) && inFB I (candN I y))
        (List.range k) 0
      have h4 : (List.range k).foldl (fun c y => c + (candOK I Z (candN I y) &&
          inFB I (candN I y)).toNat) 0 ≤ mC I := by
        rw [h3, Nat.zero_add]
        exact le_trans (le_of_le_of_eq List.countP_le_length List.length_range) hk
      refine le_trans (B15_size_le_of_le h4) ?_
      have := B15_size_mC I
      omega)
  refine ⟨∑ y ∈ Finset.range (mC I), (t y + 1),
    size (I, Z) + size (mC I) + ((size (I, Z) + 2) +
      (c1 * (2 * (size (I, Z) + 1) ^ 2) ^ e1 + 2 * (size (I, Z) + 1) + 2)) + 1, ?_, ?_, ?_⟩
  · rw [← hres]
    unfold cntM
    exact hbody
  · unfold t1B
    calc ∑ y ∈ Finset.range (mC I), (t y + 1)
        ≤ ∑ y ∈ Finset.range (mC I), ((hRc I).factorial * (2 * mC I + 2) + 2) :=
          Finset.sum_le_sum fun y hy => by
            have := (ht y (Finset.mem_range.1 hy)).1
            omega
      _ = mC I * ((hRc I).factorial * (2 * mC I + 2) + 2) := by
          simp [Finset.sum_const, Finset.card_range]
  · have hmC := B15_size_mC I
    have hfin := B15_final c1 e1 (size (I, Z) + 1) (by omega)
    show size (I, Z) + size (mC I) + ((size (I, Z) + 2) +
      (c1 * (2 * (size (I, Z) + 1) ^ 2) ^ e1 + 2 * (size (I, Z) + 1) + 2)) + 1 ≤
      (c1 * 2 ^ e1 + 10) * (size (I, Z) + 1) ^ (2 * e1 + 2)
    linarith

theorem cntsM_runs : ∃ c e : ℕ, ∀ (I : HI) (Z : List ℕ),
    ∃ T S, cntsM.Runs (I, Z) T S ((List.range (hM I)).map fun j => cntF I (Z ++ [j])) ∧
      T ≤ hM I * (t1B I + 1) ∧ S ≤ c * (size (I, Z) + 1) ^ e := by
  obtain ⟨cc, ec, hc⟩ := cntM_runs
  refine ⟨cc * 3 ^ ec + 12, ec + 2, fun I Z => ?_⟩
  have hj : ∀ j : ℕ, ∃ T : ℕ, j < hM I →
      (T ≤ t1B I ∧ (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2 ++ [p.2])) cntM).Runs
        ((I, Z), j) T (cc * (3 * (size (I, Z) + 1)) ^ ec) (cntF I (Z ++ [j]))) := by
    intro j
    by_cases hjl : j < hM I
    · obtain ⟨T, S, hr, hT, hS⟩ := hc I (Z ++ [j])
      have hsz := B15_size_snoc Z j
      have hMs := B15_hM_le_size I
      have hjs : size j ≤ hM I := by
        have := B15_nat_size_le j
        omega
      have e1 : size (I, Z ++ [j]) = size I + size (Z ++ [j]) := rfl
      have e2 : size (I, Z) = size I + size Z := rfl
      have hpair : size (I, Z ++ [j]) + 1 ≤ 3 * (size (I, Z) + 1) := by
        omega
      have hS' : S ≤ cc * (3 * (size (I, Z) + 1)) ^ ec :=
        le_trans hS (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair ec))
      exact ⟨T, fun _ => ⟨hT, (Stepped.mapIn_runs (f := fun p : (HI × List ℕ) × ℕ =>
        (p.1.1, p.1.2 ++ [p.2])) (a := ((I, Z), j)) hr).mono le_rfl hS'⟩⟩
    · exact ⟨0, fun h => absurd h hjl⟩
  choose t ht using hj
  have hres : (List.range (hM I)).foldl (fun c y => c ++ [cntF I (Z ++ [y])]) [] =
      (List.range (hM I)).map fun j => cntF I (Z ++ [j]) :=
    B15_foldl_snoc (fun j => cntF I (Z ++ [j])) (hM I)
  have hMs := B15_hM_le_size I
  have hIs : size I ≤ size (I, Z) := by
    show size I ≤ size I + size Z
    omega
  have hbody := Stepped.foldRange_runs (N := fun a : HI × List ℕ => hM a.1)
    (M := Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2 ++ [p.2])) cntM)
    (g := fun (acc : List ℕ) (_ : ℕ) (c : ℕ) => acc ++ [c]) (c₀ := fun _ => [])
    (a := (I, Z)) t (fun j => cntF I (Z ++ [j])) (5 * (size (I, Z) + 1) ^ 2)
    (cc * (3 * (size (I, Z) + 1)) ^ ec)
    (fun j hj => (ht j hj).2)
    (fun k hk => by
      show size ((List.range k).foldl (fun c y => c ++ [cntF I (Z ++ [y])]) []) ≤ _
      rw [B15_foldl_snoc (fun j => cntF I (Z ++ [j])) k]
      have hl : ((List.range k).map fun j => cntF I (Z ++ [j])).length = k := by
        simp
      have h5 := B15_size_list_le ((List.range k).map fun j => cntF I (Z ++ [j])) (hM I + 2)
        (fun x hx => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
          exact le_trans (B15_size_le_of_le (cntF_le I _)) (B15_size_mC I))
      rw [hl] at h5
      have h6 := B15_counts_bound (size (I, Z)) (hM I) (by omega)
      have h7 : k * (hM I + 2 + 1) ≤ hM I * (hM I + 3) := by
        have := Nat.mul_le_mul_right (hM I + 3) (show k ≤ hM I from hk)
        omega
      omega)
  refine ⟨∑ j ∈ Finset.range (hM I), (t j + 1),
    size (I, Z) + size (hM I) + ((5 * (size (I, Z) + 1) ^ 2) +
      (cc * (3 * (size (I, Z) + 1)) ^ ec)) + 1, ?_, ?_, ?_⟩
  · rw [← hres]
    exact hbody
  · calc ∑ j ∈ Finset.range (hM I), (t j + 1)
        ≤ ∑ j ∈ Finset.range (hM I), (t1B I + 1) :=
          Finset.sum_le_sum fun j hj => by
            have := (ht j (Finset.mem_range.1 hj)).1
            omega
      _ = hM I * (t1B I + 1) := by simp [Finset.sum_const, Finset.card_range]
  · have hfin := B15_final2 cc ec (size (I, Z) + 1) (by omega)
    have hsh := B15_nat_size_le (hM I)
    show size (I, Z) + size (hM I) + ((5 * (size (I, Z) + 1) ^ 2) +
      (cc * (3 * (size (I, Z) + 1)) ^ ec)) + 1 ≤
      (cc * 3 ^ ec + 12) * (size (I, Z) + 1) ^ (ec + 2)
    linarith

theorem B15_finish_size (q : ((HI × List ℕ) × ℕ) × List ℕ) :
    size (finish q) ≤ 2 * q.2.length + 2 := by
  unfold finish
  split_ifs
  · simp [size_none]
  · rw [size_some]
    have h := B15_size_list_le (q.2.map fun c' => decide (q.1.2 ≤ alsxD q.1.1.1.2.1 q.1.1.1.1 * c'))
      1 (fun x _ => by simp [size_bool])
    rw [List.length_map] at h
    omega

theorem coreM_runs : ∃ c e : ℕ, ∀ (I : HI) (Z : List ℕ),
    ∃ T S, coreM.Runs (I, Z) T S (maskOf I Z) ∧ T ≤ tB I ∧
      S ≤ c * (size (I, Z) + 1) ^ e := by
  obtain ⟨cc, ec, hc⟩ := cntM_runs
  obtain ⟨cs, es, hs⟩ := cntsM_runs
  refine ⟨cc + cs + 30, ec + es + 4, fun I Z => ?_⟩
  obtain ⟨T1, S1, hr1, hT1, hS1⟩ := hc I Z
  obtain ⟨T2, S2, hr2, hT2, hS2⟩ := hs I Z
  have hr2' := Stepped.mapIn_runs (f := fun q : (HI × List ℕ) × ℕ => q.1)
    (a := ((I, Z), cntF I Z)) hr2
  have hfo := Stepped.ofFun_runs (finish)
    ((((I, Z), cntF I Z)), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))
  have hin := Stepped.bind_runs hr2' hfo
  have hout := Stepped.bind_runs hr1 hin
  refine ⟨T1 + 1 + (T2 + 1 + 1), _, hout, ?_, ?_⟩
  · unfold tB
    nlinarith
  · obtain ⟨K, hK⟩ : ∃ K, K = size (I, Z) + 1 := ⟨_, rfl⟩
    rw [← hK] at hS1 hS2 ⊢
    have hK1 : 1 ≤ K := by omega
    have hMs := B15_hM_le_size I
    have hIs : size I ≤ size (I, Z) := by
      show size I ≤ size I + size Z
      omega
    have hcntF : size (cntF I Z) ≤ hM I + 2 :=
      le_trans (B15_size_le_of_le (cntF_le I Z)) (B15_size_mC I)
    have hcnt : size ((List.range (hM I)).map fun j => cntF I (Z ++ [j])) ≤ hM I * (hM I + 3) + 1 := by
      have h5 := B15_size_list_le ((List.range (hM I)).map fun j => cntF I (Z ++ [j])) (hM I + 2)
        (fun x hx => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
          exact le_trans (B15_size_le_of_le (cntF_le I _)) (B15_size_mC I))
      rw [List.length_map, List.length_range] at h5
      exact h5
    have hcnt' : size ((List.range (hM I)).map fun j => cntF I (Z ++ [j])) ≤ 5 * K ^ 2 := by
      have := B15_counts_bound (size (I, Z)) (hM I) (le_trans hMs hIs)
      rw [hK]
      omega
    have hLlen : ((List.range (hM I)).map fun j => cntF I (Z ++ [j])).length = hM I := by simp
    have hfin : size (finish (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j])))
        ≤ 2 * hM I + 2 := by
      have h := B15_finish_size (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))
      have hl : (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j])).2.length
          = hM I := hLlen
      rw [hl] at h
      exact h
    have eA : size ((I, Z), cntF I Z) = size (I, Z) + size (cntF I Z) := rfl
    have eB : size (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))
        = size ((I, Z), cntF I Z) + size ((List.range (hM I)).map fun j => cntF I (Z ++ [j])) := rfl
    have hKK2 : K ≤ K ^ 2 := by nlinarith
    have hSf : max (size (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j])))
        (size (finish (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))))
        ≤ 8 * K ^ 2 := max_le (by omega) (by omega)
    have hSfo : max (size (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j])))
        (size (finish (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))))
        + 1 ≤ 8 * K ^ 2 + 1 := by omega
    have hKE : K ≤ K ^ (ec + es + 4) := Nat.le_self_pow (by omega) K
    have hKec : K ^ ec ≤ K ^ (ec + es + 4) := Nat.pow_le_pow_right hK1 (by omega)
    have hKes : K ^ es ≤ K ^ (ec + es + 4) := Nat.pow_le_pow_right hK1 (by omega)
    have hK2 : K ^ 2 ≤ K ^ (ec + es + 4) := Nat.pow_le_pow_right hK1 (by omega)
    have hP1 : 1 ≤ K ^ (ec + es + 4) := Nat.one_le_pow _ _ hK1
    have hS1' : S1 ≤ cc * K ^ (ec + es + 4) := le_trans hS1 (Nat.mul_le_mul_left cc hKec)
    have hS2' : S2 ≤ cs * K ^ (ec + es + 4) := le_trans hS2 (Nat.mul_le_mul_left cs hKes)
    have hexp : (cc + cs + 30) * K ^ (ec + es + 4)
        = cc * K ^ (ec + es + 4) + cs * K ^ (ec + es + 4) + 30 * K ^ (ec + es + 4) := by ring
    rw [hexp]
    have hB : size ((I, Z), cntF I Z) + S2 ≤ 2 * K + cs * K ^ (ec + es + 4) := by omega
    have hmx2 : max (size ((I, Z), cntF I Z) + S2) (max (size (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))) (size (finish (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))))
        + 1) ≤ 2 * K + cs * K ^ (ec + es + 4) + 8 * K ^ 2 + 1 :=
      max_le (by omega) (by omega)
    have hm : max (size (I, Z) + S1) (max (size ((I, Z), cntF I Z) + S2) (max (size (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))) (size (finish (((I, Z), cntF I Z), (List.range (hM I)).map fun j => cntF I (Z ++ [j]))))
        + 1) + 1)
        ≤ (K + cc * K ^ (ec + es + 4)) + (2 * K + cs * K ^ (ec + es + 4) + 8 * K ^ 2 + 2) :=
      max_le (by omega) (by omega)
    omega

end RingCSP.HSM
