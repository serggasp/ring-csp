module

public import RingCSP.TSPA.PadDeg
public import RingCSP.Cont.TMRate

@[expose] public section

namespace RingCSP.TSPA

open RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

private lemma R1_find (p : ℕ → Bool) (m a : ℕ) (h : (List.range m).find? p = some a) :
    p a = true ∧ a < m ∧ ∀ w < m, p w = true → a ≤ w := by
  induction m generalizing a with
  | zero => simp at h
  | succ k ih =>
    rw [List.range_succ, List.find?_append] at h
    cases hk : (List.range k).find? p with
    | none =>
      rw [hk] at h
      simp only [Option.none_or, List.find?_singleton] at h
      split_ifs at h with hp
      cases h
      refine ⟨hp, by omega, fun w hw hpw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
      · exact absurd hpw (List.find?_eq_none.1 hk w (List.mem_range.2 hw))
      · omega
    | some b =>
      rw [hk] at h
      simp only [Option.some_or] at h
      cases h
      obtain ⟨h1, h2, h3⟩ := ih _ hk
      refine ⟨h1, by omega, fun w hw hpw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
      · exact h3 w hw hpw
      · omega

private lemma R1_tZ (n : ℕ) : n ≤ tZ n ^ 3 ∧ ∀ w ≤ n, n ≤ w ^ 3 → tZ n ≤ w := by
  unfold tZ
  rcases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with _ | a
  · exfalso
    have := List.find?_eq_none.1 h n (List.mem_range.2 (by omega))
    simp at this
    have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    omega
  · obtain ⟨h1, _, h3⟩ := R1_find _ _ _ h
    simp only [Option.getD_some]
    exact ⟨by simpa using h1, fun w hw hpw => h3 w (by omega) (by simpa using hpw)⟩

private lemma R1_allLists (k B : ℕ) : (allLists k B).length = (B + 1) ^ k := by
  induction k with
  | zero => simp [allLists]
  | succ k ih =>
    simp [allLists, List.length_flatMap, ih, pow_succ, mul_comm]

private lemma R1_clog_le (m : ℕ) : (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 ∧ 0 ≤ Real.logb 2 m := by
  rcases le_or_gt m 1 with h | h
  · have : Nat.clog 2 m = 0 := Nat.clog_of_right_le_one h 2
    rw [this]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h0 <;> subst h0 <;> simp
  · have h2 : 2 ^ (Nat.clog 2 m).pred < m := Nat.pow_pred_clog_lt_self 2 h
    have h3 : (2 : ℝ) ^ ((Nat.clog 2 m).pred : ℝ) < m := by
      rw [Real.rpow_natCast]; exact_mod_cast h2
    have hm : (0 : ℝ) < m := by positivity
    have h4 : ((Nat.clog 2 m).pred : ℝ) < Real.logb 2 m := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hm]; exact h3
    have h5 : (Nat.clog 2 m : ℝ) ≤ (Nat.clog 2 m).pred + 1 := by
      have : Nat.clog 2 m ≤ (Nat.clog 2 m).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
      exact_mod_cast this
    refine ⟨by linarith, ?_⟩
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) < m := by exact_mod_cast h
    linarith

private lemma R1_allLists_le (n : ℕ) (hn : 1 ≤ n) :
    ((allLists (tDelta n * tZ n * tZ n) n).length : ℝ) ≤
      2 ^ (8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (n + 4) ^ 2) := by
  set δ := tDelta n
  set z := tZ n
  set k := δ * z * z
  have hlen : (allLists k n).length ≤ (n + 1) ^ k := (R1_allLists _ _).le
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y := Real.logb 2 (n + 4)
  have hy2 : (2 : ℝ) ≤ y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
  have hδ : (δ : ℝ) ≤ 2 * y := by
    have hc := R1_clog_le (n - 1)
    have hle : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ y := by
      rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
      · rw [h0]; simp; linarith
      · apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0)
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        linarith
    have : (δ : ℝ) ≤ max 1 ((Nat.clog 2 (n - 1) : ℕ) : ℝ) := by
      simp only [δ, tDelta]; push_cast; exact le_rfl
    exact this.trans (max_le (by linarith) (by linarith [hc.1]))
  have hn0 : (0 : ℝ) < n := by linarith
  set c := (n : ℝ) ^ (1 / 3 : ℝ)
  have hc1 : 1 ≤ c := Real.one_le_rpow hnr (by norm_num)
  have hc3 : c ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hcn : c ≤ n := by
    have : c ≤ c ^ 3 := by
      have : c * 1 ≤ c * c ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hc1) (by linarith)
      nlinarith
    linarith
  set w := ⌈c⌉₊
  have hwn : w ≤ n := Nat.ceil_le.2 hcn
  have hw3 : n ≤ w ^ 3 := by
    have h1 : c ≤ w := Nat.le_ceil c
    have h2 : (n : ℝ) ≤ (w : ℝ) ^ 3 := by
      rw [← hc3]; exact pow_le_pow_left₀ (by linarith) h1 3
    exact_mod_cast h2
  have hzw : z ≤ w := (R1_tZ n).2 w hwn hw3
  have hz : (z : ℝ) ≤ 2 * c := by
    have h1 : (z : ℝ) ≤ w := by exact_mod_cast hzw
    have h2 : (w : ℝ) < c + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hc2 : c ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hz2 : (z : ℝ) * z ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← hc2]; have : (0 : ℝ) ≤ z := by positivity
    nlinarith
  have hl1 : Real.logb 2 ((n : ℝ) + 1) ≤ y :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hcast : ((allLists k n).length : ℝ) ≤ ((n : ℝ) + 1) ^ k := by exact_mod_cast hlen
  refine hcast.trans ?_
  have : ((n : ℝ) + 1) ^ k = (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 1) * k) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_natCast]
  rw [this]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hk : (k : ℝ) = δ * (z * z) := by simp only [k]; push_cast; ring
  rw [hk]
  have hδ0 : (0 : ℝ) ≤ δ := by positivity
  have hzz : (0 : ℝ) ≤ z * z := by positivity
  calc Real.logb 2 ((n : ℝ) + 1) * (δ * (z * z)) ≤ y * (2 * y * (4 * (n : ℝ) ^ (2 / 3 : ℝ))) := by
        gcongr
    _ = 8 * (n : ℝ) ^ (2 / 3 : ℝ) * y ^ 2 := by ring

private lemma R1_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by unfold tspRate; positivity

private lemma R1_div_le_rate (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / Real.logb 2 (n + 4) ≤ tspRate n := by
  have hL := TRate.L_ge n
  have hLL := TRate.LL_ge n
  set L := Real.logb 2 ((n : ℝ) + 4)
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hsL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  unfold tspRate
  calc (n : ℝ) / L ≤ n / Real.sqrt L := div_le_div_of_nonneg_left hn0 hs0 hsL
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hs0.le
      have : (1 : ℝ) ≤ Real.logb 2 L ^ 2 := by nlinarith
      nlinarith

private lemma R1_pow23_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (n + 4) ^ 2 ≤ 21952 * ((n : ℝ) / Real.logb 2 (n + 4)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : (0 : ℝ) ≤ n + 4 := by positivity
  have h1 := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 9 by norm_num)
  have h2 := Real.log_two_gt_d9
  have hLg := TRate.L_ge n
  set L := Real.logb 2 ((n : ℝ) + 4)
  have hr0 : 0 ≤ ((n : ℝ) + 4) ^ (1 / 9 : ℝ) := by positivity
  have hL : L ≤ 14 * ((n : ℝ) + 4) ^ (1 / 9 : ℝ) := by
    simp only [L]
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    have : Real.log ((n : ℝ) + 4) ≤ 9 * ((n : ℝ) + 4) ^ (1 / 9 : ℝ) := by
      have e : ((n : ℝ) + 4) ^ (1 / 9 : ℝ) / (1 / 9) = 9 * ((n : ℝ) + 4) ^ (1 / 9 : ℝ) := by ring
      linarith
    nlinarith
  set c := (n : ℝ) ^ (1 / 3 : ℝ)
  have hc0 : 0 < c := Real.rpow_pos_of_pos hn0 _
  have hc3 : c ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hc2 : c ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have e3 : (((n : ℝ) + 4) ^ (1 / 9 : ℝ)) ^ 3 = ((n : ℝ) + 4) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h3 : ((n : ℝ) + 4) ^ (1 / 3 : ℝ) ≤ (8 * (n : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hx (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) hn0.le] at h3
  have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) ≤ 8 := by
    calc (8 : ℝ) ^ (1 / 3 : ℝ) ≤ 8 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 8 := by norm_num
  have hL3 : L ^ 3 ≤ 21952 * c := by
    have hL0 : 0 ≤ L := by linarith
    have : L ^ 3 ≤ (14 * ((n : ℝ) + 4) ^ (1 / 9 : ℝ)) ^ 3 := pow_le_pow_left₀ hL0 hL 3
    rw [mul_pow, e3] at this
    have h9 : ((n : ℝ) + 4) ^ (1 / 3 : ℝ) ≤ 8 * c := by
      refine h3.trans ?_
      exact mul_le_mul_of_nonneg_right h8 hc0.le
    nlinarith
  rw [← hc2, mul_div_assoc', le_div_iff₀ (by linarith)]
  rw [← hc3]
  have : c ^ 2 * L ^ 2 * L = c ^ 2 * L ^ 3 := by ring
  rw [this]
  have : c ^ 2 * L ^ 3 ≤ c ^ 2 * (21952 * c) := mul_le_mul_of_nonneg_left hL3 (by positivity)
  nlinarith

private lemma R1_rate_double (n n' : ℕ) (hn : 1 ≤ n) (h1 : n ≤ n') (h2 : n' ≤ 2 * n) :
    tspRate n' ≤ 8 * tspRate n := by
  have hL := TRate.L_ge n
  have hLL := TRate.LL_ge n
  have hL' := TRate.L_ge n'
  have hLL' := TRate.LL_ge n'
  have h1r : (n : ℝ) ≤ n' := by exact_mod_cast h1
  have h2r : (n' : ℝ) ≤ 2 * n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set L := Real.logb 2 ((n : ℝ) + 4)
  set L' := Real.logb 2 ((n' : ℝ) + 4)
  have hLL'' : L ≤ L' := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hL'up : L' ≤ L + 1 := by
    have : L' ≤ Real.logb 2 (2 * ((n : ℝ) + 4)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hLLup : Real.logb 2 L' ≤ 2 * Real.logb 2 L := by
    have : Real.logb 2 L' ≤ Real.logb 2 (2 * L) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt L ≤ Real.sqrt L' := Real.sqrt_le_sqrt hLL''
  unfold tspRate
  have hsq : Real.logb 2 L' ^ 2 ≤ 4 * Real.logb 2 L ^ 2 := by nlinarith
  calc (n' : ℝ) * Real.logb 2 L' ^ 2 / Real.sqrt L' ≤ (n' : ℝ) * Real.logb 2 L' ^ 2 / Real.sqrt L :=
        div_le_div_of_nonneg_left (by positivity) hs0 hss
    _ ≤ (2 * n) * (4 * Real.logb 2 L ^ 2) / Real.sqrt L := by
        apply div_le_div_of_nonneg_right _ hs0.le
        exact mul_le_mul h2r hsq (by positivity) (by positivity)
    _ = 8 * ((n : ℝ) * Real.logb 2 L ^ 2 / Real.sqrt L) := by ring

private lemma R1_sum_le {α : Type} (l : List α) (f : α → ℕ) (M : ℝ)
    (h : ∀ x ∈ l, (f x : ℝ) ≤ M) : (((l.map f).sum : ℕ) : ℝ) ≤ l.length * M := by
  rw [Nat.cast_list_sum, List.map_map]
  have := List.sum_le_length_nsmul (l.map ((Nat.cast : ℕ → ℝ) ∘ f)) M (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa [nsmul_eq_mul] using this

theorem tCountLam_le_deg (c' : ℝ) (hc' : 0 < c') : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℕ,
    ∀ H : Digraph, H.WellFormed → 2 ≤ H.n → (∀ v, (outIdx H v).length ≤ tDeg H.n) →
      (tCountLam c' (padG H) : ℝ) ≤ c * (2 : ℝ) ^ (c₀ * tspRate H.n) := by
  obtain ⟨c₁, hc₁, hE⟩ := engLam_tBCsp_le c' hc'
  refine ⟨8 * (8 * 21952 + c₁), by positivity, 1, fun G hwf hn hdeg => ?_⟩
  obtain ⟨hn1, hn2, -⟩ := TPad.padN_ge G.n hn
  have hPwf : (padG G).WellFormed := TPad.padG_wf G hwf hn
  have hP1 : 1 ≤ (padG G).n := by
    show 1 ≤ padN G.n
    omega
  set E : ℝ := (2 : ℝ) ^ (c₁ * tspRate (padG G).n) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num)
    (mul_nonneg hc₁.le (R1_rate_nonneg _))
  have hterm : ∀ A ∈ tBranches (padG G),
      ∀ r ∈ allLists (tDelta (padG G).n * tZ (padG G).n * tZ (padG G).n) (padG G).n,
      ((if (padG G).n ≤ (restrictG (padG G) A).arcs.length ∧
          GuessOK (padG G).n (tDelta (padG G).n) (tZ (padG G).n) r then
        engLam c' tEvE (tBCsp (restrictG (padG G) A) r) else 1 : ℕ) : ℝ) ≤ E := by
    intro A hA r hr
    split_ifs with h
    · exact hE (restrictG (padG G) A) (restrictG_wellFormed _ hPwf A).1 (TPad.padN_padN G.n)
        (branch_deg (padG G) hPwf A hA) r (List.mem_filter.2 ⟨hr, decide_eq_true h.2⟩)
    · simpa using hE1
  have hsum : (tCountLam c' (padG G) : ℝ) ≤ (tBranches (padG G)).length *
      ((allLists (tDelta (padG G).n * tZ (padG G).n * tZ (padG G).n) (padG G).n).length * E) := by
    unfold tCountLam
    apply R1_sum_le
    intro A hA
    exact R1_sum_le _ _ _ (hterm A hA)
  rw [tBranches_padG_length hwf hn hdeg, Nat.cast_one, one_mul] at hsum
  have hAL := R1_allLists_le (padG G).n hP1
  have hrate := R1_rate_double G.n (padG G).n (by omega) hn1 (by
    show padN G.n ≤ 2 * G.n
    omega)
  have hdiv := R1_div_le_rate (padG G).n hP1
  have h23 := R1_pow23_le (padG G).n hP1
  set τ' := tspRate (padG G).n
  set L' := Real.logb 2 (((padG G).n : ℝ) + 4)
  refine hsum.trans ?_
  calc _ ≤ (2 : ℝ) ^ (8 * ((padG G).n : ℝ) ^ (2 / 3 : ℝ) * L' ^ 2) * E := by
        gcongr
    _ = (2 : ℝ) ^ (8 * ((padG G).n : ℝ) ^ (2 / 3 : ℝ) * L' ^ 2 + c₁ * τ') := by
        rw [Real.rpow_add (by norm_num)]
    _ ≤ (1 : ℕ) * (2 : ℝ) ^ (8 * (8 * 21952 + c₁) * tspRate G.n) := by
        rw [Nat.cast_one, one_mul]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hτ0 := R1_rate_nonneg (padG G).n
        have hy : 8 * ((padG G).n : ℝ) ^ (2 / 3 : ℝ) * L' ^ 2 ≤ 8 * 21952 * τ' := by
          nlinarith
        have hk : 0 ≤ 8 * 21952 + c₁ := by positivity
        nlinarith

end RingCSP.TSPA
