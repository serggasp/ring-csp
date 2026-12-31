module

public import RingCSP.Cont.TMDefs
public import RingCSP.Cont.TRate
public import RingCSP.Cont.TArity
public import RingCSP.Cont.TBranch
public import RingCSP.Cont.TPad
public import RingCSP.Cont.HBounds
public import RingCSP.Cont.HSparsify
public import RingCSP.Cont.HSize
public import RingCSP.Cont.KMConts
public import RingCSP.Cont.KEnum

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSP.Cont

private lemma TMR_find (p : ℕ → Bool) (m a : ℕ) (h : (List.range m).find? p = some a) :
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

private lemma TMR_tZ (n : ℕ) : n ≤ tZ n ^ 3 ∧ ∀ w ≤ n, n ≤ w ^ 3 → tZ n ≤ w := by
  unfold tZ
  rcases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with _ | a
  · exfalso
    have := List.find?_eq_none.1 h n (List.mem_range.2 (by omega))
    simp at this
    have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    omega
  · obtain ⟨h1, _, h3⟩ := TMR_find _ _ _ h
    simp only [Option.getD_some]
    exact ⟨by simpa using h1, fun w hw hpw => h3 w (by omega) (by simpa using hpw)⟩

private lemma TMR_allLists (k B : ℕ) : (allLists k B).length = (B + 1) ^ k := by
  induction k with
  | zero => simp [allLists]
  | succ k ih =>
    simp [allLists, List.length_flatMap, ih, pow_succ, mul_comm]

private lemma TMR_clog_le (m : ℕ) : (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 ∧ 0 ≤ Real.logb 2 m := by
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

private lemma TMR_allLists_le (n : ℕ) (hn : 1 ≤ n) :
    ((allLists (tDelta n * tZ n * tZ n) n).length : ℝ) ≤
      2 ^ (8 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (n + 4) ^ 2) := by
  set δ := tDelta n
  set z := tZ n
  set k := δ * z * z
  have hlen : (allLists k n).length ≤ (n + 1) ^ k := (TMR_allLists _ _).le
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y := Real.logb 2 (n + 4)
  have hy2 : (2 : ℝ) ≤ y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
  have hδ : (δ : ℝ) ≤ 2 * y := by
    have hc := TMR_clog_le (n - 1)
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
  have hzw : z ≤ w := (TMR_tZ n).2 w hwn hw3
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

private lemma TMR_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by unfold tspRate; positivity

private lemma TMR_div_le_rate (n : ℕ) (hn : 1 ≤ n) :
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

private lemma TMR_pow23_le (n : ℕ) (hn : 1 ≤ n) :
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

private lemma TMR_rate_double (n n' : ℕ) (hn : 1 ≤ n) (h1 : n ≤ n') (h2 : n' ≤ 2 * n) :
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

private lemma TMR_sum_le {α : Type} (l : List α) (f : α → ℕ) (M : ℝ)
    (h : ∀ x ∈ l, (f x : ℝ) ≤ M) : (((l.map f).sum : ℕ) : ℝ) ≤ l.length * M := by
  rw [Nat.cast_list_sum, List.map_map]
  have := List.sum_le_length_nsmul (l.map ((Nat.cast : ℕ → ℝ) ∘ f)) M (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa [nsmul_eq_mul] using this

private lemma TMR_restrict_len (G : Digraph) (A : Finset ℕ) :
    (restrictG G A).arcs.length ≤ A.card := by
  unfold restrictG
  simp only [List.length_map]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply Finset.card_le_card
  intro x hx
  simp at hx
  exact hx.2

private lemma TMR_arcs_le (G : Digraph) (hwf : G.WellFormed) : G.arcs.length ≤ G.n * G.n := by
  have h := hwf.2
  have e : (G.arcs.map fun a => (a.1, a.2.1)).length = G.arcs.length := by simp
  rw [← e, ← List.toFinset_card_of_nodup h]
  calc _ ≤ (range G.n ×ˢ range G.n).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨(hwf.1 a ha).1, (hwf.1 a ha).2.1⟩
    _ = G.n * G.n := by simp

theorem tCountLam_le (c' : ℝ) (hc' : 0 < c') (a : ℕ) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℕ,
    ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      (G.arcs.length : ℝ) ≤ a * G.n * Real.logb 2 (G.n + 4) ^ 2 →
        (tCountLam c' (padG G) : ℝ) ≤ c * (2 : ℝ) ^ (c₀ * tspRate G.n) := by
  obtain ⟨a₄, ha₄⟩ := tBranches_le (a + 1)
  obtain ⟨c₁, hc₁, hE⟩ := engLam_tBCsp_le c' hc'
  refine ⟨8 * (max a₄ 0 + 8 * 21952 + c₁), by positivity, 1, fun G hwf hn hm => ?_⟩
  obtain ⟨hn1, hn2, -⟩ := TPad.padN_ge G.n hn
  have hPwf : (padG G).WellFormed := TPad.padG_wf G hwf hn
  have hPn : (padG G).n = padN G.n := rfl
  have hP1 : 1 ≤ (padG G).n := by omega
  set E : ℝ := (2 : ℝ) ^ (c₁ * tspRate (padG G).n) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num)
    (mul_nonneg hc₁.le (TMR_rate_nonneg _))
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
    apply TMR_sum_le
    intro A hA
    exact TMR_sum_le _ _ _ (hterm A hA)
  -- the arcs of the padded digraph
  have hlenP : (padG G).arcs.length = G.arcs.length + (padN G.n - G.n) := by
    simp [padG]
  have hn' : ((G.n : ℕ) : ℝ) ≤ (padG G).n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ G.n := by positivity
  have hLm : Real.logb 2 ((G.n : ℝ) + 4) ≤ Real.logb 2 (((padG G).n : ℝ) + 4) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hL0 := TRate.L_ge G.n
  have hL' := TRate.L_ge (padG G).n
  have hmP : ((padG G).arcs.length : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (padG G).n *
      Real.logb 2 ((padG G).n + 4) ^ 2 := by
    rw [hlenP]
    push_cast
    have hsub : ((padN G.n - G.n : ℕ) : ℝ) ≤ (padG G).n := by
      rw [hPn]; exact_mod_cast Nat.sub_le _ _
    have h1 : (a : ℝ) * G.n * Real.logb 2 ((G.n : ℝ) + 4) ^ 2 ≤
        (a : ℝ) * (padG G).n * Real.logb 2 (((padG G).n : ℝ) + 4) ^ 2 := by
      gcongr
    have h2 : ((padG G).n : ℝ) ≤ (padG G).n * Real.logb 2 (((padG G).n : ℝ) + 4) ^ 2 := by
      have : (1 : ℝ) ≤ Real.logb 2 (((padG G).n : ℝ) + 4) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hB := ha₄ (padG G) hPwf hP1 hmP
  have hAL := TMR_allLists_le (padG G).n hP1
  have hrate := TMR_rate_double G.n (padG G).n (by omega) hn1 (by omega)
  have hdiv := TMR_div_le_rate (padG G).n hP1
  have h23 := TMR_pow23_le (padG G).n hP1
  set τ' := tspRate (padG G).n
  set L' := Real.logb 2 (((padG G).n : ℝ) + 4)
  refine hsum.trans ?_
  have hBn : (0 : ℝ) ≤ (tBranches (padG G)).length := by positivity
  calc _ ≤ (2 : ℝ) ^ (a₄ * (padG G).n / L') * ((2 : ℝ) ^ (8 * ((padG G).n : ℝ) ^ (2 / 3 : ℝ) * L' ^ 2) * E) := by
        gcongr
    _ = (2 : ℝ) ^ (a₄ * (padG G).n / L' + 8 * ((padG G).n : ℝ) ^ (2 / 3 : ℝ) * L' ^ 2 + c₁ * τ') := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    _ ≤ (1 : ℕ) * (2 : ℝ) ^ (8 * (max a₄ 0 + 8 * 21952 + c₁) * tspRate G.n) := by
        rw [Nat.cast_one, one_mul]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hτ0 := TMR_rate_nonneg (padG G).n
        have hL'0 : 0 < L' := by linarith
        have hx : a₄ * (padG G).n / L' ≤ max a₄ 0 * τ' := by
          rw [mul_div_assoc]
          have : (0 : ℝ) ≤ (padG G).n / L' := by positivity
          calc a₄ * (((padG G).n : ℝ) / L') ≤ max a₄ 0 * (((padG G).n : ℝ) / L') :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) this
            _ ≤ max a₄ 0 * τ' := mul_le_mul_of_nonneg_left hdiv (le_max_right _ _)
        have hy : 8 * ((padG G).n : ℝ) ^ (2 / 3 : ℝ) * L' ^ 2 ≤ 8 * 21952 * τ' := by
          nlinarith
        have hsum' : a₄ * (padG G).n / L' + 8 * ((padG G).n : ℝ) ^ (2 / 3 : ℝ) * L' ^ 2 + c₁ * τ'
            ≤ (max a₄ 0 + 8 * 21952 + c₁) * τ' := by nlinarith
        have hk : 0 ≤ max a₄ 0 + 8 * 21952 + c₁ := by positivity
        nlinarith

theorem tMinLam_le (c' : ℝ) (hc' : 0 < c') : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℕ,
    ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      (tMinLam c' G : ℝ) ≤ c * (2 : ℝ) ^ (c₀ * tspRate G.n) := by
  obtain ⟨a₀, ha₀⟩ := hSize_le
  obtain ⟨c₁, hc₁, k, hk⟩ := tCountLam_le c' hc' ⌈a₀⌉₊
  obtain ⟨aR, haR⟩ := hRate_le 10
  refine ⟨max aR 0 + c₁, by positivity, k + 1, fun G hwf hn => ?_⟩
  have hn1 : 1 ≤ G.n := by omega
  have hm : G.arcs.length ≤ G.n * G.n := TMR_arcs_le G hwf
  obtain ⟨hℓ1, hℓn⟩ := hEll_pos_le G.n hn1
  have hdc := memH_downClosed G hwf
  have hfam := famLe_memH_lt G hwf hn1
  have hdfs : (dfsList G.arcs.length (hEll G.n) (memH G)).length =
      (famLe G.arcs.length (hEll G.n) (memH G)).card := by
    rw [← dfsList_toFinset _ _ _ hdc, List.toFinset_card_of_nodup (dfsList_nodup _ _ _)]
  have hcs := contsSpec_length_le G.arcs.length (hEll G.n) (hD G.n) (memH G) hdc
  have hd1 : 2 ≤ hD G.n := by
    unfold hD
    have : 1 ≤ (G.n / hEll G.n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    linarith
  have hR := haR G.n hn1
  set ℓ := hEll G.n
  set d := hD G.n
  set m := G.arcs.length
  set n := G.n
  set N := (dfsList m ℓ (memH G)).length
  set Q : ℕ := (n + 1) ^ (10 * ℓ) * d ^ (2 * ℓ) with hQ
  have hQR : (Q : ℝ) ≤ (2 : ℝ) ^ (aR * tspRate n) := by
    rw [hQ]; push_cast; exact hR
  have hn1' : 1 ≤ n + 1 := by omega
  -- part 1
  have hP1 : (N + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2) ≤ Q := by
    have e1 : N + 1 ≤ d ^ ℓ := by omega
    have e2 : m + ℓ + d + 2 ≤ (n + 1) ^ 2 * d := by
      have : m + ℓ + 2 ≤ (n + 1) ^ 2 := by nlinarith
      have h2 : 2 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith
    have e3 : (m + 2) ^ (2 * ℓ + 2) ≤ (n + 1) ^ (4 * ℓ + 4) := by
      have : m + 2 ≤ (n + 1) ^ 2 := by nlinarith
      calc (m + 2) ^ (2 * ℓ + 2) ≤ ((n + 1) ^ 2) ^ (2 * ℓ + 2) := Nat.pow_le_pow_left this _
        _ = (n + 1) ^ (4 * ℓ + 4) := by rw [← pow_mul]; ring_nf
    calc (N + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2)
        ≤ d ^ ℓ * ((n + 1) ^ 2 * d) * (n + 1) ^ (4 * ℓ + 4) := by gcongr
      _ = (n + 1) ^ (4 * ℓ + 6) * d ^ (ℓ + 1) := by ring
      _ ≤ (n + 1) ^ (10 * ℓ) * d ^ (2 * ℓ) := by
        gcongr <;> omega
  -- part 2
  have hlen2 : (contsSpec m ℓ d (memH G)).length * m ≤ Q := by
    have e1 : (contsSpec m ℓ d (memH G)).length ≤ d ^ (2 * ℓ) :=
      le_trans hcs (le_trans hfam.le (Nat.pow_le_pow_right (by omega) (by omega)))
    have e2 : m ≤ (n + 1) ^ (10 * ℓ) := by
      calc m ≤ (n + 1) ^ 2 := by nlinarith
        _ ≤ _ := Nat.pow_le_pow_right hn1' (by omega)
    calc _ ≤ d ^ (2 * ℓ) * (n + 1) ^ (10 * ℓ) := Nat.mul_le_mul e1 e2
      _ = Q := by rw [hQ]; ring
  set E : ℝ := (2 : ℝ) ^ (c₁ * tspRate n)
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num) (mul_nonneg hc₁.le (TMR_rate_nonneg _))
  have hterm : ∀ K ∈ contsSpec m ℓ d (memH G), ∀ i ∈ List.range m,
      (tCountLam c' (padG (restrictG G (insert i K))) : ℝ) ≤ k * E := by
    intro K hK i _
    have hKc : K ∈ hConts G := by
      unfold hConts
      rw [← contsSpec_toFinset _ _ _ _ hdc hℓ1]
      exact List.mem_toFinset.2 hK
    have hKcard := ((hConts_card G hwf hn1).2 K hKc).1
    have hlen : (restrictG G (insert i K)).arcs.length ≤ 2 * ℓ * d + 1 := by
      have h1 := TMR_restrict_len G (insert i K)
      have h2 := Finset.card_insert_le i K
      have h3 : K.card + 1 ≤ 2 * ℓ * d + 1 := Nat.add_le_add_right hKcard.le 1
      exact h1.trans (h2.trans h3)
    have harcs : ((restrictG G (insert i K)).arcs.length : ℝ) ≤
        (⌈a₀⌉₊ : ℕ) * (restrictG G (insert i K)).n *
          Real.logb 2 ((restrictG G (insert i K)).n + 4) ^ 2 := by
      have h1 : ((restrictG G (insert i K)).arcs.length : ℝ) ≤ ((2 * ℓ * d + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlen
      refine h1.trans ((ha₀ n hn1).trans ?_)
      show a₀ * n * Real.logb 2 ((n : ℝ) + 4) ^ 2 ≤
        (⌈a₀⌉₊ : ℕ) * n * Real.logb 2 ((n : ℝ) + 4) ^ 2
      have : (0 : ℝ) ≤ n * Real.logb 2 ((n : ℝ) + 4) ^ 2 := by positivity
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil a₀) this
    exact hk (restrictG G (insert i K)) (restrictG_wellFormed G hwf _).1 hn harcs
  have hpart2 : ((((contsSpec m ℓ d (memH G)).map fun K =>
      ((List.range m).map fun i => tCountLam c' (padG (restrictG G (insert i K)))).sum).sum : ℕ) : ℝ)
      ≤ (contsSpec m ℓ d (memH G)).length * ((List.range m).length * (k * E)) := by
    apply TMR_sum_le
    intro K hK
    exact TMR_sum_le _ _ _ (hterm K hK)
  rw [List.length_range] at hpart2
  have hp1r : (((N + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2) : ℕ) : ℝ) ≤ Q := by
    exact_mod_cast hP1
  have hl2r : ((contsSpec m ℓ d (memH G)).length : ℝ) * m ≤ Q := by exact_mod_cast hlen2
  have hRR : (2 : ℝ) ^ (aR * tspRate n) ≤ (2 : ℝ) ^ (max aR 0 * tspRate n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (TMR_rate_nonneg _))
  have hsplit : (2 : ℝ) ^ ((max aR 0 + c₁) * tspRate n) = (2 : ℝ) ^ (max aR 0 * tspRate n) * E := by
    rw [add_mul, Real.rpow_add (by norm_num)]
  have htm : (tMinLam c' G : ℝ) = (((N + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2) : ℕ) : ℝ) +
      ((((contsSpec m ℓ d (memH G)).map fun K =>
      ((List.range m).map fun i => tCountLam c' (padG (restrictG G (insert i K)))).sum).sum : ℕ) : ℝ) := by
    unfold tMinLam; rw [Nat.cast_add]
  rw [htm, hsplit]
  push_cast
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (max aR 0 * tspRate n) := by positivity
  have hQ0 : (0 : ℝ) ≤ Q := by positivity
  have h2 : ((contsSpec m ℓ d (memH G)).length : ℝ) * (m * (k * E)) ≤ Q * (k * E) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl2r (by positivity)
  have hQX : (Q : ℝ) ≤ (2 : ℝ) ^ (max aR 0 * tspRate n) := hQR.trans hRR
  have h3 : (Q : ℝ) * (k * E) ≤ (2 : ℝ) ^ (max aR 0 * tspRate n) * (k * E) :=
    mul_le_mul_of_nonneg_right hQX (by positivity)
  have h4 : (Q : ℝ) ≤ (2 : ℝ) ^ (max aR 0 * tspRate n) * E := by nlinarith
  have hp1' : ((N : ℝ) + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2) ≤ Q := by exact_mod_cast hP1
  have hp2' := hpart2
  push_cast at hp2'
  nlinarith

end RingCSP.Cont.TM
