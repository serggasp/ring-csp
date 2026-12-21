module

public import RingCSP.Cont.SCMDefs
public import RingCSP.Cont.ELarge
public import RingCSP.Cont.SCSize
public import RingCSP.Cont.SCSparsify
public import RingCSP.Cont.SCWidth
public import RingCSP.Cont.SCParams
public import RingCSP.Cont.SCSub
public import RingCSP.Cont.KEnum
public import RingCSP.Cont.SCEngAdapt

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork

namespace SCR

theorem getD_mem_or' {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some v => left; exact List.mem_of_getElem? h

/-- `log₂ x ≤ 3 √x`. -/
theorem logb_le_sqrt {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 3 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs, show (Real.sqrt x) ^ (2 : ℝ) = x by
      rw [Real.rpow_two, Real.sq_sqrt hx.le]]
  have h2 := Real.log_le_sub_one_of_pos hs
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  unfold Real.logb
  rw [div_le_iff₀ (by linarith), h1]
  nlinarith

/-- `y² / 10 ≤ 2^y`. -/
theorem sq_le_two_rpow {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 10 ≤ (2 : ℝ) ^ y := by
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h : Real.exp (Real.log 2 * y) = Real.exp (Real.log 2 * y / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h]
  have h3 := Real.add_one_le_exp (Real.log 2 * y / 2)
  have h4 : 0 ≤ Real.log 2 * y / 2 + 1 := by positivity
  have h5 : (Real.log 2 * y / 2 + 1) ^ 2 ≤ Real.exp (Real.log 2 * y / 2) ^ 2 :=
    pow_le_pow_left₀ h4 h3 2
  have h7 : 0.345 * y ≤ Real.log 2 * y / 2 + 1 := by nlinarith
  have h8 : (0.345 * y) ^ 2 ≤ (Real.log 2 * y / 2 + 1) ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
  have h6 : y ^ 2 / 10 ≤ (Real.log 2 * y / 2 + 1) ^ 2 := by nlinarith
  linarith

/-- The asymptotic facts, in `q = s^{1/2} = L^{1/4}`. -/
theorem af1 {q : ℝ} (hq : 1000 ≤ q) :
    4 * q ^ 2 * (2 + q ^ 4 + 15 * q ^ 3) ≤ (2 : ℝ) ^ (q ^ 4 / 2) := by
  have h := sq_le_two_rpow (y := q ^ 4 / 2) (by positivity)
  have h1 : 4 * q ^ 2 * (2 + q ^ 4 + 15 * q ^ 3) ≤ 72 * q ^ 6 := by
    have : 1 ≤ q := by linarith
    have h2 : 2 ≤ 2 * q ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) this 4]
    have h3 : 15 * q ^ 3 ≤ 15 * q ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) this 3]
    nlinarith
  have h2 : 72 * q ^ 6 ≤ (q ^ 4 / 2) ^ 2 / 10 := by
    have : 2880 * q ^ 6 ≤ q ^ 2 * q ^ 6 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    nlinarith
  linarith

theorem af2 {q : ℝ} (hq : 1000 ≤ q) :
    10 * q ^ 2 * (2 : ℝ) ^ (15 * q ^ 3) * (3 + q ^ 4 + 15 * q ^ 3) + 2 ≤ (2 : ℝ) ^ (q ^ 4 / 8) := by
  have hq1 : 1 ≤ q := by linarith
  have hA : 10 * q ^ 2 * (3 + q ^ 4 + 15 * q ^ 3) + 2 ≤ 200 * q ^ 6 := by
    have h2 : 3 ≤ 3 * q ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hq1 4]
    have h3 : 15 * q ^ 3 ≤ 15 * q ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hq1 3]
    have h4 : 2 ≤ q ^ 6 := by
      have := one_le_pow₀ (n := 5) hq1
      have e : q ^ 6 = q * q ^ 5 := by ring
      nlinarith
    nlinarith
  have hB : 200 * q ^ 6 ≤ (2 : ℝ) ^ (q ^ 4 / 16) := by
    have h := sq_le_two_rpow (y := q ^ 4 / 16) (by positivity)
    have : 512000 * q ^ 6 ≤ q ^ 2 * q ^ 6 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    nlinarith
  have hC : (2 : ℝ) ^ (15 * q ^ 3) ≤ (2 : ℝ) ^ (q ^ 4 / 16) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : 240 * q ^ 3 ≤ q * q ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    nlinarith
  have hD : (2 : ℝ) ^ (q ^ 4 / 8) = (2 : ℝ) ^ (q ^ 4 / 16) * (2 : ℝ) ^ (q ^ 4 / 16) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hP : 0 < (2 : ℝ) ^ (15 * q ^ 3) := by positivity
  have h1 : (2 : ℝ) ^ (15 * q ^ 3) ≥ 1 := Real.one_le_rpow (by norm_num) (by positivity)
  rw [hD]
  calc 10 * q ^ 2 * (2 : ℝ) ^ (15 * q ^ 3) * (3 + q ^ 4 + 15 * q ^ 3) + 2
      ≤ (10 * q ^ 2 * (3 + q ^ 4 + 15 * q ^ 3) + 2) * (2 : ℝ) ^ (15 * q ^ 3) := by nlinarith
    _ ≤ 200 * q ^ 6 * (2 : ℝ) ^ (15 * q ^ 3) := mul_le_mul_of_nonneg_right hA hP.le
    _ ≤ (2 : ℝ) ^ (q ^ 4 / 16) * (2 : ℝ) ^ (q ^ 4 / 16) :=
        mul_le_mul hB hC hP.le (by positivity)

/-- `⌊log₂ n⌋ ≤ log₂ n < ⌊log₂ n⌋ + 1`. -/
theorem natLog_logb (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 n ∧ Real.logb 2 n < Nat.log 2 n + 1 := by
  have h1 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hn', Real.rpow_natCast]; exact_mod_cast h1
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn']
    have e : ((Nat.log 2 n : ℝ) + 1) = ((Nat.log 2 n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e, Real.rpow_natCast]; exact_mod_cast h2

/-- `ℓ ≤ n / √L` and `n / (2 √L) ≤ ℓ`. -/
theorem scL_bounds (n : ℕ) (hn2 : 2 ≤ n) :
    (scL n : ℝ) ≤ n / Real.sqrt (Real.logb 2 n) ∧
      (3 ≤ Real.sqrt (Real.logb 2 n) → 4 * Real.sqrt (Real.logb 2 n) ≤ n →
        (n : ℝ) / (2 * Real.sqrt (Real.logb 2 n)) ≤ scL n) := by
  have hn : 1 ≤ n := by omega
  obtain ⟨hj1, hj2⟩ := natLog_logb n hn
  have hL1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn2
  set L := Real.logb 2 n
  set j := Nat.log 2 n
  set a := Nat.sqrt j
  have ha1 : j < (a + 1) * (a + 1) := Nat.lt_succ_sqrt j
  have ha2 : a * a ≤ j := Nat.sqrt_le j
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg _) hj1
  have hs_lt : Real.sqrt L < a + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have : ((j : ℕ) : ℝ) + 1 ≤ ((a + 1) * (a + 1) : ℕ) := by exact_mod_cast ha1
    push_cast at this; nlinarith
  have hs_ge : (a : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by positivity) hL0]
    have : ((a * a : ℕ) : ℝ) ≤ j := by exact_mod_cast ha2
    push_cast at this; nlinarith
  have hsdef : scL n = n / (a + 1) := rfl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [hsdef]
    refine le_trans Nat.cast_div_le ?_
    push_cast
    have h : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
    exact div_le_div_of_nonneg_left hn'.le h hs_lt.le
  · intro h3 h4
    have hlt := Nat.lt_div_mul_add (a := n) (b := a + 1) (by omega)
    have hlt' : (n : ℝ) < (n / (a + 1) : ℕ) * (a + 1) + (a + 1) := by exact_mod_cast hlt
    rw [hsdef]
    set ℓ : ℝ := ((n / (a + 1) : ℕ) : ℝ)
    set s := Real.sqrt L
    have hapos : (0 : ℝ) < a + 1 := by positivity
    have h5 : (n : ℝ) / (a + 1) - 1 < ℓ := by
      rw [div_sub_one hapos.ne', div_lt_iff₀ hapos]; linarith
    have h6 : (n : ℝ) / (s + 1) ≤ n / (a + 1) :=
      div_le_div_of_nonneg_left hn'.le hapos (by linarith)
    have h7 : (n : ℝ) / (2 * s) ≤ n / (s + 1) - 1 := by
      rw [div_le_iff₀ (by positivity)]
      have e : ((n : ℝ) / (s + 1) - 1) * (2 * s) = n * (2 * s) / (s + 1) - 2 * s := by
        field_simp
      rw [e, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      nlinarith
    linarith

theorem scB_m (J : SCInst) (pad : List Unit) (r : List ℕ) :
    (scB J pad r).m = (scCsp J r).scopes.length := rfl

theorem scB_scope (J : SCInst) (pad : List Unit) (r : List ℕ) (k : ℕ) :
    (scB J pad r).scope k = (scCsp J r).scopes.getD k [] := rfl

theorem scB_domAt (J : SCInst) (pad : List Unit) (r : List ℕ) (x : ℕ) (hx : x < (scCsp J r).nv) :
    (scB J pad r).domAt x = 2 := by
  show (List.replicate (scCsp J r).nv 2).getD x 1 = 2
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]; simp

theorem scB_bCw (J : SCInst) (pad : List Unit) (r : List ℕ) (k : ℕ) :
    bCw (scB J pad r) k = ((scCsp J r).scopes.getD k []).length := by
  have hsp : ∀ x ∈ (scCsp J r).scopes.getD k [], x < (scCsp J r).nv := by
    intro x hx
    rcases getD_mem_or' (scCsp J r).scopes k [] with h | h
    · exact (scCsp_scopes_nodup J r _ h).2 x hx
    · rw [h] at hx; simp at hx
  unfold bCw
  rw [scB_scope]
  have : ∀ x ∈ (scCsp J r).scopes.getD k [], Real.logb 2 ((scB J pad r).domAt x) = 1 := by
    intro x hx
    rw [scB_domAt J pad r x (hsp x hx)]
    simp
  rw [List.map_congr_left this]
  simp

theorem listSum_range' (z : ℕ) (f : ℕ → ℝ) : ((List.range z).map f).sum = ∑ i ∈ range z, f i := by
  induction z with
  | zero => simp
  | succ z ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem scB_bTw (J : SCInst) (pad : List Unit) (r : List ℕ) :
    bTw (scB J pad r) ≤ 2 * (scCsp J r).nv := by
  set sc := (scCsp J r).scopes
  set N := (scCsp J r).nv
  unfold bTw
  rw [scB_m, listSum_range']
  rw [Finset.sum_congr rfl fun k _ => scB_bCw J pad r k]
  have hspec : ∀ h, (sc.getD h []).Nodup ∧ ∀ x ∈ sc.getD h [], x < N := by
    intro h
    rcases getD_mem_or' sc h [] with h1 | h1
    · exact scCsp_scopes_nodup J r _ h1
    · rw [h1]; simp
  have hcard : ∀ h, (sc.getD h []).length = ((range N).filter fun x => x ∈ sc.getD h []).card := by
    intro h
    obtain ⟨h1, h2⟩ := hspec h
    rw [← List.toFinset_card_of_nodup h1]
    congr 1
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hx => ⟨h2 x hx, hx⟩, fun hx => hx.2⟩
  have hnat : ∑ h ∈ range sc.length, (sc.getD h []).length ≤ 2 * N := by
    simp only [hcard, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ x ∈ range N, (∑ h ∈ range sc.length, if x ∈ sc.getD h [] then 1 else 0) ≤ 2 := by
      intro x hx
      rw [← Finset.card_filter]
      have h2 := scCsp_two_scopes J r x (Finset.mem_range.1 hx)
      have e : ((range sc.length).filter fun h => x ∈ sc.getD h []).card =
          (sc.filter fun s => x ∈ s).length := by
        rw [← List.countP_eq_length_filter]
        clear h2 hcard hspec hx
        induction sc using List.reverseRecOn with
        | nil => simp
        | append_singleton l a ih =>
          rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
            List.countP_append]
          have e1 : (l ++ [a]).getD l.length [] = a := by simp
          have e2 : ((range l.length).filter fun h => x ∈ (l ++ [a]).getD h []) =
              (range l.length).filter fun h => x ∈ l.getD h [] := by
            apply Finset.filter_congr
            intro h hh
            rw [Finset.mem_range] at hh
            rw [List.getD_append _ _ _ _ hh]
          rw [e1, e2, ← ih]
          by_cases hxa : x ∈ a
          · rw [if_pos hxa, Finset.card_insert_of_notMem (by simp)]; simp [hxa]
          · rw [if_neg hxa]; simp [hxa]
      rw [e]; exact le_of_eq h2
    calc _ ≤ ∑ x ∈ range N, 2 := Finset.sum_le_sum this
      _ = 2 * N := by simp [mul_comm]
  exact_mod_cast hnat

theorem boundedLists_length_le (bs : List ℕ) (B : ℕ) (h : ∀ b ∈ bs, b ≤ B) :
    (boundedLists bs).length ≤ (B + 1) ^ bs.length := by
  induction bs with
  | nil => simp [boundedLists]
  | cons b bs ih =>
    simp only [boundedLists, List.length_flatMap, List.length_map, List.length_cons]
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb := h b List.mem_cons_self
    rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, pow_succ]
    calc (b + 1) * (boundedLists bs).length ≤ (B + 1) * (B + 1) ^ bs.length :=
          Nat.mul_le_mul (by omega) ih'
      _ = _ := Nat.mul_comm _ _

theorem scPairs_length_le' (J : SCInst) (k : ℕ) (hk : ∀ i < J.m, (J.setOf i).card ≤ k) (p q : ℕ) :
    (scPairs J p q).length ≤ k * J.m := by
  unfold scPairs
  rw [List.length_flatMap]
  have := List.sum_le_length_nsmul (((List.range J.m).filter fun i => i % scZ J = p).map
      fun a => (List.map (fun u => (a, u))
        (List.filter (fun u => decide (u % scZ J = q)) ((J.setOf a).sort fun x1 x2 => x1 ≤ x2))).length) k
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have hi' := (List.mem_range.1 (List.mem_filter.1 hi).1)
      simp only [List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      rw [length_sort]; exact hk i hi')
  simp only [List.length_map, smul_eq_mul] at this ⊢
  refine this.trans ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ((List.length_filter_le _ _).trans (by simp))

theorem scBL_length_le (J : SCInst) (k : ℕ) (hk : ∀ i < J.m, (J.setOf i).card ≤ k) :
    (scBL J).length ≤ (k * J.m + 1) ^ (scZ J * scZ J) := by
  unfold scBL
  have := boundedLists_length_le (scBounds J) (k * J.m) (by
    intro b hb
    unfold scBounds at hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact scPairs_length_le' J k hk _ _)
  unfold scBounds at this ⊢
  simpa using this

theorem nat_sqrt_bounds (n : ℕ) :
    Real.sqrt n < Nat.sqrt n + 1 ∧ (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
  have h1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  constructor
  · rw [Real.sqrt_lt' (by positivity)]
    have : (n : ℝ) < ((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : ℕ) := by exact_mod_cast h1
    push_cast at this; nlinarith
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    have : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at this; nlinarith

theorem scZ_bounds (J : SCInst) :
    Real.sqrt (Real.sqrt J.n) < scZ J ∧ (scZ J : ℝ) ≤ Real.sqrt (Real.sqrt J.n) + 1 := by
  obtain ⟨a1, a2⟩ := nat_sqrt_bounds J.n
  obtain ⟨b1, b2⟩ := nat_sqrt_bounds (Nat.sqrt J.n)
  have hz : (scZ J : ℝ) = Nat.sqrt (Nat.sqrt J.n) + 1 := by unfold scZ; push_cast; ring
  rw [hz]
  constructor
  · -- √√n < √(b+1) ≤ c + 1
    have h1 : Real.sqrt (Real.sqrt J.n) < Real.sqrt ((Nat.sqrt J.n : ℝ) + 1) :=
      Real.sqrt_lt_sqrt (by positivity) a1
    have h2 : Real.sqrt ((Nat.sqrt J.n : ℝ) + 1) ≤ Nat.sqrt (Nat.sqrt J.n) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h3 : Nat.sqrt J.n < (Nat.sqrt (Nat.sqrt J.n) + 1) * (Nat.sqrt (Nat.sqrt J.n) + 1) :=
        Nat.lt_succ_sqrt _
      have : ((Nat.sqrt J.n : ℕ) : ℝ) + 1 ≤
          ((Nat.sqrt (Nat.sqrt J.n) + 1) * (Nat.sqrt (Nat.sqrt J.n) + 1) : ℕ) := by exact_mod_cast h3
      push_cast at this; nlinarith
    linarith
  · have : (Nat.sqrt (Nat.sqrt J.n) : ℝ) ≤ Real.sqrt (Real.sqrt J.n) :=
      b2.trans (Real.sqrt_le_sqrt a2)
    linarith

theorem logb_le_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h := Real.log_le_sub_one_of_pos hx
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem trick {t T A : ℝ} (ht : 0 < t) (htT : t ≤ T) (hTA : T ≤ A) :
    t * Real.logb 2 (A / t) ≤ T * Real.logb 2 (A / T) + 2 * T := by
  have hT : 0 < T := lt_of_lt_of_le ht htT
  have hA : 0 < A := lt_of_lt_of_le hT hTA
  have e : A / t = (A / T) * (T / t) := by field_simp
  rw [e, Real.logb_mul (by positivity) (by positivity)]
  have h1 : 0 ≤ Real.logb 2 (A / T) := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hT]; linarith)
  have h2 : t * Real.logb 2 (T / t) ≤ 2 * T := by
    have := logb_le_two_mul (x := T / t) (by positivity)
    calc t * Real.logb 2 (T / t) ≤ t * (2 * (T / t)) := mul_le_mul_of_nonneg_left this ht.le
      _ = 2 * T := by field_simp
  nlinarith

theorem logb_three_ge : (1.5 : ℝ) ≤ Real.logb 2 3 := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
  have : (2 : ℝ) ^ (1.5 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [this]
  have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2.25 by norm_num)
  rw [show (2.25 : ℝ) = 1.5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  linarith

/-- The bound on `d`. -/
theorem scD_le (n k k' : ℕ) (s : ℝ) (hk' : 1 ≤ k') (hkk : k' ≤ k) (hs : 3 * (k : ℝ) ≤ s)
    (hn : 0 < n) (hℓ : (n : ℝ) / (2 * s) ≤ scL n) :
    (scD n k' : ℝ) ≤ (2 : ℝ) ^ (5 * k * Real.logb 2 (s / k)) := by
  have hk0 : (0 : ℝ) < k' := by exact_mod_cast hk'
  have hkk' : (k' : ℝ) ≤ k := by exact_mod_cast hkk
  have hk1 : (1 : ℝ) ≤ k := by linarith [show (1 : ℝ) ≤ k' by exact_mod_cast hk']
  have hs0 : 0 < s := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ0 : (0 : ℝ) < scL n := lt_of_lt_of_le (by positivity) hℓ
  unfold scD
  set ℓ := scL n
  -- the base
  have hb : (((6 * n / (k' * ℓ) : ℕ) : ℝ) + 1) ≤ 13 * s / k' := by
    have h1 : (((6 * n / (k' * ℓ) : ℕ) : ℝ)) ≤ 6 * n / (k' * ℓ) := by
      have := Nat.cast_div_le (m := 6 * n) (n := k' * ℓ) (α := ℝ); push_cast at this; exact this
    have h2 : (6 * n : ℝ) / (k' * ℓ) ≤ 12 * s / k' := by
      rw [div_le_div_iff₀ (by positivity) hk0]
      have : (n : ℝ) ≤ 2 * s * ℓ := by rw [div_le_iff₀ (by positivity)] at hℓ; linarith
      nlinarith
    have h3 : (1 : ℝ) ≤ s / k' := by rw [le_div_iff₀ hk0]; linarith
    have : 12 * s / k' + 1 ≤ 13 * s / k' := by
      have e : 13 * s / k' = 12 * s / k' + s / k' := by ring
      linarith
    linarith
  push_cast
  have hpos : (0 : ℝ) < ((6 * n / (k' * ℓ) : ℕ) : ℝ) + 1 := by positivity
  calc ((((6 * n / (k' * ℓ) : ℕ) : ℝ) + 1)) ^ k' ≤ (13 * s / k') ^ k' :=
        pow_le_pow_left₀ hpos.le hb k'
    _ = (2 : ℝ) ^ ((k' : ℝ) * Real.logb 2 (13 * s / k')) := by
        rw [mul_comm ((k' : ℝ)), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
          (by positivity), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (5 * k * Real.logb 2 (s / k)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h1 := trick (t := k') (T := k) (A := 13 * s) hk0 hkk' (by linarith)
        have h2 : Real.logb 2 (13 * s / k) = Real.logb 2 13 + Real.logb 2 (s / k) := by
          rw [mul_div_assoc, Real.logb_mul (by norm_num) (by positivity)]
        have h3 : Real.logb 2 13 ≤ 4 := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
        have h4 : (1.5 : ℝ) ≤ Real.logb 2 (s / k) := by
          refine le_trans logb_three_ge (Real.logb_le_logb_of_le (by norm_num) (by norm_num) ?_)
          rw [le_div_iff₀ (by linarith)]; linarith
        rw [h2] at h1
        nlinarith

/-- The parameters of a large instance. -/
structure Par (I : SCInst) (k : ℕ) (s q lam R : ℝ) : Prop where
  hs : s = Real.sqrt (Real.logb 2 I.n)
  hq : q = Real.sqrt s
  hq1 : 1000 ≤ q
  hn : (I.n : ℝ) = 2 ^ (q ^ 4)
  hsq : s = q ^ 2
  hk : 3 * (k : ℝ) ≤ s
  hk1 : 1 ≤ k
  hlam : lam = Real.logb 2 (s / k)
  hlam1 : 1.5 ≤ lam
  hklam : (k : ℝ) * lam ≤ q ^ 3
  hR : R = k * lam * I.n / s

theorem par_of (I : SCInst) (k : ℕ) (hk1 : 1 ≤ k) (hn2 : 2 ≤ I.n)
    (hκ : (k : ℝ) / Real.sqrt (Real.logb 2 I.n) ≤ 1 / 3) (hL : (10 : ℝ) ^ 12 ≤ Real.logb 2 I.n) :
    Par I k (Real.sqrt (Real.logb 2 I.n)) (Real.sqrt (Real.sqrt (Real.logb 2 I.n)))
      (Real.logb 2 (Real.sqrt (Real.logb 2 I.n) / k)) (scRate k I.n) := by
  set L := Real.logb 2 I.n with hLdef
  set s := Real.sqrt L with hsdef
  set q := Real.sqrt s with hqdef
  have hL0 : 0 ≤ L := by linarith [show (0 : ℝ) < 10 ^ 12 by norm_num]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = L := Real.sq_sqrt hL0
  have hq2 : q ^ 2 = s := Real.sq_sqrt hs0
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hs6 : (10 : ℝ) ^ 6 ≤ s := by
    rw [hsdef, Real.le_sqrt (by norm_num) hL0]; linarith
  have hq1 : 1000 ≤ q := by
    rw [hqdef, Real.le_sqrt (by norm_num) hs0]; linarith
  have hn0 : (0 : ℝ) < I.n := by exact_mod_cast (show 0 < I.n by omega)
  have hspos : 0 < s := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk3 : 3 * (k : ℝ) ≤ s := by rw [div_le_iff₀ hspos] at hκ; linarith
  have hlam1 : 1.5 ≤ Real.logb 2 (s / k) :=
    le_trans logb_three_ge (Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ hk0]; linarith))
  refine ⟨rfl, rfl, hq1, ?_, hq2.symm, hk3, hk1, rfl, hlam1, ?_, ?_⟩
  · rw [show q ^ 4 = L by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2, hs2], hLdef,
      Real.rpow_logb (by norm_num) (by norm_num) hn0]
  · have h1 : Real.logb 2 (s / k) ≤ Real.logb 2 s :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (div_le_self hs0 (by exact_mod_cast hk1))
    have h2 : Real.logb 2 s ≤ 3 * Real.sqrt s := logb_le_sqrt hspos
    have h3 : (k : ℝ) ≤ q ^ 2 / 3 := by rw [hq2]; linarith
    have hl0 : 0 ≤ Real.logb 2 (s / k) := by linarith
    calc (k : ℝ) * Real.logb 2 (s / k) ≤ (q ^ 2 / 3) * (3 * q) := by
          apply mul_le_mul h3 (by rw [← hqdef] at h2; linarith) hl0 (by positivity)
      _ = q ^ 3 := by ring
  · unfold scRate
    simp only []
    rw [← hLdef, ← hsdef, one_div_div]
    ring

/-- The common facts of a large instance. -/
theorem large_facts (I : SCInst) (k : ℕ) (s q lam R : ℝ) (P : Par I k s q lam R) :
    let n : ℝ := I.n
    0 < s ∧ 1 ≤ q ∧ 2 ≤ I.n ∧ n / (2 * s) ≤ scL I.n ∧ (scL I.n : ℝ) ≤ n / s ∧
      5 * s ≤ n ∧ 0 ≤ R ∧ (k : ℝ) * n / s ≤ R ∧ 5 * k * lam ≤ R ∧ 1 ≤ (k : ℝ) * lam := by
  intro n
  obtain ⟨hs, hq, hq1, hn, hsq, hk, hk1, hlam, hlam1, hklam, hR⟩ := P
  have hq0 : 1 ≤ q := by linarith
  have hspos : 0 < s := by rw [hsq]; positivity
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  -- n is huge
  have hnbig : 4 * q ^ 2 * (2 + q ^ 4 + 15 * q ^ 3) ≤ (2 : ℝ) ^ (q ^ 4 / 2) := af1 hq1
  have hhalf : (2 : ℝ) ^ (q ^ 4 / 2) * (2 : ℝ) ^ (q ^ 4 / 2) = n := by
    rw [← Real.rpow_add (by norm_num)]; show _ = (I.n : ℝ); rw [hn]; ring_nf
  have hh1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q ^ 4 / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq0
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq0
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq0
  have h5s : 5 * s ≤ n := by
    have : 5 * s ≤ (2 : ℝ) ^ (q ^ 4 / 2) := by rw [hsq]; nlinarith
    nlinarith
  have hn2 : 2 ≤ I.n := by
    have : (2 : ℝ) ≤ n := by nlinarith
    have : (2 : ℝ) ≤ (I.n : ℝ) := this
    exact_mod_cast this
  obtain ⟨hl1, hl2⟩ := scL_bounds I.n hn2
  rw [← hs] at hl1 hl2
  have hn0 : (0 : ℝ) < n := by positivity
  have hRk : (k : ℝ) * n / s ≤ R := by
    rw [hR, div_le_div_iff_of_pos_right hspos]
    have : (k : ℝ) * n ≤ k * n * lam := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  refine ⟨hspos, hq0, hn2, hl2 (by rw [hsq]; nlinarith) (by linarith), hl1, h5s, ?_, hRk, ?_, ?_⟩
  · rw [hR]; have : 0 ≤ lam := by linarith
    positivity
  · rw [hR, le_div_iff₀ hspos]
    have : 0 ≤ (k : ℝ) * lam := by have : 0 ≤ lam := by linarith
                                   positivity
    nlinarith
  · nlinarith

theorem A_facts (q : ℝ) (hq : 1000 ≤ q) :
    let A : ℝ := (2 : ℝ) ^ (q ^ 4 / 8)
    (2 : ℝ) ^ (q ^ 4) = A ^ 8 ∧ Real.sqrt (Real.sqrt ((2 : ℝ) ^ (q ^ 4))) = A ^ 2 ∧
      q ^ 2 ≤ A ∧ 2 ≤ A := by
  intro A
  have hA0 : 0 < A := by positivity
  have h8 : (2 : ℝ) ^ (q ^ 4) = A ^ 8 := by
    show _ = ((2 : ℝ) ^ (q ^ 4 / 8)) ^ (8 : ℕ)
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
  refine ⟨h8, ?_, ?_, ?_⟩
  · rw [h8, show A ^ 8 = (A ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity),
      show A ^ 4 = (A ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  · have h := af2 hq
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (15 * q ^ 3) := Real.one_le_rpow (by norm_num) (by positivity)
    have : q ^ 2 ≤ 10 * q ^ 2 * (2 : ℝ) ^ (15 * q ^ 3) * (3 + q ^ 4 + 15 * q ^ 3) := by
      have h3 : (1 : ℝ) ≤ 3 + q ^ 4 + 15 * q ^ 3 := by
        nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ q) 4, pow_nonneg (by linarith : (0:ℝ) ≤ q) 3]
      have : q ^ 2 ≤ q ^ 2 * (2 : ℝ) ^ (15 * q ^ 3) := le_mul_of_one_le_right (by positivity) h1
      nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ q ^ 2 * (2 : ℝ) ^ (15 * q ^ 3) by positivity)]
    show q ^ 2 ≤ (2 : ℝ) ^ (q ^ 4 / 8); linarith
  · have h := af2 hq
    have : 0 ≤ 10 * q ^ 2 * (2 : ℝ) ^ (15 * q ^ 3) * (3 + q ^ 4 + 15 * q ^ 3) := by positivity
    show 2 ≤ (2 : ℝ) ^ (q ^ 4 / 8); linarith

theorem scope_arith (n s q k d A z Cc l : ℝ) (hnA : n = A ^ 8) (hz1 : A ^ 2 < z)
    (hz2 : z ≤ 2 * A ^ 2) (hC : Cc ≤ 2 * (n / s) * d) (hk3 : 3 * k ≤ s) (hk1 : 1 ≤ k) (hs : 0 < s)
    (hsA : s ≤ A) (hd1 : 1 ≤ d) (hl0 : 0 ≤ l) (hl : l ≤ q ^ 4 + 5 * q ^ 3)
    (hd2 : 2 + 4 * d * (q ^ 4 + 5 * q ^ 3) ≤ A) (hA2 : 2 ≤ A) (hCc : 0 ≤ Cc) :
    z + (n / z + 1 + k * (Cc / z + 1)) * l ≤ A ^ 7 := by
  have hA0 : 0 < A := by linarith
  have hA6 : 1 ≤ A ^ 6 := one_le_pow₀ (by linarith)
  have hz0 : 0 < z := lt_of_le_of_lt (by positivity) hz1
  have hnz : n / z ≤ A ^ 6 := by
    rw [div_le_iff₀ hz0, hnA]
    have : A ^ 8 = A ^ 6 * A ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hz1.le (by positivity)
  have hCz : Cc / z ≤ 2 * A ^ 6 * d / s := by
    rw [div_le_iff₀ hz0]
    calc Cc ≤ 2 * (n / s) * d := hC
      _ = 2 * A ^ 6 * d / s * A ^ 2 := by rw [hnA]; field_simp
      _ ≤ 2 * A ^ 6 * d / s * z := mul_le_mul_of_nonneg_left hz1.le (by positivity)
  have hk0 : 0 ≤ k := by linarith
  have h2 : k * (2 * A ^ 6 * d / s) ≤ A ^ 6 * d := by
    rw [show k * (2 * A ^ 6 * d / s) = (2 * k / s) * (A ^ 6 * d) by ring]
    have : 2 * k / s ≤ 1 := by rw [div_le_iff₀ hs]; linarith
    nlinarith [show 0 ≤ A ^ 6 * d by positivity]
  have h3 : k ≤ A ^ 6 := by
    have : A ≤ A ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hinner : n / z + 1 + k * (Cc / z + 1) ≤ 4 * A ^ 6 * d := by
    have h1 : k * (Cc / z + 1) ≤ A ^ 6 * d + A ^ 6 := by
      have := mul_le_mul_of_nonneg_left hCz hk0
      nlinarith
    nlinarith [show A ^ 6 ≤ A ^ 6 * d from le_mul_of_one_le_right (by positivity) hd1]
  have hn0 : 0 ≤ n := by rw [hnA]; positivity
  have hin0 : 0 ≤ n / z + 1 + k * (Cc / z + 1) := by positivity
  have hm : (n / z + 1 + k * (Cc / z + 1)) * l ≤ 4 * A ^ 6 * d * (q ^ 4 + 5 * q ^ 3) :=
    mul_le_mul hinner hl hl0 (by positivity)
  have h4 : 2 * A ^ 2 ≤ 2 * A ^ 6 := by
    have := pow_le_pow_right₀ (show (1:ℝ) ≤ A by linarith) (show 2 ≤ 6 by norm_num)
    linarith
  have h5 := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ A ^ 6 by positivity)
  have e : A ^ 7 = A ^ 6 * A := by ring
  nlinarith

/-- The common derived facts of a container. -/
theorem cont_facts (I : SCInst) (k : ℕ) (s q lam R : ℝ) (P : Par I k s q lam R) (C : Finset ℕ)
    (d : ℝ) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ (5 * k * lam)) (hC : (C.card : ℝ) ≤ 2 * (I.n / s) * d) :
    (I.n : ℝ) = ((2 : ℝ) ^ (q ^ 4 / 8)) ^ 8 ∧ ((2 : ℝ) ^ (q ^ 4 / 8)) ^ 2 < scZ (subInst I C) ∧
      (scZ (subInst I C) : ℝ) ≤ 2 * ((2 : ℝ) ^ (q ^ 4 / 8)) ^ 2 ∧ 2 ≤ (2 : ℝ) ^ (q ^ 4 / 8) ∧
      s ≤ (2 : ℝ) ^ (q ^ 4 / 8) ∧ d ≤ (2 : ℝ) ^ (15 * q ^ 3) ∧ Real.logb 2 d ≤ 5 * k * lam ∧
      (k : ℝ) * C.card / I.n ≤ d ∧ (k : ℝ) * C.card + 1 ≤ I.n * d := by
  obtain ⟨hspos, hq0, hn2, -, -, -, -, -, -, hkl1⟩ := large_facts I k s q lam R P
  obtain ⟨-, -, hq1, hn, hsq, hk3, hk1, -, hlam1, hklam, -⟩ := P
  obtain ⟨hA8, hA2, hqA, hA2'⟩ := A_facts q hq1
  have hJn : (subInst I C).n = I.n := rfl
  obtain ⟨hz1, hz2⟩ := scZ_bounds (subInst I C)
  rw [hJn, hn, hA2] at hz1 hz2
  have hA21 : (1 : ℝ) ≤ ((2 : ℝ) ^ (q ^ 4 / 8)) ^ 2 := one_le_pow₀ (by linarith)
  have hn0 : (0 : ℝ) < I.n := by rw [hn]; positivity
  have hn3 : (3 : ℝ) ≤ I.n := by
    rw [hn, hA8]
    have := pow_le_pow_left₀ (by norm_num) hA2' 8
    linarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkC : (k : ℝ) * C.card / I.n ≤ d := by
    rw [div_le_iff₀ hn0]
    calc (k : ℝ) * C.card ≤ k * (2 * (I.n / s) * d) := mul_le_mul_of_nonneg_left hC hk0
      _ = 2 * k / s * (I.n * d) := by ring
      _ ≤ 1 * (I.n * d) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hspos]; linarith
      _ = d * I.n := by ring
  refine ⟨by rw [hn, hA8], hz1, by linarith, hA2', by rw [hsq]; exact hqA,
    hd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)),
    by rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]; exact hd, hkC, ?_⟩
  have h5 : (k : ℝ) * C.card ≤ 2 * (I.n / s) * d * k := by
    have := mul_le_mul_of_nonneg_left hC hk0; linarith
  have h6 : 2 * (I.n / s) * d * k ≤ (2 / 3) * (I.n * d) := by
    have : (k : ℝ) / s ≤ 1 / 3 := by rw [div_le_iff₀ hspos]; linarith
    have e : 2 * ((I.n : ℝ) / s) * d * k = 2 * (k / s) * (I.n * d) := by field_simp
    rw [e]; nlinarith [show (0 : ℝ) ≤ I.n * d by positivity]
  have : (3 : ℝ) ≤ I.n * d := by nlinarith
  linarith

theorem nvN (I : SCInst) (k : ℕ) (s q lam R : ℝ) (P : Par I k s q lam R) (hwf : I.WellFormed)
    (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (C : Finset ℕ) (hCm : C ⊆ range I.m) (d : ℝ) (hd1 : 1 ≤ d)
    (hd : d ≤ 2 ^ (5 * k * lam)) (hC : (C.card : ℝ) ≤ 2 * (I.n / s) * d) (r : List ℕ)
    (hr : r ∈ scGuesses (subInst I C)) :
    ((scCsp (subInst I C) r).nv : ℝ) ≤ 9 * I.n * k * lam := by
  obtain ⟨hnA, hz1, hz2A, hA2', -, -, hlogd, hkC, -⟩ := cont_facts I k s q lam R P C d hd1 hd hC
  obtain ⟨-, -, hn2, -, -, -, -, -, -, hkl1⟩ := large_facts I k s q lam R P
  obtain ⟨hJwf, hJn, -, hJm, hJk⟩ := subInst_wf I hwf C hCm k hk
  have hnv := scCsp_nv_le (subInst I C) k hJwf (by rw [hJn]; omega) hJk r hr
  rw [hJn, hJm] at hnv
  generalize (2 : ℝ) ^ (q ^ 4 / 8) = A at hnA hz1 hz2A hA2'
  have hn0 : (0 : ℝ) < I.n := by rw [hnA]; positivity
  have hzz : (scZ (subInst I C) : ℝ) ^ 2 ≤ I.n := by
    have h1 : (scZ (subInst I C) : ℝ) ^ 2 ≤ (2 * A ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hz2A 2
    have h16 : (2 : ℝ) ^ 4 ≤ A ^ 4 := pow_le_pow_left₀ (by norm_num) hA2' 4
    have h2 : 4 * A ^ 4 ≤ A ^ 4 * A ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e1 : (2 * A ^ 2) ^ 2 = 4 * A ^ 4 := by ring
    have e2 : A ^ 8 = A ^ 4 * A ^ 4 := by ring
    rw [hnA]; linarith
  have hlog1 : Real.logb 2 (1 + k * C.card / I.n) ≤ 1 + 5 * k * lam := by
    have h0 : (0 : ℝ) ≤ k * C.card / I.n :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn0.le
    have h1 : Real.logb 2 (1 + k * C.card / I.n) ≤ Real.logb 2 (2 * d) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have : (I.n : ℝ) * (2 + Real.logb 2 (1 + k * C.card / I.n)) ≤ I.n * (3 + 5 * k * lam) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0.le
  have hn1 : (I.n : ℝ) ≤ I.n * (k * lam) := le_mul_of_one_le_right hn0.le hkl1
  have e : 9 * (I.n : ℝ) * k * lam = 9 * (I.n * (k * lam)) := by ring
  have e2 : (I.n : ℝ) * (3 + 5 * k * lam) = 3 * I.n + 5 * (I.n * (k * lam)) := by ring
  rw [e]; linarith

theorem scopeN (I : SCInst) (k : ℕ) (s q lam R : ℝ) (P : Par I k s q lam R) (hwf : I.WellFormed)
    (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (C : Finset ℕ) (hCm : C ⊆ range I.m) (d : ℝ) (hd1 : 1 ≤ d)
    (hd : d ≤ 2 ^ (5 * k * lam)) (hC : (C.card : ℝ) ≤ 2 * (I.n / s) * d) (r : List ℕ)
    (hr : r ∈ scGuesses (subInst I C)) :
    ∀ sc ∈ (scCsp (subInst I C) r).scopes, (sc.length : ℝ) ≤ (I.n : ℝ) ^ (1 - 1 / 8 : ℝ) := by
  intro sc hsc0
  have hklam := P.hklam
  obtain ⟨hnA, hz1, hz2A, hA2', hsA, hd15, hlogd0, -, hkC1⟩ := cont_facts I k s q lam R P C d hd1 hd hC
  obtain ⟨hspos, hq0, -, -, -, -, -, -, -, -⟩ := large_facts I k s q lam R P
  obtain ⟨-, -, hq1, hn, -, hk3, hk1, -, -, -, -⟩ := P
  obtain ⟨hJwf, hJn, -, hJm, hJk⟩ := subInst_wf I hwf C hCm k hk
  have hsc := scCsp_scope_le (subInst I C) k hJwf hJk r hr sc hsc0
  rw [hJn, hJm] at hsc
  have haf := af2 hq1
  generalize hAd : (2 : ℝ) ^ (q ^ 4 / 8) = A at hnA hz1 hz2A hA2' hsA haf
  have hn0 : (0 : ℝ) < I.n := by rw [hnA]; positivity
  have hA0 : 0 < A := by linarith
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hC0 : (0 : ℝ) ≤ k * C.card := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlog2 : Real.logb 2 (k * C.card + 1) ≤ q ^ 4 + 5 * q ^ 3 := by
    have h2 : Real.logb 2 (I.n * d) = q ^ 4 + Real.logb 2 d := by
      rw [Real.logb_mul hn0.ne' (by linarith), hn, Real.logb_rpow (by norm_num) (by norm_num)]
    have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hkC1
    have hlogd : Real.logb 2 d ≤ 5 * q ^ 3 := by linarith
    rw [h2] at h3
    linarith
  have hl0 : 0 ≤ Real.logb 2 (k * C.card + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hd2 : 2 + 4 * d * (q ^ 4 + 5 * q ^ 3) ≤ A := by
    have h1 : 4 * d * (q ^ 4 + 5 * q ^ 3) ≤
        10 * q ^ 2 * (2 : ℝ) ^ (15 * q ^ 3) * (3 + q ^ 4 + 15 * q ^ 3) := by
      have : 4 * (q ^ 4 + 5 * q ^ 3) ≤ 10 * q ^ 2 * (3 + q ^ 4 + 15 * q ^ 3) := by
        have : 1 ≤ q ^ 2 := one_le_pow₀ hq0
        nlinarith [show 0 ≤ q ^ 4 + 5 * q ^ 3 by positivity]
      have h2 : 4 * d * (q ^ 4 + 5 * q ^ 3) = d * (4 * (q ^ 4 + 5 * q ^ 3)) := by ring
      have h3 : 10 * q ^ 2 * (2 : ℝ) ^ (15 * q ^ 3) * (3 + q ^ 4 + 15 * q ^ 3) =
          (2 : ℝ) ^ (15 * q ^ 3) * (10 * q ^ 2 * (3 + q ^ 4 + 15 * q ^ 3)) := by ring
      rw [h2, h3]
      exact mul_le_mul hd15 this (by positivity) (by positivity)
    linarith
  have h78 : (I.n : ℝ) ^ (1 - 1 / 8 : ℝ) = A ^ 7 := by
    rw [hnA, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
  rw [h78]
  exact hsc.trans (scope_arith I.n s q k d A (scZ (subInst I C)) C.card _ hnA hz1 hz2A hC
    (by exact_mod_cast hk3) hk0 hspos hsA hd1 hl0 hlog2 hd2 hA2' (Nat.cast_nonneg _))

theorem expo (c' : ℝ) (hc' : 0 < c') (I : SCInst) (k : ℕ) (s q lam R : ℝ) (P : Par I k s q lam R)
    (N : ℝ) (hN : N = 9 * I.n * k * lam) (hnN : (I.n : ℝ) ≤ N) :
    c' * Real.sqrt 2 * 2 * N / Real.sqrt (1 / 8 * Real.logb 2 N) ≤ 72 * c' * R := by
  obtain ⟨hspos, hq0, -, -, -, -, -, -, -, -⟩ := large_facts I k s q lam R P
  obtain ⟨-, -, -, hn, hsq, -, -, -, -, -, hR⟩ := P
  have hn0 : (0 : ℝ) < I.n := by rw [hn]; positivity
  have hlogN : q ^ 4 ≤ Real.logb 2 N := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn0 hnN
    rwa [hn, Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hqpos : 0 < q := by linarith
  have h8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hlN0 : 0 ≤ Real.logb 2 N := le_trans (by positivity) hlogN
  have hsqrt : q ^ 2 / Real.sqrt 8 ≤ Real.sqrt (1 / 8 * Real.logb 2 N) := by
    rw [div_le_iff₀ h8, ← Real.sqrt_mul (by positivity)]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith
  have hs8 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
    rw [← Real.sqrt_mul (by norm_num)]
    rw [show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq2pos : 0 < q ^ 2 / Real.sqrt 8 := div_pos (pow_pos hqpos 2) h8
  have hN0 : 0 ≤ N := le_trans hn0.le hnN
  calc c' * Real.sqrt 2 * 2 * N / Real.sqrt (1 / 8 * Real.logb 2 N)
      ≤ c' * Real.sqrt 2 * 2 * N / (q ^ 2 / Real.sqrt 8) :=
        div_le_div_of_nonneg_left (by positivity) hq2pos hsqrt
    _ = 2 * c' * N * (Real.sqrt 2 * Real.sqrt 8) / q ^ 2 := by field_simp
    _ = 72 * c' * R := by
        rw [hs8, hR, hN, ← hsq]; field_simp; ring

theorem engLam_guess (c' : ℝ) (hc' : 0 < c') (I : SCInst) (k : ℕ) (s q lam R : ℝ)
    (P : Par I k s q lam R) (hwf : I.WellFormed) (hk : ∀ i < I.m, (I.setOf i).card ≤ k)
    (C : Finset ℕ) (hCm : C ⊆ range I.m) (d : ℝ) (hd1 : 1 ≤ d) (hd : d ≤ 2 ^ (5 * k * lam))
    (hC : (C.card : ℝ) ≤ 2 * (I.n / s) * d) (pad : List Unit) (r : List ℕ)
    (hr : r ∈ scGuesses (subInst I C)) :
    (engLam c' scEv (scB (subInst I C) pad r) : ℝ) ≤ 2 ^ (72 * c' * R) + 1 := by
  obtain ⟨-, -, hn2, -, -, -, -, -, -, hkl1⟩ := large_facts I k s q lam R P
  have hnv := nvN I k s q lam R P hwf hk C hCm d hd1 hd hC r hr
  have hsc := scopeN I k s q lam R P hwf hk C hCm d hd1 hd hC r hr
  have hn0 : (2 : ℝ) ≤ I.n := by exact_mod_cast hn2
  have hnN : (I.n : ℝ) ≤ 9 * I.n * k * lam := by
    have : (I.n : ℝ) ≤ I.n * (k * lam) := le_mul_of_one_le_right (by linarith) hkl1
    have e : 9 * (I.n : ℝ) * k * lam = 9 * (I.n * (k * lam)) := by ring
    rw [e]; linarith
  have hL : bTw (scB (subInst I C) pad r) ≤ 2 * (9 * I.n * k * lam) :=
    le_trans (scB_bTw _ pad r) (by linarith)
  have hB : ∀ j < (scB (subInst I C) pad r).m, bCw (scB (subInst I C) pad r) j ≤
      (9 * I.n * k * lam) ^ (1 - 1 / 8 : ℝ) := by
    intro j hj
    rw [scB_bCw]
    rw [scB_m] at hj
    have hmem : (scCsp (subInst I C) r).scopes.getD j [] ∈ (scCsp (subInst I C) r).scopes := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    exact (hsc _ hmem).trans (Real.rpow_le_rpow (by linarith) hnN (by norm_num))
  have hE := engLam_le c' 2 (1 / 8) (9 * I.n * k * lam) hc' (by norm_num) (by norm_num) (by norm_num)
    (by linarith) scEv (scB (subInst I C) pad r) (scB_wf _ pad r) hL hB
  exact hE.trans (add_le_add_left (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
    (expo c' hc' I k s q lam R P _ rfl hnN)) 1)

theorem BL_le (I : SCInst) (k : ℕ) (s q lam R : ℝ) (P : Par I k s q lam R) (hwf : I.WellFormed)
    (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (C : Finset ℕ) (hCm : C ⊆ range I.m) (d : ℝ) (hd1 : 1 ≤ d)
    (hd : d ≤ 2 ^ (5 * k * lam)) (hC : (C.card : ℝ) ≤ 2 * (I.n / s) * d) :
    ((scBL (subInst I C)).length : ℝ) ≤ 2 ^ R := by
  have hklam := P.hklam
  obtain ⟨hnA, hz1, hz2A, hA2', -, -, hlogd, -, hkC1⟩ := cont_facts I k s q lam R P C d hd1 hd hC
  obtain ⟨hspos, hq0, -, -, -, -, -, hRk, -, -⟩ := large_facts I k s q lam R P
  obtain ⟨-, -, hq1, hn, hsq, -, hk1, -, -, -, -⟩ := P
  obtain ⟨-, -, -, hJm, hJk⟩ := subInst_wf I hwf C hCm k hk
  have hBL := scBL_length_le (subInst I C) k hJk
  rw [hJm] at hBL
  have haf := af1 hq1
  have hA4 : ((2 : ℝ) ^ (q ^ 4 / 8)) ^ 4 = (2 : ℝ) ^ (q ^ 4 / 2) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num; ring_nf
  generalize hAd : (2 : ℝ) ^ (q ^ 4 / 8) = A at hnA hz1 hz2A hA2' hA4
  rw [← hA4] at haf
  have hn0 : (0 : ℝ) < I.n := by rw [hnA]; positivity
  set z := scZ (subInst I C)
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  -- (k |C| + 1)^{z²} ≤ (n d)^{z²} = 2^{z² log₂ (n d)}
  have h1 : ((k * C.card + 1) ^ (z * z) : ℕ) ≤ ((I.n : ℝ) * d) ^ (z * z) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) hkC1 _
  have hnd0 : (0 : ℝ) < I.n * d := by positivity
  have h2 : ((I.n : ℝ) * d) ^ (z * z) = (2 : ℝ) ^ ((z * z : ℕ) * Real.logb 2 (I.n * d)) := by
    rw [mul_comm ((z * z : ℕ) : ℝ), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
      (by norm_num) hnd0, Real.rpow_natCast]
  have hlog : Real.logb 2 (I.n * d) ≤ q ^ 4 + 5 * q ^ 3 := by
    rw [Real.logb_mul hn0.ne' (by linarith), hn, Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  have hzz : ((z * z : ℕ) : ℝ) ≤ 4 * A ^ 4 := by
    push_cast
    have : (z : ℝ) * z ≤ (2 * A ^ 2) * (2 * A ^ 2) :=
      mul_le_mul hz2A hz2A (by positivity) (by positivity)
    nlinarith
  have hR' : A ^ 8 / q ^ 2 ≤ R := by
    have : (k : ℝ) * I.n / s ≥ I.n / s := by
      rw [ge_iff_le, div_le_div_iff_of_pos_right hspos]; nlinarith
    rw [← hnA, ← hsq]; linarith
  have hlogn : 0 ≤ Real.logb 2 (I.n * d) := Real.logb_nonneg (by norm_num) (by nlinarith)
  have hexp : ((z * z : ℕ) : ℝ) * Real.logb 2 (I.n * d) ≤ R := by
    have hq2 : 0 < q ^ 2 := by positivity
    calc ((z * z : ℕ) : ℝ) * Real.logb 2 (I.n * d) ≤ 4 * A ^ 4 * (q ^ 4 + 5 * q ^ 3) :=
          mul_le_mul hzz hlog hlogn (by positivity)
      _ ≤ A ^ 8 / q ^ 2 := by
          rw [le_div_iff₀ hq2]
          have h3 : 4 * q ^ 2 * (q ^ 4 + 5 * q ^ 3) ≤ A ^ 4 := by
            have : 0 ≤ q ^ 3 := by positivity
            nlinarith
          have e : A ^ 8 = A ^ 4 * A ^ 4 := by ring
          rw [e]
          nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ A ^ 4 by positivity)]
      _ ≤ R := hR'
  calc ((scBL (subInst I C)).length : ℝ) ≤ ((k * C.card + 1) ^ (z * z) : ℕ) := by exact_mod_cast hBL
    _ ≤ _ := h1
    _ = _ := h2
    _ ≤ 2 ^ R := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

theorem sum_le_len_mul {α : Type} (l : List α) (f : α → ℝ) (M : ℝ) (h : ∀ x ∈ l, f x ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  have := List.sum_le_card_nsmul (l.map f) M (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x hx)
  simpa using this

theorem large (c' : ℝ) (hc' : 0 < c') (I : SCInst) (k : ℕ) (hwf : I.WellFormed) (hn2 : 2 ≤ I.n)
    (hk1 : 1 ≤ k) (hκ : (k : ℝ) / Real.sqrt (Real.logb 2 I.n) ≤ 1 / 3)
    (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (hL : (10 : ℝ) ^ 12 ≤ Real.logb 2 I.n)
    (n0 : ℕ) (hn0 : n0 ≤ I.n) :
    (scLam c' n0 I : ℝ) ≤ 4 * (2 : ℝ) ^ ((7 + 72 * c') * scRate k I.n) := by
  have P := par_of I k hk1 hn2 hκ hL
  generalize Real.logb 2 (Real.sqrt (Real.logb 2 I.n) / k) = lam at P
  generalize Real.sqrt (Real.sqrt (Real.logb 2 I.n)) = q at P
  generalize scRate k I.n = R at P ⊢
  have hs := P.hs
  generalize Real.sqrt (Real.logb 2 I.n) = s at P hs
  obtain ⟨hspos, hq0, -, hℓlo, hℓup, h5s, hR0, hRk, h5R, hkl1⟩ := large_facts I k s q lam R P
  have hk3 := P.hk
  have hlam1 := P.hlam1
  obtain ⟨hk'k, hk'1, hk'⟩ := scK_le I k hk1 hk
  obtain ⟨hℓ1, h2kℓ⟩ := scL_facts I.n k hn2 hk1 hκ
  have h2k'ℓ : 2 * scK I * scL I.n ≤ I.n :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk'k)) h2kℓ
  have hn0' : 0 < I.n := by omega
  have hd := scD_le I.n k (scK I) s hk'1 hk'k hk3 hn0' hℓlo
  rw [← P.hlam] at hd
  have hd1 : (1 : ℝ) ≤ scD I.n (scK I) := by
    have : 1 ≤ scD I.n (scK I) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact_mod_cast this
  set d := scD I.n (scK I) with hddef
  set ℓ := scL I.n with hℓdef
  have hR1 : 0 ≤ R := hR0
  -- d^ℓ ≤ 2^{5R}
  have hdl : (d : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (5 * R) := by
    calc (d : ℝ) ^ ℓ ≤ ((2 : ℝ) ^ (5 * k * lam)) ^ ℓ := pow_le_pow_left₀ (by positivity) hd ℓ
      _ = (2 : ℝ) ^ (5 * k * lam * ℓ) := by rw [← Real.rpow_mul_natCast (by norm_num)]
      _ ≤ (2 : ℝ) ^ (5 * R) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hR := P.hR
          have : (5 * k * lam) * (ℓ : ℝ) ≤ (5 * k * lam) * (I.n / s) :=
            mul_le_mul_of_nonneg_left hℓup (by nlinarith)
          rw [hR]
          calc 5 * k * lam * (ℓ : ℝ) ≤ 5 * k * lam * (I.n / s) := this
            _ = 5 * (k * lam * I.n / s) := by ring
  have hd2 : (d : ℝ) ≤ (2 : ℝ) ^ R :=
    hd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  -- the containers
  obtain ⟨hcl, hcC⟩ := scConts_bounds I hwf hℓ1 h2k'ℓ
  have hfam := famLe_memSC_card_lt I (scK I) hwf hk'1 hk' hℓ1 h2k'ℓ
  have hdfs : (dfsList I.m ℓ (memSC I)).length = (famLe I.m ℓ (memSC I)).card := by
    rw [← dfsList_toFinset I.m ℓ (memSC I) (memSC_downClosed I),
      List.toFinset_card_of_nodup (dfsList_nodup _ _ _)]
  have hdfsR : (((dfsList I.m ℓ (memSC I)).length + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (5 * R) := by
    have : (dfsList I.m ℓ (memSC I)).length + 1 ≤ d ^ ℓ := by rw [hdfs]; exact hfam
    calc (((dfsList I.m ℓ (memSC I)).length + 1 : ℕ) : ℝ) ≤ ((d ^ ℓ : ℕ) : ℝ) := by exact_mod_cast this
      _ = (d : ℝ) ^ ℓ := by push_cast; ring
      _ ≤ _ := hdl
  have h2t : ((2 ^ (scK I * ℓ) : ℕ) : ℝ) ≤ (2 : ℝ) ^ R := by
    push_cast
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hk'r : ((scK I : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'k
    push_cast
    calc (scK I : ℝ) * ℓ ≤ k * (I.n / s) := mul_le_mul hk'r hℓup (by positivity) (by positivity)
      _ = k * I.n / s := by ring
      _ ≤ R := hRk
  -- the engine part: one container
  have hM : ∀ C ∈ scConts I, ((((scBL (subInst I C)).map fun r =>
      scLamR c' (subInst I C) (List.replicate (scPadLen (I.n, I.W, I.sets, I.wt)) ()) r).sum : ℕ) : ℝ)
        ≤ 2 ^ R * (2 * 2 ^ (72 * c' * R)) := by
    intro C hC
    obtain ⟨hCc, hCm⟩ := hcC C hC
    have hCr : (C.card : ℝ) ≤ 2 * (I.n / s) * d := by
      have : (C.card : ℝ) < 2 * ℓ * d := by exact_mod_cast hCc
      have : (2 * ℓ * d : ℝ) ≤ 2 * (I.n / s) * d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      linarith
    have hBL := BL_le I k s q lam R P hwf hk C hCm d hd1 hd hCr
    push_cast
    rw [List.map_map]
    refine le_trans (sum_le_len_mul _ _ (2 * 2 ^ (72 * c' * R)) ?_) ?_
    · intro r hr
      simp only [Function.comp_apply]
      unfold scLamR
      split
      · rename_i hv
        have hg : r ∈ scGuesses (subInst I C) := by
          unfold scGuesses; rw [List.mem_filter]
          refine ⟨hr, ?_⟩
          simp only [scValidP, Bool.and_eq_true] at hv
          exact hv.2
        have := engLam_guess c' hc' I k s q lam R P hwf hk C hCm d hd1 hd hCr
          (List.replicate (scPadLen (I.n, I.W, I.sets, I.wt)) ()) r hg
        have : (1 : ℝ) ≤ 2 ^ (72 * c' * R) := Real.one_le_rpow (by norm_num) (by positivity)
        linarith
      · have : (1 : ℝ) ≤ 2 ^ (72 * c' * R) := Real.one_le_rpow (by norm_num) (by positivity)
        push_cast; linarith
    · exact mul_le_mul_of_nonneg_right hBL (by positivity)
  -- assembly
  unfold scLam
  rw [if_neg (by omega)]
  push_cast
  have hE : ((scConts I).map fun C => ((((scBL (subInst I C)).map fun r =>
      scLamR c' (subInst I C) (List.replicate (scPadLen (I.n, I.W, I.sets, I.wt)) ()) r).sum : ℕ) : ℝ)).sum
        ≤ 2 ^ (5 * R) * (2 ^ R * (2 * 2 ^ (72 * c' * R))) := by
    refine le_trans (sum_le_len_mul _ _ _ hM) ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : ((scConts I).length : ℝ) ≤ ((d ^ ℓ : ℕ) : ℝ) := by exact_mod_cast hcl.le
    push_cast at this; linarith
  rw [List.map_map]
  have hdfs' : ((dfsList I.m ℓ (memSC I)).length : ℝ) + 1 ≤ (2 : ℝ) ^ (5 * R) := by
    exact_mod_cast hdfsR
  have hd' : (d : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ R := by linarith
  have h2t' : (2 : ℝ) ^ (scK I * ℓ) ≤ (2 : ℝ) ^ R := by exact_mod_cast h2t
  have hF : ((dfsList I.m ℓ (memSC I)).length + 1 : ℝ) * ((d : ℝ) + 1) * (2 : ℝ) ^ (scK I * ℓ) ≤
      2 ^ (5 * R) * (2 * 2 ^ R) * 2 ^ R := by
    apply mul_le_mul (mul_le_mul hdfs' hd' (by positivity) (by positivity)) h2t' (by positivity)
      (by positivity)
  have hE' : ((scConts I).map ((fun x : ℕ => (x : ℝ)) ∘ fun C => ((scBL (subInst I C)).map fun r =>
      scLamR c' (subInst I C) (List.replicate (scPadLen (I.n, I.W, I.sets, I.wt)) ()) r).sum)).sum
        ≤ 2 ^ (5 * R) * (2 ^ R * (2 * 2 ^ (72 * c' * R))) := hE
  have e1 : (2 : ℝ) ^ (5 * R) * (2 * 2 ^ R) * 2 ^ R = 2 * 2 ^ (7 * R) := by
    have : (2 : ℝ) ^ (7 * R) = 2 ^ (5 * R) * 2 ^ R * 2 ^ R := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [this]; ring
  have e2 : (2 : ℝ) ^ (5 * R) * (2 ^ R * (2 * 2 ^ (72 * c' * R))) = 2 * 2 ^ ((6 + 72 * c') * R) := by
    have : (2 : ℝ) ^ ((6 + 72 * c') * R) = 2 ^ (5 * R) * 2 ^ R * 2 ^ (72 * c' * R) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [this]; ring
  have h7 : (2 : ℝ) ^ (7 * R) ≤ 2 ^ ((7 + 72 * c') * R) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h6 : (2 : ℝ) ^ ((6 + 72 * c') * R) ≤ 2 ^ ((7 + 72 * c') * R) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  rw [e1] at hF
  rw [e2] at hE'
  linarith

theorem rate_nonneg (I : SCInst) (k : ℕ) (hn2 : 2 ≤ I.n) (hk1 : 1 ≤ k)
    (hκ : (k : ℝ) / Real.sqrt (Real.logb 2 I.n) ≤ 1 / 3) : 0 ≤ scRate k I.n := by
  unfold scRate
  simp only []
  have hL : 1 ≤ Real.logb 2 (I.n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (2 : ℝ) ≤ I.n := by exact_mod_cast hn2
    simpa using this
  have hs : 0 < Real.sqrt (Real.logb 2 I.n) := Real.sqrt_pos.2 (by linarith)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hκ0 : 0 < (k : ℝ) / Real.sqrt (Real.logb 2 I.n) := div_pos hk0 hs
  have h3 : 1 ≤ 1 / ((k : ℝ) / Real.sqrt (Real.logb 2 I.n)) := by
    rw [le_div_iff₀ hκ0]; linarith
  have := Real.logb_nonneg (b := 2) (by norm_num) h3
  positivity

end SCR

open SCR in
theorem scLam_le (c' : ℝ) (hc' : 0 < c') :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n0 C : ℕ, ∀ (I : SCInst) (k : ℕ), I.WellFormed → 2 ≤ I.n → 1 ≤ k →
      (k : ℝ) / Real.sqrt (Real.logb 2 I.n) ≤ 1 / 3 → (∀ i < I.m, (I.setOf i).card ≤ k) →
      (scLam c' n0 I : ℝ) ≤
        C * (2 : ℝ) ^ (c₀ * scRate k I.n) * (I.n + I.W + (encNats I.nats).length + 1) ^ C := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℝ) = 10 ^ 12 := ⟨10 ^ 12, by norm_num⟩
  refine ⟨7 + 72 * c', by positivity, 2 ^ M, 4 + 2 ^ (2 ^ M), ?_⟩
  intro I k hwf hn2 hk1 hκ hk
  have hR := rate_nonneg I k hn2 hk1 hκ
  have h2R : (1 : ℝ) ≤ (2 : ℝ) ^ ((7 + 72 * c') * scRate k I.n) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hP : (1 : ℝ) ≤ ((I.n : ℝ) + I.W + (encNats I.nats).length + 1) ^ (4 + 2 ^ (2 ^ M)) :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ (I.n : ℝ) + I.W + (encNats I.nats).length := by positivity
                    linarith)
  generalize ((I.n : ℝ) + I.W + (encNats I.nats).length + 1) ^ (4 + 2 ^ (2 ^ M)) = P at hP ⊢
  generalize hX : (2 : ℝ) ^ ((7 + 72 * c') * scRate k I.n) = X at h2R
  have hC : (4 : ℝ) ≤ ((4 + 2 ^ (2 ^ M) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right 4 _
  rcases Nat.lt_or_ge I.n (2 ^ M) with hsmall | hsmall
  · unfold scLam
    rw [if_pos hsmall]
    have h1 : (2 : ℕ) ^ I.n ≤ 4 + 2 ^ (2 ^ M) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) hsmall.le) (Nat.le_add_left _ _)
    have h1' : ((2 ^ I.n : ℕ) : ℝ) ≤ ((4 + 2 ^ (2 ^ M) : ℕ) : ℝ) := by exact_mod_cast h1
    generalize ((4 + 2 ^ (2 ^ M) : ℕ) : ℝ) = Cr at h1' hC ⊢
    have : Cr * 1 ≤ Cr * (X * P) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have e : Cr * X * P = Cr * (X * P) := by ring
    push_cast at h1' ⊢
    linarith
  · have hL : (10 : ℝ) ^ 12 ≤ Real.logb 2 I.n := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), ← hM, Real.rpow_natCast]
      exact_mod_cast hsmall
    have hmain := large c' hc' I k hwf hn2 hk1 hκ hk hL _ hsmall
    rw [hX] at hmain
    generalize ((4 + 2 ^ (2 ^ M) : ℕ) : ℝ) = Cr at hC ⊢
    have h1 : 4 * X ≤ Cr * X := mul_le_mul_of_nonneg_right hC (by linarith)
    have h2 : Cr * X * 1 ≤ Cr * X * P := mul_le_mul_of_nonneg_left hP (by nlinarith)
    linarith

end RingCSP.Cont.SC
