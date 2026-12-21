module

public import RingCSP.Cont.PMDefs
public import RingCSP.Cont.PMRuns
public import RingCSP.Cont.PSparsify
public import RingCSP.Cont.PGen
public import RingCSP.Cont.PRate
public import RingCSP.Cont.ELarge

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpec RingCSPSpecCont RingCSPSpecUniform RingCSP.Cont Groundwork

/-! ### `bParL = bPar` -/

private theorem Q_find?_range'_eq (P : ℕ → Bool) (p : ℕ) :
    ∀ (n a : ℕ), a ≤ p → p < a + n → P p = true → (∀ q, a ≤ q → q < p → P q = false) →
      (List.range' a n).find? P = some p
  | 0, a, h1, h2, _, _ => by omega
  | n + 1, a, h1, h2, hp, hmin => by
    rw [List.range'_succ, List.find?_cons]
    by_cases hap : a = p
    · subst hap; simp [hp]
    · have hlt : a < p := by omega
      rw [hmin a le_rfl hlt]
      exact Q_find?_range'_eq P p n (a + 1) (by omega) (by omega) hp
        (fun q hq1 hq2 => hmin q (by omega) hq2)

private theorem Q_bParL_eq (d k : ℕ) : bParL d k = bPar d k := by
  unfold bParL bPar
  congr 1
  have hex : ∃ b, bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b := ⟨bTarget k, Or.inr le_rfl⟩
  have hle : Nat.find hex ≤ bTarget k := Nat.find_min' hex (Or.inr le_rfl)
  rw [List.range_eq_range', Q_find?_range'_eq _ (Nat.find hex) (bTarget k + 1) 0 (by omega)
    (by omega) (by simpa using Nat.find_spec hex)]
  · rfl
  · intro q _ hq
    have := Nat.find_min hex hq
    simpa using this

/-! ### The rate -/

private theorem Q_pkRate_nonneg (d k : ℕ) : 0 ≤ pkRate d k := by
  unfold pkRate
  have h1 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h2 : 0 ≤ Real.logb 2 (Real.logb 2 ((k : ℝ) + 4)) := Real.logb_nonneg (by norm_num) h1
  have h3 : 0 ≤ Real.logb 2 ((k : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  positivity

/-- `b ≤ 2 C pkRate` for `k ≥ 1`. -/
private theorem Q_b_le (d : ℕ) (hd : 2 ≤ d) (C : ℝ)
    (hrate : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * (bPar d k : ℝ) ^ (d - 1) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤
      C * pkRate d k) (k : ℕ) (hk : 1 ≤ k) : (bPar d k : ℝ) ≤ 2 * C * pkRate d k := by
  have hb2 := bPar_two_le d k
  have hb : (2 : ℝ) ≤ bPar d k := by exact_mod_cast hb2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbd : (bPar d k : ℝ) ≤ (bPar d k : ℝ) ^ (d - 1) := by
    calc (bPar d k : ℝ) = (bPar d k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hlog : Real.logb 2 ((k : ℝ) + 2) < (k : ℝ) + 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    have : (k + 2 : ℕ) < 2 ^ (k + 2) := Nat.lt_two_pow_self
    have h' : ((k + 2 : ℕ) : ℝ) < ((2 ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    rw [show ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast; exact h'
  have hL0 : 0 < Real.logb 2 ((k : ℝ) + 2) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hsq : Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤ 2 * k := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hsq0 : 0 < Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) := Real.sqrt_pos.2 hL0
  have h1 := hrate k hk
  have hbpow : 0 ≤ (bPar d k : ℝ) ^ (d - 1) := by positivity
  have h2 : (bPar d k : ℝ) ^ (d - 1) ≤
      2 * ((k : ℝ) * (bPar d k : ℝ) ^ (d - 1) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2))) := by
    rw [mul_div_assoc', le_div_iff₀ hsq0]
    nlinarith
  linarith

/-! ### Binomial coefficients -/

private theorem Q_choose_mono (n a : ℕ) : ∀ c, a ≤ c → c ≤ n / 2 → n.choose a ≤ n.choose c
  | 0, h1, _ => by rw [Nat.le_zero.1 h1]
  | c + 1, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact le_rfl
    · exact (Q_choose_mono n a c (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem Q_choose_le_b (d j r b : ℕ) (hd : 1 ≤ d) (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hj : j < (r + 1) * b) : (d * j).choose (d * r) ≤ b ^ (4 * (d * r)) := by
  set q := d * r with hq
  set n := d * j with hn
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have h1 : ((n.choose q : ℕ) : ℝ) ≤ (n : ℝ) ^ q / (q.factorial : ℝ) := Nat.choose_le_pow_div q n
  have h2 : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ 3 ^ q := by
    refine (Real.pow_div_factorial_le_exp q hqR.le q).trans ?_
    rw [show (q : ℝ) = q * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) q
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  have h3 : (n : ℝ) ^ q / (q.factorial : ℝ) = ((n : ℝ) / q) ^ q * ((q : ℝ) ^ q / q.factorial) := by
    rw [div_pow]; field_simp
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h4 : 3 * ((n : ℝ) / q) ≤ (b : ℝ) ^ 4 := by
    rw [hn, hq]; push_cast
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hjR : (j : ℝ) + 1 ≤ ((r : ℝ) + 1) * b := by exact_mod_cast hj
    rw [show (d : ℝ) * j / (d * r) = j / r by field_simp]
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have hb3 : (8 : ℝ) ≤ b ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hbR 3
      norm_num at this; linarith
    have hbr : (0 : ℝ) ≤ b * r := by positivity
    have e1 : (b : ℝ) ^ 4 * r = b ^ 3 * (b * r) := by ring
    have e2 : 8 * ((b : ℝ) * r) ≤ b ^ 3 * (b * r) := mul_le_mul_of_nonneg_right hb3 hbr
    have e3 : ((r : ℝ) + 1) * b ≤ 2 * (r * b) := by nlinarith
    nlinarith
  have h5 : ((n.choose q : ℕ) : ℝ) ≤ ((b ^ (4 * q) : ℕ) : ℝ) := by
    rw [h3] at h1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) / q := by positivity
    calc ((n.choose q : ℕ) : ℝ) ≤ ((n : ℝ) / q) ^ q * 3 ^ q :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (3 * ((n : ℝ) / q)) ^ q := by rw [mul_pow]; ring
      _ ≤ ((b : ℝ) ^ 4) ^ q := pow_le_pow_left₀ (by positivity) h4 q
      _ = ((b ^ (4 * q) : ℕ) : ℝ) := by push_cast; rw [← pow_mul]
  exact_mod_cast h5

/-! ### The level pad -/

private theorem Q_foldr_max_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem Q_two_pow_le (x y : ℝ) (h : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem Q_lpad_le (d : ℕ) (hd : 2 ≤ d) (C : ℝ) (hC : 0 < C)
    (hrate : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) / bPar d k * Real.logb 2 (bPar d k) ≤ C * pkRate d k ∧
      (k : ℝ) * (bPar d k : ℝ) ^ (d - 1) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤ C * pkRate d k)
    (t : SCT) (j : ℕ) (hjk : j ≤ t.1) :
    (lpadLen d j (rOf d t j) : ℝ) ≤ d * j + (2 : ℝ) ^ (4 * d * C * pkRate d t.1) := by
  set k := t.1 with hk
  set b := bPar d k with hb
  have hρ := Q_pkRate_nonneg d k
  have hb2 : 2 ≤ b := bPar_two_le d k
  have hbL : bParL d t.1 = b := Q_bParL_eq d k
  have hK1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * d * C * pkRate d k) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  unfold lpadLen
  push_cast
  suffices h : ((((List.range (rOf d t j + 1)).map fun i => (d * j).choose (d * i)).foldr max 0 : ℕ)
      : ℝ) ≤ (2 : ℝ) ^ (4 * d * C * pkRate d k) by linarith
  unfold rOf
  rw [hbL]
  split_ifs with hjb
  · -- `j < b`: all at most `2^{dj}`
    have h1 := Q_foldr_max_le ((List.range (j + 1)).map fun i => (d * j).choose (d * i)) (2 ^ (d * j))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact Nat.choose_le_two_pow _ _)
    refine (Nat.cast_le.2 h1).trans ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using hK1
    · have hk1 : 1 ≤ k := by omega
      have hbr := Q_b_le d hd C (fun k hk => (hrate k hk).2) k hk1
      push_cast
      rw [← Real.rpow_natCast]
      apply Q_two_pow_le
      push_cast
      have : (j : ℝ) ≤ b := by exact_mod_cast hjb.le
      have hdR : (0 : ℝ) ≤ d := by positivity
      have : (d : ℝ) * j ≤ d * b := mul_le_mul_of_nonneg_left this hdR
      nlinarith
  · -- `j ≥ b`: at most `b^{4dr}`
    rw [not_lt] at hjb
    set r := j / b with hr
    have hr1 : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hrb : r * b ≤ j := Nat.div_mul_le_self j b
    have hjr : j < (r + 1) * b := by
      have := Nat.div_add_mod j b
      have := Nat.mod_lt j (show 0 < b by omega)
      rw [add_mul, one_mul]; nlinarith
    have h2r : 2 * r ≤ j := le_trans (by nlinarith) hrb
    have h1 := Q_foldr_max_le ((List.range (r + 1)).map fun i => (d * j).choose (d * i))
      (b ^ (4 * (d * r))) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have hi' := List.mem_range.1 hi
        refine (Q_choose_mono (d * j) (d * i) (d * r) (Nat.mul_le_mul_left _ (by omega)) ?_).trans
          (Q_choose_le_b d j r b (by omega) hb2 hr1 hjr)
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        nlinarith)
    refine (Nat.cast_le.2 h1).trans ?_
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    have hlogb : 0 ≤ Real.logb 2 b := Real.logb_nonneg (by norm_num) (by linarith)
    have e1 : ((b ^ (4 * (d * r)) : ℕ) : ℝ) = (2 : ℝ) ^ (Real.logb 2 b * (4 * (d * r) : ℕ)) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
        Real.rpow_natCast]
      push_cast; ring
    rw [e1]
    apply Q_two_pow_le
    have hk1 : 1 ≤ k := by omega
    have h3 := (hrate k hk1).1
    rw [← hb] at h3
    have hrk : (r : ℝ) ≤ (k : ℝ) / b := by
      rw [le_div_iff₀ (by linarith)]
      have : r * b ≤ k := le_trans hrb hjk
      exact_mod_cast this
    push_cast
    have hdR : (0 : ℝ) ≤ d := by positivity
    calc Real.logb 2 b * (4 * (d * r)) = 4 * d * (r * Real.logb 2 b) := by ring
      _ ≤ 4 * d * ((k : ℝ) / b * Real.logb 2 b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrk hlogb) (by positivity)
      _ ≤ 4 * d * (C * pkRate d k) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * d * C * pkRate d k := by ring

/-! ### Families -/

private theorem Q_fam_count (m D n : ℕ) (L : List (List ℕ)) :
    (freqOutL m D (capL n L)).length ≤ L.length * n := by
  unfold freqOutL
  rw [List.length_flatMap]
  have h : ∀ x ∈ (capL n L).map (fun Q => ((Q.sublists.filter fun s => decide (s.length < Q.length)).map
      fun s => freqSetL m D (capL n L) s).length), x ≤ n := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hx
    have hQ' := (List.mem_filter.1 hQ).2
    simp only [decide_eq_true_eq] at hQ'
    rw [List.length_map]
    exact ((List.length_filter_le _ _).trans (List.length_sublists Q).le).trans hQ'
  have := List.sum_le_length_nsmul _ _ h
  rw [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))

private theorem Q_count_contains (m : ℕ) (Q : List ℕ) :
    ((List.range m).filter fun a => Q.contains a).length ≤ Q.length := by
  have hnd : ((List.range m).filter fun a => Q.contains a).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le Q)
  intro a ha
  simp only [List.mem_toFinset, List.mem_filter, List.contains_iff_mem] at ha ⊢
  exact ha.2

private theorem Q_sum_ite (p : ℕ → Bool) : ∀ l : List ℕ,
    (l.map fun a => if p a = true then 1 else 0).sum = (l.filter p).length
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.sum_cons, Q_sum_ite p l, List.filter_cons]
    split_ifs <;> simp_all; omega

private theorem Q_sum_cnt (m : ℕ) : ∀ l : List (List ℕ),
    ((List.range m).map fun a => (l.filter fun Q => Q.contains a).length).sum ≤ (l.map List.length).sum
  | [] => by simp
  | Q :: l => by
    have ih := Q_sum_cnt m l
    have e : ∀ a, ((Q :: l).filter fun R => R.contains a).length =
        (if Q.contains a then 1 else 0) + (l.filter fun R => R.contains a).length := by
      intro a; rw [List.filter_cons]; split_ifs <;> simp_all; omega
    simp only [e, List.sum_map_add, List.map_cons, List.sum_cons]
    have h1 : ((List.range m).map fun a => if Q.contains a = true then 1 else 0).sum =
        ((List.range m).filter fun a => Q.contains a).length := by
      exact Q_sum_ite _ _
    have := Q_count_contains m Q
    omega

private theorem Q_fam_card (m D r : ℕ) (L : List (List ℕ)) (hL : ∀ Q ∈ L, Q.length ≤ r)
    (F : List ℕ) (hF : F ∈ freqOutL m D L) : F.length ≤ D * r := by
  simp only [freqOutL, List.mem_flatMap, List.mem_map, List.mem_filter] at hF
  obtain ⟨Q, hQ, s, ⟨hs, -⟩, rfl⟩ := hF
  set LZ := subLL L s with hLZ
  have hQZ : Q ∈ LZ := by
    rw [hLZ]; unfold subLL
    rw [List.mem_filter]
    refine ⟨hQ, ?_⟩
    rw [List.all_eq_true]
    intro x hx
    exact List.contains_iff_mem.2 ((List.mem_sublists.1 hs).subset hx)
  have hn : 1 ≤ LZ.length := List.length_pos_of_mem hQZ
  have hLZr : ∀ R ∈ LZ, R.length ≤ r := fun R hR => hL R (List.mem_of_mem_filter hR)
  set cnt : ℕ → ℕ := fun a => (LZ.filter fun Q => Q.contains a).length with hcnt
  have hsum : ((List.range m).map cnt).sum ≤ LZ.length * r := by
    refine (Q_sum_cnt m LZ).trans ?_
    have := List.sum_le_length_nsmul (LZ.map List.length) r (by
      intro x hx; obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hx; exact hLZr R hR)
    rwa [List.length_map, smul_eq_mul] at this
  unfold freqSetL
  rw [← hLZ]
  set Fs := (List.range m).filter fun a => decide (LZ.length ≤ D * cnt a) with hFs
  have h1 : Fs.length * LZ.length ≤ D * (Fs.map cnt).sum := by
    rw [← List.sum_map_mul_left]
    have := List.sum_le_sum (l := Fs) (f := fun _ => LZ.length) (g := fun a => D * cnt a) (by
      intro a ha
      have := (List.mem_filter.1 ha).2
      simpa using this)
    rw [List.map_const', List.sum_replicate, smul_eq_mul] at this
    exact this
  have h2 : (Fs.map cnt).sum ≤ ((List.range m).map cnt).sum :=
    (List.filter_sublist.map cnt).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h3 : Fs.length * LZ.length ≤ (D * r) * LZ.length := by
    calc Fs.length * LZ.length ≤ D * (Fs.map cnt).sum := h1
      _ ≤ D * (LZ.length * r) := Nat.mul_le_mul_left _ (h2.trans hsum)
      _ = (D * r) * LZ.length := by ring
  exact Nat.le_of_mul_le_mul_right h3 hn

private theorem Q_dPar_le (d j b : ℕ) (hb : 2 ≤ b) (hr : 1 ≤ j / b) : dPar d j b ≤ (6 * b) ^ d := by
  unfold dPar
  apply Nat.pow_le_pow_left
  set r := j / b with hrdef
  have hjr : j < (r + 1) * b := by
    have := Nat.div_add_mod j b
    have := Nat.mod_lt j (show 0 < b by omega)
    rw [add_mul, one_mul]; nlinarith
  have h1 : (j + r - 1) / r ≤ 2 * b := by
    have : (j + r - 1) / r < 2 * b + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have e1 : (r + 1) * b = r * b + b := by ring
      have e2 : (2 * b + 1) * r = 2 * (r * b) + r := by ring
      have e3 : b ≤ r * b := Nat.le_mul_of_pos_left b (by omega)
      omega
    omega
  omega

private theorem Q_lev_facts (d : ℕ) (t : SCT) (pad : List Unit) (j : ℕ) :
    (levOf d t pad j).length ≤ lpadLen d j (rOf d t j) + 1 ∧
      ∀ Q ∈ levOf d t pad j, Q.length ≤ rOf d t j := by
  have h := R_levels_props (primeTD pad (pbound d t.2.2.1)) d j t.2.2.1.length
    (R_primeTD_pos _ _) (psetsL d t.2.2.1) t.2.2.2
    (List.replicate (lpadLen d j (rOf d t j)) ()) (rOf d t j)
  rw [List.length_replicate] at h
  exact ⟨h.1, fun Q hQ => (h.2 Q hQ).1⟩

private theorem Q_fams_len (d : ℕ) (t : SCT) (pad : List Unit) (j : ℕ) :
    (famsL d t pad j).length ≤ (lpadLen d j (rOf d t j) + 1) * lpadLen d j (rOf d t j) :=
  (Q_fam_count _ _ _ _).trans (Nat.mul_le_mul_right _ (Q_lev_facts d t pad j).1)

private theorem Q_fam_F_le (d : ℕ) (hd : 1 ≤ d) (t : SCT) (pad : List Unit) (j : ℕ) (hjb : bParL d t.1 ≤ j)
    (hjk : j ≤ t.1) (F : List ℕ) (hF : F ∈ famsL d t pad j) :
    F.length ≤ 6 ^ d * (t.1 * bPar d t.1 ^ (d - 1)) := by
  have hbL := Q_bParL_eq d t.1
  set b := bPar d t.1 with hb
  have hb2 : 2 ≤ b := bPar_two_le d t.1
  have hr : rOf d t j = j / b := by unfold rOf; rw [if_neg (by omega), hbL]
  have hr1 : 1 ≤ j / b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hcap : ∀ Q ∈ capL (lpadLen d j (rOf d t j)) (levOf d t pad j), Q.length ≤ j / b := by
    intro Q hQ
    rw [← hr]; exact (Q_lev_facts d t pad j).2 Q (List.mem_of_mem_filter hQ)
  have h1 := Q_fam_card _ _ _ _ hcap F (by unfold famsL at hF; exact hF)
  rw [hbL] at h1
  have h2 := Q_dPar_le d j b hb2 hr1
  have hrb : j / b * b ≤ t.1 := (Nat.div_mul_le_self j b).trans hjk
  calc F.length ≤ dPar d j b * (j / b) := h1
    _ ≤ (6 * b) ^ d * (j / b) := Nat.mul_le_mul_right _ h2
    _ ≤ 6 ^ d * (t.1 * b ^ (d - 1)) := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [mul_pow, pow_succ b, Nat.add_sub_cancel]
      calc 6 ^ (e + 1) * (b ^ e * b) * (j / b) = 6 ^ (e + 1) * (b ^ e * (j / b * b)) := by ring
        _ ≤ 6 ^ (e + 1) * (b ^ e * t.1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrb)
        _ = 6 ^ (e + 1) * (t.1 * b ^ e) := by ring

/-! ### The engine on a family -/

private theorem Q_eng_le (c : ℝ) (hc : 0 < c) (d : ℕ) (t : SCT)
    (hlen : ∀ A ∈ t.2.2.1, A.length ≤ d) (j : ℕ) (pad : List Unit) (F : List ℕ) (M : ℝ)
    (hM : 9 ≤ M) (hnv : ((d + 1) * F.length : ℕ) ≤ M) :
    (engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) : ℝ) ≤
      (2 : ℝ) ^ (c * Real.sqrt 2 * 3 * M / Real.sqrt (1 / 2 * Real.logb 2 M)) + 1 := by
  set C := pkCspL t.2.2.1 t.2.2.2 (bigBL t.2.2.2 F) F with hC
  set deg := pad.take ((j + 1) * bigBL t.2.2.2 F) with hdeg
  have hb : famBCsp t.2.2.1 t.2.2.2 j pad F = toBCspU C deg := rfl
  have hWF := R_famB_WF t j pad F
  rw [hb] at hWF ⊢
  have hnv' : C.nv ≤ (d + 1) * F.length := by
    rw [hC, R_pkCspL_eq]
    apply pkCsp_nv_le
    intro i _
    refine (List.toFinset_card_le _).trans ?_
    rcases getD_mem_or t.2.2.1 i with h | h
    · exact hlen _ h
    · rw [h]; simp
  have hm : (toBCspU C deg).m = C.nv := by
    simp only [BCsp.m, BCsp.sc, toBCspU, List.length_map]
    rw [hC, R_pkCspL_len]
  have hsc3 : ∀ k, ((toBCspU C deg).scope k).length ≤ 3 := by
    intro k
    simp only [BCsp.scope, BCsp.sc, toBCspU]
    rcases getD_mem_or (C.cons.map Prod.fst) k with h | h
    · obtain ⟨c', hc', he⟩ := List.mem_map.1 h
      rw [← he]
      have := pkCsp_scopes _ _ _ _ c' (by rw [hC, R_pkCspL_eq] at hc'; exact hc')
      exact this.1
    · rw [h]; simp
  have hcw : ∀ k, bCw (toBCspU C deg) k ≤ 3 := by
    intro k
    have := bCw_le (toBCspU C deg) k 1 (by
      intro x _
      simp only [BCsp.domAt, BCsp.dom, toBCspU, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> simp)
    have h3 : (((toBCspU C deg).scope k).length : ℝ) ≤ 3 := by exact_mod_cast hsc3 k
    push_cast at this
    linarith
  have hnvR : (C.nv : ℝ) ≤ M := le_trans (by exact_mod_cast hnv') hnv
  apply engLam_le c 3 (1 / 2) M hc (by norm_num) (by norm_num) (by norm_num) (by linarith) tabEv _ hWF
  · unfold bTw
    have := List.sum_le_card_nsmul ((List.range (toBCspU C deg).m).map (bCw (toBCspU C deg))) 3 (by
      intro x hx; obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; exact hcw k)
    rw [List.length_map, List.length_range, nsmul_eq_mul, hm] at this
    rw [hm]
    linarith
  · intro k _
    refine (hcw k).trans ?_
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith

private theorem Q_eng_rate (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ)
    (hrate : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * (bPar d k : ℝ) ^ (d - 1) /
      Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤ C * pkRate d k)
    (t : SCT) (hlen : ∀ A ∈ t.2.2.1, A.length ≤ d) (pad : List Unit) (j : ℕ)
    (hjb : bParL d t.1 ≤ j) (hjk : j ≤ t.1) (F : List ℕ) (hF : F ∈ famsL d t pad j) :
    (engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) : ℝ) ≤
      (2 : ℝ) ^ (c * Real.sqrt 2 * 3 * ((d + 1) * 6 ^ d + 10) / Real.sqrt (1 / 2) * C *
        pkRate d t.1) + 1 := by
  set k := t.1 with hk
  set b := bPar d k with hb
  set K : ℕ := (d + 1) * 6 ^ d + 10 with hK
  have hbL := Q_bParL_eq d k
  have hb2 : 2 ≤ b := bPar_two_le d k
  have hk2 : 2 ≤ k := by omega
  have hbp : 1 ≤ b ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
  have hFl := Q_fam_F_le d (by omega) t pad j hjb hjk F hF
  rw [← hb] at hFl
  set Mn : ℕ := K * (k * b ^ (d - 1)) with hMn
  have hkb : k ≤ k * b ^ (d - 1) := Nat.le_mul_of_pos_right _ hbp
  have hM9 : 10 * k ≤ Mn := by
    rw [hMn]; have : 10 ≤ K := by omega
    calc 10 * k ≤ K * k := Nat.mul_le_mul_right _ this
      _ ≤ K * (k * b ^ (d - 1)) := Nat.mul_le_mul_left _ hkb
  have hnvM : (d + 1) * F.length ≤ Mn := by
    rw [hMn]
    calc (d + 1) * F.length ≤ (d + 1) * (6 ^ d * (k * b ^ (d - 1))) := Nat.mul_le_mul_left _ hFl
      _ ≤ K * (k * b ^ (d - 1)) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have hMR : (9 : ℝ) ≤ Mn := by exact_mod_cast (show 9 ≤ Mn by omega)
  have h1 := Q_eng_le c hc d t hlen j pad F Mn hMR (by exact_mod_cast hnvM)
  refine h1.trans (add_le_add_left (Q_two_pow_le _ _ ?_) 1)
  -- the exponent
  have hk1 : 1 ≤ k := by omega
  have hr := hrate k hk1
  rw [← hb] at hr
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hL0 : 0 < Real.logb 2 ((k : ℝ) + 2) := Real.logb_pos (by norm_num) (by linarith)
  have hMk : (k : ℝ) + 2 ≤ Mn := by exact_mod_cast (show k + 2 ≤ Mn by omega)
  have hL1 : Real.logb 2 ((k : ℝ) + 2) ≤ Real.logb 2 Mn :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hMk
  have hs1 : Real.sqrt (1 / 2) * Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤
      Real.sqrt (1 / 2 * Real.logb 2 Mn) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt (1 / 2) * Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 hL0)
  have hnum : 0 ≤ c * Real.sqrt 2 * 3 * (Mn : ℝ) := by positivity
  have hMnR : (Mn : ℝ) = (K : ℝ) * ((k : ℝ) * (b : ℝ) ^ (d - 1)) := by rw [hMn]; push_cast; ring
  have hKR : (K : ℝ) = (d + 1) * 6 ^ d + 10 := by rw [hK]; push_cast; ring
  calc c * Real.sqrt 2 * 3 * (Mn : ℝ) / Real.sqrt (1 / 2 * Real.logb 2 Mn)
      ≤ c * Real.sqrt 2 * 3 * (Mn : ℝ) /
          (Real.sqrt (1 / 2) * Real.sqrt (Real.logb 2 ((k : ℝ) + 2))) :=
        div_le_div_of_nonneg_left hnum hs0 hs1
    _ = c * Real.sqrt 2 * 3 * K / Real.sqrt (1 / 2) *
          ((k : ℝ) * (b : ℝ) ^ (d - 1) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2))) := by
        rw [hMnR]; field_simp
    _ ≤ c * Real.sqrt 2 * 3 * K / Real.sqrt (1 / 2) * (C * pkRate d k) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = c * Real.sqrt 2 * 3 * ((d + 1) * 6 ^ d + 10) / Real.sqrt (1 / 2) * C * pkRate d k := by
        rw [hKR]; ring

/-! ### One target -/

private theorem Q_term_le (c : ℝ) (hc : 0 < c) (d : ℕ) (hd : 2 ≤ d) (C : ℝ) (hC : 0 < C)
    (hrate : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) / bPar d k * Real.logb 2 (bPar d k) ≤ C * pkRate d k ∧
      (k : ℝ) * (bPar d k : ℝ) ^ (d - 1) / Real.sqrt (Real.logb 2 ((k : ℝ) + 2)) ≤ C * pkRate d k)
    (t : SCT) (hlen : ∀ A ∈ t.2.2.1, A.length ≤ d) (j : ℕ) (hjk : j ≤ t.1)
    (hjm : j ≤ t.2.2.1.length) :
    ((lpadN d ((t, List.replicate (gLen d t) ()), j) + rOf d t j + 1 +
      (if j < bParL d t.1 then 0
       else ((famsL d t (List.replicate (gLen d t) ()) j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F) + 1).sum) : ℕ)
      : ℝ) ≤ 9 * ((d : ℝ) * t.2.2.1.length + 2) ^ 2 *
        ((2 : ℝ) ^ (4 * d * C * pkRate d t.1) * (2 : ℝ) ^ (4 * d * C * pkRate d t.1) *
          (2 : ℝ) ^ (c * Real.sqrt 2 * 3 * ((d + 1) * 6 ^ d + 10) / Real.sqrt (1 / 2) * C *
            pkRate d t.1)) := by
  set pad := List.replicate (gLen d t) () with hpad
  set m := t.2.2.1.length with hm
  set A := (2 : ℝ) ^ (4 * d * C * pkRate d t.1) with hA
  set B := (2 : ℝ) ^ (c * Real.sqrt 2 * 3 * ((d + 1) * 6 ^ d + 10) / Real.sqrt (1 / 2) * C *
    pkRate d t.1) with hB
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = lpadLen d j (rOf d t j) := ⟨_, rfl⟩
  have hρ := Q_pkRate_nonneg d t.1
  have hA1 : 1 ≤ A := Real.one_le_rpow (by norm_num) (by positivity)
  have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) (by positivity)
  have hL0le : (L0 : ℝ) ≤ d * j + A := by rw [hL0]; exact Q_lpad_le d hd C hC hrate t j hjk
  have hjmR : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmR : (0 : ℝ) ≤ m := by positivity
  set X : ℝ := (d : ℝ) * m + 2 with hX
  have hP : (L0 : ℝ) + 1 ≤ X * A := by
    have : (d : ℝ) * j ≤ d * m := mul_le_mul_of_nonneg_left hjmR (by positivity)
    have : (d : ℝ) * m + 1 ≤ ((d : ℝ) * m + 1) * A := le_mul_of_one_le_right (by positivity) hA1
    have e : X * A = ((d : ℝ) * m + 1) * A + A := by rw [hX]; ring
    linarith
  have hlp : lpadN d ((t, pad), j) ≤ L0 := by
    unfold lpadN; rw [hL0]; split_ifs
    all_goals exact le_rfl
  have hr : rOf d t j ≤ j := R_rOf_le d t j
  have hfam : (((if j < bParL d t.1 then 0
       else ((famsL d t pad j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) + 1).sum) : ℕ) : ℝ) ≤
      (X * A) * (X * A) * (3 * B) := by
    split_ifs with hjb
    · simp; positivity
    · rw [not_lt] at hjb
      have e : ((((famsL d t pad j).map fun F =>
          engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) + 1).sum : ℕ) : ℝ) =
          ((famsL d t pad j).map fun F =>
            (engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) : ℝ) + 1).sum := by
        rw [Nat.cast_list_sum, List.map_map]
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      rw [e]
      have h1 := List.sum_le_card_nsmul ((famsL d t pad j).map fun F =>
          (engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) : ℝ) + 1) (B + 2) (by
        intro x hx
        obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hx
        have := Q_eng_rate c hc d hd C (fun k hk => (hrate k hk).2) t hlen pad j hjb hjk F hF
        linarith)
      rw [List.length_map, nsmul_eq_mul] at h1
      have h2n : (famsL d t pad j).length ≤ (L0 + 1) * L0 := by
        have := Q_fams_len d t pad j; rw [← hL0] at this; exact this
      have h2 : ((famsL d t pad j).length : ℝ) ≤ ((L0 : ℝ) + 1) * L0 := by
        have := Nat.cast_le (α := ℝ) |>.2 h2n
        push_cast at this; exact this
      have hL0n : (0 : ℝ) ≤ L0 := Nat.cast_nonneg _
      have h3 : ((L0 : ℝ) + 1) * L0 ≤ (X * A) * (X * A) :=
        mul_le_mul hP (by linarith) hL0n (by linarith)
      have h4 : B + 2 ≤ 3 * B := by linarith
      refine h1.trans ?_
      exact mul_le_mul (h2.trans h3) h4 (by linarith) (by positivity)
  push_cast
  have hlpR : (lpadN d ((t, pad), j) : ℝ) ≤ L0 := by exact_mod_cast hlp
  have hrR : (rOf d t j : ℝ) ≤ m := by exact_mod_cast hr.trans hjm
  have hdm : (0 : ℝ) ≤ d * m := by positivity
  have hX1' : 1 ≤ X := by rw [hX]; linarith
  have hXA : X ≤ X * A := le_mul_of_one_le_right (by linarith) hA1
  have hX1 : (m : ℝ) + 1 ≤ X := by
    have : (m : ℝ) ≤ d * m := le_mul_of_one_le_left hmR (by linarith)
    rw [hX]; linarith
  have hAB : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hXX : X ≤ X ^ 2 := by
    calc X = X * 1 := (mul_one X).symm
      _ ≤ X * X := mul_le_mul_of_nonneg_left hX1' (by linarith)
      _ = X ^ 2 := (sq X).symm
  have hQ1 : X * A ≤ X ^ 2 * (A * A * B) := by
    have : A ≤ A * A * B := by
      calc A = A * 1 := (mul_one A).symm
        _ ≤ A * (A * B) := mul_le_mul_of_nonneg_left hAB (by linarith)
        _ = A * A * B := by ring
    calc X * A ≤ X ^ 2 * A := mul_le_mul_of_nonneg_right hXX (by linarith)
      _ ≤ X ^ 2 * (A * A * B) := mul_le_mul_of_nonneg_left this (by positivity)
  have hQ2 : X ≤ X ^ 2 * (A * A * B) := hXA.trans hQ1
  have e3 : (X * A) * (X * A) * (3 * B) = 3 * (X ^ 2 * (A * A * B)) := by ring
  have hfam' := hfam
  rw [e3] at hfam'
  push_cast at hfam'
  linarith

theorem pkLam_le (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C e : ℕ, ∀ t : SCT, (∀ A ∈ t.2.2.1, A.Pairwise (· < ·)) →
      (∀ A ∈ t.2.2.1, A.length ≤ d) → (∀ A ∈ t.2.2.1, ∀ v ∈ A, v < size t) →
        pkLam c d t ≤ C * ⌈(2 : ℝ) ^ (c₀ * pkRate d t.1)⌉₊ * (size t + wmax t + 1) ^ e := by
  obtain ⟨C, hC, hrate⟩ := pk_rate d hd
  set K1 : ℝ := 4 * d * C with hK1
  set K3 : ℝ := c * Real.sqrt 2 * 3 * ((d + 1) * 6 ^ d + 10) / Real.sqrt (1 / 2) * C with hK3
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hK1p : 0 < K1 := by rw [hK1]; positivity
  have hK3p : 0 < K3 := by rw [hK3]; positivity
  refine ⟨2 * K1 + K3, by linarith, 9 * (d + 2) ^ 2 + 4 * d + 5, 3, fun t _ hlen hlt => ?_⟩
  set k := t.1 with hk
  set m := t.2.2.1.length with hm
  set s := size t with hs
  set w := wmax t with hw
  set ρ := pkRate d k with hρdef
  have hρ : 0 ≤ ρ := Q_pkRate_nonneg d k
  set A := (2 : ℝ) ^ (K1 * ρ) with hA
  set B := (2 : ℝ) ^ (K3 * ρ) with hB
  set R := (2 : ℝ) ^ ((2 * K1 + K3) * ρ) with hR
  have hRe : A * A * B = R := by
    rw [hA, hB, hR, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
  have hR1 : 1 ≤ R := Real.one_le_rpow (by norm_num) (by positivity)
  set X : ℝ := (d : ℝ) * m + 2 with hX
  -- the targets
  set term : ℕ → ℕ := fun j => lpadN d ((t, List.replicate (gLen d t) ()), j) + rOf d t j + 1 +
      (if j < bParL d t.1 then 0
       else ((famsL d t (List.replicate (gLen d t) ()) j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F) + 1).sum)
    with hterm
  have hΛ : pkLam c d t = gLen d t + ((List.range (min k m + 1)).map term).sum := rfl
  have hT : ∀ j ∈ List.range (min k m + 1), (term j : ℝ) ≤ 9 * X ^ 2 * R := by
    intro j hj
    have hj' := List.mem_range.1 hj
    have := Q_term_le c hc d hd C hC hrate t hlen j (by omega) (by omega)
    rw [hRe] at this
    exact this
  have hsum : (((List.range (min k m + 1)).map term).sum : ℝ) ≤ (m + 1) * (9 * X ^ 2 * R) := by
    rw [Nat.cast_list_sum, List.map_map]
    have := List.sum_le_card_nsmul ((List.range (min k m + 1)).map (Nat.cast ∘ term))
      (9 * X ^ 2 * R) (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact hT j hj)
    rw [List.length_map, List.length_range, nsmul_eq_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : min k m + 1 ≤ m + 1 := by omega
    exact_mod_cast this
  -- the global pad
  have hms : m ≤ s := R_m_le_size t
  have hs1 : 1 ≤ s := by
    rw [hs]
    have : 1 ≤ size t.1 := by simp
    simp only [size_prod]; omega
  have hfresh : freshL t.2.2.1 ≤ s := by
    unfold freshL
    have := Q_foldr_max_le t.2.2.1.flatten (s - 1) (by
      intro v hv
      obtain ⟨A', hA', hv'⟩ := List.mem_flatten.1 hv
      have := hlt A' hA' v hv'
      omega)
    omega
  have hgl : gLen d t ≤ (m + 1) * (m * w + 1) + 2 * (s + d * m + d) + 2 := by
    unfold gLen pbound
    show (min k m + 1) * (m * w + 1) + 2 * (freshL t.2.2.1 + d * m + d) + 2 ≤ _
    have : (min k m + 1) * (m * w + 1) ≤ (m + 1) * (m * w + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- assembling in the reals
  set Y : ℕ := s + w + 1 with hY
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hmY : (m : ℝ) + 1 ≤ Y := by exact_mod_cast (show m + 1 ≤ Y by omega)
  have hsY : (s : ℝ) + 1 ≤ Y := by exact_mod_cast (show s + 1 ≤ Y by omega)
  have hmwY : ((m * w + 1 : ℕ) : ℝ) ≤ (Y : ℝ) ^ 2 := by
    have : m * w + 1 ≤ Y ^ 2 := by
      rw [hY, sq]
      have : m * w ≤ s * w := Nat.mul_le_mul_right _ hms
      nlinarith
    exact_mod_cast this
  have hdR : (0 : ℝ) ≤ d := by positivity
  have hXY : X ≤ (d + 2) * Y := by
    rw [hX]
    have : (d : ℝ) * m ≤ d * Y := mul_le_mul_of_nonneg_left (by linarith) hdR
    nlinarith
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY3 : (Y : ℝ) ≤ (Y : ℝ) ^ 3 := by
    calc (Y : ℝ) = (Y : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Y : ℝ) ^ 3 := pow_le_pow_right₀ hYR (by norm_num)
  have hY23 : (Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ 3 := pow_le_pow_right₀ hYR (by norm_num)
  have hglR : (gLen d t : ℝ) ≤ (4 * d + 5) * (Y : ℝ) ^ 3 * R := by
    have h1 : (gLen d t : ℝ) ≤ ((m + 1) * (m * w + 1) + 2 * (s + d * m + d) + 2 : ℕ) := by
      exact_mod_cast hgl
    push_cast at h1
    have h2 : ((m : ℝ) + 1) * ((m : ℝ) * w + 1) ≤ (Y : ℝ) * (Y : ℝ) ^ 2 := by
      have hmw : ((m : ℝ) * w + 1) ≤ (Y : ℝ) ^ 2 := by exact_mod_cast hmwY
      exact mul_le_mul hmY hmw (by positivity) (by positivity)
    have h3 : (2 : ℝ) * (s + d * m + d) + 2 ≤ (4 * d + 4) * Y := by
      have : (d : ℝ) * m ≤ d * Y := mul_le_mul_of_nonneg_left (by linarith) hdR
      have : (d : ℝ) ≤ d * Y := le_mul_of_one_le_right hdR hYR
      nlinarith
    have h4 : (Y : ℝ) * (Y : ℝ) ^ 2 = (Y : ℝ) ^ 3 := by ring
    have h5 : (4 * (d : ℝ) + 4) * Y ≤ (4 * d + 4) * (Y : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hY3 (by positivity)
    have h6 : (4 * (d : ℝ) + 5) * (Y : ℝ) ^ 3 ≤ (4 * d + 5) * (Y : ℝ) ^ 3 * R :=
      le_mul_of_one_le_right (by positivity) hR1
    nlinarith
  have hsumR : ((m : ℝ) + 1) * (9 * X ^ 2 * R) ≤ 9 * ((d : ℝ) + 2) ^ 2 * (Y : ℝ) ^ 3 * R := by
    have h1 : X ^ 2 ≤ ((d + 2) * Y) ^ 2 := pow_le_pow_left₀ hX0 hXY 2
    have h2 : ((m : ℝ) + 1) * X ^ 2 ≤ Y * ((d + 2) * Y) ^ 2 :=
      mul_le_mul hmY h1 (by positivity) (by positivity)
    have h3 : (Y : ℝ) * (((d : ℝ) + 2) * Y) ^ 2 = ((d : ℝ) + 2) ^ 2 * (Y : ℝ) ^ 3 := by ring
    have hR0 : 0 ≤ R := by positivity
    calc ((m : ℝ) + 1) * (9 * X ^ 2 * R) = 9 * R * (((m : ℝ) + 1) * X ^ 2) := by ring
      _ ≤ 9 * R * (Y * ((d + 2) * Y) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 9 * ((d : ℝ) + 2) ^ 2 * (Y : ℝ) ^ 3 * R := by rw [h3]; ring
  have hmain : (pkLam c d t : ℝ) ≤ ((9 * (d + 2) ^ 2 + 4 * d + 5 : ℕ) : ℝ) * R * (Y : ℝ) ^ 3 := by
    rw [hΛ, Nat.cast_add]
    have h1 := hsum.trans hsumR
    have e : (((9 * (d + 2) ^ 2 + 4 * d + 5 : ℕ) : ℝ) * R * (Y : ℝ) ^ 3) =
        (4 * d + 5) * (Y : ℝ) ^ 3 * R + 9 * ((d : ℝ) + 2) ^ 2 * (Y : ℝ) ^ 3 * R := by
      push_cast; ring
    rw [e]
    linarith
  have hceil : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hfin : (pkLam c d t : ℝ) ≤
      (((9 * (d + 2) ^ 2 + 4 * d + 5) * ⌈R⌉₊ * Y ^ 3 : ℕ) : ℝ) := by
    push_cast
    refine hmain.trans ?_
    have : (0 : ℝ) ≤ (9 * (d + 2) ^ 2 + 4 * d + 5 : ℝ) := by positivity
    push_cast at this ⊢
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil this) (by positivity)
  exact_mod_cast hfin

end RingCSP.Cont.Pack
