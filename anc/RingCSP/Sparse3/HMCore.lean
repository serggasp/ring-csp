module

public import RingCSP.Sparse3.HMEnumRuns
public import RingCSP.Sparse3.HMArith
public import RingCSP.Sparse3.HMSize
public import RingCSP.Sparse3.HBInv
public import RingCSP.Sparse3.HBList
public import RingCSP.Sparse2.S2Basic
public import RingCSP.Sparse2.LTopRuns

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSP.Sparse2

theorem HMCore_pick_get {β : Type} (i : ℕ) : ∀ (l : List β) (k : ℕ) (o : Option β),
    (l.foldl pickUpd (i, k, o)).2.2 = if k ≤ i ∧ i < k + l.length then l[i - k]? else o
  | [], k, o => by
    simp
  | b :: l, k, o => by
    rw [List.foldl_cons]
    show (l.foldl pickUpd (i, k + 1, if k = i then some b else o)).2.2 = _
    rw [HMCore_pick_get i l (k + 1) (if k = i then some b else o)]
    simp only [List.length_cons]
    split_ifs <;> simp_all <;> first | omega | (rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ])

theorem HMCore_pick_zero {β : Type} (i : ℕ) (l : List β) :
    (l.foldl pickUpd (i, 0, none)).2.2 = l[i]? := by
  rw [HMCore_pick_get i l 0 none]
  split_ifs with h
  · simp
  · rw [List.getElem?_eq_none]
    simp only [Nat.zero_add] at h
    omega

theorem HMCore_encNat_len (x : ℕ) : (RingCSPSpecUniform.encNat x).length = 2 * Nat.size x + 1 := by
  simp [RingCSPSpecUniform.encNat, Nat.size_eq_bits_len, List.length_flatMap]
  ring

theorem HMCore_size_nats (l : List ℕ) : size l ≤ 2 * (RingCSPSpecUniform.encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := HMCore_encNat_len x
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [RingCSPSpecUniform.encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

theorem HMCore_size_hyp_aux (H : List (List ℕ)) :
    (H.map fun E => size E + 1).sum ≤
      2 * (RingCSPSpecUniform.encNats (H.map fun E => E.length :: E).flatten).length := by
  induction H with
  | nil => simp
  | cons E H ih =>
    have h1 := HMCore_size_nats E
    have h2 := HMCore_encNat_len E.length
    simp only [List.map_cons, List.sum_cons, List.flatten_cons] at ih ⊢
    simp only [RingCSPSpecUniform.encNats, List.flatMap_append, List.flatMap_cons,
      List.length_append] at ih h1 ⊢
    omega

theorem HMCore_inLen (N k s i : ℕ) (H : List (List ℕ)) :
    hsInLen N k s i H = (2 * Nat.size N + 1) + (2 * Nat.size k + 1) + (2 * Nat.size s + 1) +
      (2 * Nat.size i + 1) + (2 * Nat.size H.length + 1) +
      (RingCSPSpecUniform.encNats (H.map fun E => E.length :: E).flatten).length := by
  simp only [hsInLen, RingCSPSpecUniform.encNats, RingCSPSpecSparsify2.hgNats, List.flatMap_cons,
    List.length_append, HMCore_encNat_len]
  omega

theorem HMCore_size_H (N k s i : ℕ) (H : List (List ℕ)) : size H ≤ 2 * hsInLen N k s i H := by
  have h := HMCore_size_hyp_aux H
  rw [HMCore_inLen, size_list]
  omega

theorem HMCore_size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b + 1 := by
  apply Nat.size_le.2
  have h1 : a ≤ 2 ^ Nat.size a := (Nat.lt_size_self a).le
  have h2 : b ≤ 2 ^ Nat.size b := (Nat.lt_size_self b).le
  calc a * b ≤ 2 ^ Nat.size a * 2 ^ Nat.size b := Nat.mul_le_mul h1 h2
    _ = 2 ^ (Nat.size a + Nat.size b) := (pow_add _ _ _).symm
    _ < 2 ^ (Nat.size a + Nat.size b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem HMCore_size_pow (a e : ℕ) : Nat.size (a ^ e) ≤ e * Nat.size a + 1 := by
  apply Nat.size_le.2
  have h1 : a ≤ 2 ^ Nat.size a := (Nat.lt_size_self a).le
  calc a ^ e ≤ (2 ^ Nat.size a) ^ e := Nat.pow_le_pow_left h1 e
    _ = 2 ^ (e * Nat.size a) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (e * Nat.size a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem HMCore_size_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem HMCore_log_le (s : ℕ) : Nat.log 2 s ≤ Nat.size s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  · have h1 := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 hs0)
    have h2 := Nat.lt_size_self s
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h1 h2)).le

theorem HMCore_sizeD (k s : ℕ) : Nat.size (hsD k s) ≤ 2 * Nat.size k + 2 * Nat.size s + 14 := by
  unfold hsD hsLs
  have h40 : Nat.size 40 ≤ 6 := Nat.size_le.2 (by norm_num)
  have a1 := HMCore_size_mul (40 * k ^ 2 * s) (Nat.log 2 s + 4)
  have a2 := HMCore_size_mul (40 * k ^ 2) s
  have a3 := HMCore_size_mul 40 (k ^ 2)
  have a4 := HMCore_size_pow k 2
  have a5 := HMCore_size_self (Nat.log 2 s + 4)
  have a6 := HMCore_log_le s
  omega

theorem HMCore_sizeDl (k s : ℕ) :
    Nat.size (hsDl k s) ≤ Nat.size k + Nat.size s + 8 + (k - 1) * Nat.size (hsD k s) := by
  unfold hsDl
  have h8 : Nat.size 8 ≤ 4 := Nat.size_le.2 (by norm_num)
  have a1 := HMCore_size_mul (8 * k * s) (hsD k s ^ (k - 1))
  have a2 := HMCore_size_mul (8 * k) s
  have a3 := HMCore_size_mul 8 k
  have a4 := HMCore_size_pow (hsD k s) (k - 1)
  omega

theorem HMCore_len_le (n : ℕ) (l : List ℕ) (hp : l.Pairwise (· < ·)) (hv : ∀ v ∈ l, v < n) :
    l.length ≤ n := by
  have hnd : l.Nodup := hp.imp (fun h => ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card (by intro v hv'; simp only [List.mem_toFinset] at hv'; simpa using hv v hv')
    _ = n := Finset.card_range n

theorem HMCore_transport {α β : Type} [HasSize α] {M : Stepped α β} {a : α} {t S : ℕ}
    {b b' : β} (h : M.Runs a t S b) (e : b = b') : M.Runs a t S b' := e ▸ h

theorem HMCore_main : ∃ C : ℕ, ∀ (N k s i : ℕ) (H : List (List ℕ)), 2 ≤ k → 1 ≤ s → HsWF N k H →
    ∃ T S : ℕ, hsCoreM.Runs (N, k, s, i, H) T S (hsListL N k s H)[i]? ∧
      T ≤ C * ⌈(2 : ℝ) ^ ((N + k : ℝ) / s)⌉₊ * (N + hsInLen N k s i H + 2) ^ (8 * k) ∧
      S ≤ C * (N + hsInLen N k s i H + 2) ^ (8 * k) := by
  obtain ⟨CE, hE⟩ := HMEnumRuns_main
  obtain ⟨CA, hA⟩ := HMArith_main
  refine ⟨50 + 48 * CE + CE * CA, fun N k s i H hk hs hH => ?_⟩
  obtain ⟨hk2, hkk, hkN, hkmin⟩ := HMono_hsK N k hk
  have hc1 : 1 ≤ hcC (hcOf N k s) := by
    show 1 ≤ N + hsK N k - 1
    omega
  have hK1 : 1 ≤ hcK (hcOf N k s) := by
    show 1 ≤ hsK N k
    omega
  have hencS : ∀ S ∈ sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s)),
      S = encG (vnum N (hsK N k)) (decG (vnum N (hsK N k)) S) := by
    intro S hS
    obtain ⟨hp, -, hv⟩ := ((HBSubs_sCandL _ _ hc1).2 S).1 hS
    exact (HBEnc_encDec _ (HBEnc_vnum_inj N (hsK N k)) S hp
      (fun n hn => HBEnc_vnum_surj N (hsK N k) n (hv n hn))).symm
  have hPc : (N + hsK N k - 1 + 2) ^ 2 ≤ (N + hsK N k - 1 + 2) ^ (hsK N k + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hPN : (N + 2) ^ (hsK N k + 3) ≤ (N + hsK N k - 1 + 2) ^ (hsK N k + 3) :=
    Nat.pow_le_pow_left (by omega) _
  have hPN2 : (N + 2) ^ 2 ≤ (N + hsK N k - 1 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  -- the first-stage states
  have hB1 : ∀ (x : Finset (RingCSP.Sparse.VP (Fin N) (hsK N k))) (t : ℕ),
      size (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x) t) ≤
        3 * (N + hsK N k - 1 + 2) ^ (hsK N k + 3) := by
    intro x t
    obtain ⟨a1, a2, a3, a4⟩ := HBInv_run1 N k s H hk hs hH x t _ rfl
    have e1 := HMSize_set _ _ a1 a2
    have e2 := HMSize_hyp _ _ _ a3 a4
    rw [size_prod]
    omega
  have h1 : ∀ S ∈ sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s)),
      csRuleL (hcOf N k s) (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) S
        (t1N (hcN (hcOf N k s)) (hcK (hcOf N k s)))).2 = none ∧
      ∀ t ≤ t1N (hcN (hcOf N k s)) (hcK (hcOf N k s)),
        size (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) S t) ≤
          3 * (N + hsK N k - 1 + 2) ^ (hsK N k + 3) := by
    intro S hS
    rw [hencS S hS]
    exact ⟨HBInv_stop1 N k s H hk hs hH _, fun t _ => hB1 _ t⟩
  -- the second-stage states
  have hsubE : ∀ S ∈ sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s)), ∀ g,
      row1L (hcOf N k s) (hPlusL (hcOf N k s) H) S = some g →
      ∀ j < 2 ^ (hsHiL (hcDl (hcOf N k s)) g).length, ∃ y : Finset (Fin N),
        subOfIdx (hsHiL (hcDl (hcOf N k s)) g) j = encG (fun v : Fin N => v.val) y := by
    intro S hS g hg j hj
    rw [hencS S hS] at hg
    have hhi := HBRows_hi N k s H hk hs hH _ g hg
    have hp : (hsHiL (hcDl (hcOf N k s)) g).Pairwise (· < ·) := by
      rw [hhi]; exact HBEnc_pw _ _
    have hsub : (subOfIdx (hsHiL (hcDl (hcOf N k s)) g) j).Sublist
        (hsHiL (hcDl (hcOf N k s)) g) :=
      ((HBSubs_subOfIdx _ hp).2 _).1 (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    refine ⟨decG (fun v : Fin N => v.val) (subOfIdx (hsHiL (hcDl (hcOf N k s)) g) j),
      (HBEnc_encDec _ Fin.val_injective _ (hp.sublist hsub) ?_).symm⟩
    intro n hn
    have := hsub.subset hn
    rw [hhi, HBEnc_mem] at this
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, hw⟩
  have h2 : ∀ S ∈ sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s)), ∀ g,
      row1L (hcOf N k s) (hPlusL (hcOf N k s) H) S = some g →
      ∀ j < 2 ^ (hsHiL (hcDl (hcOf N k s)) g).length,
        degRuleL (hcDl (hcOf N k s)) (run2L (hcDl (hcOf N k s)) g
            (subOfIdx (hsHiL (hcDl (hcOf N k s)) g) j) (hcN (hcOf N k s))).1
          (run2L (hcDl (hcOf N k s)) g (subOfIdx (hsHiL (hcDl (hcOf N k s)) g) j)
            (hcN (hcOf N k s))).2 = none ∧
        ∀ t ≤ hcN (hcOf N k s), size (run2L (hcDl (hcOf N k s)) g
          (subOfIdx (hsHiL (hcDl (hcOf N k s)) g) j) t) ≤
            3 * (N + hsK N k - 1 + 2) ^ (hsK N k + 3) := by
    intro S hS g hg j hj
    obtain ⟨y, hy⟩ := hsubE S hS g hg j hj
    rw [hy]
    rw [hencS S hS] at hg
    refine ⟨HBInv_stop2 N k s H hk hs hH _ g hg y, fun t _ => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := HBInv_run2 N k s H hk hs hH _ g hg y t _ rfl
    have e1 := HMSize_set _ _ a1 a2
    have e2 := HMSize_hyp _ _ _ a3 a4
    rw [size_prod]
    omega
  -- the entries
  have hEnt : ∀ e ∈ hsListC (hcOf N k s) (hPlusL (hcOf N k s) H),
      size e ≤ 3 * (N + hsK N k - 1 + 2) ^ (hsK N k + 3) := by
    intro e he
    unfold hsListC at he
    obtain ⟨S, hS, he⟩ := List.mem_flatMap.1 he
    split at he
    · simp at he
    · rename_i g hg
      obtain ⟨a, ha, hae⟩ := List.mem_filterMap.1 he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy⟩ := hsubE S hS g hg j (List.mem_range.1 hj)
      rw [hy] at hae
      have hg' := hg
      rw [hencS S hS] at hg'
      obtain ⟨-, -, a3, a4⟩ := HBInv_run2 N k s H hk hs hH _ g hg' y (hcN (hcOf N k s)) _ rfl
      obtain ⟨hSp, -, hSv⟩ := ((HBSubs_sCandL _ _ hc1).2 S).1 hS
      unfold row2L at hae
      simp only at hae
      split_ifs at hae with hc
      simp only [Option.some.injEq] at hae
      subst hae
      have hl1 := HBSet_lunion (S.filter (· < hcN (hcOf N k s))) (encG (fun v : Fin N => v.val) y)
        (hSp.sublist List.filter_sublist)
      have e1 := HMSize_set N _ hl1.1 (by
        intro v hv
        have hv' : v ∈ (lunion (S.filter (· < hcN (hcOf N k s)))
            (encG (fun v : Fin N => v.val) y)).toFinset := List.mem_toFinset.2 hv
        rw [hl1.2, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hv'
        rcases hv' with hv' | hv'
        · have := (List.mem_filter.1 hv').2
          simp only [decide_eq_true_eq] at this
          exact this
        · obtain ⟨w, -, rfl⟩ := (HBEnc_mem _ _ _).1 hv'
          exact w.isLt)
      obtain ⟨hd1, hd2⟩ := HBHyp_hdedup ((run2L (hcDl (hcOf N k s)) g
        (encG (fun v : Fin N => v.val) y) (hcN (hcOf N k s))).2.map
          fun e => ldiff e (encG (fun v : Fin N => v.val) y))
      have e2 := HMSize_hyp N (hsK N k) _ hd1 (by
        intro x hx
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 ((hd2 x).1 hx)
        obtain ⟨b1, b2, b3⟩ := a4 e' he'
        have hsl : (ldiff e' (encG (fun v : Fin N => v.val) y)).Sublist e' := List.filter_sublist
        exact ⟨b1.sublist hsl, hsl.length_le.trans b2, fun v hv => b3 v (hsl.subset hv)⟩)
      simp only [size_prod]
      unfold outHL
      omega
  -- the length
  have hLen : (hsListC (hcOf N k s) (hPlusL (hcOf N k s) H)).length ≤
      (2 ^ (N + hsK N k - 1) + 1) * 2 ^ N := by
    unfold hsListC
    rw [List.length_flatMap]
    have hcard : (sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s))).length ≤
        2 ^ (N + hsK N k - 1) + 1 := by
      unfold sCandL
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (LTopRuns_comb_len _ _)
    refine (List.sum_le_length_nsmul _ (2 ^ N) ?_).trans ?_
    · intro y hy
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hy
      split
      · simp
      · rename_i g hg
        refine (List.length_filterMap_le _ _).trans ?_
        rw [List.length_map, List.length_range]
        apply Nat.pow_le_pow_right (by norm_num)
        rw [hencS S hS] at hg
        rw [HBRows_hi N k s H hk hs hH _ g hg, HBEnc_length _ Fin.val_injective]
        exact (Finset.card_le_univ _).trans (by simp)
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard
  have hLenB : size (hsListC (hcOf N k s) (hPlusL (hcOf N k s) H)).length ≤
      3 * (N + hsK N k - 1 + 2) ^ (hsK N k + 3) := by
    have hlt : (hsListC (hcOf N k s) (hPlusL (hcOf N k s) H)).length <
        2 ^ (N + hsK N k - 1 + N + 2) := by
      have e : (2 : ℕ) ^ (N + hsK N k - 1 + N + 2) = 4 * (2 ^ (N + hsK N k - 1) * 2 ^ N) := by
        rw [show N + hsK N k - 1 + N + 2 = 2 + ((N + hsK N k - 1) + N) by omega, pow_add, pow_add]
        norm_num
      have : 1 ≤ 2 ^ (N + hsK N k - 1) * 2 ^ N := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h3 : (2 ^ (N + hsK N k - 1) + 1) * 2 ^ N ≤ 2 * (2 ^ (N + hsK N k - 1) * 2 ^ N) := by
        have : 1 ≤ 2 ^ (N + hsK N k - 1) := Nat.one_le_two_pow
        nlinarith
      omega
    have h := Nat.size_le.2 hlt
    rw [size_nat]
    have : N + hsK N k - 1 + N + 3 ≤ (N + hsK N k - 1 + 2) ^ 2 := by nlinarith
    omega
  obtain ⟨TE, SE, hRE, hTE, hSE⟩ := hE (hcOf N k s) (hPlusL (hcOf N k s) H) i
    (3 * (N + hsK N k - 1 + 2) ^ (hsK N k + 3)) hc1 hK1 h1 h2 hEnt hLenB
  have hR1 := Stepped.mapIn_runs (f := hsStart) (M := enumM)
    (a := ((N, k, s, i, H), List.replicate (hsPadLen N) ())) hRE
  have hR2 := Stepped.mapOut_runs (f := fun acc : PickAcc => acc.2.2) hR1
  have hU := S2Basic_unaryM_runs (fun z : HsIn => hsPadLen z.1) (N, k, s, i, H)
  have hR := Stepped.bind_runs hU hR2
  have hR' := HMCore_transport hR (HMCore_pick_zero i _)
  -- the bounds
  have hL5 : 5 ≤ hsInLen N k s i H := by rw [HMCore_inLen]; omega
  have hσ : 2 * Nat.size s + 1 ≤ hsInLen N k s i H := by rw [HMCore_inLen]; omega
  have hσi : 2 * Nat.size i + 1 ≤ hsInLen N k s i H := by rw [HMCore_inLen]; omega
  have hσN : 2 * Nat.size N + 1 ≤ hsInLen N k s i H := by rw [HMCore_inLen]; omega
  have hσk : 2 * Nat.size k + 1 ≤ hsInLen N k s i H := by rw [HMCore_inLen]; omega
  have hHs := HMCore_size_H N k s i H
  have hceil : 1 ≤ ⌈(2 : ℝ) ^ ((N + k : ℝ) / s)⌉₊ :=
    Nat.lt_ceil.2 (by simp only [Nat.cast_zero]; positivity)
  have hX7 : 7 ≤ N + hsInLen N k s i H + 2 := by omega
  have hk8 : 1 ≤ 8 * k := by omega
  have hXY : N + hsInLen N k s i H + 2 ≤ (N + hsInLen N k s i H + 2) ^ (8 * k) := by
    calc N + hsInLen N k s i H + 2 = (N + hsInLen N k s i H + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hk8
  have hX2Y : (N + hsInLen N k s i H + 2) ^ 2 ≤ (N + hsInLen N k s i H + 2) ^ (8 * k) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hNY : (N + 3) ^ (8 * k) ≤ (N + hsInLen N k s i H + 2) ^ (8 * k) :=
    Nat.pow_le_pow_left (by omega) _
  have hPY : (N + hsK N k - 1 + 2) ^ (hsK N k + 3) ≤ (N + hsInLen N k s i H + 2) ^ (8 * k) := by
    have hcX : N + hsK N k - 1 + 2 ≤ (N + hsInLen N k s i H + 2) ^ 2 := by
      have := Nat.mul_le_mul_right (N + hsInLen N k s i H + 2) (show 2 ≤ N + hsInLen N k s i H + 2 by omega)
      rw [sq]
      omega
    calc (N + hsK N k - 1 + 2) ^ (hsK N k + 3)
        ≤ ((N + hsInLen N k s i H + 2) ^ 2) ^ (hsK N k + 3) := Nat.pow_le_pow_left hcX _
      _ = (N + hsInLen N k s i H + 2) ^ (2 * (hsK N k + 3)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  generalize hY : (N + hsInLen N k s i H + 2) ^ (8 * k) = Y at hXY hX2Y hNY hPY ⊢
  generalize hce : ⌈(2 : ℝ) ^ ((N + k : ℝ) / s)⌉₊ = ce at hceil hA ⊢
  refine ⟨_, _, hR', ?_, ?_⟩
  · have hAr := hA N k s H hk hs hH
    rw [hce] at hAr
    have hT1 : TE ≤ CE * (CA * ce * (N + 3) ^ (8 * k)) := by
      calc TE ≤ CE * ((List.map (rowCost (hcOf N k s) (hPlusL (hcOf N k s) H))
            (sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s)))).sum +
            ((combList (hcC (hcOf N k s)) (max 1 (min (hcM (hcOf N k s))
              (hcC (hcOf N k s))))).length + 1)) := by rw [mul_add]; exact hTE
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hT2 : CE * (CA * ce * (N + 3) ^ (8 * k)) ≤ CE * CA * ce * Y := by
      rw [show CE * CA * ce * Y = CE * (CA * ce * Y) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hNY)
    have hT3 : 50 * Y ≤ 50 * ce * Y := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hceil)
    have hT4 : 0 ≤ 48 * CE * ce * Y := Nat.zero_le _
    have e : (50 + 48 * CE + CE * CA) * ce * Y = 50 * ce * Y + 48 * CE * ce * Y + CE * CA * ce * Y := by
      ring
    show 2 * (2 * N + 4) + 1 + TE ≤ _
    rw [e]
    omega
  · -- the context
    have hD := HMCore_sizeD (hsK N k) s
    have hDl := HMCore_sizeDl (hsK N k) s
    have hsk := HMCore_size_self (hsK N k)
    have hsN := HMCore_size_self N
    have hm : (hsK N k - 1) * Nat.size (hsD (hsK N k) s) ≤
        (N + hsInLen N k s i H + 2) * (2 * (N + hsInLen N k s i H + 2) + 14) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hhc : size (hcOf N k s) ≤ 40 * (N + hsInLen N k s i H + 2) ^ 2 := by
      show size ((List.replicate (hsPadLen N) (), N, hsK N k, hsD (hsK N k) s,
        hcDl (hcOf N k s)) : HCtx) ≤ _
      rw [HBRows_dl N k s hk]
      simp only [size_prod, size_nat, S2Basic_size_replicate, hsPadLen]
      generalize (hsK N k - 1) * Nat.size (hsD (hsK N k) s) = P at hDl hm
      have h14 : (N + hsInLen N k s i H + 2) * (2 * (N + hsInLen N k s i H + 2) + 14) ≤
          4 * (N + hsInLen N k s i H + 2) ^ 2 := by
        have := Nat.mul_le_mul_right (N + hsInLen N k s i H + 2)
          (show 7 ≤ N + hsInLen N k s i H + 2 by omega)
        rw [sq, Nat.mul_add, Nat.mul_comm (N + hsInLen N k s i H + 2) (2 * _)]
        rw [Nat.mul_assoc]
        omega
      have hXX : N + hsInLen N k s i H + 2 ≤ (N + hsInLen N k s i H + 2) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hhP : size (hPlusL (hcOf N k s) H) ≤ 2 * (N + hsK N k - 1 + 2) ^ (hsK N k + 3) := by
      obtain ⟨-, -, a3, a4⟩ := HBInv_run1 N k s H hk hs hH ∅ 0 _ rfl
      have e0 : (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) ∅) 0).2 =
          hPlusL (hcOf N k s) H := by
        simp only [run1L, Function.iterate_zero, id]
      rw [e0] at a3 a4
      exact HMSize_hyp _ _ _ a3 a4
    have hsc : size (hcC (hcOf N k s)) ≤ N + hsK N k - 1 + 1 := by
      rw [size_nat]; have := HMCore_size_self (hcC (hcOf N k s)); exact Nat.succ_le_succ this
    have hkc : (hcK (hcOf N k s) + 1) * (size (hcC (hcOf N k s)) + 1) ≤
        (N + hsK N k - 1 + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (show hsK N k + 1 ≤ N + hsK N k - 1 + 2 by omega) (by omega)
    have hcc : (hcC (hcOf N k s) + 2) ^ 2 = (N + hsK N k - 1 + 2) ^ 2 := rfl
    have hsi : size i ≤ hsInLen N k s i H := by rw [size_nat]; omega
    have hS1 : SE ≤ CE * (48 * Y) := by
      refine hSE.trans (Nat.mul_le_mul_left _ ?_)
      rw [hcc]
      omega
    have hsa : size (N, k, s, i, H) ≤ 6 * hsInLen N k s i H := by
      simp only [size_prod, size_nat]
      omega
    have e : (50 + 48 * CE + CE * CA) * Y = 50 * Y + 48 * CE * Y + CE * CA * Y := by ring
    have e2 : CE * (48 * Y) = 48 * CE * Y := by ring
    show max (size (N, k, s, i, H) + (2 * size (N, k, s, i, H) + 4 * (2 * N + 4) + 6)) SE + 1 ≤ _
    rw [e]
    have : 0 ≤ CE * CA * Y := Nat.zero_le _
    omega

end RingCSP.Sparse3
