module

public import RingCSP.Sparse3.HBRows
public import RingCSP.Sparse3.HBSubs
public import RingCSP.Sparse3.HGCntG
public import RingCSP.Sparse3.HGCntLen
public import RingCSP.Sparse3.HParams

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse RingCSP.Sparse2

private theorem HMArith_powc (c a : ℕ) :
    ((Finset.Icc 1 c).powerset.filter fun C => C.card ≤ a).card ≤ (a + 1) * (c + 1) ^ a := by
  have hsub : ((Finset.Icc 1 c).powerset.filter fun C => C.card ≤ a) ⊆
      (Finset.range (a + 1)).biUnion fun j => (Finset.Icc 1 c).powersetCard j := by
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_powerset] at hC
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨C.card, by omega, hC.1, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ j ∈ Finset.range (a + 1), ((Finset.Icc 1 c).powersetCard j).card
      ≤ ∑ j ∈ Finset.range (a + 1), (c + 1) ^ a := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
        exact (Nat.choose_le_pow _ _).trans
          ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = (a + 1) * (c + 1) ^ a := by simp

private theorem HMArith_t1N (N k : ℕ) : t1N N k ≤ k * (N + k - 1 + 1) ^ k := by
  unfold t1N
  calc ∑ j ∈ Finset.range k, (N + k - 1).choose j ≤ ∑ j ∈ Finset.range k, (N + k - 1 + 1) ^ k := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact (Nat.choose_le_pow _ _).trans
          ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = k * (N + k - 1 + 1) ^ k := by simp

private theorem HMArith_sq (N : ℕ) : 4 * N + 7 ≤ (N + 3) ^ 2 := by nlinarith

theorem HMArith_main : ∃ C : ℕ, ∀ (N k s : ℕ) (H : List (List ℕ)), 2 ≤ k → 1 ≤ s → HsWF N k H →
    ((sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s))).map
        (rowCost (hcOf N k s) (hPlusL (hcOf N k s) H))).sum +
      (combList (hcC (hcOf N k s)) (max 1 (min (hcM (hcOf N k s)) (hcC (hcOf N k s))))).length + 1 ≤
    C * ⌈(2 : ℝ) ^ ((N + k : ℝ) / s)⌉₊ * (N + 3) ^ (8 * k) := by
  refine ⟨8, ?_⟩
  intro N k s H hk hs hH
  obtain ⟨hk2, hkk, hkN, -⟩ := HMono_hsK N k hk
  set k' := hsK N k with hk'
  set hc := hcOf N k s with hhc
  set hP := hPlusL hc H with hhP
  set m := hcM hc with hm
  have hMdef : m = 8 * k' ^ 2 * (N + k' - 1) / hsD k' s := rfl
  have hC : hcC hc = N + k' - 1 := rfl
  have hN : hcN hc = N := rfl
  have hK : hcK hc = k' := rfl
  rw [hC]
  set c := N + k' - 1 with hcdef
  have hc1 : 1 ≤ c := by omega
  obtain ⟨hp0, hp8, -, hθ0, hθ2, hbin, hpθ, -, -, hΔε, -⟩ := HParams_all k' s hk2 hs
  have hD1 := HParams_D_pos k' s hk2 hs
  have hR' : IsCSRule k' (hsPr k' s) (csRuleC N k' (hsD k' s)) :=
    HRuleCS_main N k' (hsD k' s) hk2 hD1
  obtain ⟨hHE, -⟩ := HBEnc_hgOf N k H hH
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hε0 : (0 : ℝ) < 1 / (s : ℝ) := by positivity
  set Q : ℝ := (2 : ℝ) ^ (1 / (s : ℝ) * ((N : ℝ) + k') / 2) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by norm_num) (by positivity)
  set P : ℕ := (N + 3) ^ (2 * k' + 1) with hPdef
  -- the polynomial factors
  have hc2 : c + 1 ≤ (N + 3) ^ 2 := by
    have := HMArith_sq N
    omega
  have hbase : (k' + 1) * (c + 1) ^ k' ≤ P := by
    rw [hPdef, pow_succ, pow_mul, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hc2 _) (by omega)
  have hpos1 : 1 ≤ (c + 1) ^ k' := Nat.one_le_pow _ _ (by omega)
  have hX : t1N N k' + 1 ≤ P := by
    have := HMArith_t1N N k'
    rw [← hcdef] at this
    have h2 : (k' + 1) * (c + 1) ^ k' = k' * (c + 1) ^ k' + (c + 1) ^ k' := by ring
    omega
  have hY : (combList c (min k' c)).length + 3 ≤ 4 * P := by
    have h1 := LComb_card c (min k' c) (min_le_right _ _)
    have h2 := HMArith_powc c (min k' c)
    have h3 : (min k' c + 1) * (c + 1) ^ (min k' c) ≤ (k' + 1) * (c + 1) ^ k' :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (min_le_left _ _))
    have : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    omega
  have hXY : (t1N N k' + 1) * ((combList c (min k' c)).length + 3) ≤ 4 * P ^ 2 := by
    calc _ ≤ P * (4 * P) := Nat.mul_le_mul hX hY
      _ = 4 * P ^ 2 := by ring
  -- candidates as sets
  obtain ⟨hSnd, hSmem⟩ := HBSubs_sCandL c m hc1
  have hdec : ∀ l ∈ sCandL c m, encG (vnum N k') (decG (vnum N k') l) = l := by
    intro l hl
    have h := (hSmem l).mp hl
    exact HBEnc_encDec _ (HBEnc_vnum_inj N k') l h.1 fun n hn => HBEnc_vnum_surj N k' n (h.2.2 n hn)
  -- the high-degree vertices
  have hhi : ∀ l ∈ sCandL c m, ∀ g, row1L hc hP l = some g →
      ((2 : ℝ) ^ (hsHiL (hcDl hc) g).length) ≤ Q := by
    intro l hl g hg
    rw [← hdec l hl] at hg
    have h1 := HBRows_hi N k s H hk hs hH _ g hg
    rw [h1, HBEnc_length _ Fin.val_injective]
    have h2 := HGCntG_hi k' (hsPr k' s) (hsDl k' s) (1 / (s : ℝ)) hk2 hp0 hp8 hε0 hΔε
      (csRuleC N k' (hsD k' s)) hR' (hgOf N H) hHE (decG (vnum N k') l)
    rw [Fintype.card_fin] at h2
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
  have hrow : ∀ l ∈ sCandL c m, (rowCost hc hP l : ℝ) ≤ 4 * (P : ℝ) ^ 2 + Q * (N + 3) := by
    intro l hl
    unfold rowCost
    rw [hN, hK, hC]
    have hXY' : (((t1N N k' + 1) * ((combList c (min k' c)).length + 3) : ℕ) : ℝ) ≤ 4 * (P : ℝ) ^ 2 := by
      exact_mod_cast hXY
    cases hg : row1L hc hP l with
    | none =>
      simp only [Nat.add_zero]
      have : 0 ≤ Q * ((N : ℝ) + 3) := by positivity
      linarith
    | some g =>
      have h := hhi l hl g hg
      push_cast at hXY' ⊢
      have : (2 : ℝ) ^ (hsHiL (hcDl hc) g).length * ((N : ℝ) + 3) ≤ Q * ((N : ℝ) + 3) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      linarith
  have hsum : (((sCandL c m).map (rowCost hc hP)).sum : ℝ) ≤
      (sCandL c m).length * (4 * (P : ℝ) ^ 2 + Q * (N + 3)) := by
    rw [Nat.cast_list_sum, List.map_map]
    have := List.sum_le_length_nsmul ((sCandL c m).map ((Nat.cast : ℕ → ℝ) ∘ rowCost hc hP))
      (4 * (P : ℝ) ^ 2 + Q * (N + 3)) (by
        intro x hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact hrow l hl)
    rw [List.length_map, nsmul_eq_mul] at this
    exact this
  -- the number of candidates
  have hnS : ((sCandL c m).length : ℝ) ≤ Q := by
    have hnd : ((sCandL c m).map (decG (vnum N k'))).Nodup := by
      refine hSnd.map_on ?_
      intro x hx y hy hxy
      rw [← hdec x hx, ← hdec y hy, hxy]
    have hlen : (sCandL c m).length = ((sCandL c m).map (decG (vnum N k'))).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    have hVP : Fintype.card (VP (Fin N) k') = c := by
      simp only [VP, Fintype.card_sum, Fintype.card_fin]; omega
    have hpR : ((hsPr k' s : ℚ) : ℝ) = 1 / (hsD k' s : ℝ) := by simp [hsPr]
    have hDpos : (0 : ℝ) < (hsD k' s : ℝ) := by exact_mod_cast hD1
    have hF : ∀ S ∈ ((sCandL c m).map (decG (vnum N k'))).toFinset,
        (S.card : ℝ) ≤ 8 * (k' : ℝ) ^ 2 * ((hsPr k' s : ℚ) : ℝ) * Fintype.card (VP (Fin N) k') := by
      intro S hS
      rw [List.mem_toFinset, List.mem_map] at hS
      obtain ⟨l, hl, rfl⟩ := hS
      have hcard : (decG (vnum N k') l).card = l.length := by
        rw [← HBEnc_length _ (HBEnc_vnum_inj N k'), hdec l hl]
      have hlm : l.length ≤ m := ((hSmem l).mp hl).2.1
      rw [hcard, hVP, hpR]
      have h1 : (l.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlm
      have h2 : (m : ℝ) ≤ ((8 * k' ^ 2 * c : ℕ) : ℝ) / (hsD k' s : ℝ) := by
        rw [hMdef]; exact Nat.cast_div_le
      have h3 : ((8 * k' ^ 2 * c : ℕ) : ℝ) / (hsD k' s : ℝ) =
          8 * (k' : ℝ) ^ 2 * (1 / (hsD k' s : ℝ)) * (c : ℝ) := by
        push_cast; field_simp
      linarith
    have h := HGCntLen_small k' (hsPr k' s) (1 / (s : ℝ)) (hsTheta (1 / (s : ℝ))) hk2 hε0 hθ0 hθ2
      hbin hpθ _ hF
    rw [Fintype.card_fin] at h
    rw [hlen]; exact h
  -- the outer orbit
  have hcomb : (combList c (max 1 (min m c))).length ≤ (sCandL c m).length + 2 * (c + 1) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]
      have h1 := LComb_card c (max 1 (min 0 c)) (by omega)
      have h2 := HMArith_powc c (max 1 (min 0 c))
      have : max 1 (min 0 c) = 1 := by omega
      rw [this] at h1 h2
      rw [this, pow_one] at *
      omega
    · have ha : max 1 (min m c) = min m c := by omega
      have hfil : (combList c (max 1 (min m c))).filter (fun R => R.length ≤ m) =
          combList c (max 1 (min m c)) := by
        rw [List.filter_eq_self]
        intro R hR
        have := ((LComb_inv c (max 1 (min m c)) (by omega)).1 R hR).1
        simp only [decide_eq_true_eq]; omega
      have : (sCandL c m).length = (combList c (max 1 (min m c))).length := by
        unfold sCandL; rw [List.length_map, hfil]
      omega
  -- assembly
  set Z : ℕ := ⌈(2 : ℝ) ^ ((N + k : ℝ) / s)⌉₊ with hZ
  have hZQ : Q * Q ≤ (Z : ℝ) := by
    rw [hQ, ← Real.rpow_add (by norm_num)]
    refine le_trans ?_ (Nat.le_ceil _)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hkR : (k' : ℝ) ≤ k := by exact_mod_cast hkk
    have : 1 / (s : ℝ) * ((N : ℝ) + k') / 2 + 1 / (s : ℝ) * ((N : ℝ) + k') / 2 =
        ((N : ℝ) + k') / s := by field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hs0.le
  have hPW : P ^ 2 ≤ (N + 3) ^ (8 * k) := by
    rw [hPdef, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hPW' : ((P : ℝ)) ^ 2 ≤ ((N : ℝ) + 3) ^ (8 * k) := by exact_mod_cast hPW
  have hP2 : (N + 3) ^ 2 ≤ P ^ 2 := by
    rw [hPdef, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hP2' : ((N : ℝ) + 3) ^ 2 ≤ (P : ℝ) ^ 2 := by exact_mod_cast hP2
  have hcR : (2 * (c + 1) + 1 : ℝ) ≤ ((N : ℝ) + 3) ^ 2 := by
    have : 2 * (c + 1) + 1 ≤ (N + 3) ^ 2 := by
      have := HMArith_sq N
      omega
    exact_mod_cast this
  have hcomb' : ((combList c (max 1 (min m c))).length : ℝ) ≤ (sCandL c m).length + 2 * (c + 1) := by
    exact_mod_cast hcomb
  rw [← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  have hPp : (1 : ℝ) ≤ (P : ℝ) ^ 2 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
    exact_mod_cast this
  have hN3 : (N : ℝ) + 3 ≤ ((N : ℝ) + 3) ^ 2 :=
    le_self_pow₀ (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith) (by norm_num)
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hQQ : Q ≤ Q * Q := le_mul_of_one_le_right hQ0 hQ1
  have hQQ0 : (0 : ℝ) ≤ Q * Q := mul_nonneg hQ0 hQ0
  have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ 2 := by linarith
  have hN3P : (N : ℝ) + 3 ≤ (P : ℝ) ^ 2 := le_trans hN3 hP2'
  have hA : ((sCandL c m).length : ℝ) * (4 * (P : ℝ) ^ 2 + Q * (N + 3)) ≤
      Q * Q * (5 * (P : ℝ) ^ 2) := by
    calc ((sCandL c m).length : ℝ) * (4 * (P : ℝ) ^ 2 + Q * (N + 3))
        ≤ Q * (4 * (P : ℝ) ^ 2 + Q * (N + 3)) :=
          mul_le_mul_of_nonneg_right hnS (by positivity)
      _ = 4 * (Q * (P : ℝ) ^ 2) + Q * Q * (N + 3) := by ring
      _ ≤ 4 * (Q * Q * (P : ℝ) ^ 2) + Q * Q * (P : ℝ) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQQ hP0) (by norm_num))
            (mul_le_mul_of_nonneg_left hN3P hQQ0)
      _ = Q * Q * (5 * (P : ℝ) ^ 2) := by ring
  have hB : ((sCandL c m).length : ℝ) + 2 * (c + 1) + 1 ≤ Q * Q * (2 * (P : ℝ) ^ 2) := by
    have h1 : Q * Q ≤ Q * Q * (P : ℝ) ^ 2 := le_mul_of_one_le_right hQQ0 hPp
    have h2 : (P : ℝ) ^ 2 ≤ Q * Q * (P : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (le_trans hQ1 hQQ) hP0
      linarith
    have h3 : Q * Q * (2 * (P : ℝ) ^ 2) = Q * Q * (P : ℝ) ^ 2 + Q * Q * (P : ℝ) ^ 2 := by ring
    rw [h3]
    linarith
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ ((N : ℝ) + 3) ^ (8 * k) := by positivity
  calc _ ≤ Q * Q * (5 * (P : ℝ) ^ 2) + Q * Q * (2 * (P : ℝ) ^ 2) := by
        have := le_trans hsum hA
        linarith
    _ = Q * Q * (7 * (P : ℝ) ^ 2) := by ring
    _ ≤ (Z : ℝ) * (7 * ((N : ℝ) + 3) ^ (8 * k)) :=
        mul_le_mul hZQ (by linarith) (by positivity) hZ0
    _ ≤ 8 * (Z : ℝ) * ((N : ℝ) + 3) ^ (8 * k) := by
        have : (0 : ℝ) ≤ (Z : ℝ) * ((N : ℝ) + 3) ^ (8 * k) := mul_nonneg hZ0 hW0
        linarith

end RingCSP.Sparse3
