module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Sparse2.TJRuns
public import RingCSP.Sparse2.S2Basic
public import RingCSP.Sparse2.TSize
public import RingCSP.Sparse2.TPolyT
public import RingCSP.WFree.Prime

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

theorem TMain_bParL (d k : ℕ) : bParL d k ≤ bTarget k + 2 := by
  unfold bParL
  apply max_le (by omega)
  rcases h : (List.range (bTarget k + 1)).find? (fun b =>
      decide (bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b)) with _ | b
  · simp
  · have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp; omega

theorem TMain_size4 (k : ℕ) : Nat.size (k + 4) ≤ Nat.size k + 3 := by
  apply Nat.size_le.2
  have := Nat.lt_size_self k
  rw [pow_add]; omega

/-- The size of the context. -/
theorem TMain_size (d k : ℕ) (I : PI) :
    size (tcOf d (k, I)) + piN I + 2 ≤ (10 * d ^ 2 + 9 * d + 80) * (size (k, I) + piN I + 2) ^ 3 := by
  set U := size (k, I) + piN I + 2 with hU
  have hsz : size (tcOf d (k, I)) = size (List.replicate (tpPadLen d (piSets I).length) ()) +
      (size I + (size d + (size k + (size (bParL d k) + size (leastPrimeAbove (piN I)))))) := rfl
  have hkI : size (k, I) = size k + size I := rfl
  have hm : (piSets I).length ≤ size I := le_trans (PPFrame_length_le_size _) (PSOracle_sz_sets _)
  have hpad := TSize_padLen d (piSets I).length U (by omega)
  have hrep := S2Basic_size_replicate (tpPadLen d (piSets I).length)
  have hb := TMain_bParL d k
  have hbt := TPolyT_bTarget_le k
  have h4 := TMain_size4 k
  have hsk : size k = Nat.size k + 1 := size_nat k
  have hs3 : Nat.size (k + 4) ≤ U := by omega
  have hbt' : bTarget k ≤ U ^ 3 := by
    have := Nat.mul_le_mul hs3 (Nat.mul_le_mul hs3 hs3)
    have e : U ^ 3 = U * (U * U) := by ring
    omega
  have hP : leastPrimeAbove (piN I) ≤ 2 * piN I + 4 := by
    rw [← S2Basic_primeFrom]; have := (primeFrom_spec (piN I + 1)).2.2.1; omega
  have s1 := LTopRuns_size_le (bParL d k)
  have s2 := LTopRuns_size_le (leastPrimeAbove (piN I))
  have s3 := LTopRuns_size_le d
  have hU1 : 1 ≤ U := by omega
  have hU2 : U ≤ U ^ 2 := by nlinarith
  have hU3 : U ^ 2 ≤ U ^ 3 := by nlinarith
  have hdU : (d * U) ^ 2 = d ^ 2 * U ^ 2 := by ring
  have h1 : d * U ≤ d * U ^ 2 := Nat.mul_le_mul_left _ hU2
  have h2 : d ^ 2 * U ^ 2 ≤ d ^ 2 * U ^ 3 := Nat.mul_le_mul_left _ hU3
  have h3 : d * U ^ 2 ≤ d * U ^ 3 := Nat.mul_le_mul_left _ hU3
  have e : (10 * d ^ 2 + 9 * d + 80) * U ^ 3 = 10 * (d ^ 2 * U ^ 3) + 9 * (d * U ^ 3) + 80 * U ^ 3 := by ring
  rw [e]
  have h5 : d ≤ d * U := Nat.le_mul_of_pos_right _ hU1
  omega

/-- The weight of a packing of the instance is at most `m W`. -/
theorem TMain_wt_le (I : PI) (hw : ∀ w ∈ piWt I, w ≤ piW I) (F : Finset ℕ)
    (hF : ∀ i ∈ F, i < (piSets I).length) : (toSP I).weight F ≤ (piSets I).length * piW I := by
  have h1 : (toSP I).weight F ≤ F.card * piW I := by
    unfold SPInst.weight
    have : ∀ i ∈ F, (toSP I).wtOf i ≤ piW I := by
      intro i _
      unfold SPInst.wtOf
      rcases lt_or_ge i (toSP I).wt.length with h | h
      · rw [List.getD_eq_getElem _ _ h]; exact hw _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ h]; omega
    calc ∑ i ∈ F, (toSP I).wtOf i ≤ ∑ _i ∈ F, piW I := Finset.sum_le_sum this
      _ = F.card * piW I := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : F.card ≤ (piSets I).length := by
    have : F ⊆ Finset.range (piSets I).length := fun i hi => Finset.mem_range.2 (hF i hi)
    simpa using Finset.card_le_card this
  exact le_trans h1 (Nat.mul_le_mul_right _ h2)

/-- The answer for `j` is at most `m W`. -/
theorem TMain_jval_le (z : TC) (hz : TCOK z) (hw : ∀ w ∈ piWt (tcI z), w ≤ piW (tcI z)) (j : ℕ)
    (hj : 1 ≤ j) (hjm : j ≤ (piSets (tcI z)).length) :
    (tpJVal z j).getD 0 ≤ (piSets (tcI z)).length * piW (tcI z) := by
  have key : ∀ w, IsMax w (fun F => (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F ∧
      F.card = j) (toSP (tcI z)).weight → w ≤ (piSets (tcI z)).length * piW (tcI z) := by
    rintro w ⟨⟨F, ⟨hF, -⟩, rfl⟩, -⟩
    exact TMain_wt_le _ hw F (fun i hi => (hF.1 i hi).1)
  rcases h : tpJVal z j with _ | w
  · simp
  · simp only [Option.getD_some]
    apply key
    unfold tpJVal at h
    split_ifs at h with hs
    · exact (TSmall_spec z hz j hj hjm).2 w h
    · exact (TSparse_spec z hz j hj hjm (by simpa using hs)).2.2 w h

theorem TMain_ok (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (I : PI) (hI : PIOK I d) : TCOK (tcOf d (k, I)) :=
  ⟨hI, hd, rfl, by simp [tcOf, tcPad, tcI, tcD], rfl⟩

/-- The accumulator of the core stays `≤ m W`. -/
theorem TMain_acc_le (z : TC) (hz : TCOK z) (hw : ∀ w ∈ piWt (tcI z), w ≤ piW (tcI z)) :
    ∀ k' ≤ min (tcK z) (piSets (tcI z)).length,
      (List.range k').foldl (fun c y => max c ((tpJVal z (y + 1)).getD 0)) 0 ≤
        (piSets (tcI z)).length * piW (tcI z) := by
  intro k' hk'
  induction k' with
  | zero => simp
  | succ k ih =>
    rw [Stepped.foldl_range_succ]
    apply max_le (ih (by omega))
    exact TMain_jval_le z hz hw (k + 1) (by omega) (le_trans hk' (min_le_right _ _))

set_option maxHeartbeats 4000000 in
theorem TMain_runs (d : ℕ) (hd : 2 ≤ d) (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ C : ℕ, ∀ (k : ℕ) (I : PI), PIOK I d → (∀ A ∈ piSets I, A.length ≤ d) →
      (∀ w ∈ piWt I, w ≤ piW I) →
      ∃ T S : ℕ, (tpMainM d c1 cp x0).Runs (k, I) T S (tpVal (tcOf d (k, I))) ∧
        (T : ℝ) ≤ C * (2 : ℝ) ^ (C * pkRate d k) * ((size (k, I) : ℝ) + piN I + piW I + 2) ^ C ∧
        S ≤ C * (size (k, I) + piN I + 2) ^ C := by
  obtain ⟨x0, hx0, C0, hC0⟩ := TJRuns_runs d hd c1 hc1 cp
  set K1 := 10 * d ^ 2 + 9 * d + 80 with hK1
  set KS := 20 * K1 + 200 + C0 * K1 ^ C0 with hKS
  set KT := 2 * K1 + 40 + C0 * K1 ^ C0 with hKT
  set C := KS + KT + 3 * C0 + 3 with hC
  refine ⟨x0, hx0, C, fun k I hI hlen hw => ?_⟩
  have hz := TMain_ok d hd k I hI
  set z := tcOf d (k, I) with hzdef
  set m := (piSets I).length with hmdef
  set N := tpPadLen d m with hNdef
  set n := piN I with hndef
  set W := piW I with hWdef
  set U := size (k, I) + n + 2 with hU
  have hzs := TMain_size d k I
  rw [← hzdef, ← hndef, ← hU, ← hK1] at hzs
  have hNz : N ≤ size z := by
    have : size z = size (List.replicate N ()) + size (z.2) := rfl
    have := S2Basic_size_replicate N
    omega
  have hm : m ≤ size I := le_trans (PPFrame_length_le_size _) (PSOracle_sz_sets _)
  have hkI : size (k, I) = size k + size I := rfl
  have hWs : size W ≤ size I := PSOracle_sz_W I
  have hU1 : 1 ≤ U := by omega
  -- the j-steps
  have hy : ∀ y, y < min k m → ∃ T S : ℕ, (tpJM c1 cp x0).Runs (z, y) T S (tpJVal z (y + 1)) ∧
      (T : ℝ) ≤ C0 * (2 : ℝ) ^ (C0 * pkRate d k) * ((size z : ℝ) + n + W + 2) ^ C0 ∧
      S ≤ C0 * (size z + n + 2) ^ C0 := by
    intro y hy'
    obtain ⟨T, S, hr, hT, hS⟩ := hC0 z (y + 1) hz rfl hlen hw (by omega) hy'
    rw [Nat.add_sub_cancel] at hr
    exact ⟨T, S, hr, hT, hS⟩
  choose! Tf Sf hTf using hy
  set Sm := C0 * (size z + n + 2) ^ C0 with hSm
  set Sc := size (m * W) with hSc
  have hcore := Stepped.foldRange_runs (N := fun z : TC => min (tcK z) (piSets (tcI z)).length)
    (M := tpJM c1 cp x0) (g := fun acc _ o => max acc (o.getD 0)) (c₀ := fun _ => 0) (a := z)
    Tf (fun y => tpJVal z (y + 1)) Sc Sm
    (fun y hy' => ((hTf y hy').1).mono le_rfl (hTf y hy').2.2)
    (fun k' hk' => TJRuns_size_mono (TMain_acc_le z hz hw k' hk'))
  have hcore' : (tpCoreM c1 cp x0).Runs z (∑ y ∈ Finset.range (min k m), (Tf y + 1))
      (size z + size (min k m) + (Sc + Sm) + 1) (tpVal z) := hcore
  have hc2 := Stepped.mapIn_runs (f := fun q : ((ℕ × PI) × List Unit) × ℕ =>
          ((q.1.2, q.1.1.2, d, q.1.1.1, bParL d q.1.1.1, q.2) : TC))
    (a := (((k, I), List.replicate N ()), leastPrimeAbove n)) hcore'
  obtain ⟨T1, S1, hP0, hT1, hS1⟩ := primeFromM_runs (n + 1)
  rw [S2Basic_primeFrom] at hP0
  have hP := Stepped.mapIn_runs (f := fun q : (ℕ × PI) × List Unit => piN q.1.2 + 1)
    (M := primeFromM) (a := ((k, I), List.replicate N ())) hP0
  have hb1 := Stepped.bind_runs hP hc2
  have hu := S2Basic_unaryM_runs (fun z : ℕ × PI => tpPadLen d (piSets z.2).length) (k, I)
  have hrun := Stepped.bind_runs hu hb1
  refine ⟨_, _, hrun, ?_, ?_⟩
  · dsimp only
    clear_value C KT KS K1
    have hpk := TJRuns_pk_nonneg d k
    set P : ℝ := (2 : ℝ) ^ (pkRate d k) with hPdef
    have hP1 : 1 ≤ P := Real.one_le_rpow (by norm_num) hpk
    have hpow : ∀ a : ℕ, (2 : ℝ) ^ ((a : ℝ) * pkRate d k) = P ^ a := fun a => by
      rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    have hUW : ((U + W : ℕ) : ℝ) = (size (k, I) : ℝ) + n + W + 2 := by rw [hU]; push_cast; ring
    rw [hpow C, ← hUW]
    set B : ℝ := ((U + W : ℕ) : ℝ) with hBdef
    have hB1 : 1 ≤ B := by rw [hBdef]; exact_mod_cast (by omega : 1 ≤ U + W)
    have hB0 : 0 ≤ B := by linarith
    set Q : ℝ := P * B with hQdef
    have hBQ : B ≤ Q := by nlinarith
    have hQ1 : 1 ≤ Q := le_trans hB1 hBQ
    have hQC : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b h => pow_le_pow_right₀ hQ1 h
    -- the context
    have hVn : size z + n + W + 2 ≤ K1 * (U + W) ^ 3 := by
      have e : (U + W) ^ 3 = U ^ 3 + W * (3 * U ^ 2 + 3 * U * W + W ^ 2) := by ring
      have h1 : W ≤ W * (3 * U ^ 2 + 3 * U * W + W ^ 2) :=
        Nat.le_mul_of_pos_right _ (by have := Nat.one_le_pow 2 U hU1; omega)
      have h2 : K1 * (U + W) ^ 3 = K1 * U ^ 3 + K1 * (W * (3 * U ^ 2 + 3 * U * W + W ^ 2)) := by
        rw [e]; ring
      have h3 : W * (3 * U ^ 2 + 3 * U * W + W ^ 2) ≤ K1 * (W * (3 * U ^ 2 + 3 * U * W + W ^ 2)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hV : (size z : ℝ) + n + W + 2 ≤ K1 * B ^ 3 := by
      have := (Nat.cast_le (α := ℝ)).2 hVn; push_cast at this; rw [hBdef]; push_cast; linarith
    have hTy : ∀ y ∈ Finset.range (min k m), ((Tf y + 1 : ℕ) : ℝ) ≤ C0 * K1 ^ C0 * Q ^ (3 * C0) + 1 := by
      intro y hy
      have hT := (hTf y (Finset.mem_range.1 hy)).2.1
      rw [hpow C0] at hT
      have h1 : ((size z : ℝ) + n + W + 2) ^ C0 ≤ (K1 * B ^ 3) ^ C0 :=
        pow_le_pow_left₀ (by positivity) hV _
      have h2 : P ^ C0 ≤ P ^ (3 * C0) := pow_le_pow_right₀ hP1 (by omega)
      have h3 : (K1 * B ^ 3 : ℝ) ^ C0 = K1 ^ C0 * B ^ (3 * C0) := by rw [mul_pow, ← pow_mul]
      have h4 : Q ^ (3 * C0) = P ^ (3 * C0) * B ^ (3 * C0) := by rw [hQdef, mul_pow]
      have h5 : (C0 : ℝ) * P ^ C0 * ((size z : ℝ) + n + W + 2) ^ C0 ≤
          C0 * P ^ C0 * (K1 ^ C0 * B ^ (3 * C0)) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h6 : (C0 : ℝ) * P ^ C0 * (K1 ^ C0 * B ^ (3 * C0)) ≤
          C0 * P ^ (3 * C0) * (K1 ^ C0 * B ^ (3 * C0)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
      have h7 : (C0 : ℝ) * P ^ (3 * C0) * (K1 ^ C0 * B ^ (3 * C0)) = C0 * K1 ^ C0 * Q ^ (3 * C0) := by
        rw [h4]; ring
      push_cast; linarith
    have hsum := Finset.sum_le_card_nsmul (Finset.range (min k m)) (fun y => ((Tf y + 1 : ℕ) : ℝ)) _ hTy
    rw [Finset.card_range, nsmul_eq_mul] at hsum
    have hmB : ((min k m : ℕ) : ℝ) ≤ B := by
      rw [hBdef]; exact_mod_cast (by omega : min k m ≤ U + W)
    have hM0 : (0 : ℝ) ≤ C0 * K1 ^ C0 * Q ^ (3 * C0) + 1 := by positivity
    have hsum' : (∑ y ∈ Finset.range (min k m), ((Tf y + 1 : ℕ) : ℝ)) ≤
        B * (C0 * K1 ^ C0 * Q ^ (3 * C0) + 1) :=
      le_trans hsum (mul_le_mul_of_nonneg_right hmB hM0)
    have hT1' : (T1 : ℝ) ≤ 32 * B ^ 2 := by
      have h := (Nat.cast_le (α := ℝ)).2 hT1
      have h2 : ((n : ℝ) + 1 + 2) ≤ 2 * B := by
        rw [hBdef]; have := (Nat.cast_le (α := ℝ)).2 (by omega : n + 3 ≤ 2 * (U + W)); push_cast at this ⊢
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      push_cast at h; nlinarith
    have hN' : (N : ℝ) ≤ K1 * B ^ 3 := by
      have : N ≤ K1 * (U + W) ^ 3 := by omega
      have := (Nat.cast_le (α := ℝ)).2 this; push_cast at this; rw [hBdef]; push_cast; exact this
    have e : ((2 * N + 1 + (T1 + 1 + ∑ y ∈ Finset.range (min k m), (Tf y + 1)) : ℕ) : ℝ) =
        2 * (N : ℝ) + 1 + (T1 + 1 + ∑ y ∈ Finset.range (min k m), ((Tf y + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [e]
    have q3 : B ^ 3 ≤ Q ^ (3 * C0 + 3) := le_trans (pow_le_pow_left₀ hB0 hBQ 3) (hQC _ _ (by omega))
    have q2 : B ^ 2 ≤ Q ^ (3 * C0 + 3) := le_trans (pow_le_pow_left₀ hB0 hBQ 2) (hQC _ _ (by omega))
    have q1 : (1 : ℝ) ≤ Q ^ (3 * C0 + 3) := one_le_pow₀ hQ1
    have q0 : B ≤ Q ^ (3 * C0 + 3) := le_trans hBQ (by simpa using hQC 1 (3 * C0 + 3) (by omega))
    have qm : B * Q ^ (3 * C0) ≤ Q ^ (3 * C0 + 3) := by
      calc B * Q ^ (3 * C0) ≤ Q * Q ^ (3 * C0) := mul_le_mul_of_nonneg_right hBQ (by positivity)
        _ = Q ^ (3 * C0 + 1) := by ring
        _ ≤ _ := hQC _ _ (by omega)
    have hK0 : (0 : ℝ) ≤ C0 * K1 ^ C0 := by positivity
    have hK1r : (0 : ℝ) ≤ K1 := by positivity
    have s1 : (K1 : ℝ) * B ^ 3 ≤ K1 * Q ^ (3 * C0 + 3) := mul_le_mul_of_nonneg_left q3 hK1r
    have s2 : (C0 * K1 ^ C0 : ℝ) * (B * Q ^ (3 * C0)) ≤ C0 * K1 ^ C0 * Q ^ (3 * C0 + 3) :=
      mul_le_mul_of_nonneg_left qm hK0
    have hfin : 2 * (N : ℝ) + 1 + (T1 + 1 + B * (C0 * K1 ^ C0 * Q ^ (3 * C0) + 1)) ≤
        KT * Q ^ (3 * C0 + 3) := by
      have eK : (KT : ℝ) = 2 * K1 + 40 + C0 * K1 ^ C0 := by rw [hKT]; push_cast; ring
      rw [eK]
      have e2 : B * (C0 * K1 ^ C0 * Q ^ (3 * C0) + 1) = (C0 * K1 ^ C0 : ℝ) * (B * Q ^ (3 * C0)) + B := by
        ring
      rw [e2]
      nlinarith
    have hQCC : (KT : ℝ) * Q ^ (3 * C0 + 3) ≤ C * Q ^ C := by
      have h1 : (KT : ℝ) ≤ C := by exact_mod_cast (by omega : KT ≤ C)
      exact mul_le_mul h1 (hQC _ _ (by omega)) (by positivity) (by positivity)
    have hfinal : (C : ℝ) * Q ^ C = C * P ^ C * B ^ C := by rw [hQdef, mul_pow]; ring
    rw [← hfinal]
    linarith
  · dsimp only
    clear_value C KT KS K1
    have hrep := S2Basic_size_replicate N
    have hpr : size ((k, I), List.replicate N ()) = size (k, I) + size (List.replicate N ()) := rfl
    have hmin : size (min k m) ≤ m + 1 := le_trans (LTopRuns_size_le _) (by omega)
    have hScl : Sc ≤ m + 1 + size I := by
      have := TJRuns_size_mul m W
      have := LTopRuns_size_le m
      omega
    have hS1' : S1 ≤ 8 * (n + 2) + 40 := by
      have := LTopRuns_size_le (n + 1); omega
    have hSm : Sm ≤ C0 * K1 ^ C0 * U ^ (3 * C0) := by
      rw [hSm, mul_assoc]
      apply Nat.mul_le_mul_left
      calc (size z + n + 2) ^ C0 ≤ (K1 * U ^ 3) ^ C0 := Nat.pow_le_pow_left hzs _
        _ = K1 ^ C0 * U ^ (3 * C0) := by rw [mul_pow, ← pow_mul]
    have hX : U ≤ K1 * U ^ 3 := by
      have : U ≤ U ^ 3 := by
        calc U = U ^ 1 := (pow_one U).symm
          _ ≤ U ^ 3 := Nat.pow_le_pow_right hU1 (by omega)
      exact le_trans this (Nat.le_mul_of_pos_left _ (by omega))
    have hmax : ∀ a b : ℕ, max a b ≤ a + b := fun a b => max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)
    have hm1 := hmax (size ((k, I), List.replicate N ()) + S1) (size z + size (min k m) + (Sc + Sm) + 1)
    have hm2 := hmax (size (k, I) + (2 * size (k, I) + 4 * N + 6))
      (max (size ((k, I), List.replicate N ()) + S1) (size z + size (min k m) + (Sc + Sm) + 1) + 1)
    have hstep : max (size (k, I) + (2 * size (k, I) + 4 * N + 6))
        (max (size ((k, I), List.replicate N ()) + S1) (size z + size (min k m) + (Sc + Sm) + 1) + 1) + 1 ≤
        20 * (K1 * U ^ 3) + 200 * U + C0 * K1 ^ C0 * U ^ (3 * C0) := by omega
    refine le_trans hstep ?_
    have hUC : ∀ a, a ≤ C → U ^ a ≤ U ^ C := fun a ha => Nat.pow_le_pow_right hU1 ha
    have e1 : 20 * (K1 * U ^ 3) = 20 * K1 * U ^ 3 := by ring
    have e2 : C0 * K1 ^ C0 * U ^ (3 * C0) ≤ C0 * K1 ^ C0 * U ^ C :=
      Nat.mul_le_mul_left _ (hUC _ (by omega))
    have e3 : 20 * K1 * U ^ 3 ≤ 20 * K1 * U ^ C := Nat.mul_le_mul_left _ (hUC _ (by omega))
    have e4 : 200 * U ≤ 200 * U ^ C := by
      have := hUC 1 (by omega); rw [pow_one] at this; omega
    have e5 : (20 * K1 + 200 + C0 * K1 ^ C0) * U ^ C ≤ C * U ^ C :=
      Nat.mul_le_mul_right _ (by omega)
    have e6 : (20 * K1 + 200 + C0 * K1 ^ C0) * U ^ C =
      20 * K1 * U ^ C + 200 * U ^ C + C0 * K1 ^ C0 * U ^ C := by ring
    omega

end RingCSP.Sparse2
