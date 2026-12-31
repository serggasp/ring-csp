module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.PPLoop
public import RingCSP.Sparse2.PPRec
public import RingCSP.Sparse2.PPT
public import RingCSP.Sparse2.S2Basic
public import RingCSP.WFree.Prime

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- A packing in `g` has at most `n` sets (its sets are disjoint, nonempty, inside `[n]`). -/
theorem PPTop_card_le_n (I : SPInst) (d : ℕ) (hI : I.WellFormed d) (g F : Finset ℕ)
    (hF : I.IsPackIn g F) : F.card ≤ I.n := by
  obtain ⟨h1, h2⟩ := hF
  have hmem : ∀ i ∈ F, I.sets.getD i [] ∈ I.sets := by
    intro i hi
    have hi' := (h1 i hi).1
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem _
  have hsub : ∀ i ∈ F, I.setOf i ⊆ Finset.Icc 1 I.n := by
    intro i hi v hv
    obtain ⟨-, -, hA⟩ := hI.2.2 _ (hmem i hi)
    exact Finset.mem_Icc.2 (hA v (List.mem_toFinset.1 hv))
  have hne : ∀ i ∈ F, 1 ≤ (I.setOf i).card := by
    intro i hi
    obtain ⟨hne0, -, -⟩ := hI.2.2 _ (hmem i hi)
    exact Finset.card_pos.2 ((List.toFinset_nonempty_iff _).2 hne0)
  have hUsub : F.biUnion I.setOf ⊆ Finset.Icc 1 I.n := by
    intro v hv
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 hv
    exact hsub i hi hv
  have hcard : F.card ≤ ∑ i ∈ F, (I.setOf i).card :=
    calc F.card = ∑ _i ∈ F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hne
  have hU := Finset.card_biUnion h2
  have := Finset.card_le_card hUsub
  rw [Nat.card_Icc] at this
  omega

/-- No `ρ`-packing when `ρ > min(n, m)`. -/
theorem PPTop_none (I : SPInst) (d : ℕ) (hI : I.WellFormed d) (g : List ℕ) (ρ : ℕ)
    (h : min I.n I.sets.length < ρ) : ∀ F, I.IsPackIn g.toFinset F → F.card ≠ ρ := by
  intro F hF hc
  have h1 := PPTop_card_le_n I d hI _ F hF
  have h2 : F.card ≤ I.sets.length := by
    have hsub : F ⊆ Finset.range I.sets.length := fun i hi =>
      Finset.mem_range.2 (by simpa [SPInst.m] using (hF.1 i hi).1)
    simpa using Finset.card_le_card hsub
  omega

/-- The instance tuple is reachable for `d' = min(d, n)`. -/
theorem PPTop_piok (I : SPInst) (d : ℕ) (hI : I.WellFormed d) :
    PIOK (I.n, I.W, I.sets, I.wt) (min d I.n) := by
  refine ⟨hI.1, ?_⟩
  intro A hA
  obtain ⟨h0, hc, hv⟩ := hI.2.2 A hA
  refine ⟨h0, le_min hc ?_, fun v hv' => hv v hv'⟩
  have hsub : A.toFinset ⊆ Finset.Icc 1 I.n := by
    intro v hv'
    exact Finset.mem_Icc.2 (hv v (List.mem_toFinset.1 hv'))
  simpa using Finset.card_le_card hsub

/-- Arithmetic of the pad length. -/
theorem PPTop_padLen_le (n d ρ : ℕ) : ppPadLen n (min d n) ρ ≤ 3 * n + 2 * (d * ρ) + 1 := by
  unfold ppPadLen
  have hcl : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow n.lt_two_pow_self.le
  have hmd : min d n * ρ ≤ d * ρ := Nat.mul_le_mul_right ρ (min_le_left _ _)
  omega

theorem PPTop_padLen_le2 (n d ρ : ℕ) (hρ : ρ ≤ n) :
    ppPadLen n (min d n) ρ ≤ n + 2 * (n + n * n) + 1 := by
  unfold ppPadLen
  have hcl : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow n.lt_two_pow_self.le
  have hmd : min d n * ρ ≤ n * n := Nat.mul_le_mul (min_le_right _ _) hρ
  omega

theorem PPTop_size_succ (n : ℕ) : size (n + 1) ≤ n + 2 := by
  rw [size_nat]
  have := PPFrame_natsize_le (n + 1)
  omega

theorem PPTop_tp (n Tp : ℕ) (h : Tp ≤ 8 * (n + 1 + 2) ^ 2) : Tp ≤ 32 * (n + 2) ^ 2 := by
  have h1 : (n + 1 + 2) ^ 2 ≤ (2 * (n + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (2 * (n + 2)) ^ 2 = 4 * (n + 2) ^ 2 := by ring
  omega

theorem PPTop_le_sq (n : ℕ) : n ≤ (n + 2) ^ 2 := by nlinarith

/-- The time bound of the main case, in naturals. -/
theorem PPTop_time_final (CL CT C n d ρ Np Tp T1 E W : ℕ)
    (hC : C = CL * CT + CL + CT + 5 * CL + 200)
    (hNp : Np ≤ 3 * n + 2 * (d * ρ) + 1) (hTp : Tp ≤ 32 * W) (hW : W ≤ E) (hnE : n ≤ E)
    (hE3 : d * ρ + 1 ≤ E) (hT1 : T1 ≤ CL * (CT * E) + CL) (hCLE : CL ≤ CL * E) (hE1 : 1 ≤ E) :
    2 * Np + 1 + (Tp + 1 + T1) ≤ C * E := by
  subst hC
  nlinarith [Nat.zero_le (CT * E), Nat.zero_le (CL * E), Nat.zero_le (CL * CT * E)]

/-- The space bound of the main case. -/
theorem PPTop_space_final (CL C n Np sI sg sd sr sZ Sp S1 Xe : ℕ)
    (hC : 5 * CL + 2 ≤ C) (hC' : 120 + CL ≤ C)
    (hXe : Xe = n + sI + sg + sd + sr + 2) (hsZ : sZ = sd + sr + sg + sI)
    (hnX : n ≤ Xe) (hXe2 : 2 ≤ Xe) (hNp : Np ≤ n + 2 * (n + n * n) + 1)
    (hSp : Sp ≤ 8 * (n + 2) + 40) (hS1 : S1 ≤ CL * (Np + sI + sg + 2) ^ CL) :
    max (sZ + (2 * sZ + 4 * Np + 6)) (max (sZ + (2 * Np + 1) + Sp) S1 + 1) + 1 + 1 ≤ C * Xe ^ C := by
  have hXX : Xe ≤ Xe ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self Xe
  have hnn : n * n ≤ Xe * Xe := Nat.mul_le_mul hnX hnX
  have hX2 : Xe * Xe = Xe ^ 2 := by ring
  have hNpX : Np ≤ 6 * Xe ^ 2 := by omega
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = Xe ^ (5 * CL + 2) := ⟨_, rfl⟩
  have hXY : Xe ≤ Y := by
    rw [hY]
    exact Nat.le_self_pow (by omega) Xe
  have hX2Y : Xe ^ 2 ≤ Y := by
    rw [hY]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : 8 ≤ Xe ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ Xe ^ 3 := Nat.pow_le_pow_left hXe2 3
  have hB : Np + sI + sg + 2 ≤ Xe ^ 5 := by
    have h5 : Xe ^ 5 = Xe ^ 2 * Xe ^ 3 := by ring
    have h6 : Xe ^ 2 * 8 ≤ Xe ^ 2 * Xe ^ 3 := Nat.mul_le_mul_left _ h8
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, CL * Y = Z := ⟨_, rfl⟩
  have hS1Y : S1 ≤ Z := by
    rw [← hZ]
    calc S1 ≤ CL * (Np + sI + sg + 2) ^ CL := hS1
      _ ≤ CL * (Xe ^ 5) ^ CL := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB CL)
      _ = CL * Xe ^ (5 * CL) := by rw [← pow_mul]
      _ ≤ CL * Y := by
        rw [hY]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hYC : Y ≤ Xe ^ C := by
    rw [hY]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hkey : 120 * Y + Z ≤ C * Xe ^ C := by
    rw [← hZ]
    calc 120 * Y + CL * Y = (120 + CL) * Y := by ring
      _ ≤ C * Xe ^ C := Nat.mul_le_mul hC' hYC
  have hY1 : 1 ≤ Y := by omega
  have hA : sZ + (2 * sZ + 4 * Np + 6) ≤ 40 * Y := by omega
  have hB2 : sZ + (2 * Np + 1) + Sp + S1 + 1 ≤ 90 * Y + Z := by omega
  omega

theorem PPTop_runs : ∃ C : ℕ, ∀ (d ρ : ℕ) (g : List ℕ) (I : SPInst), 1 ≤ d → 1 ≤ ρ →
    I.WellFormed d →
    ∃ (o : Option (List ℕ)) (T S : ℕ),
      (o = none ↔ ∀ F, I.IsPackIn g.toFinset F → F.card ≠ ρ) ∧
      (∀ l, o = some l → l.Pairwise (· < ·) ∧ I.IsPreferred ρ g.toFinset l.toFinset) ∧
      ppCoreM.Runs (d, ρ, g, (I.n, I.W, I.sets, I.wt)) T S o ∧
      (T : ℝ) ≤ C * ((I.n : ℝ) + 2) ^ (C * (1 + Nat.log 2 ρ)) * (2 : ℝ) ^ (C * d * ρ) ∧
      S ≤ C * (I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size g + size d + size ρ + 2) ^ C := by
  obtain ⟨CL, hCL⟩ := PPLoop_runs
  obtain ⟨CT, hCT⟩ := PPT_le
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = CL * CT + CL + CT + 5 * CL + 200 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  have hC1 : 5 * CL + 200 ≤ C := by omega
  have hC2 : CT ≤ C := by omega
  have hC3 : CL ≤ C := by omega
  have hC4 : 46 + CL ≤ C := by omega
  have hC5 : 114 + CL ≤ C := by omega
  have hC5' : 5 * CL + 2 ≤ C := by omega
  have hC6' : 120 + CL ≤ C := by omega
  intro d ρ g I hd hρ hI
  by_cases htriv : min I.n I.sets.length < ρ
  · -- no packing: answer `none` after two steps
    have hsel : ppTriv (d, ρ, g, (I.n, I.W, I.sets, I.wt)) = .inl () := by
      unfold ppTriv
      simp [piN, piSets, htriv]
    have hR : ppCoreM.Runs (d, ρ, g, (I.n, I.W, I.sets, I.wt)) 1 3 none := by
      unfold ppCoreM
      exact Stepped.Runs.mono (Stepped.branch_runs_inl hsel (Stepped.ofFun_runs _ ())) le_rfl (by simp)
    have hX1 : 1 ≤ (I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size g + size d + size ρ + 2) ^ C :=
      Nat.one_le_pow _ _ (by omega)
    refine ⟨none, 1, 3, ⟨fun _ F hF => PPTop_none I d hI g ρ htriv F hF, fun _ => rfl⟩,
      (fun l hl => by cases hl), hR, ?_, ?_⟩
    · have hn : (1 : ℝ) ≤ (I.n : ℝ) + 2 := by
        have : (0 : ℝ) ≤ I.n := by positivity
        linarith
      have h1 : (1 : ℝ) ≤ ((I.n : ℝ) + 2) ^ (C * (1 + Nat.log 2 ρ)) := one_le_pow₀ hn
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (C * d * ρ) := one_le_pow₀ (by norm_num)
      have hC' : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : 1 ≤ C)
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC' h1) h2
      norm_num
      exact this
    · calc 3 ≤ C := by omega
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size g + size d + size ρ + 2) ^ C :=
          Nat.mul_le_mul_left _ hX1
  · -- the main case
    have hρn : ρ ≤ I.n := by omega
    have hn1 : 1 ≤ I.n := by omega
    have hD1 : 1 ≤ min d I.n := le_min hd hn1
    have hsel : ppTriv (d, ρ, g, (I.n, I.W, I.sets, I.wt)) =
        .inr (d, ρ, g, (I.n, I.W, I.sets, I.wt)) := by
      unfold ppTriv
      simp [piN, piSets, htriv]
    set Ip : PI := (I.n, I.W, I.sets, I.wt) with hIp
    set Np : ℕ := ppPadLen I.n (min d I.n) ρ with hNp
    set Ctx : PCtx := (List.replicate Np (), Ip, min d I.n, leastPrimeAbove I.n) with hCtx
    have hok : PCtxOK Ctx ρ :=
      ⟨PPTop_piok I d hI, hD1, hρ, hρn, by rw [List.length_replicate]; exact le_refl _, rfl⟩
    -- the unary pad
    have hU : (RingCSP.Cont.Pack.unaryM (fun z : ℕ × ℕ × List ℕ × PI =>
        ppPadLen (piN z.2.2.2) (ppD z) z.2.1)).Runs (d, ρ, g, Ip) (2 * Np)
        (2 * size (d, ρ, g, Ip) + 4 * Np + 6) (List.replicate Np ()) :=
      S2Basic_unaryM_runs _ _
    -- the prime
    obtain ⟨Tp, Sp, hp, hTp, hSp⟩ := primeFromM_runs (I.n + 1)
    rw [S2Basic_primeFrom] at hp
    have hM1 : (Stepped.mapIn (fun q : (ℕ × ℕ × List ℕ × PI) × List Unit => piN q.1.2.2.2 + 1)
        primeFromM).Runs ((d, ρ, g, Ip), List.replicate Np ()) Tp Sp (leastPrimeAbove I.n) :=
      Stepped.mapIn_runs hp
    -- the preferred packing machine
    obtain ⟨T1, S1, hloop, hT1, hS1⟩ := hCL Ctx ρ g hok
    have hM2 : (Stepped.mapIn (fun q : ((ℕ × ℕ × List ℕ × PI) × List Unit) × ℕ =>
        (((q.1.2, q.1.1.2.2.2, ppD q.1.1, q.2) : PCtx), q.1.1.2.1, q.1.1.2.2.1)) ppM).Runs
        (((d, ρ, g, Ip), List.replicate Np ()), leastPrimeAbove I.n) T1 S1 (ppVal Ctx ρ g) :=
      Stepped.mapIn_runs hloop
    have hBi := Stepped.bind_runs hM1 hM2
    have hBo := Stepped.bind_runs hU hBi
    have hRun := (Stepped.branch_runs_inr hsel hBo :
      ppCoreM.Runs (d, ρ, g, Ip) _ _ (ppVal Ctx ρ g))
    -- correctness
    have hcorr := PPRec_spec Ctx ρ hok g
    -- facts that need the definitions (unfolded before the arithmetic)
    have hpiN : piN Ctx.2.1 = I.n := rfl
    have hTT : ppT Ctx ρ ρ ≤ CT * ((I.n + 2) ^ (CT * (1 + Nat.log 2 ρ)) * 2 ^ (CT * min d I.n * ρ)) := by
      have h := hCT Ctx ρ hok
      rw [hpiN] at h
      have h2 : ((ppT Ctx ρ ρ : ℕ) : ℝ) ≤
          ((CT * ((I.n + 2) ^ (CT * (1 + Nat.log 2 ρ)) * 2 ^ (CT * min d I.n * ρ)) : ℕ) : ℝ) := by
        push_cast
        rw [← mul_assoc]
        exact h
      exact_mod_cast h2
    have hS1' : S1 ≤ CL * (Np + size Ip + size g + 2) ^ CL := by
      have h := hS1
      simp only [Ctx, List.length_replicate] at h
      exact h
    have hiff : ppVal Ctx ρ g = none ↔ ∀ F, I.IsPackIn g.toFinset F → F.card ≠ ρ := hcorr.1
    have hprop : ∀ l, ppVal Ctx ρ g = some l → l.Pairwise (· < ·) ∧ I.IsPreferred ρ g.toFinset l.toFinset :=
      fun l hl => hcorr.2 l hl
    have hNpE : Np = ppPadLen I.n (min d I.n) ρ := rfl
    have hNp' : Np ≤ 3 * I.n + 2 * (d * ρ) + 1 := by
      rw [hNpE]
      exact PPTop_padLen_le I.n d ρ
    have hNpX : Np ≤ I.n + 2 * (I.n + I.n * I.n) + 1 := by
      rw [hNpE]
      exact PPTop_padLen_le2 I.n d ρ hρn
    have hszZ : size (d, ρ, g, Ip) = size d + size ρ + size g + size Ip := by
      simp only [size_prod]
      omega
    have hpad : size (List.replicate Np ()) = 2 * Np + 1 := S2Basic_size_replicate Np
    have hpair : size ((d, ρ, g, Ip), List.replicate Np ()) = size (d, ρ, g, Ip) + (2 * Np + 1) := by
      rw [size_prod, hpad]
    have hSpb : Sp ≤ 8 * (I.n + 2) + 40 :=
      le_trans hSp (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (PPTop_size_succ I.n)) 40)
    clear_value Ctx Np Ip
    -- the time bound, in naturals
    obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = (I.n + 2) ^ (C * (1 + Nat.log 2 ρ)) * 2 ^ (C * d * ρ) :=
      ⟨_, rfl⟩
    have hE_a : (I.n + 2) ^ (CT * (1 + Nat.log 2 ρ)) * 2 ^ (CT * min d I.n * ρ) ≤ E := by
      rw [hEdef]
      apply Nat.mul_le_mul
      · apply Nat.pow_le_pow_right (by omega)
        exact Nat.mul_le_mul_right _ hC2
      · apply Nat.pow_le_pow_right (by norm_num)
        exact Nat.mul_le_mul (Nat.mul_le_mul hC2 (min_le_left _ _)) le_rfl
    have hppT : ppT Ctx ρ ρ ≤ CT * E := le_trans hTT (Nat.mul_le_mul_left CT hE_a)
    have hE1 : 1 ≤ E := by
      rw [hEdef]
      exact Nat.mul_pos (by positivity) (by positivity)
    have hE2 : (I.n + 2) ^ 2 ≤ E := by
      rw [hEdef]
      have h2le : 2 ≤ C * (1 + Nat.log 2 ρ) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right C (by omega))
      calc (I.n + 2) ^ 2 ≤ (I.n + 2) ^ (C * (1 + Nat.log 2 ρ)) :=
            Nat.pow_le_pow_right (by omega) h2le
        _ ≤ (I.n + 2) ^ (C * (1 + Nat.log 2 ρ)) * 2 ^ (C * d * ρ) :=
            Nat.le_mul_of_pos_right _ (by positivity)
    have hE3 : d * ρ + 1 ≤ E := by
      have hCd : d * ρ ≤ C * d * ρ :=
        Nat.mul_le_mul_right ρ (Nat.le_mul_of_pos_left d (by omega))
      have h1 : d * ρ < 2 ^ (C * d * ρ) :=
        lt_of_lt_of_le (d * ρ).lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hCd)
      rw [hEdef]
      calc d * ρ + 1 ≤ 2 ^ (C * d * ρ) := Nat.succ_le_of_lt h1
        _ ≤ (I.n + 2) ^ (C * (1 + Nat.log 2 ρ)) * 2 ^ (C * d * ρ) :=
            Nat.le_mul_of_pos_left _ (by positivity)
    have hnE : I.n ≤ E := le_trans (PPTop_le_sq I.n) hE2
    have hCLE : CL ≤ CL * E := Nat.le_mul_of_pos_right CL hE1
    have hT1' : T1 ≤ CL * (CT * E) + CL :=
      le_trans hT1 (Nat.add_le_add_right (Nat.mul_le_mul_left CL hppT) CL)
    have hTp' : Tp ≤ 32 * (I.n + 2) ^ 2 := PPTop_tp I.n Tp hTp
    have htime : 2 * Np + 1 + (Tp + 1 + T1) ≤ C * E :=
      PPTop_time_final CL CT C I.n d ρ Np Tp T1 E ((I.n + 2) ^ 2) hC hNp' hTp' hE2 hnE hE3 hT1'
        hCLE hE1
    -- the space bound
    obtain ⟨Xe, hXe⟩ : ∃ X : ℕ, X = I.n + size Ip + size g + size d + size ρ + 2 := ⟨_, rfl⟩
    have hXe2 : 2 ≤ Xe := by omega
    have hnX : I.n ≤ Xe := by omega
    refine ⟨ppVal Ctx ρ g, 2 * Np + 1 + (Tp + 1 + T1), C * Xe ^ C, hiff, hprop,
      Stepped.Runs.mono hRun le_rfl ?_, ?_, le_of_eq (by rw [hXe])⟩
    · rw [hpair]
      exact PPTop_space_final CL C I.n Np (size Ip) (size g) (size d) (size ρ) (size (d, ρ, g, Ip))
        Sp S1 Xe hC5' hC6' hXe hszZ hnX hXe2 hNpX hSpb hS1'
    · have hT : ((2 * Np + 1 + (Tp + 1 + T1) : ℕ) : ℝ) ≤
          (C : ℝ) * ((I.n : ℝ) + 2) ^ (C * (1 + Nat.log 2 ρ)) * (2 : ℝ) ^ (C * d * ρ) := by
        have h := (Nat.cast_le (α := ℝ)).2 htime
        rw [hEdef] at h
        push_cast at h ⊢
        rw [mul_assoc]
        exact h
      exact hT

end RingCSP.Sparse2
