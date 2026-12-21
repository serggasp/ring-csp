module

public import RingCSP.SpaceLogW2.VLAns
public import RingCSP.SpaceLogW2.VLMeasure
public import RingCSP.SpaceLogW2.VLSize
public import RingCSP.WFree.PtRuns
public import RingCSP.Value.Runs

@[expose] public section

namespace RingCSP.SpaceLogW2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Cont RingCSP.Value RingCSP.WFree

/-- Absorbing a constant factor into a power of `Y ≥ 2`. -/
private theorem VLRuns_absorb (A k Y : ℕ) (hY : 2 ≤ Y) : A * Y ^ k ≤ Y ^ (A + k) := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 2 ^ A ≤ Y ^ A := Nat.pow_le_pow_left hY A
  have h3 : A ≤ Y ^ A := by omega
  calc A * Y ^ k ≤ Y ^ A * Y ^ k := Nat.mul_le_mul_right _ h3
    _ = Y ^ (A + k) := (pow_add Y A k).symm

/-- The size of the bound `N` is at most the size of `p`. -/
private theorem VLRuns_sizeN (p : VPrep) : size p.N ≤ size p := by
  have hPsz : size p = size p.sd + (size p.R + (size p.dom + (size p.K + (size p.h' + size p.N))))
    := rfl
  omega

/-- **V6.** The runs of the machine: time polynomial in the measure `vLam` of `Value` and the
input length, space polynomial in the input length alone. -/
theorem vlM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ, ∀ (h : ℕ) (I : VInst), 1 ≤ h → I.WellFormed →
      ∃ t Sz : ℕ, t ≤ (vLam c h I * ((vInput h I).length + 1)) ^ e' ∧
        Sz ≤ ((vInput h I).length + 1) ^ e' ∧
        (vlM c1 cp x0).Runs (vInput h I) t Sz [vAns h I] := by
  obtain ⟨x0, hx0, c, hc, e0, hE⟩ := engPtM_runs c1 hc1 cp
  obtain ⟨a1, ha1⟩ := vlBC_size
  obtain ⟨a0, ha0⟩ := RingCSP.Value.prep_size
  obtain ⟨K1, hK1⟩ : ∃ K : ℕ, K = (a1 + 2) ^ e0 + 1 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : ℕ, K = (a1 + a0 + 1) ^ e0 := ⟨_, rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E : ℕ, E = K1 + (3 * e0 + 1) + (2 * a0 + K2 + 4) + (2 * e0 + 2) :=
    ⟨_, rfl⟩
  refine ⟨x0, hx0, c, hc, E, fun h I hh hI => ?_⟩
  have hL : 1 ≤ (vInput h I).length := by
    simp [vInput, encNats, encNat]
    omega
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = (vInput h I).length + 1 := ⟨_, rfl⟩
  rw [← hX]
  have hX2 : 2 ≤ X := by omega
  have hsel : vSel (vInput h I) = vPrepT (h, toVT I) := vSel_vInput h I hI
  cases hp : vPrepT (h, toVT I) with
  | inl b =>
    have hb : b = vAns h I := vPrepT_inl h I hh hI b hp
    have hs : vSel (vInput h I) = .inl b := by rw [hsel, hp]
    have hrun : (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vlLoopM c1 cp x0)).Runs
        (vInput h I) 1 3 b := by
      have := Stepped.branch_runs_inl (M₂ := vlLoopM c1 cp x0) hs
        (Stepped.ofFun_runs (id : Bool → Bool) b)
      exact Stepped.Runs.mono this le_rfl (by simp)
    have hfin := Stepped.mapOut_runs (f := fun b : Bool => [b]) hrun
    subst hb
    have hlam : vLam c h I = 1 := vLam_inl (c := c) hp
    refine ⟨1, 3, ?_, ?_, hfin⟩
    · rw [hlam, one_mul]
      exact Nat.one_le_pow _ _ (by omega)
    · have h2 : 2 ^ 2 ≤ X ^ E := (Nat.pow_le_pow_left hX2 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      norm_num at h2
      omega
  | inr p =>
    have hs : vSel (vInput h I) = .inr p := by rw [hsel, hp]
    have hWF : (vlBC p).WF := vlBC_wf h I hI p hp
    obtain ⟨hLen1, hLen2, hLam⟩ := vlLen_le c hc h I p hp
    have hsz := ha1 h I hI p hp
    have hsp := (ha0 h I hI p hp).1
    rw [← hX] at hsz hsp
    obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = vLam c h I * X := ⟨_, rfl⟩
    have hΛ1 : 1 ≤ vLam c h I := by omega
    have hLY : vLam c h I ≤ Y := by rw [hY]; nlinarith
    have hXY : X ≤ Y := by rw [hY]; nlinarith
    have hY2 : 2 ≤ Y := le_trans hX2 hXY
    have hYY : Y ≤ Y ^ 2 := by nlinarith
    have hX2Y : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY 2
    have hLY' : vlLen p ≤ Y := by omega
    -- the sizes of the rounds
    have hszL : size (vlLen p) ≤ size p + 1 := by
      have h1 := Nat.lt_size_self p.N
      have h2 : vlLen p < 2 ^ (Nat.size p.N + 1) := by
        rw [pow_succ]
        have h3 : 0 < 2 ^ Nat.size p.N := pow_pos (by norm_num) _
        omega
      have h4 : Nat.size (vlLen p) ≤ Nat.size p.N + 1 := Nat.size_le.mpr h2
      have h5 := VLRuns_sizeN p
      rw [size_nat] at h5 ⊢
      omega
    -- one round: time and space
    have hround : ∀ y : ℕ, ∃ t : ℕ, y < vlLen p → t ≤ (a1 + 2) ^ e0 * Y ^ (3 * e0) ∧
        (vlRound c1 cp x0).Runs (p, y) t (K2 * X ^ (2 * e0))
          (gfCoef vlEv (vlBC p) (p.h' + y)) := by
      intro y
      by_cases hy : y < vlLen p
      · obtain ⟨t, Sz, ht, hSz, hrun⟩ := hE vlEv (vlBC p) hWF (p.h' + y)
        have hyN : p.h' + y ≤ p.N := hLen2 y hy
        have hbase : ptLam c vlEv (vlBC p) (p.h' + y) *
            (size (vlBC p) + (p.h' + y) + 2) ≤ (a1 + 2) * Y ^ 3 := by
          have h1 : ptLam c vlEv (vlBC p) (p.h' + y) ≤ vLam c h I :=
            vlBC_ptLam c h I hI p hp (p.h' + y)
          have h2 : size (vlBC p) + (p.h' + y) + 2 ≤ (a1 + 2) * Y ^ 2 := by
            have e : (a1 + 2) * Y ^ 2 = a1 * Y ^ 2 + 2 * Y ^ 2 := by ring
            have h3 : a1 * X ^ 2 ≤ a1 * Y ^ 2 := Nat.mul_le_mul_left _ hX2Y
            omega
          calc ptLam c vlEv (vlBC p) (p.h' + y) * (size (vlBC p) + (p.h' + y) + 2)
              ≤ vLam c h I * ((a1 + 2) * Y ^ 2) := Nat.mul_le_mul h1 h2
            _ ≤ Y * ((a1 + 2) * Y ^ 2) := Nat.mul_le_mul_right _ hLY
            _ = (a1 + 2) * Y ^ 3 := by ring
        have htime : t ≤ (a1 + 2) ^ e0 * Y ^ (3 * e0) :=
          calc t ≤ _ := ht
            _ ≤ ((a1 + 2) * Y ^ 3) ^ e0 := Nat.pow_le_pow_left hbase e0
            _ = (a1 + 2) ^ e0 * Y ^ (3 * e0) := by rw [mul_pow, ← pow_mul]
        have hpy : size (p.h' + y) ≤ size p := by
          have h5 := Nat.size_le_size hyN
          have h6 := VLRuns_sizeN p
          rw [size_nat] at h6 ⊢
          omega
        have hb : size (vlBC p) + size (p.h' + y) + 1 ≤ (a1 + a0 + 1) * X ^ 2 := by
          have e : (a1 + a0 + 1) * X ^ 2 = a1 * X ^ 2 + a0 * X ^ 2 + X ^ 2 := by ring
          have h1 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ (by omega)
          omega
        have hSzb : Sz ≤ K2 * X ^ (2 * e0) :=
          calc Sz ≤ (size (vlBC p) + size (p.h' + y) + 1) ^ e0 := hSz
            _ ≤ ((a1 + a0 + 1) * X ^ 2) ^ e0 := Nat.pow_le_pow_left hb e0
            _ = K2 * X ^ (2 * e0) := by rw [hK2, mul_pow, ← pow_mul]
        have hrun' := Stepped.Runs.mono
          (Stepped.mapIn_runs (f := fun z : VPrep × ℕ => (vlBC z.1, z.1.h' + z.2))
            (a := (p, y)) hrun) le_rfl hSzb
        exact ⟨t, fun _ => ⟨htime, hrun'⟩⟩
      · exact ⟨0, fun h' => absurd h' hy⟩
    choose tt htt using hround
    have hM : ∀ y < vlLen p, (vlRound c1 cp x0).Runs (p, y) (tt y) (K2 * X ^ (2 * e0))
        ((fun y => gfCoef vlEv (vlBC p) (p.h' + y)) y) := fun y hy => (htt y hy).2
    have hfold := Stepped.foldRange_runs (N := vlLen) (M := vlRound c1 cp x0) (g := vlAcc)
      (c₀ := fun _ => false) (a := p) tt (fun y => gfCoef vlEv (vlBC p) (p.h' + y)) 1
      (K2 * X ^ (2 * e0)) hM (fun k _ => (size_bool _).le)
    have hbr := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : Bool → Bool))
      (M₂ := vlLoopM c1 cp x0) hs hfold
    have hmap := Stepped.mapOut_runs (f := fun b : Bool => [b]) hbr
    have hval : (List.range (vlLen p)).foldl
        (fun c y => vlAcc c y (gfCoef vlEv (vlBC p) (p.h' + y))) false = vAns h I := by
      refine (vlAcc_fold (vlLen p) (fun y => gfCoef vlEv (vlBC p) (p.h' + y))).trans ?_
      refine Bool.eq_iff_iff.mpr ?_
      simp only [decide_eq_true_eq, vAns_eq_true]
      exact vlAns_iff h I hh hI p hp
    have hfinal : (vlM c1 cp x0).Runs (vInput h I)
        (∑ y ∈ Finset.range (vlLen p), (tt y + 1))
        (size p + size (vlLen p) + (1 + K2 * X ^ (2 * e0)) + 1 + 1) [vAns h I] := by
      rw [← hval]
      exact hmap
    refine ⟨∑ y ∈ Finset.range (vlLen p), (tt y + 1),
      size p + size (vlLen p) + (1 + K2 * X ^ (2 * e0)) + 1 + 1, ?_, ?_, hfinal⟩
    · rw [← hY]
      have hterm : ∀ y ∈ Finset.range (vlLen p),
          tt y + 1 ≤ (a1 + 2) ^ e0 * Y ^ (3 * e0) + 1 := fun y hy => by
        have := (htt y (Finset.mem_range.mp hy)).1
        omega
      have hsum := Finset.sum_le_card_nsmul (Finset.range (vlLen p)) (fun y => tt y + 1)
        ((a1 + 2) ^ e0 * Y ^ (3 * e0) + 1) hterm
      rw [Finset.card_range, smul_eq_mul] at hsum
      have hYk : Y ≤ Y ^ (3 * e0 + 1) := by
        calc Y = Y ^ 1 := (pow_one Y).symm
          _ ≤ Y ^ (3 * e0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have e2 : K1 * Y ^ (3 * e0 + 1) = (a1 + 2) ^ e0 * Y ^ (3 * e0 + 1) + Y ^ (3 * e0 + 1) := by
        rw [hK1]; ring
      have e3 : Y * ((a1 + 2) ^ e0 * Y ^ (3 * e0) + 1) =
          (a1 + 2) ^ e0 * Y ^ (3 * e0 + 1) + Y := by ring
      have hA := VLRuns_absorb K1 (3 * e0 + 1) Y hY2
      have hE1 : Y ^ (K1 + (3 * e0 + 1)) ≤ Y ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : vlLen p * ((a1 + 2) ^ e0 * Y ^ (3 * e0) + 1) ≤
          Y * ((a1 + 2) ^ e0 * Y ^ (3 * e0) + 1) := Nat.mul_le_mul_right _ hLY'
      omega
    · rw [← hX] at *
      have hQ : X ^ 2 ≤ X ^ (2 * e0 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hQ2 : X ^ (2 * e0) ≤ X ^ (2 * e0 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hQ1 : 1 ≤ X ^ (2 * e0 + 2) := Nat.one_le_pow _ _ (by omega)
      have hA2 : a0 * X ^ 2 ≤ a0 * X ^ (2 * e0 + 2) := Nat.mul_le_mul_left _ hQ
      have hB2 : K2 * X ^ (2 * e0) ≤ K2 * X ^ (2 * e0 + 2) := Nat.mul_le_mul_left _ hQ2
      have hC : (2 * a0 + K2 + 4) * X ^ (2 * e0 + 2) =
          2 * (a0 * X ^ (2 * e0 + 2)) + K2 * X ^ (2 * e0 + 2) + 4 * X ^ (2 * e0 + 2) := by ring
      have hS : size p + size (vlLen p) + (1 + K2 * X ^ (2 * e0)) + 1 + 1 ≤
          (2 * a0 + K2 + 4) * X ^ (2 * e0 + 2) := by
        omega
      have hA := VLRuns_absorb (2 * a0 + K2 + 4) (2 * e0 + 2) X hX2
      have hE2 : X ^ ((2 * a0 + K2 + 4) + (2 * e0 + 2)) ≤ X ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

end RingCSP.SpaceLogW2
