module

public import RingCSP.Value.Parse
public import RingCSP.Value.CoreRuns
public import RingCSP.Value.SelValue

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- **V16b.** -/
theorem vM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ, ∀ (h : ℕ) (I : VInst), 1 ≤ h → I.WellFormed →
      ∃ t Sz : ℕ, t ≤ (vLam c h I * ((vInput h I).length + 1)) ^ e' ∧
        Sz ≤ (vLam c h I * ((vInput h I).length + 1)) ^ e' ∧
        (vM c1 cp x0).Runs (vInput h I) t Sz [vAns h I] := by
  obtain ⟨x0, c, hc, e', hcore⟩ := vCore_runs c1 hc1 cp
  refine ⟨x0, c, hc, e' + 2, ?_⟩
  intro h I hh hI
  have hL : 2 ≤ (vInput h I).length + 1 := by
    simp only [vInput, encNats, encNat, List.flatMap_cons, List.length_append,
      List.length_singleton]
    omega
  have hsel : vSel (vInput h I) = vPrepT (h, toVT I) := vSel_vInput h I hI
  unfold vM
  cases hp : vPrepT (h, toVT I) with
  | inl b =>
    have hb : b = vAns h I := vPrepT_inl h I hh hI b hp
    have hlam : vLam c h I = 1 := vLam_inl (c := c) hp
    have hs : vSel (vInput h I) = .inl b := by rw [hsel, hp]
    have hX : vLam c h I * ((vInput h I).length + 1) = (vInput h I).length + 1 := by
      rw [hlam, one_mul]
    rw [hX]
    have h2 : 2 ^ (e' + 2) ≤ ((vInput h I).length + 1) ^ (e' + 2) :=
      Nat.pow_le_pow_left hL _
    have h3 : 2 ^ 2 ≤ 2 ^ (e' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 1 ≤ ((vInput h I).length + 1) ^ (e' + 2) := Nat.one_le_pow _ _ (by omega)
    norm_num at h3
    have hrun : (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vCore c1 cp x0)).Runs
        (vInput h I) 1 3 b := by
      have := Stepped.branch_runs_inl (M₂ := vCore c1 cp x0) hs
        (Stepped.ofFun_runs (id : Bool → Bool) b)
      exact Stepped.Runs.mono this le_rfl (by simp)
    have hfin := Stepped.mapOut_runs (f := fun b : Bool => [b]) hrun
    subst hb
    exact ⟨1, 3, h1, by omega, hfin⟩
  | inr p =>
    obtain ⟨t, Sz, ht, hSz, hrun⟩ := hcore h I hh hI p hp
    have hlam : vLam c h I = ⌈TsqU c (shapeOfSD p.sd)⌉₊ * (p.N + 1) :=
      vLam_inr (c := c) hp
    have hTpos : 0 < TsqU c (shapeOfSD p.sd) := by
      unfold TsqU
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hceil : 0 < ⌈TsqU c (shapeOfSD p.sd)⌉₊ := Nat.ceil_pos.mpr hTpos
    have hV : 1 ≤ vLam c h I := by
      rw [hlam]
      exact Nat.mul_pos hceil (Nat.succ_pos _)
    have hX2 : 2 ≤ vLam c h I * ((vInput h I).length + 1) := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ vLam c h I * ((vInput h I).length + 1) := Nat.mul_le_mul hV hL
    generalize hXd : vLam c h I * ((vInput h I).length + 1) = X at ht hSz hX2 ⊢
    have hone : 1 ≤ X ^ e' := Nat.one_le_pow _ _ (by omega)
    have hpow : X ^ (e' + 2) = X * (X * X ^ e') := by ring
    have hXY : X ^ e' ≤ X * X ^ e' := Nat.le_mul_of_pos_left _ (by omega)
    have hXY2 : X * X ^ e' ≤ X * (X * X ^ e') := Nat.le_mul_of_pos_left _ (by omega)
    have hkey1 : t ≤ X ^ (e' + 2) := by rw [hpow]; omega
    have hkey2 : Sz + 1 ≤ X ^ (e' + 2) := by
      rw [hpow]
      nlinarith
    have hs : vSel (vInput h I) = .inr p := by rw [hsel, hp]
    have hb := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : Bool → Bool)) hs hrun
    exact ⟨t, Sz + 1, hkey1, hkey2, Stepped.mapOut_runs hb⟩

end RingCSP.Value
