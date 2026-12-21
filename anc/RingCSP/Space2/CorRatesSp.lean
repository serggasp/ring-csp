module

public import RingCSP.Space2.SchArith
public import RingCSP.Space2.MainToTMSp
public import RingCSP.Main.CorRates

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2

/-- `timeBound` is monotone in the constant `c`. -/
theorem A3_timeBound_mono_c (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    {c c' d : ℕ} (δ : ℝ) (h : c ≤ c') (F : RingCSPSpec.Formula) :
    RingCSPSpec.timeBound Γ δ c d F ≤ RingCSPSpec.timeBound Γ δ c' d F := by
  unfold RingCSPSpec.timeBound
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- `timeBound` is monotone in the degree `d`. -/
theorem A3_timeBound_mono_d (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    {c d d' : ℕ} (δ : ℝ) (h : d ≤ d') (F : RingCSPSpec.Formula) :
    RingCSPSpec.timeBound Γ δ c d F ≤ RingCSPSpec.timeBound Γ δ c d' F := by
  unfold RingCSPSpec.timeBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)

theorem corRatesUniformSpace : CorRatesUniformSpace := by
  intro k hk
  have hk1 : 1 ≤ k := by omega
  obtain ⟨Γ, i1, i2, i3, i4, M, outΓ, C, D, hinj, hM⟩ :=
    mainM_singleTape_space k hk1 (RingCSP.Main.schU k) (RingCSP.Main.schU_unary k)
      (RingCSP.Main.schU_ge k) RingCSPSpec.natWord RingCSP.Front.natWord_polyT
  obtain ⟨d, hd⟩ := RingCSP.Main.uniform_time k hk1 C D
  obtain ⟨c₁, hc₁⟩ := space_uniform k hk1 D
  refine ⟨Γ, i1, i2, i3, i4, M, outΓ, max d D, hinj, fun δ hδ => ?_⟩
  obtain ⟨c, hc⟩ := hd δ hδ
  refine ⟨c + C * c₁, fun F hF => ?_⟩
  refine OutputsWithinTimeSpace.mono (hM F hF) ?_ ?_
  · exact (hc Γ F hF).trans ((A3_timeBound_mono_c Γ δ (Nat.le_add_right c _) F).trans
      (A3_timeBound_mono_d Γ δ (le_max_left d D) F))
  · calc _ ≤ C * (c₁ * inSpace Γ D F) := Nat.mul_le_mul_left _ (hc₁ Γ F)
      _ = (C * c₁) * inSpace Γ D F := by ring
      _ ≤ (c + C * c₁) * inSpace Γ (max d D) F :=
          Nat.mul_le_mul (by omega) (inSpace_mono Γ (le_max_right d D) F)

end RingCSP.Space2
