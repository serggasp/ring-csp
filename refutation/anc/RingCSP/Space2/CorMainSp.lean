module

public import RingCSP.Space2.SchArith
public import RingCSP.Space2.MainToTMSp
public import RingCSP.Main.CorMain
public import RingCSP.Main.Eth

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 UniformInK RingCSP.Main

theorem corMainCountSpace : CorMainCountSpace := by
  intro k hk δ hδ
  have hk1 : 1 ≤ k := by omega
  obtain ⟨s₀, hs₀, hT⟩ := RingCSP.Main.const_time k hk1 δ hδ
  obtain ⟨Γ, i1, i2, i3, i4, M, outΓ, C, D, hinj, hM⟩ :=
    mainM_singleTape_space k hk1 (fun _ => s₀) (Groundwork.Unary.const s₀) (fun _ => hs₀)
      RingCSPSpec.natWord RingCSP.Front.natWord_polyT
  obtain ⟨c₁, hc₁⟩ := space_const k s₀ D
  obtain ⟨c, d, hcd⟩ := hT C D
  refine ⟨Γ, i1, i2, i3, i4, M, outΓ, max c (C * c₁), max d D, hinj, fun F hF => ?_⟩
  have htime : RingCSPSpec.timeBound Γ δ c d F ≤
      RingCSPSpec.timeBound Γ δ (max c (C * c₁)) (max d D) F := by
    unfold RingCSPSpec.timeBound
    exact bound_mono _ _ (le_max_left _ _) (le_max_left _ _)
  have hspace : C * (RingCSP.Main.encLen F + 2 ^ betaU k s₀ + s₀ + 2) ^ D ≤
      max c (C * c₁) * inSpace Γ (max d D) F := by
    have h1 := hc₁ Γ F
    calc C * (RingCSP.Main.encLen F + 2 ^ betaU k s₀ + s₀ + 2) ^ D
        ≤ C * (c₁ * inSpace Γ D F) := Nat.mul_le_mul_left C h1
      _ = (C * c₁) * inSpace Γ D F := by ring
      _ ≤ (C * c₁) * inSpace Γ (max d D) F :=
          Nat.mul_le_mul_left _ (inSpace_mono Γ (le_max_right d D) F)
      _ ≤ max c (C * c₁) * inSpace Γ (max d D) F :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
  exact OutputsWithinTimeSpace.mono (hM F hF) ((hcd Γ F hF).trans htime) hspace

theorem ethFalseSpace : EthFalseSpace := by
  intro δ hδ
  obtain ⟨s₀, hs₀, hT⟩ := RingCSP.Main.const_time 3 (by norm_num) δ hδ
  obtain ⟨Γ, i1, i2, i3, i4, M, outΓ, C, D, -, hM⟩ :=
    mainM_singleTape_space 3 (by norm_num) (fun _ => s₀) (Groundwork.Unary.const s₀)
      (fun _ => hs₀) RingCSP.Front.ethOut RingCSP.Front.ethOut_polyT
  obtain ⟨c₁, hc₁⟩ := space_const 3 s₀ D
  obtain ⟨c, d, hcd⟩ := hT C D
  refine ⟨Γ, i1, i2, i3, i4, M, [], max c (C * c₁), max d D, fun F hF => ?_⟩
  have htime : RingCSPSpec.timeBound Γ δ c d F ≤
      RingCSPSpec.timeBound Γ δ (max c (C * c₁)) (max d D) F := by
    unfold RingCSPSpec.timeBound
    exact bound_mono _ _ (le_max_left _ _) (le_max_left _ _)
  have hspace : C * (RingCSP.Main.encLen F + 2 ^ betaU 3 s₀ + s₀ + 2) ^ D ≤
      max c (C * c₁) * inSpace Γ (max d D) F := by
    have h1 := hc₁ Γ F
    calc C * (RingCSP.Main.encLen F + 2 ^ betaU 3 s₀ + s₀ + 2) ^ D
        ≤ C * (c₁ * inSpace Γ D F) := Nat.mul_le_mul_left C h1
      _ = (C * c₁) * inSpace Γ D F := by ring
      _ ≤ (C * c₁) * inSpace Γ (max d D) F :=
          Nat.mul_le_mul_left _ (inSpace_mono Γ (le_max_right d D) F)
      _ ≤ max c (C * c₁) * inSpace Γ (max d D) F :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
  refine ⟨(RingCSP.Front.ethOut (RingCSPSpec.countSat F)).map outΓ,
    OutputsWithinTimeSpace.mono (hM F hF) ((hcd Γ F hF).trans htime) hspace, ?_⟩
  rw [List.map_eq_nil_iff, RingCSP.Front.ethOut_eq_nil_iff, RingCSP.Main.countSat_ne_zero_iff]

end RingCSP.Space2
