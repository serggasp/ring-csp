module

public import RingCSP.Space2.RSparse
public import RingCSP.Space2.RBrute
public import RingCSP.WR.CoreProg

@[expose] public section

namespace RingCSP.Space2

section

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space Finset
open RingCSP.WR Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q : Type}

private theorem W4_sum_len {ι : Type} (P : ι → RP Q) (l : List ι) (b : ℝ)
    (hb : ∀ i ∈ l, ∀ r, ((P i r).length : ℝ) ≤ b) (r : ℕ) :
    ((rsumL P l r).length : ℝ) ≤ l.length * (b + 1) + 1 := by
  have hle : (l.map fun i => ((P i (r + 1)).length : ℝ)).sum ≤ l.length • b := by
    refine (List.sum_le_length_nsmul _ b fun x hx => ?_).trans (by simp)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hb i hi _
  rw [length_rsumL]
  push_cast
  rw [nsmul_eq_mul] at hle
  simp only [List.map_map, Function.comp_def, Nat.cast_add, Nat.cast_one, List.sum_map_add,
    List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
  linarith

private theorem W4_zero_correct (C : (R : Type) → [CommRing R] → Prop) (v : OVal Q)
    (hv : ∀ (R : Type) [CommRing R], C R → ∀ h : Q → R, v R h = 0) :
    RCorrectAt (fun r => [RInstr.zero (Q := Q) r]) C v := by
  intro r R _ hC h regs
  simp [rrunFrom, rstep, hv R hC h]

private theorem W4_zero_regs : RRegsIn (fun r => [RInstr.zero (Q := Q) r]) 1 := by
  intro r ins hins i hi
  simp only [List.mem_singleton] at hins
  subst hins
  simp [RInstr.regs] at hi
  omega

theorem rcoreProg_ok (A₀ : RAlg) (c₀ : ℝ) (hc₀ : 0 < c₀) (a d : ℕ)
    (hA : ∀ S : Shape, S.Reduced → RComputesWithin A₀ S
      ((2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))))
      ((a : ℝ) * (S.totalWidth + 1) ^ d))
    {k n ν : ℕ} (hk : 2 ≤ k) (hn : 29 * LD (ΔW k n) + 19 ≤ n) (hν : 1 ≤ ν) (ψ : Fml)
    (hψ : WfL k n [ψ]) (w : Wts Q n) :
    RCorrectAt (rcoreProg A₀ k n ν ψ w) (fun R _ => (2 : R) ^ ν = 0)
        (fun R _ h => ZW R h n ψ w) ∧
      RRegsIn (rcoreProg A₀ k n ν ψ w) (a * (UW k n (ΔW k n) ν + gW n ^ 2 + 1) ^ d + 9) ∧
      ∀ r, ((rcoreProg A₀ k n ν ψ w r).length : ℝ) ≤ rcoreCost c₀ a d k n ν := by
  classical
  have hs : UniformInK.s0U k ≤ sW k n := le_max_left _ _
  obtain ⟨hleaves, hleaf⟩ := spars_facts k (sW k n) n (by omega) hs ψ hψ
  have hβ : 2 ≤ 2 ^ UniformInK.betaU k (sW k n) := by
    have : 1 ≤ UniformInK.betaU k (sW k n) := by unfold UniformInK.betaU; nlinarith
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this
  have hΔβ : 2 ^ UniformInK.betaU k (sW k n) ≤ ΔW k n := by
    unfold ΔW; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hΔ2 : 2 ≤ ΔW k n := hβ.trans hΔβ
  have hsc2 : 2 ≤ rsparseCost c₀ a d k n (ΔW k n) ν := by
    have hpc : 0 ≤ rprofCost c₀ a d k n (ΔW k n) ν := by unfold rprofCost; positivity
    have hnP : (1 : ℝ) ≤ nPrW n (ΔW k n) := by
      have : 1 ≤ nPrW n (ΔW k n) := by unfold nPrW; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
      exact_mod_cast this
    unfold rsparseCost
    nlinarith
  set C : (R : Type) → [CommRing R] → Prop := fun R _ => (2 : R) ^ ν = 0 with hC
  set K := a * (UW k n (ΔW k n) ν + gW n ^ 2 + 1) ^ d + 7 with hK
  -- one restricted formula
  have hα : ∀ y ∈ RingCSP.Main.spLeaves k (sW k n) n ψ, ∀ α : Fin n → Bool,
      RCorrectAt (if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y)
          then fun r => [.zero r]
          else rsparseProg A₀ k n (ΔW k n) ν
            (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
            (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α)) C
        (fun R _ h => ZW R h n
          (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
          (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α)) ∧
      RRegsIn (if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y)
          then fun r => [.zero r]
          else rsparseProg A₀ k n (ΔW k n) ν
            (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
            (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α)) K ∧
      ∀ r, (((if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y)
          then fun r => [.zero r]
          else rsparseProg A₀ k n (ΔW k n) ν
            (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
            (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α) : RP Q) r).length : ℝ) + 1 ≤
        rsparseCost c₀ a d k n (ΔW k n) ν := by
    intro y hy α
    obtain ⟨hwf, hlen⟩ := hleaf y hy
    split_ifs with hnil
    · refine ⟨W4_zero_correct _ _ fun R _ _ h => zw_eq_zero_of_nil h _ _ hnil,
        W4_zero_regs.mono (by omega), fun r => ?_⟩
      simp; linarith
    · have hm : (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y)).length ≤
          ΔW k n * n :=
        (length_restr_le _ _ _).trans (hlen.trans (Nat.mul_le_mul_right _ hΔβ))
      have hwf' := wfL_restr _ α _ hwf hnil
      have hocc' := occ_restr_le (ΔW k n) _ hwf α
      have hok := rsparseProg_ok A₀ c₀ hc₀ a d hA _
        (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α) hk hwf' hocc' hm hΔ2 hn hν
      exact ⟨hok.1, hok.2.1, rsparseProg_len_succ A₀ c₀ hc₀ a d hA _
        (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α) hk hwf' hocc' hm hΔ2 hn hν⟩
  have hinR : ∀ y ∈ RingCSP.Main.spLeaves k (sW k n) n ψ,
      RRegsIn (rsumL (fun α =>
          if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y) then
            fun r => [.zero r]
          else rsparseProg A₀ k n (ΔW k n) ν
            (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
            (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α))
          (hAsg (heavy n (ΔW k n) (RingCSP.Main.leafG y))).toList) (K + 1) := fun y hy =>
    rsumL_regs _ _ _ (fun α _ => (hα y hy α).2.1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hcorr := rsumL_correct _ _ C _ (K + 1) (fun y hy => rsumL_correct _ _ C _ K
      (fun α _ => (hα y hy α).1) (fun α _ => (hα y hy α).2.1)) hinR
    intro r R _ h2 h regs
    unfold rcoreProg
    rw [hcorr r R h2 h regs]
    dsimp only
    rw [zw_spars h k (sW k n) n (by omega) hs ψ hψ w]
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    rw [zw_heavy h (heavy n (ΔW k n) (RingCSP.Main.leafG y)) (RingCSP.Main.leafG y) w,
      ← Finset.sum_map_toList]
  · have := rsumL_regs _ _ _ hinR (by omega)
    unfold rcoreProg
    convert this using 1
  · intro r
    have hC1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) := one_le_pow₀ (by norm_num)
    have hinner : ∀ y ∈ RingCSP.Main.spLeaves k (sW k n) n ψ, ∀ r,
        ((rsumL (fun α =>
          if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y) then
            fun r => [.zero r]
          else rsparseProg A₀ k n (ΔW k n) ν
            (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
            (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α))
          (hAsg (heavy n (ΔW k n) (RingCSP.Main.leafG y))).toList r).length : ℝ) ≤
        (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * rsparseCost c₀ a d k n (ΔW k n) ν + 1 := by
      intro y hy r
      refine (W4_sum_len _ _ (rsparseCost c₀ a d k n (ΔW k n) ν - 1)
        (fun α _ r => by linarith [(hα y hy α).2.2 r]) r).trans ?_
      rw [Finset.length_toList, card_hAsg]
      have hH : (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card ≤ k * n / (Nat.log 2 n + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
        have h1 := card_heavy_mul_le (ΔW k n) _ (hleaf y hy).1
        have h2 := (hleaf y hy).2
        refine Nat.le_of_mul_le_mul_right (c := 2 ^ UniformInK.betaU k (sW k n)) ?_
          (by positivity)
        calc (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card * (Nat.log 2 n + 1) *
              2 ^ UniformInK.betaU k (sW k n)
            = (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card * ΔW k n := by unfold ΔW; ring
          _ ≤ (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card * (ΔW k n + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ ≤ k * (RingCSP.Main.leafG y).length := h1
          _ ≤ k * (2 ^ UniformInK.betaU k (sW k n) * n) := Nat.mul_le_mul_left _ h2
          _ = k * n * 2 ^ UniformInK.betaU k (sW k n) := by ring
      have hp : ((2 ^ (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) := by
        push_cast; exact pow_le_pow_right₀ (by norm_num) hH
      have := mul_le_mul_of_nonneg_right hp
        (by linarith : (0 : ℝ) ≤ rsparseCost c₀ a d k n (ΔW k n) ν)
      linarith
    unfold rcoreProg
    refine (W4_sum_len _ _ _ hinner r).trans ?_
    unfold rcoreCost
    have hL : ((RingCSP.Main.spLeaves k (sW k n) n ψ).length : ℝ) ≤
        (2 : ℝ) ^ (n / 2 ^ sW k n + 1) := by exact_mod_cast hleaves
    have hX : (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * rsparseCost c₀ a d k n (ΔW k n) ν + 1 + 1 ≤
        (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * (rsparseCost c₀ a d k n (ΔW k n) ν + 1) + 1 := by
      nlinarith
    have := mul_le_mul hL hX (by positivity) (by positivity)
    linarith

end

end RingCSP.Space2
