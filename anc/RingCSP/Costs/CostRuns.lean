module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.PreEq
public import RingCSP.Costs.KronWF
public import RingCSP.Costs.KronSem
public import RingCSP.Costs.PostEq
public import RingCSP.Costs.Sizes
public import RingCSP.Costs.NatsLen
public import RingCSP.Group3W.WideRuns

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private lemma CostRuns_size_bools (l : List Bool) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [size_list] at ih ⊢
    simp only [List.map_cons, List.sum_cons, size_bool, List.length_cons] at ih ⊢
    omega

theorem costM_runs (k : ℕ) (hk : 1 ≤ k) (c₀ s : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k' s₀ c e : ℕ) (K : ℝ), ∀ I : PInst, I.WellFormed s →
      (∀ cc ∈ I.C, cc.scope.length ≤ k) →
      (I.F.filter fun cl => k < cl.length).length ≤ c₀ * (I.n + I.totalWidth) →
      ∃ T : ℕ, (costM s k' s₀).Runs (encNats I.nats) T (c * ((encNats I.nats).length + 1) ^ e)
          (encNats (I.outNats s)) ∧
        (T : ℝ) + 1 ≤ 2 ^ (δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) + K) := by
  obtain ⟨k', s₀, c₁, e₁, K, hW⟩ := RingCSP.Group3W.wdM_runs k hk c₀ δ hδ
  obtain ⟨a₁, b₁, hpre⟩ := preC_size s
  obtain ⟨a₂, b₂, hout⟩ := outC_size s
  refine ⟨k', s₀, 20 + c₁ * (a₁ + 1) ^ e₁ + 4 * a₂, b₁ * e₁ + b₂ + 1, K + 2, ?_⟩
  intro I hI hCk hlong
  set w := encNats I.nats with hw
  set ℓ := w.length with hℓ
  set I' := kronI s (kβ s w) I with hI'
  have hlong' : (I'.F.filter fun cl => k < cl.length).length ≤ c₀ * (I'.n + I'.totalWidth) := by
    rw [hI', kronI_totalWidth]; exact hlong
  obtain ⟨T, hrun, htime⟩ := hW I' (kronI_wellFormed s _ I hI) (kronI_width s _ k I hCk) hlong'
  rw [hI', kronI_Z s _ I hI] at hrun
  rw [← preC_eq s I hI] at hrun
  set out := intWord (MvPolynomial.eval (kpt s (kβ s w) I.deg) (I.Z s)) with hout'
  have hpost : postC s (w, out) = encNats (I.outNats s) := postC_eq s I hI
  obtain ⟨ho1, ho2⟩ := hout I hI
  have hp1 := hpre I hI
  refine ⟨T + 1 + 1, ?_, ?_⟩
  · unfold costM
    have h := Stepped.bind_runs (Stepped.mapIn_runs (f := preC s) hrun)
      (Stepped.ofFun_runs (postC s) (w, out))
    rw [hpost] at h
    refine h.mono le_rfl ?_
    rw [preC_eq s I hI] at *
    set w' := encNats I'.nats with hw'
    rw [size_prod, CostRuns_size_bools, CostRuns_size_bools, CostRuns_size_bools]
    set P := (ℓ + 1) ^ (b₁ * e₁ + b₂ + 1) with hP
    have hX1 : (w'.length + 1) ^ e₁ ≤ (a₁ + 1) ^ e₁ * P := by
      calc (w'.length + 1) ^ e₁ ≤ ((a₁ + 1) * (ℓ + 1) ^ b₁) ^ e₁ := by
            refine Nat.pow_le_pow_left ?_ _
            have : 1 ≤ (ℓ + 1) ^ b₁ := Nat.one_le_pow _ _ (by omega)
            nlinarith
        _ = (a₁ + 1) ^ e₁ * (ℓ + 1) ^ (b₁ * e₁) := by rw [mul_pow, ← pow_mul]
        _ ≤ (a₁ + 1) ^ e₁ * P := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hX2 : (ℓ + 1) ^ b₂ ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    have hX3 : ℓ + 1 ≤ P := by
      calc ℓ + 1 = (ℓ + 1) ^ 1 := (pow_one _).symm
        _ ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    have hc1 : c₁ * (w'.length + 1) ^ e₁ ≤ c₁ * (a₁ + 1) ^ e₁ * P := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hX1
    have ho1' : out.length ≤ a₂ * P := ho1.trans (Nat.mul_le_mul_left _ hX2)
    have ho2' : (encNats (I.outNats s)).length ≤ a₂ * P := ho2.trans (Nat.mul_le_mul_left _ hX2)
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have : (20 + c₁ * (a₁ + 1) ^ e₁ + 4 * a₂) * P =
        20 * P + c₁ * (a₁ + 1) ^ e₁ * P + 4 * (a₂ * P) := by ring
    rw [this]
    have hℓ' : (encNats I.nats).length = ℓ := rfl
    dsimp only
    rw [hℓ']
    omega
  · have hn : I'.n + I'.totalWidth = I.n + I.totalWidth := by
      rw [hI', kronI_totalWidth]; rfl
    rw [hn] at htime
    set x := δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) + K
    have h2 : (2 : ℝ) ^ (x + 2) = 2 ^ x * 4 := by
      rw [Real.rpow_add (by norm_num)]; norm_num
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have : x + 2 = δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) + (K + 2) := by ring
    rw [← this, h2]
    push_cast
    nlinarith

end RingCSP.Costs
