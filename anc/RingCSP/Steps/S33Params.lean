module

public import RingCSP.Steps.ChkDefsB
public import AppVariablesStatement
import VariableBound.Params.Ineq
import VariableBound.Params.Spec

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps PaddedDescent.F Groundwork

/-- The value found by `find?` on `range N` is the least `j` with `p j`, if some `c < N` has `p c`. -/
private theorem S33_find (p : ℕ → Bool) (N c : ℕ) (hc : c < N) (h : p c = true) :
    p (((List.range N).find? p).getD 0) = true ∧
      ∀ j < ((List.range N).find? p).getD 0, p j = false := by
  classical
  have hex : ∃ j, p j = true := ⟨c, h⟩
  have hk : (List.range N).find? p = some (Nat.find hex) := by
    rw [List.find?_range_eq_some]
    refine ⟨Nat.find_spec hex, List.mem_range.2 ((Nat.find_min' hex h).trans_lt hc), ?_⟩
    intro j hj
    have := Nat.find_min hex hj
    simpa using this
  rw [hk, Option.getD_some]
  refine ⟨Nat.find_spec hex, fun j hj => ?_⟩
  have := Nat.find_min hex hj
  simpa using this

private theorem S33_isRb (β : ℕ) : AppVariables.IsRb β (rbF β) := by
  have hR := VariableBound.Spec.isRb_rbD β
  have hlt : VariableBound.rbD β < 3 * β + 4 := by
    unfold VariableBound.rbD
    have := List.length_filter_le (fun j => decide (¬ 3 ^ j * 2 ^ β < 4 ^ j)) (List.range (3 * β + 2))
    rw [List.length_range] at this
    omega
  obtain ⟨h1, h2⟩ := S33_find (fun r => decide (3 ^ r * 2 ^ β < 4 ^ r)) (3 * β + 4) _ hlt
    (by simpa using hR.1)
  unfold rbF
  refine ⟨by simpa using h1, fun j hj => ?_⟩
  have := h2 j hj
  simpa using this

private theorem S33_isTb (m nb rb : ℕ) (hnb : 2 ≤ nb) : AppVariables.IsTb m nb rb (tbF m nb rb) := by
  have hP : (m : ℚ) * (1 + AppVariables.pp nb) ^ rb ≤ 2 ^ (m + rb) := by
    have hp0 : 0 ≤ AppVariables.pp nb := by unfold AppVariables.pp; positivity
    have hp1 : AppVariables.pp nb ≤ 1 := by
      unfold AppVariables.pp
      have : (2 : ℚ) ≤ nb := by exact_mod_cast hnb
      rw [div_le_one (by positivity)]
      linarith
    have hm : (m : ℚ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hq : (1 + AppVariables.pp nb) ^ rb ≤ (2 : ℚ) ^ rb := pow_le_pow_left₀ (by linarith) (by linarith) rb
    rw [pow_add]
    exact mul_le_mul hm hq (by positivity) (by positivity)
  obtain ⟨h1, h2⟩ := S33_find (fun c => decide ((m : ℚ) * (1 + AppVariables.pp nb) ^ rb ≤ 2 ^ c))
    (m + rb + 2) (m + rb) (by omega) (by simpa using hP)
  unfold tbF
  refine ⟨by simpa using h1, fun j hj => ?_⟩
  have := h2 j hj
  simpa using this

private theorem S33_card (n : ℕ) (F : FmlS) (hF : FmlOK n F) : (fmlSet n F).card = F.length := by
  unfold fmlSet
  rw [List.toFinset_card_of_nodup hF.1, List.length_map]

private theorem S33_m_le (n k Δ : ℕ) (Φ : Finset (Clause n)) (hk : ∀ E ∈ Φ, ClauseOK k E)
    (hΔ : ∀ v : Fin n, (Φ.filter fun E => v ∈ cvars E).card ≤ Δ) : Φ.card ≤ Δ * n := by
  classical
  have hsub : Φ ⊆ (Finset.univ : Finset (Fin n)).biUnion fun v => Φ.filter fun E => v ∈ cvars E := by
    intro E hE
    obtain ⟨l, hl⟩ := (hk E hE).1
    rw [Finset.mem_biUnion]
    refine ⟨l.1, Finset.mem_univ _, Finset.mem_filter.2 ⟨hE, ?_⟩⟩
    unfold cvars
    exact Finset.mem_image_of_mem _ hl
  calc Φ.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ v : Fin n, (Φ.filter fun E => v ∈ cvars E).card := Finset.card_biUnion_le
    _ ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ => hΔ v
    _ = Δ * n := by simp [mul_comm]

private theorem S33_isNb (n Δ nb : ℕ) (hΔ : 2 ≤ Δ) (he : ∃ e : ℕ, nb = 2 ^ e)
    (h1 : (n : ℝ) / (2 * Real.logb 2 (2 * Δ)) < nb) (h2 : (nb : ℝ) ≤ n / Real.logb 2 (2 * Δ)) :
    AppVariables.IsNb n Δ nb := by
  have hL := VariableBound.Ineq.two_le_lg hΔ
  have hL' : 2 ≤ Real.logb 2 (2 * Δ) := hL
  have h0 : (0 : ℝ) < 2 * Δ := by
    have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hpow : ∀ a : ℕ, ((2 : ℝ) * Δ) ^ a = (2 : ℝ) ^ (Real.logb 2 (2 * Δ) * a) := by
    intro a
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h0, Real.rpow_natCast]
  have h2n : ∀ a : ℕ, (2 : ℝ) ^ (a : ℝ) = (2 : ℝ) ^ a := fun a => Real.rpow_natCast 2 a
  refine ⟨he, ?_, ?_⟩
  · have hle : Real.logb 2 (2 * Δ) * nb ≤ n := by
      rw [le_div_iff₀ (by linarith)] at h2; linarith
    have : ((2 : ℝ) * Δ) ^ nb ≤ (2 : ℝ) ^ n := by
      rw [hpow, ← h2n]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    exact_mod_cast this
  · have hlt : (n : ℝ) < Real.logb 2 (2 * Δ) * ((2 * nb : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by linarith)] at h1; push_cast; linarith
    have : (2 : ℝ) ^ n < ((2 : ℝ) * Δ) ^ (2 * nb) := by
      rw [hpow, ← h2n]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
    exact_mod_cast this

theorem parA_spec (n k Δ nb : ℕ) (F : FmlS) (hF : FmlOK n F) (hS : SettingP n k Δ nb (fmlSet n F))
    (hm : nb < (fmlSet n F).card) :
    AppVariables.IsRb (AppVariables.beta n F.length nb) (parA n nb F).2.2.1 ∧
      AppVariables.IsTb F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 ∧
      (parA n nb F).2.2.1 ≤ 10 * n ∧
      ((parA n nb F).2.2.2 : ℝ) ≤ Real.logb 2 F.length + 33 * Real.logb 2 (2 * Δ) + 1 := by
  obtain ⟨_, hk, hΔ, hn40, hdeg, he, h1, h2⟩ := hS
  have hcard := S33_card n F hF
  set m := F.length with hmdef
  have hL := VariableBound.Ineq.two_le_lg hΔ
  have hL' : 2 ≤ Real.logb 2 (2 * Δ) := hL
  have hNb := S33_isNb n Δ nb hΔ he h1 h2
  have hmΔ : m ≤ Δ * n := hcard ▸ S33_m_le n k Δ _ hk hdeg
  have hnm : nb < m := hcard ▸ hm
  have hnb2 : 2 ≤ nb := by
    have : (1 : ℝ) ≤ n / (2 * Real.logb 2 (2 * Δ)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have : (1 : ℝ) < nb := by linarith
    exact_mod_cast this
  have hR := S33_isRb (AppVariables.beta n m nb)
  have hT := S33_isTb m nb (rbF (AppVariables.beta n m nb)) hnb2
  have hn29 : 29 * VariableBound.lg (2 * Δ) + 19 ≤ n := by
    show 29 * Real.logb 2 (2 * Δ) + 19 ≤ (n : ℝ); linarith
  have h10 := (VariableBound.Ineq.large hΔ hnm hmΔ hNb hR hn29).1
  have htb := VariableBound.Ineq.tb_le hΔ (by omega) hNb h10 hT
  exact ⟨hR, hT, h10, htb⟩

end RingCSP.Steps
