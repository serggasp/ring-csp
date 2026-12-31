module

public import RingCSP.Unif.UZAmpWidth
public import RingCSP.Unif.UZComb

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable (c1 : ℕ) (fr : UFrame) (g K' : ℕ) (ks : List (ℕ × ℕ)) (tab : PTab) (s : ℕ) {c₀ DP : ℕ}
  (hg : 2 ≤ g) (hK : fr.K = g * g) (hlam : 1 ≤ tab.lam)
  (hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b)
  (hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ tab.lam)
  (hp : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf tab.hcf)

private theorem UZAmpLine_iota_lt (tab : PTab) (hN : 1 ≤ tab.N) (g s q : ℕ) : iotaU tab g s q < tab.N := by
  unfold iotaU groupMap
  by_cases hq : q < nRect g
  · have hd : (List.replicate (nRect g) tab.N).getD q 1 = tab.N := by
      simp [List.getD_eq_getElem?_getD, hq]
    have := mrDigit_lt (List.replicate (nRect g) tab.N) s q (by omega)
    rwa [hd] at this
  · rw [mrDigit_of_le _ _ _ (by simp; omega)]
    omega

include hg hK hlam hpos hle hp

theorem ampU_lineSum_le (k : ℕ) (ctx : UCtx) (t : ℕ)
    (ht : ∀ A z, A < g * g → uwz c1 (UNode.oracleNode (fr :: ctx) A z) ≤ t)
    (a : ℕ) (ha : a < g) (w : List ℕ) :
    uwz c1 (.lineSum (ampFrame ((K', g) :: ks) tab s fr k) (fr :: ctx) a w) ≤
      (t + 2) * lineT g tab.lam c₀ := by
  set F := ampFrame ((K', g) :: ks) tab s fr k with hF
  set B₀ := 2 ^ (c₀ * tab.lam)
  have hN := hp.one_le_n
  have hio := UZAmpLine_iota_lt tab hN
  have hB1 : (1 : ℤ) ≤ 2 ^ B₀ := one_le_pow₀ (by norm_num)
  have hlen : ∀ π : List ℕ, F = .amp (tableOf fr.K fr.d) s tab K' π → π.length = g := by
    intro π h
    simp only [hF, ampFrame, List.headD_cons, UFrame.amp.injEq] at h
    rw [← h.2.2.2.2]
    simp [listOf]
  have hv : ∀ v w', v ∈ members F.bN F.mu a →
      uwz c1 (UNode.vertexNode F (fr :: ctx) v w') ≤ max t (2 * B₀ + 3) := by
    intro v w' _
    have hF' : F = .amp (tableOf fr.K fr.d) s tab K'
        (listOf g (groupMap g K' k)) := by simp [hF, ampFrame]
    have hl := hlen _ hF'
    rw [hF']
    apply uwz_vertexNode_amp
    · intro A z hA
      rw [hl] at hA
      exact ht A z hA
    · intro q a b ℓ
      simp only [LfU]
      split_ifs
      · exact hp.fr_bd _ (hio _ _ _) _ _ _
      · exact hp.fc_bd _ (hio _ _ _) _ _ _
      · simpa using hB1
      · simp
    · intro q a b ℓ
      simp only [RfU]
      split_ifs
      · exact hp.hr_bd _ (hio _ _ _) _ _ _
      · exact hp.hc_bd _ (hio _ _ _) _ _ _
      · exact hp.A_bd _ (hio _ _ _) _ _ _ _
      · exact hp.A_bd _ (hio _ _ _) _ _ _ _
      · simp
  have h1 := uwz_lineSum_le c1 F (fr :: ctx) a w _ hv
  have hX := ampU_lineD_diag_le fr g K' ks tab s hg hK hlam hpos hle hp k a ha
  have hm := ampU_members_le fr g K' ks tab s hg hK hlam hpos hle hp k a ha
  refine h1.trans ?_
  unfold lineT
  set X := F.lineD a a
  set m := (members F.bN F.mu a).length
  set P := 2 ^ (g ^ 3 * tab.lam)
  set m' := g + g ^ 3
  have hM : max t (2 * B₀ + 3) ≤ t + (2 * B₀ + 3) := max_le (by omega) (by omega)
  have h2 : X * (1 + m * max t (2 * B₀ + 3)) ≤ P * (1 + m' * (t + (2 * B₀ + 3))) :=
    Nat.mul_le_mul hX (Nat.add_le_add_left (Nat.mul_le_mul hm hM) 1)
  have h3 : m' * (t + (2 * B₀ + 3)) ≤ (t + 2) * (m' * (3 * B₀ + 8)) := by
    have : t + (2 * B₀ + 3) ≤ (t + 2) * (3 * B₀ + 8) := by nlinarith
    calc m' * (t + (2 * B₀ + 3)) ≤ m' * ((t + 2) * (3 * B₀ + 8)) := Nat.mul_le_mul_left _ this
      _ = (t + 2) * (m' * (3 * B₀ + 8)) := by ring
  have h4 : P * (1 + m' * (t + (2 * B₀ + 3))) ≤ (t + 2) * (P * (m' * (3 * B₀ + 8) + 2)) := by
    calc P * (1 + m' * (t + (2 * B₀ + 3))) ≤ P * (1 + (t + 2) * (m' * (3 * B₀ + 8))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left h3 1)
      _ ≤ P * ((t + 2) * (m' * (3 * B₀ + 8) + 2)) := by
          apply Nat.mul_le_mul_left
          nlinarith
      _ = (t + 2) * (P * (m' * (3 * B₀ + 8) + 2)) := by ring
  show 1 + X * (1 + m * max t (2 * B₀ + 3)) ≤ (t + 2) * (P * (m' * (3 * B₀ + 8) + 2) + 1)
  have h5 : (t + 2) * (P * (m' * (3 * B₀ + 8) + 2) + 1) =
      (t + 2) * (P * (m' * (3 * B₀ + 8) + 2)) + (t + 2) := by ring
  rw [h5]
  have := h2.trans h4
  omega

end RingCSP.Unif
