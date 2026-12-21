module

public import RingCSP.Sparse3.HDefs
public import RingCSP.Sparse.HGCount

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The first stage with the rational parameter `p` (copy of `HGCount_shape`). -/
theorem HGCntG_shape (k : ℕ) (p : ℚ) (hk : 2 ≤ k) (hp0 : 0 < p) (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2))
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ∃ (C : Finset (VP V k)) (G : Hyp (VP V k)),
      (hsRun1 k R₁ H S).2 = ((univ \ C).image fun v => ({v} : Finset (VP V k))) ∪ G ∧
      (∀ E ∈ G, 2 ≤ E.card ∧ E.card ≤ k) ∧ pw p G ≤ p * C.card := by
  obtain ⟨-, C, G, heq, hG, hw⟩ := CSThm_rule k hk p hp0 hp R₁ hR₁ (hPlus k H)
    (HGPad_unif k hk H hH) S
  exact ⟨C, G, heq, fun E hE => ⟨(hG E hE).1, (hG E hE).2.1⟩, hw⟩

theorem HGCntG_edge (k : ℕ) (p : ℚ) (hk : 2 ≤ k) (hp0 : 0 < p) (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2))
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ∀ E ∈ hsG k R₁ H S, E.card ≤ k := by
  intro E hE
  unfold hsG at hE
  obtain ⟨E', hE', rfl⟩ := Finset.mem_image.1 hE
  obtain ⟨C, G, heq, hG, -⟩ := HGCntG_shape k p hk hp0 hp R₁ hR₁ H hH S
  rw [heq] at hE'
  have hc : E'.card ≤ k := by
    rcases Finset.mem_union.1 hE' with h | h
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.card_singleton]
      omega
    · exact (hG E' h).2
  exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_toLeft_le.trans hc)

theorem HGCntG_card (k : ℕ) (p : ℚ) (hk : 2 ≤ k) (hp0 : 0 < p) (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2))
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ((hsG k R₁ H S).card : ℝ) ≤ 3 * (1 / (p : ℝ)) ^ (k - 1) * (Fintype.card V + k - 1) := by
  obtain ⟨C, G, heq, hG, hw⟩ := HGCntG_shape k p hk hp0 hp R₁ hR₁ H hH S
  have hp2 : p ≤ 1 / 2 := by
    have h8 : (2 : ℚ) ≤ 8 * (k : ℚ) ^ 2 := by
      have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith
    exact hp.trans (one_div_le_one_div_of_le (by norm_num) h8)
  have h1 : (hsG k R₁ H S).card ≤ (hsRun1 k R₁ H S).2.card := by
    unfold hsG
    exact Finset.card_image_le
  have h2 := HGStage1_card k p hk hp0 hp2 C G hG hw
  rw [← heq] at h2
  have hcVP : (Fintype.card (VP V k) : ℝ) = (Fintype.card V : ℝ) + k - 1 := by
    rw [HGPad_card, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  rw [hcVP] at h2
  have h3 : ((hsG k R₁ H S).card : ℝ) ≤ ((hsRun1 k R₁ H S).2.card : ℝ) := by
    exact_mod_cast h1
  linarith

theorem HGCntG_hi (k : ℕ) (p : ℚ) (Δ : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (hε0 : 0 < ε)
    (hΔε : 8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1) ≤ ε * ((Δ : ℝ) + 1))
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ((hsHiP k Δ R₁ H S).card : ℝ) ≤ ε * ((Fintype.card V : ℝ) + k) / 2 := by
  have hHigh : (hsHiP k Δ R₁ H S).card * (Δ + 1) ≤ k * (hsG k R₁ H S).card :=
    HGHigh_card (hsG k R₁ H S) k Δ (HGCntG_edge k p hk hp0 hp R₁ hR₁ H hH S)
  have hH' : ((hsHiP k Δ R₁ H S).card : ℝ) * ((Δ : ℝ) + 1) ≤
      (k : ℝ) * ((hsG k R₁ H S).card : ℝ) := by
    exact_mod_cast hHigh
  have hGc := HGCntG_card k p hk hp0 hp R₁ hR₁ H hH S
  have hq : 0 < (1 / (p : ℝ)) ^ (k - 1) := by
    apply pow_pos
    have : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hi0 : (0 : ℝ) ≤ ((hsHiP k Δ R₁ H S).card : ℝ) := Nat.cast_nonneg _
  have hkq : 0 < 8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1) :=
    mul_pos (mul_pos (by norm_num) hk') hq
  have hfin : ((hsHiP k Δ R₁ H S).card : ℝ) * (8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1)) ≤
      (8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1)) * (3 * ε * ((Fintype.card V : ℝ) + k - 1) / 8) := by
    calc ((hsHiP k Δ R₁ H S).card : ℝ) * (8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1))
        ≤ ((hsHiP k Δ R₁ H S).card : ℝ) * (ε * ((Δ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hΔε hi0
      _ = ε * (((hsHiP k Δ R₁ H S).card : ℝ) * ((Δ : ℝ) + 1)) := by ring
      _ ≤ ε * ((k : ℝ) * ((hsG k R₁ H S).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hH' hε0.le
      _ ≤ ε * ((k : ℝ) * (3 * (1 / (p : ℝ)) ^ (k - 1) * ((Fintype.card V : ℝ) + k - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGc hk'.le) hε0.le
      _ = (8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1)) * (3 * ε * ((Fintype.card V : ℝ) + k - 1) / 8) := by
          ring
  have hfin2 : (8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1)) * ((hsHiP k Δ R₁ H S).card : ℝ) ≤
      (8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1)) * (3 * ε * ((Fintype.card V : ℝ) + k - 1) / 8) := by
    calc (8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1)) * ((hsHiP k Δ R₁ H S).card : ℝ)
        = ((hsHiP k Δ R₁ H S).card : ℝ) * (8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1)) :=
          mul_comm _ _
      _ ≤ _ := hfin
  have hi_le : ((hsHiP k Δ R₁ H S).card : ℝ) ≤ 3 * ε * ((Fintype.card V : ℝ) + k - 1) / 8 :=
    le_of_mul_le_mul_left hfin2 hkq
  have hNk : (0 : ℝ) ≤ (Fintype.card V : ℝ) + k := by positivity
  nlinarith [mul_nonneg hε0.le hNk]

end RingCSP.Sparse3
