module

public import RingCSP.Sparse.CSThm
public import RingCSP.Sparse.HGPad
public import RingCSP.Sparse.HGEntropy
public import RingCSP.Sparse.HGParams
public import RingCSP.Sparse.HGStage1
public import RingCSP.Sparse.HGDegRule
public import RingCSP.Sparse.HGHigh

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The first stage: `H_S = {singletons outside C} ∪ G` with the edges of `G` of sizes `2..k`
and `p`-weight `≤ p|C|` (`CSThm_rule` for `H⁺`). -/
theorem HGCount_shape (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ∃ (C : Finset (VP V k)) (G : Hyp (VP V k)),
      (hsRun1 k R₁ H S).2 = ((univ \ C).image fun v => ({v} : Finset (VP V k))) ∪ G ∧
      (∀ E ∈ G, 2 ≤ E.card ∧ E.card ≤ k) ∧ pw (hsP k ε) G ≤ hsP k ε * C.card := by
  obtain ⟨-, -, -, hp0, -, hp, -, -, -, -⟩ := HGParams_all k ε hk hε0 hε1
  obtain ⟨-, C, G, heq, hG, hw⟩ := CSThm_rule k hk (hsP k ε) hp0 hp R₁ hR₁ (hPlus k H)
    (HGPad_unif k hk H hH) S
  exact ⟨C, G, heq, fun E hE => ⟨(hG E hE).1, (hG E hE).2.1⟩, hw⟩

/-- Every edge of `G_S` has at most `k` elements. -/
theorem HGCount_G_edge (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ∀ E ∈ hsG k R₁ H S, E.card ≤ k := by
  intro E hE
  unfold hsG at hE
  obtain ⟨E', hE', rfl⟩ := Finset.mem_image.1 hE
  obtain ⟨C, G, heq, hG, -⟩ := HGCount_shape k ε hk hε0 hε1 R₁ hR₁ H hH S
  rw [heq] at hE'
  have hc : E'.card ≤ k := by
    rcases Finset.mem_union.1 hE' with h | h
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.card_singleton]
      omega
    · exact (hG E' h).2
  exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_toLeft_le.trans hc)

/-- `|G_S| ≤ 3 p^{1−k} N⁺` with `N⁺ = N + k − 1`. -/
theorem HGCount_G_card (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ((hsG k R₁ H S).card : ℝ) ≤
      3 * (1 / ((hsP k ε : ℚ) : ℝ)) ^ (k - 1) * (Fintype.card V + k - 1) := by
  obtain ⟨C, G, heq, hG, hw⟩ := HGCount_shape k ε hk hε0 hε1 R₁ hR₁ H hH S
  obtain ⟨-, -, -, hp0, -, -, hp2, -, -, -⟩ := HGParams_all k ε hk hε0 hε1
  have h1 : (hsG k R₁ H S).card ≤ (hsRun1 k R₁ H S).2.card := by
    unfold hsG
    exact Finset.card_image_le
  have h2 := HGStage1_card k (hsP k ε) hk hp0 hp2 C G hG hw
  rw [← heq] at h2
  have hcVP : (Fintype.card (VP V k) : ℝ) = (Fintype.card V : ℝ) + k - 1 := by
    rw [HGPad_card, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  rw [hcVP] at h2
  have h3 : ((hsG k R₁ H S).card : ℝ) ≤ ((hsRun1 k R₁ H S).2.card : ℝ) := by
    exact_mod_cast h1
  linarith

/-- `1 ≤ (1/p)^{k−1}`. -/
theorem HGCount_q (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ (1 / ((hsP k ε : ℚ) : ℝ)) ^ (k - 1) := by
  obtain ⟨-, -, -, hp0, -, -, hp2, -, -, -⟩ := HGParams_all k ε hk hε0 hε1
  have hp0' : (0 : ℝ) < ((hsP k ε : ℚ) : ℝ) := by exact_mod_cast hp0
  have hp2' : ((hsP k ε : ℚ) : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hp2
    push_cast at this
    linarith
  apply one_le_pow₀
  rw [le_div_iff₀ hp0']
  linarith

/-- The degree-`> Δ` elements of `G_S` are at most `3εN⁺/8`. -/
theorem HGCount_hi (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ((hsHi k ε R₁ H S).card : ℝ) ≤ 3 * ε * (Fintype.card V + k - 1) / 8 := by
  obtain ⟨-, -, -, -, -, -, -, hγ, -, hΔ⟩ := HGParams_all k ε hk hε0 hε1
  have hGc := HGCount_G_card k ε hk hε0 hε1 R₁ hR₁ H hH S
  have hHigh := HGHigh_card (hsG k R₁ H S) k (hsDelta k ε)
    (HGCount_G_edge k ε hk hε0 hε1 R₁ hR₁ H hH S)
  have hHigh' : ((hsHi k ε R₁ H S).card : ℝ) * ((hsDelta k ε : ℝ) + 1) ≤
      (k : ℝ) * ((hsG k R₁ H S).card : ℝ) := by
    unfold hsHi
    exact_mod_cast hHigh
  have hq1 := HGCount_q k ε hk hε0 hε1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hX0 : (0 : ℝ) ≤ ((hsHi k ε R₁ H S).card : ℝ) := Nat.cast_nonneg _
  have hΔ' : 2 * (k : ℝ) * hsGamma k ε ≤ (hsDelta k ε : ℝ) * ε := by
    have h := hΔ
    rw [div_le_iff₀ hε0] at h
    exact h
  set q : ℝ := (1 / ((hsP k ε : ℚ) : ℝ)) ^ (k - 1) with hq
  have h4 : 2 * (k : ℝ) * (4 * q) ≤ 2 * (k : ℝ) * hsGamma k ε :=
    mul_le_mul_of_nonneg_left hγ (by positivity)
  have h8 : 8 * (k : ℝ) * q ≤ ε * ((hsDelta k ε : ℝ) + 1) := by
    nlinarith
  have e1 : ((hsHi k ε R₁ H S).card : ℝ) * (8 * (k : ℝ) * q) ≤
      ((hsHi k ε R₁ H S).card : ℝ) * (ε * ((hsDelta k ε : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h8 hX0
  have e3 : ε * (((hsHi k ε R₁ H S).card : ℝ) * ((hsDelta k ε : ℝ) + 1)) ≤
      ε * ((k : ℝ) * ((hsG k R₁ H S).card : ℝ)) :=
    mul_le_mul_of_nonneg_left hHigh' hε0.le
  have e4 : ε * ((k : ℝ) * ((hsG k R₁ H S).card : ℝ)) ≤
      ε * ((k : ℝ) * (3 * q * (Fintype.card V + k - 1))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGc hk0.le) hε0.le
  have key : ((hsHi k ε R₁ H S).card : ℝ) * (8 * (k : ℝ) * q) ≤
      (3 * ε * (Fintype.card V + k - 1) / 8) * (8 * (k : ℝ) * q) := by
    nlinarith
  exact le_of_mul_le_mul_right key (mul_pos (mul_pos (by norm_num) hk0) (by linarith))

/-- The second-stage count `|hsHi| ≤ ε(N+k)/2`, for every first-stage set. -/
theorem HGCount_hi_le (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) (S : Finset (VP V k)) :
    ((hsHi k ε R₁ H S).card : ℝ) ≤ ε * ((Fintype.card V : ℝ) + k) / 2 := by
  have h := HGCount_hi k ε hk hε0 hε1 R₁ hR₁ H hH S
  have hM0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hεM : 0 ≤ ε * (Fintype.card V : ℝ) := mul_nonneg hε0.le hM0
  have hεk : 0 ≤ ε * (k : ℝ) := mul_nonneg hε0.le hk0
  linarith

/-- The first-stage sets: `|{S : |S| ≤ θN⁺}| ≤ 2^{ε(N+k)/2}`. -/
theorem HGCount_small (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (F : Finset (Finset (VP V k)))
    (hF : ∀ S ∈ F, (S.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * ((hsP k ε : ℚ) : ℝ) * Fintype.card (VP V k)) :
    (F.card : ℝ) ≤ (2 : ℝ) ^ (ε * ((Fintype.card V : ℝ) + k) / 2) := by
  obtain ⟨hθ0, hθ2, hent, hp0, hpθ, -, -, -, -, -⟩ := HGParams_all k ε hk hε0 hε1
  have hVP0 : (0 : ℝ) ≤ Fintype.card (VP V k) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hM0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hpc : 8 * (k : ℝ) ^ 2 * ((hsP k ε : ℚ) : ℝ) ≤ hsTheta ε := by
    have h := hpθ
    rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hk0 2))] at h
    linarith
  have hsub : F ⊆ (univ : Finset (Finset (VP V k))).filter
      (fun S => (S.card : ℝ) ≤ hsTheta ε * Fintype.card (VP V k)) := by
    intro S hS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact (hF S hS).trans (mul_le_mul_of_nonneg_right hpc hVP0)
  have hcard : (F.card : ℝ) ≤
      (((univ : Finset (Finset (VP V k))).filter
        (fun S => (S.card : ℝ) ≤ hsTheta ε * Fintype.card (VP V k))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hent2 := HGEntropy_card (W := VP V k) (hsTheta ε) hθ0 hθ2
  have hcVP : (Fintype.card (VP V k) : ℝ) = (Fintype.card V : ℝ) + k - 1 := by
    rw [HGPad_card, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) + k - 1 := by linarith
  refine hcard.trans (hent2.trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [hcVP]
  have := mul_le_mul_of_nonneg_right hent hN0
  nlinarith

/-- The length of `hsList` is at most `2^{ε(N+k)}`. -/
theorem HGCount_len (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule (hsDelta k ε) R₂) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) :
    ((hsList k ε R₁ R₂ H).length : ℝ) ≤ (2 : ℝ) ^ (ε * (Fintype.card V + k)) := by
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ ε * ((Fintype.card V : ℝ) + k) / 2 →
      (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (ε * ((Fintype.card V : ℝ) + k) / 2) := by
    intro n hn
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
  unfold hsList
  rw [List.length_map, Finset.length_toList]
  unfold hsPairs
  refine le_trans (Nat.cast_le.2 Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (2 : ℝ) ^
    (ε * ((Fintype.card V : ℝ) + k) / 2)) (fun S _ => ?_)) ?_
  · refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_powerset _).le))) ?_
    push_cast
    exact hpow _ (HGCount_hi_le k ε hk hε0 hε1 R₁ hR₁ H hH S)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^
      (ε * ((Fintype.card V : ℝ) + k) / 2)) ?_ (by positivity)) ?_
    · exact HGCount_small k ε hk hε0 hε1 _ (fun S hS => (Finset.mem_filter.1 hS).2.1)
    · apply le_of_eq
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

theorem HGCount_edges (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule (hsDelta k ε) R₂) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) :
    ∀ x ∈ hsList k ε R₁ R₂ H, (x.2.card : ℝ) ≤ hsGamma k ε * (Fintype.card V + k) := by
  intro x hx
  unfold hsList at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList] at hp
  unfold hsPairs at hp
  obtain ⟨S, hS, hp⟩ := Finset.mem_biUnion.1 hp
  obtain ⟨S'', -, rfl⟩ := Finset.mem_image.1 hp
  have hnot : ∅ ∉ hsG k R₁ H S := (Finset.mem_filter.1 hS).2.2.2
  have hne : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
    Finset.nonempty_iff_ne_empty.2 (fun h => hnot (by rw [← h]; exact hE))
  obtain ⟨-, -, -, -, -, -, hp2, hγ, hΔ1, -⟩ := HGParams_all k ε hk hε0 hε1
  have hrun := (HGDegRule_run (hsDelta k ε) hΔ1 R₂ hR₂ (hsG k R₁ H S) hne).2.2 S''
  have h1 : (hsOutH k R₁ R₂ H S S'').card ≤ (hsRun2 k R₁ R₂ H S S'').2.card := by
    unfold hsOutH
    exact Finset.card_image_le
  have h2 : (hsRun2 k R₁ R₂ H S S'').2.card ≤
      (hsG k R₁ H S).card + (hsHi k ε R₁ H S).card := hrun.2.1
  have h3 : ((hsOutH k R₁ R₂ H S S'').card : ℝ) ≤
      ((hsG k R₁ H S).card : ℝ) + ((hsHi k ε R₁ H S).card : ℝ) := by
    exact_mod_cast h1.trans h2
  have hGc := HGCount_G_card k ε hk hε0 hε1 R₁ hR₁ H hH S
  have hHc := HGCount_hi k ε hk hε0 hε1 R₁ hR₁ H hH S
  have hq1 := HGCount_q k ε hk hε0 hε1
  show ((hsOutH k R₁ R₂ H S S'').card : ℝ) ≤ _
  set q : ℝ := (1 / ((hsP k ε : ℚ) : ℝ)) ^ (k - 1) with hq
  have hM0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) + k - 1 := by linarith
  have hNM : (Fintype.card V : ℝ) + k - 1 ≤ (Fintype.card V : ℝ) + k := by linarith
  have hMk0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) + k := by linarith
  have hqMk : 0 ≤ q * ((Fintype.card V : ℝ) + k) := mul_nonneg (by linarith) hMk0
  have a1 : 3 * q * ((Fintype.card V : ℝ) + k - 1) ≤ 3 * q * ((Fintype.card V : ℝ) + k) :=
    mul_le_mul_of_nonneg_left hNM (by linarith)
  have a2 : ε * ((Fintype.card V : ℝ) + k - 1) ≤ (Fintype.card V : ℝ) + k - 1 :=
    mul_le_of_le_one_left hN0 hε1
  have a3 : (Fintype.card V : ℝ) + k ≤ q * ((Fintype.card V : ℝ) + k) :=
    le_mul_of_one_le_left hMk0 hq1
  have a4 : 4 * q * ((Fintype.card V : ℝ) + k) ≤
      hsGamma k ε * ((Fintype.card V : ℝ) + k) :=
    mul_le_mul_of_nonneg_right hγ hMk0
  linarith

end RingCSP.Sparse
