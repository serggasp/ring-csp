module

public import RingCSP.Sparse3.HGCntG
public import RingCSP.Sparse3.HGPairs

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Helpers (prefix `HGCntLen_`) -/

/-- Adding the singleton `{v}` to a hypergraph and taking the minimal edges does not increase
the number of edges, when `v` has positive degree. -/
theorem HGCntLen_no_card (v : V) (H : Hyp V) (hd : 1 ≤ deg H v) :
    (minH (H ∪ {({v} : Finset V)})).card ≤ H.card := by
  obtain ⟨E0, hE0, hvE0⟩ : ∃ E0 ∈ H, v ∈ E0 := by
    by_contra hcon
    have h0 : deg H v = 0 := by
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro E hE hvE
      exact hcon ⟨E, hE, hvE⟩
    omega
  have hsub : minH (H ∪ {({v} : Finset V)}) ⊆
      insert ({v} : Finset V) (H.filter fun E => v ∉ E) := by
    intro E hE
    obtain ⟨hEU, hmin⟩ := Finset.mem_filter.1 hE
    by_cases hvE : v ∈ E
    · have h2 : ({v} : Finset V) = E :=
        hmin {v} (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          (Finset.singleton_subset_iff.2 hvE)
      rw [← h2]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.2 ⟨?_, hvE⟩
      rcases Finset.mem_union.1 hEU with h | h
      · exact h
      · rw [Finset.mem_singleton.1 h] at hvE
        exact absurd (Finset.mem_singleton_self v) hvE
  have hc1 := Finset.card_le_card hsub
  have hc2 : (insert ({v} : Finset V) (H.filter fun E => v ∉ E)).card ≤
      (H.filter fun E => v ∉ E).card + 1 := Finset.card_insert_le _ _
  have hc3 : (H.filter fun E => v ∉ E).card < H.card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨E0, hE0, fun h => h hvE0⟩)
  omega

/-- One step of a degree-rule run does not increase the number of edges. -/
theorem HGCntLen_step (Δ : ℕ) (R : QueryRule V) (hR : IsDegRule Δ R) (X : Finset V)
    (p : Finset V × Hyp V) : (runStep R X p).2.card ≤ p.2.card := by
  rcases hRp : R p.1 p.2 with _ | ⟨Q, F⟩
  · have hid : runStep R X p = p := by simp only [runStep, hRp]
    simp [hid]
  · obtain ⟨v, -, hvΔ, rfl, rfl⟩ := (hR p.1 p.2).2 Q F hRp
    have hd : 1 ≤ deg p.2 v := by omega
    have hst : runStep R X p = if ({v} : Finset V) ⊆ X then
        (p.1 ∪ {v}, minH (p.2 ∪ link {v} p.2))
        else (p.1, minH (p.2 ∪ {({v} : Finset V)})) := by
      simp only [runStep, hRp]
    rw [hst]
    split_ifs
    · exact HGDegRule_yes_card v p.2
    · exact HGCntLen_no_card v p.2 hd

/-- Along a run of a degree rule the number of edges never exceeds that of the start. -/
theorem HGCntLen_runmono (Δ : ℕ) (R : QueryRule V) (hR : IsDegRule Δ R) (G : Hyp V)
    (X : Finset V) (t : ℕ) : (runN R G X t).2.card ≤ G.card := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have hs : runN R G X (t + 1) = runStep R X (runN R G X t) :=
      Function.iterate_succ_apply' (runStep R X) t (∅, G)
    rw [hs]
    exact (HGCntLen_step Δ R hR X _).trans ih

theorem HGCntLen_small (k : ℕ) (p : ℚ) (ε θ : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hθ0 : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hent : binEnt θ ≤ ε / 2) (hpθ : 8 * (k : ℝ) ^ 2 * (p : ℝ) ≤ θ)
    (F : Finset (Finset (VP V k)))
    (hF : ∀ S ∈ F, (S.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * (p : ℝ) * Fintype.card (VP V k)) :
    (F.card : ℝ) ≤ (2 : ℝ) ^ (ε * ((Fintype.card V : ℝ) + k) / 2) := by
  have hVP : (Fintype.card (VP V k) : ℝ) = (Fintype.card V : ℝ) + k - 1 := by
    rw [HGPad_card, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k)]
    ring
  have hsub : F ⊆ (univ : Finset (Finset (VP V k))).filter
      (fun S => (S.card : ℝ) ≤ θ * Fintype.card (VP V k)) := by
    intro S hS
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact (hF S hS).trans (mul_le_mul_of_nonneg_right hpθ (Nat.cast_nonneg _))
  have hcard : (F.card : ℝ) ≤ (((univ : Finset (Finset (VP V k))).filter
      (fun S => (S.card : ℝ) ≤ θ * Fintype.card (VP V k))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hent2 := HGEntropy_card (W := VP V k) θ hθ0 hθ2
  refine hcard.trans (hent2.trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [hVP]
  have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) + k - 1 := by
    have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hM : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    linarith
  have h1 := mul_le_mul_of_nonneg_right hent hN0
  have h2 : ε / 2 * ((Fintype.card V : ℝ) + k - 1) ≤ ε * ((Fintype.card V : ℝ) + k) / 2 := by
    nlinarith
  linarith

theorem HGCntLen_len (k : ℕ) (p : ℚ) (Δ : ℕ) (ε θ : ℝ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (hε0 : 0 < ε) (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hent : binEnt θ ≤ ε / 2) (hpθ : 8 * (k : ℝ) ^ 2 * (p : ℝ) ≤ θ)
    (hΔε : 8 * (k : ℝ) * (1 / (p : ℝ)) ^ (k - 1) ≤ ε * ((Δ : ℝ) + 1))
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (R₂ : QueryRule V)
    (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (pl : List (Finset (VP V k) × Finset V)) (hpl : HsEnum k p Δ R₁ R₂ H pl) :
    (pl.length : ℝ) ≤ (2 : ℝ) ^ (ε * ((Fintype.card V : ℝ) + k)) := by
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ ε * ((Fintype.card V : ℝ) + k) / 2 →
      (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (ε * ((Fintype.card V : ℝ) + k) / 2) := by
    intro n hn
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
  obtain ⟨hnd, hmem⟩ := hpl
  have hlen : pl.length = (hsPairsP k p Δ R₁ R₂ H).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext x
    rw [List.mem_toFinset]
    exact hmem x
  rw [hlen]
  unfold hsPairsP
  refine le_trans (Nat.cast_le.2 Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (2 : ℝ) ^
    (ε * ((Fintype.card V : ℝ) + k) / 2)) (fun S _ => ?_)) ?_
  · refine le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_powerset _).le))) ?_
    push_cast
    exact hpow _ (HGCntG_hi k p Δ ε hk hp0 hp hε0 hΔε R₁ hR₁ H hH S)
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^
      (ε * ((Fintype.card V : ℝ) + k) / 2)) ?_ (by positivity)) ?_
    · exact HGCntLen_small k p ε θ hk hε0 hθ0 hθ2 hent hpθ _
        (fun S hS => (Finset.mem_filter.1 hS).2.1)
    · apply le_of_eq
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

theorem HGCntLen_edges (k : ℕ) (p : ℚ) (Δ : ℕ) (γ : ℝ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (hΔ : 1 ≤ Δ) (hγ : 4 * (1 / (p : ℝ)) ^ (k - 1) ≤ γ)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule Δ R₂) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (x : Finset (VP V k) × Finset V) (hx : x ∈ hsPairsP k p Δ R₁ R₂ H) :
    ((hsEntry k R₁ R₂ H x).2.card : ℝ) ≤ γ * ((Fintype.card V : ℝ) + k) := by
  obtain ⟨S, S''⟩ := x
  show ((hsOutH k R₁ R₂ H S S'').card : ℝ) ≤ _
  have h1 : (hsOutH k R₁ R₂ H S S'').card ≤ (hsRun2 k R₁ R₂ H S S'').2.card := by
    unfold hsOutH
    exact Finset.card_image_le
  have h2 : (hsRun2 k R₁ R₂ H S S'').2.card ≤ (hsG k R₁ H S).card :=
    HGCntLen_runmono Δ R₂ hR₂ (hsG k R₁ H S) S'' (Fintype.card V)
  have hc := HGCntG_card k p hk hp0 hp R₁ hR₁ H hH S
  have hc1 : ((hsOutH k R₁ R₂ H S S'').card : ℝ) ≤ ((hsG k R₁ H S).card : ℝ) := by
    exact_mod_cast h1.trans h2
  have hp8 : p ≤ 1 / 2 := by
    have h8 : (2 : ℚ) ≤ 8 * (k : ℚ) ^ 2 := by
      have hk' : (2 : ℚ) ≤ k := by exact_mod_cast hk
      nlinarith
    exact hp.trans (one_div_le_one_div_of_le (by norm_num) h8)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp2R : (p : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hp8
    push_cast at h
    exact h
  have hq1 : (1 : ℝ) ≤ (1 / (p : ℝ)) ^ (k - 1) := by
    apply one_le_pow₀
    rw [le_div_iff₀ hpR]
    linarith
  have hq0 : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (k - 1) := by linarith
  have hM0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hMk0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) + k := by linarith
  have h4 : 4 * (1 / (p : ℝ)) ^ (k - 1) * ((Fintype.card V : ℝ) + k) ≤
      γ * ((Fintype.card V : ℝ) + k) := mul_le_mul_of_nonneg_right hγ hMk0
  nlinarith [mul_nonneg hq0 hMk0]

end RingCSP.Sparse3
