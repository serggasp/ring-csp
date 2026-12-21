module

public import RingCSP.Sparse3.HBSubs
public import RingCSP.Sparse3.HBEnc

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

section HRuleCSHelpers

variable {N k D : ℕ} (H : Hyp (VP (Fin N) k))

theorem HRuleCS_fold_none (l : List (Finset (VP (Fin N) k)))
    (acc : Option (ℕ × Finset (VP (Fin N) k))) :
    l.foldl (csUpdC k D H) acc = none ↔ acc = none ∧ ∀ L ∈ l, sOfC k D H L = none := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    rcases hs : sOfC k D H a with _ | t
    · simp [csUpdC, hs]
    · rcases acc with _ | ⟨s0, L0⟩
      · simp [csUpdC, hs]
      · simp only [csUpdC, hs]
        split_ifs <;> simp [hs]

theorem HRuleCS_fold_some (l : List (Finset (VP (Fin N) k))) :
    ∀ (acc : Option (ℕ × Finset (VP (Fin N) k))) (s : ℕ) (L : Finset (VP (Fin N) k)),
    l.foldl (csUpdC k D H) acc = some (s, L) →
      (acc = some (s, L) ∨ (L ∈ l ∧ sOfC k D H L = some s)) ∧
      (∀ s0 L0, acc = some (s0, L0) → s ≤ s0 ∧ (s = s0 → L0.card ≤ L.card)) ∧
      (∀ L' ∈ l, ∀ s', sOfC k D H L' = some s' → s ≤ s' ∧ (s = s' → L'.card ≤ L.card)) := by
  induction l with
  | nil =>
    intro acc s L h
    simp only [List.foldl_nil] at h
    subst h
    refine ⟨Or.inl rfl, ?_, by simp⟩
    intro s0 L0 h0
    simp only [Option.some.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    exact ⟨le_rfl, fun _ => le_rfl⟩
  | cons a l ih =>
    intro acc s L h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih _ s L h
    rcases hs : sOfC k D H a with _ | t
    · have he : csUpdC k D H acc a = acc := by simp [csUpdC, hs]
      rw [he] at h1 h2
      refine ⟨?_, h2, ?_⟩
      · rcases h1 with h1 | ⟨h1, h1'⟩
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h1'⟩
      · intro L' hL' s' hs'
        rcases List.mem_cons.mp hL' with rfl | hL'
        · rw [hs] at hs'; cases hs'
        · exact h3 L' hL' s' hs'
    · rcases acc with _ | ⟨s0, L0⟩
      · have he : csUpdC k D H none a = some (t, a) := by simp [csUpdC, hs]
        rw [he] at h1 h2
        refine ⟨?_, by simp, ?_⟩
        · rcases h1 with h1 | ⟨h1, h1'⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            exact Or.inr ⟨List.mem_cons_self .., hs⟩
          · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h1'⟩
        · intro L' hL' s' hs'
          rcases List.mem_cons.mp hL' with rfl | hL'
          · rw [hs] at hs'; cases hs'
            exact h2 _ _ rfl
          · exact h3 L' hL' s' hs'
      · by_cases hb : t < s0 ∨ (t = s0 ∧ L0.card < a.card)
        · have he : csUpdC k D H (some (s0, L0)) a = some (t, a) := by
            simp only [csUpdC, hs]; split_ifs; rfl
          rw [he] at h1 h2
          obtain ⟨hA, hB⟩ := h2 _ _ rfl
          refine ⟨?_, ?_, ?_⟩
          · rcases h1 with h1 | ⟨h1, h1'⟩
            · simp only [Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              exact Or.inr ⟨List.mem_cons_self .., hs⟩
            · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h1'⟩
          · intro s1 L1 h0
            simp only [Option.some.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            constructor
            · omega
            · intro hss
              have := hB
              omega
          · intro L' hL' s' hs'
            rcases List.mem_cons.mp hL' with rfl | hL'
            · rw [hs] at hs'; cases hs'
              exact ⟨hA, hB⟩
            · exact h3 L' hL' s' hs'
        · have he : csUpdC k D H (some (s0, L0)) a = some (s0, L0) := by
            simp only [csUpdC, hs]; split_ifs; rfl
          rw [he] at h1 h2
          obtain ⟨hA, hB⟩ := h2 _ _ rfl
          refine ⟨?_, fun s1 L1 h0 => by
            simp only [Option.some.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            exact ⟨hA, hB⟩, ?_⟩
          · rcases h1 with h1 | ⟨h1, h1'⟩
            · exact Or.inl h1
            · exact Or.inr ⟨List.mem_cons_of_mem _ h1, h1'⟩
          · intro L' hL' s' hs'
            rcases List.mem_cons.mp hL' with rfl | hL'
            · rw [hs] at hs'; cases hs'
              constructor
              · omega
              · intro hss
                have := hB
                omega
            · exact h3 L' hL' s' hs'

theorem HRuleCS_find_min (p : ℕ → Bool) (n : ℕ) : ∀ (a t : ℕ),
    (List.range' a n).find? p = some t → ∀ x ∈ List.range' a n, p x = true → t ≤ x := by
  induction n with
  | zero => intro a t h; simp at h
  | succ n ih =>
    intro a t h x hx hpx
    rw [List.range'_succ] at h hx
    rw [List.find?_cons] at h
    by_cases hpa : p a = true
    · rw [hpa] at h
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · rw [List.mem_range'_1] at hx; omega
    · simp only [Bool.not_eq_true] at hpa
      rw [hpa] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hpa] at hpx; cases hpx
      · exact ih _ _ h x hx hpx

theorem HRuleCS_sOfC_some (L : Finset (VP (Fin N) k)) (s : ℕ) (h : sOfC k D H L = some s) :
    CSGood k (1 / (D : ℚ)) H s L := by
  unfold sOfC at h
  have := List.find?_some h
  simpa using this

theorem HRuleCS_sOfC_good (L : Finset (VP (Fin N) k)) (s : ℕ)
    (h : CSGood k (1 / (D : ℚ)) H s L) : ∃ t, sOfC k D H L = some t ∧ t ≤ s := by
  have hmem : s ∈ List.range' 2 (k - 1) := by
    rw [List.mem_range'_1]; obtain ⟨h1, h2, -⟩ := h; omega
  classical
  rcases ht : sOfC k D H L with _ | t
  · unfold sOfC at ht
    rw [List.find?_eq_none] at ht
    exact absurd (by simpa using h) (ht s hmem)
  · refine ⟨t, rfl, ?_⟩
    unfold sOfC at ht
    exact HRuleCS_find_min _ _ _ _ ht s hmem (by simpa using h)

end HRuleCSHelpers

theorem HRuleCS_main (N k D : ℕ) (hk : 2 ≤ k) (hD : 1 ≤ D) :
    IsCSRule k (1 / (D : ℚ)) (csRuleC N k D) := by
  classical
  intro S H
  set cands := (candL (N + k - 1) (min k (N + k - 1))).map (decG (vnum N k)) with hcands
  -- every good `L` is a candidate
  have hcand : ∀ s L, CSGood k (1 / (D : ℚ)) H s L → L ∈ cands := by
    intro s L hg
    obtain ⟨_, hsk, _, _, hw⟩ := hg
    have hne : (sLink L H s).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he] at hw
      simp only [pw, Finset.sum_empty] at hw
      have : (0 : ℚ) ≤ 1 / (4 * (k : ℚ)) := by positivity
      linarith
    obtain ⟨F, hF⟩ := hne
    simp only [sLink, Finset.mem_image, Finset.mem_filter] at hF
    obtain ⟨E, ⟨_, hEc, hLE⟩, _⟩ := hF
    have hLk : L.card ≤ k := (Finset.card_le_card hLE).trans (hEc ▸ hsk)
    have hLc : L.card ≤ N + k - 1 := by
      have h1 := Finset.card_le_univ L
      have h2 : Fintype.card (VP (Fin N) k) = N + (k - 1) := by
        show Fintype.card (Fin N ⊕ Fin (k - 1)) = _
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    rw [hcands, List.mem_map]
    refine ⟨encG (vnum N k) L, ?_, HBEnc_decG _ (HBEnc_vnum_inj N k) L⟩
    rw [(HBSubs_candL (N + k - 1) (min k (N + k - 1)) (by omega) (min_le_right _ _)).2]
    refine ⟨HBEnc_pw _ L, ?_, ?_⟩
    · rw [HBEnc_length _ (HBEnc_vnum_inj N k)]
      exact le_min hLk hLc
    · intro v hv
      obtain ⟨w, _, rfl⟩ := (HBEnc_mem _ L v).1 hv
      exact HBEnc_vnum_lt N k (by omega) w
  have hR : csRuleC N k D S H =
      if pw (1 / (D : ℚ)) (big H) ≤ 1 / (D : ℚ) * (cSet H).card then none else
      match cands.foldl (csUpdC k D H) none with
      | none => none
      | some (s, L) => some (L, sLink L H s) := rfl
  rw [hR]
  split_ifs with hstop
  · exact ⟨iff_of_true rfl (Or.inl hstop), fun Q F h => by cases h⟩
  · rcases hf : cands.foldl (csUpdC k D H) none with _ | ⟨s, L⟩
    · refine ⟨?_, fun Q F h => by cases h⟩
      simp only [true_iff, hstop, false_or]
      rintro ⟨s, L, hg⟩
      have h0 := ((HRuleCS_fold_none H cands none).1 hf).2 L (hcand s L hg)
      obtain ⟨t, ht, -⟩ := HRuleCS_sOfC_good H L s hg
      rw [h0] at ht; cases ht
    · obtain ⟨h1, -, h3⟩ := HRuleCS_fold_some H cands none s L hf
      have hsL : sOfC k D H L = some s := by
        rcases h1 with h1 | ⟨-, h1⟩
        · cases h1
        · exact h1
      have hg := HRuleCS_sOfC_some H L s hsL
      refine ⟨?_, ?_⟩
      · simp only [reduceCtorEq, false_iff, not_or, not_not]
        exact ⟨hstop, ⟨s, L, hg⟩⟩
      · intro Q F h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨s, hg, rfl, ?_, ?_⟩
        · intro s' L' hg'
          obtain ⟨t, ht, hts⟩ := HRuleCS_sOfC_good H L' s' hg'
          exact (h3 L' (hcand s' L' hg') t ht).1.trans hts
        · intro L' hg' hsub
          obtain ⟨t, ht, hts⟩ := HRuleCS_sOfC_good H L' s hg'
          obtain ⟨hst, hcard⟩ := h3 L' (hcand s L' hg') t ht
          have hts' : s = t := le_antisymm hst hts
          exact (Finset.eq_of_subset_of_card_le hsub (hcard hts')).symm

end RingCSP.Sparse3
