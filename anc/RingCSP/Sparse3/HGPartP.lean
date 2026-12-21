module

public import RingCSP.Sparse3.HGPairs

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Helpers (prefix `HGPartP_`) -/

/-- Cardinality of a closed first-stage set, with `p` in place of `hsP k ε`. -/
theorem HGPartP_card (k : ℕ) (p : ℚ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (S : Finset (VP V k))
    (hcl : (hsRun1 k R₁ H S).1 = S) :
    (S.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * (p : ℝ) * Fintype.card (VP V k) := by
  have h1 := (CSThm_rule k hk p hp0 hp R₁ hR₁ (hPlus k H) (HGPad_unif k hk H hH) S).1
  have hcl' : (runN R₁ (hPlus k H) S (∑ j ∈ range k, (Fintype.card (VP V k)).choose j)).1 = S :=
    hcl
  rw [hcl'] at h1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h1
  push_cast at h2
  exact h2

/-- Clause-size bound on the first-stage family, with `p` in place of `hsP k ε`. -/
theorem HGPartP_run1_card (k : ℕ) (p : ℚ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (S : Finset (VP V k)) :
    ∀ E ∈ (hsRun1 k R₁ H S).2, E.card ≤ k := by
  obtain ⟨-, C, G, heq, hG, -⟩ :=
    CSThm_rule k hk p hp0 hp R₁ hR₁ (hPlus k H) (HGPad_unif k hk H hH) S
  intro E hE
  have hE' : E ∈ (runN R₁ (hPlus k H) S (∑ j ∈ range k, (Fintype.card (VP V k)).choose j)).2 := hE
  rw [heq] at hE'
  rcases Finset.mem_union.mp hE' with h | h
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.card_singleton]
    omega
  · exact (hG E h).2.1

/-! ## The statements -/

theorem HGPartP_part (k : ℕ) (p : ℚ) (Δ : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (hΔ : 1 ≤ Δ)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule Δ R₂) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (pl : List (Finset (VP V k) × Finset V)) (hpl : HsEnum k p Δ R₁ R₂ H pl) :
    (∀ I : Finset V,
      IsIndep H I ↔ ∃ x ∈ pl.map (hsEntry k R₁ R₂ H), x.1 ⊆ I ∧ IsIndep x.2 (I \ x.1)) ∧
    (∀ (I : Finset V) (i j : ℕ) (hi : i < (pl.map (hsEntry k R₁ R₂ H)).length)
        (hj : j < (pl.map (hsEntry k R₁ R₂ H)).length),
      (pl.map (hsEntry k R₁ R₂ H))[i].1 ⊆ I →
      IsIndep (pl.map (hsEntry k R₁ R₂ H))[i].2 (I \ (pl.map (hsEntry k R₁ R₂ H))[i].1) →
      (pl.map (hsEntry k R₁ R₂ H))[j].1 ⊆ I →
      IsIndep (pl.map (hsEntry k R₁ R₂ H))[j].2 (I \ (pl.map (hsEntry k R₁ R₂ H))[j].1) →
      i = j) := by
  obtain ⟨hvalid, hstop⟩ := HGPairs_stage1 k hk p hp0 R₁ hR₁ H hH
  refine ⟨fun I => ⟨fun hI => ?_, fun hL => ?_⟩, ?_⟩
  · -- (→) an independent set lies in the family of an entry
    have hJ : IsIndep (hPlus k H) (withD k I) := (HGPad_indep k H I).mp hI
    obtain ⟨S, hcl1, hSJ, hind1⟩ :=
      ((lem_partition (V := VP V k) R₁ (hPlus k H) (hsT1 V k) hvalid hstop).1 (withD k I)).mp hJ
    have hSl : S.toLeft ⊆ I := (HGPart_sub_withD k S I).mp hSJ
    have hGI : IsIndep (hsG k R₁ H S) (I \ S.toLeft) :=
      (HGPart_indep_link k (hsRun1 k R₁ H S).2 I S.toLeft hSl).mpr hind1
    have hGne : ∅ ∉ hsG k R₁ H S := fun h => hGI ∅ h (Finset.empty_subset _)
    have hGnon : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
      Finset.nonempty_iff_ne_empty.mpr (fun h => hGne (h ▸ hE))
    obtain ⟨hv2, hst2⟩ := HGPairs_stage2 k Δ hΔ R₂ hR₂ (hsG k R₁ H S) hGnon
    obtain ⟨S'', hcl2, hS''I, hind2⟩ :=
      ((lem_partition (V := V) R₂ (hsG k R₁ H S) (Fintype.card V) hv2 hst2).1 (I \ S.toLeft)).mp hGI
    have hS''hi : S'' ⊆ hsHiP k Δ R₁ H S := by
      have h1 := (HGDegRule_run Δ hΔ R₂ hR₂ (hsG k R₁ H S) hGnon).2.2 S''
      have h2 := h1.1
      rw [hcl2] at h2
      exact h2
    have hOut : IsIndep (hsOutH k R₁ R₂ H S S'') (I \ (S.toLeft ∪ S'')) := by
      have h := (HGPart_indep_image (hsRun2 k R₁ R₂ H S S'').2 (I \ S.toLeft) S'' hS''I).mpr hind2
      have e : (I \ S.toLeft) \ S'' = I \ (S.toLeft ∪ S'') := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [e] at h
      exact h
    have hOutNe : ∅ ∉ hsOutH k R₁ R₂ H S S'' := fun h => hOut ∅ h (Finset.empty_subset _)
    have hcard := HGPartP_card k p hk hp0 hp H hH R₁ hR₁ S hcl1
    have hmem : (S, S'') ∈ hsPairsP k p Δ R₁ R₂ H :=
      (HGPairs_mem k p Δ R₁ R₂ H S S'').mpr ⟨⟨hcard, hcl1, hGne⟩, hS''hi, hcl2, hOutNe⟩
    have hmem' : (S, S'') ∈ pl := (hpl.2 (S, S'')).mpr hmem
    exact ⟨hsEntry k R₁ R₂ H (S, S''), List.mem_map_of_mem hmem',
      Finset.union_subset hSl (hS''I.trans Finset.sdiff_subset), hOut⟩
  · -- (←) an entry whose family contains `I` gives an independent set
    obtain ⟨x, hx, hxI, hxInd⟩ := hL
    obtain ⟨⟨S, S''⟩, hp', rfl⟩ := List.mem_map.mp hx
    have hpp : (S, S'') ∈ hsPairsP k p Δ R₁ R₂ H := (hpl.2 (S, S'')).mp hp'
    obtain ⟨hcl1, hSJ, hind1, -, -, -, -⟩ :=
      HGPairs_entry k p Δ hk hp0 hp hΔ R₁ hR₁ R₂ hR₂ H hH S S'' hpp I hxI hxInd
    exact (HGPad_indep k H I).mpr
      (((lem_partition (V := VP V k) R₁ (hPlus k H) (hsT1 V k) hvalid hstop).1 (withD k I)).mpr
        ⟨S, hcl1, hSJ, hind1⟩)
  · -- uniqueness of the index
    intro I i j hi hj hi1 hi2 hj1 hj2
    have hi' : i < pl.length := by simpa using hi
    have hj' : j < pl.length := by simpa using hj
    have hLi : ∀ (m : ℕ) (hm : m < (pl.map (hsEntry k R₁ R₂ H)).length)
        (hm' : m < pl.length),
        (pl.map (hsEntry k R₁ R₂ H))[m] = hsEntry k R₁ R₂ H (pl[m]'hm') := by
      intro m hm hm'
      exact List.getElem_map _
    rw [hLi i hi hi'] at hi1 hi2
    rw [hLi j hj hj'] at hj1 hj2
    have hx : pl[i] ∈ hsPairsP k p Δ R₁ R₂ H := (hpl.2 _).mp (List.getElem_mem hi')
    have hy : pl[j] ∈ hsPairsP k p Δ R₁ R₂ H := (hpl.2 _).mp (List.getElem_mem hj')
    have hpq : pl[i] = pl[j] :=
      HGPairs_uniq k p Δ hk hp0 hp hΔ R₁ hR₁ R₂ hR₂ H hH _ _ hx hy I hi1 hi2 hj1 hj2
    exact (List.Nodup.getElem_inj_iff hpl.1).mp hpq

theorem HGPartP_shape (k : ℕ) (p : ℚ) (Δ : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (hΔ : 1 ≤ Δ)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule Δ R₂) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (x : Finset (VP V k) × Finset V) (hx : x ∈ hsPairsP k p Δ R₁ R₂ H) :
    (∀ E ∈ (hsEntry k R₁ R₂ H x).2, E.Nonempty ∧ E.card ≤ k ∧ Disjoint E (hsEntry k R₁ R₂ H x).1) ∧
      ∀ v, deg (hsEntry k R₁ R₂ H x).2 v ≤ Δ := by
  obtain ⟨S, S''⟩ := x
  obtain ⟨⟨-, hcl1, hGne⟩, hS''hi, hcl2, hOutNe⟩ := (HGPairs_mem k p Δ R₁ R₂ H S S'').mp hx
  have hGnon : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
    Finset.nonempty_iff_ne_empty.mpr (fun h => hGne (h ▸ hE))
  obtain ⟨hv2, hst2⟩ := HGPairs_stage2 k Δ hΔ R₂ hR₂ (hsG k R₁ H S) hGnon
  have hfp2 := (HGDegRule_run Δ hΔ R₂ hR₂ (hsG k R₁ H S) hGnon).2.2 S''
  have hdeg2 : ∀ v, v ∉ S'' → deg (hsRun2 k R₁ R₂ H S S'').2 v ≤ Δ := by
    intro v hv
    have h := hfp2.2.2.1 v
    have hcl2' : (runN R₂ (hsG k R₁ H S) S'' (Fintype.card V)).1 = S'' := hcl2
    rw [hcl2'] at h
    exact h hv
  have hrun1 := HGPartP_run1_card k p hk hp0 hp H hH R₁ hR₁ S
  refine ⟨fun E hE => ?_, fun v => ?_⟩
  · have hE' : E ∈ hsOutH k R₁ R₂ H S S'' := hE
    obtain ⟨E'', hE'', rfl⟩ := Finset.mem_image.mp hE'
    obtain ⟨hne'', E', hE'G, hsub⟩ := hfp2.2.2.2 E'' hE''
    have hE'G' : E' ∈ (hsRun1 k R₁ H S).2.image fun E => E.toLeft \ S.toLeft := hE'G
    obtain ⟨E0, hE0, rfl⟩ := Finset.mem_image.mp hE'G'
    have hc1 : (E0.toLeft \ S.toLeft).card ≤ k :=
      le_trans (Finset.card_le_card Finset.sdiff_subset)
        (le_trans Finset.card_toLeft_le (hrun1 E0 hE0))
    have hne : (E'' \ S'').Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      apply hOutNe
      rw [← h]
      exact Finset.mem_image_of_mem _ hE''
    refine ⟨hne, le_trans (Finset.card_le_card Finset.sdiff_subset)
      (le_trans (Finset.card_le_card hsub) hc1), ?_⟩
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun x hx hxS =>
        (Finset.mem_sdiff.mp (hsub (Finset.mem_sdiff.mp hx).1)).2 hxS
    · exact Finset.disjoint_left.mpr fun x hx hxS => (Finset.mem_sdiff.mp hx).2 hxS
  · by_cases hv : v ∈ S''
    · show deg (hsOutH k R₁ R₂ H S S'') v ≤ Δ
      rw [show deg (hsOutH k R₁ R₂ H S S'') v = 0 from HGPart_deg_image_zero _ S'' v hv]
      exact Nat.zero_le _
    · exact le_trans (HGPart_deg_image_le _ S'' v) (hdeg2 v hv)

end RingCSP.Sparse3
