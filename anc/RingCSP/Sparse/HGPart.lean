module

public import RingCSP.Sparse.Partition
public import RingCSP.Sparse.CSThm
public import RingCSP.Sparse.HGPad
public import RingCSP.Sparse.HGParams
public import RingCSP.Sparse.HGDegRule

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Helpers (prefix `HGPart_`) -/

theorem HGPart_sub_withD (k : ℕ) (E : Finset (VP V k)) (I : Finset V) :
    E ⊆ withD k I ↔ E.toLeft ⊆ I := by
  constructor
  · intro h x hx
    have h' := h (Finset.mem_toLeft.mp hx)
    simpa [withD] using h'
  · intro h x hx
    rcases x with a | i
    · have ha : a ∈ E.toLeft := Finset.mem_toLeft.mpr hx
      simp [withD, h ha]
    · simp [withD]

theorem HGPart_indep_link (k : ℕ) (K : Hyp (VP V k)) (I Sl : Finset V) (hSl : Sl ⊆ I) :
    IsIndep (K.image fun E => E.toLeft \ Sl) (I \ Sl) ↔ IsIndep K (withD k I) := by
  constructor
  · intro h E hE hEsub
    have hL : E.toLeft ⊆ I := (HGPart_sub_withD k E I).mp hEsub
    refine h (E.toLeft \ Sl) (Finset.mem_image_of_mem _ hE) ?_
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hL (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  · intro h F hF hFsub
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF
    apply h E hE
    refine (HGPart_sub_withD k E I).mpr ?_
    intro x hx
    by_cases hxS : x ∈ Sl
    · exact hSl hxS
    · exact (Finset.mem_sdiff.mp (hFsub (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))).1

theorem HGPart_indep_image (K : Hyp V) (J S'' : Finset V) (hS : S'' ⊆ J) :
    IsIndep (K.image fun E => E \ S'') (J \ S'') ↔ IsIndep K J := by
  constructor
  · intro h E hE hEJ
    refine h (E \ S'') (Finset.mem_image_of_mem _ hE) ?_
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hEJ (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  · intro h F hF hFsub
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF
    apply h E hE
    intro x hx
    by_cases hxS : x ∈ S''
    · exact hS hxS
    · exact (Finset.mem_sdiff.mp (hFsub (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))).1

theorem HGPart_deg_image_le (K : Hyp V) (S'' : Finset V) (v : V) :
    deg (K.image fun E => E \ S'') v ≤ deg K v := by
  unfold deg
  have hsub : ((K.image fun E => E \ S'').filter fun E => v ∈ E) ⊆
      ((K.filter fun E => v ∈ E).image fun E => E \ S'') := by
    intro F hF
    obtain ⟨hF1, hF2⟩ := Finset.mem_filter.mp hF
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF1
    exact Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr ⟨hE, (Finset.mem_sdiff.mp hF2).1⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem HGPart_deg_image_zero (K : Hyp V) (S'' : Finset V) (v : V) (hv : v ∈ S'') :
    deg (K.image fun E => E \ S'') v = 0 := by
  unfold deg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF hvF
  obtain ⟨E, -, rfl⟩ := Finset.mem_image.mp hF
  exact (Finset.mem_sdiff.mp hvF).2 hv

theorem HGPart_deg_link_zero (k : ℕ) (K : Hyp (VP V k)) (Sl : Finset V) (v : V) (hv : v ∈ Sl) :
    deg (K.image fun E => E.toLeft \ Sl) v = 0 := by
  unfold deg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF hvF
  obtain ⟨E, -, rfl⟩ := Finset.mem_image.mp hF
  exact (Finset.mem_sdiff.mp hvF).2 hv

theorem HGPart_deg_hsG_zero (k : ℕ) (R₁ : QueryRule (VP V k)) (H : Hyp V) (S : Finset (VP V k))
    (v : V) (hv : v ∈ S.toLeft) : deg (hsG k R₁ H S) v = 0 :=
  HGPart_deg_link_zero k (hsRun1 k R₁ H S).2 S.toLeft v hv

theorem HGPart_run1_card (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hpos : 0 < hsP k ε)
    (hPle : hsP k ε ≤ 1 / (8 * (k : ℚ) ^ 2)) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (S : Finset (VP V k)) :
    ∀ E ∈ (hsRun1 k R₁ H S).2, E.card ≤ k := by
  obtain ⟨-, C, G, heq, hG, -⟩ :=
    CSThm_rule k hk (hsP k ε) hpos hPle R₁ hR₁ (hPlus k H) (HGPad_unif k hk H hH) S
  intro E hE
  have hE' : E ∈ (runN R₁ (hPlus k H) S (∑ j ∈ range k, (Fintype.card (VP V k)).choose j)).2 := hE
  rw [heq] at hE'
  rcases Finset.mem_union.mp hE' with h | h
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.card_singleton]
    omega
  · exact (hG E h).2.1

theorem HGPart_card (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hpos : 0 < hsP k ε)
    (hPle : hsP k ε ≤ 1 / (8 * (k : ℚ) ^ 2)) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (S : Finset (VP V k))
    (hcl : (hsRun1 k R₁ H S).1 = S) :
    (S.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * (hsP k ε : ℝ) * Fintype.card (VP V k) := by
  have h1 := (CSThm_rule k hk (hsP k ε) hpos hPle R₁ hR₁ (hPlus k H) (HGPad_unif k hk H hH) S).1
  have hcl' : (runN R₁ (hPlus k H) S (∑ j ∈ range k, (Fintype.card (VP V k)).choose j)).1 = S := hcl
  rw [hcl'] at h1
  have h2 := (Rat.cast_le (K := ℝ)).mpr h1
  push_cast at h2
  exact h2

theorem HGPart_stage1 (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hpos : 0 < hsP k ε)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) :
    R₁.Valid ∧ StopsWithin R₁ (hPlus k H) (hsT1 V k) :=
  ⟨CSRule_valid k (hsP k ε) R₁ hR₁,
    CSSteps_stop k hk (hsP k ε) hpos R₁ hR₁ (hPlus k H) (HGPad_unif k hk H hH)⟩

theorem HGPart_stage2 (k : ℕ) (ε : ℝ) (hΔ : 1 ≤ hsDelta k ε) (R₂ : QueryRule V)
    (hR₂ : IsDegRule (hsDelta k ε) R₂) (G : Hyp V) (hG : ∀ E ∈ G, E.Nonempty) :
    R₂.Valid ∧ StopsWithin R₂ G (Fintype.card V) := by
  obtain ⟨hv, hst, -⟩ := HGDegRule_run (hsDelta k ε) hΔ R₂ hR₂ G hG
  exact ⟨hv, hst⟩

theorem HGPart_mem_pairs (k : ℕ) (ε : ℝ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V)
    (H : Hyp V) (S : Finset (VP V k)) (S'' : Finset V) :
    (S, S'') ∈ hsPairs k ε R₁ R₂ H ↔
      ((S.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * (hsP k ε : ℝ) * Fintype.card (VP V k) ∧
        (hsRun1 k R₁ H S).1 = S ∧ ∅ ∉ hsG k R₁ H S) ∧
      (S'' ⊆ hsHi k ε R₁ H S ∧ (hsRun2 k R₁ R₂ H S S'').1 = S'' ∧
        ∅ ∉ hsOutH k R₁ R₂ H S S'') := by
  unfold hsPairs
  constructor
  · intro h
    obtain ⟨a, ha, hmem⟩ := Finset.mem_biUnion.mp h
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hmem
    simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨-, hP⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbp, hQ⟩ := Finset.mem_filter.mp hb
    exact ⟨hP, Finset.mem_powerset.mp hbp, hQ.1, hQ.2⟩
  · rintro ⟨hP, hsub, hcl2, hout⟩
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨S'', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcl2, hout⟩, rfl⟩

theorem HGPart_mem_list (k : ℕ) (ε : ℝ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V)
    (H : Hyp V) (S : Finset (VP V k)) (S'' : Finset V) (hp : (S, S'') ∈ hsPairs k ε R₁ R₂ H) :
    (S.toLeft ∪ S'', hsOutH k R₁ R₂ H S S'') ∈ hsList k ε R₁ R₂ H := by
  unfold hsList
  exact List.mem_map_of_mem (Finset.mem_toList.mpr hp)

/-- The data of a list entry `(S, S'')` that contains `I` in its family. -/
theorem HGPart_entry (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule (hsDelta k ε) R₂) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (S : Finset (VP V k)) (S'' : Finset V) (hp : (S, S'') ∈ hsPairs k ε R₁ R₂ H)
    (I : Finset V) (hx1 : S.toLeft ∪ S'' ⊆ I)
    (hx2 : IsIndep (hsOutH k R₁ R₂ H S S'') (I \ (S.toLeft ∪ S''))) :
    (hsRun1 k R₁ H S).1 = S ∧ S ⊆ withD k I ∧ IsIndep (hsRun1 k R₁ H S).2 (withD k I) ∧
      (hsRun2 k R₁ R₂ H S S'').1 = S'' ∧ S'' ⊆ I \ S.toLeft ∧
      IsIndep (hsRun2 k R₁ R₂ H S S'').2 (I \ S.toLeft) ∧ ∅ ∉ hsG k R₁ H S := by
  obtain ⟨⟨-, hcl1, hGne⟩, hS''hi, hcl2, -⟩ := (HGPart_mem_pairs k ε R₁ R₂ H S S'').mp hp
  obtain ⟨-, -, -, -, -, -, -, -, hΔ1, -⟩ := HGParams_all k ε hk hε0 hε1
  have hGnon : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
    Finset.nonempty_iff_ne_empty.mpr (fun h => hGne (h ▸ hE))
  obtain ⟨hv2, hst2⟩ := HGPart_stage2 k ε hΔ1 R₂ hR₂ (hsG k R₁ H S) hGnon
  have hSl : S.toLeft ⊆ I := fun x hx => hx1 (Finset.mem_union_left _ hx)
  have hS''I : S'' ⊆ I := fun x hx => hx1 (Finset.mem_union_right _ hx)
  have hdisj : ∀ v ∈ S'', v ∉ S.toLeft := by
    intro v hv hvS
    have h1 : hsDelta k ε < deg (hsG k R₁ H S) v := (Finset.mem_filter.mp (hS''hi hv)).2
    rw [HGPart_deg_hsG_zero k R₁ H S v hvS] at h1
    exact Nat.not_lt_zero _ h1
  have hS''J : S'' ⊆ I \ S.toLeft := fun v hv => Finset.mem_sdiff.mpr ⟨hS''I hv, hdisj v hv⟩
  have hx2' : IsIndep (hsOutH k R₁ R₂ H S S'') ((I \ S.toLeft) \ S'') := by
    have e : (I \ S.toLeft) \ S'' = I \ (S.toLeft ∪ S'') := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [e]
    exact hx2
  have hind2 : IsIndep (hsRun2 k R₁ R₂ H S S'').2 (I \ S.toLeft) :=
    (HGPart_indep_image (hsRun2 k R₁ R₂ H S S'').2 (I \ S.toLeft) S'' hS''J).mp hx2'
  have hGI : IsIndep (hsG k R₁ H S) (I \ S.toLeft) :=
    ((lem_partition (V := V) R₂ (hsG k R₁ H S) (Fintype.card V) hv2 hst2).1 (I \ S.toLeft)).mpr
      ⟨S'', hcl2, hS''J, hind2⟩
  have hSJ : S ⊆ withD k I := (HGPart_sub_withD k S I).mpr hSl
  have hind1 : IsIndep (hsRun1 k R₁ H S).2 (withD k I) :=
    (HGPart_indep_link k (hsRun1 k R₁ H S).2 I S.toLeft hSl).mp hGI
  exact ⟨hcl1, hSJ, hind1, hcl2, hS''J, hind2, hGne⟩

/-- Two list entries with the same `I` in their families are equal as pairs. -/
theorem HGPart_uniq (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule (hsDelta k ε) R₂) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (p q : Finset (VP V k) × Finset V) (hp : p ∈ hsPairs k ε R₁ R₂ H)
    (hq : q ∈ hsPairs k ε R₁ R₂ H) (I : Finset V)
    (hp1 : p.1.toLeft ∪ p.2 ⊆ I) (hp2 : IsIndep (hsOutH k R₁ R₂ H p.1 p.2) (I \ (p.1.toLeft ∪ p.2)))
    (hq1 : q.1.toLeft ∪ q.2 ⊆ I) (hq2 : IsIndep (hsOutH k R₁ R₂ H q.1 q.2) (I \ (q.1.toLeft ∪ q.2))) :
    p = q := by
  obtain ⟨S, S''⟩ := p
  obtain ⟨T, T''⟩ := q
  obtain ⟨hcl1p, hsubp, hindp, hcl2p, hsubp2, hindp2, hGp⟩ :=
    HGPart_entry k ε hk hε0 hε1 R₁ hR₁ R₂ hR₂ H hH S S'' hp I hp1 hp2
  obtain ⟨hcl1q, hsubq, hindq, hcl2q, hsubq2, hindq2, -⟩ :=
    HGPart_entry k ε hk hε0 hε1 R₁ hR₁ R₂ hR₂ H hH T T'' hq I hq1 hq2
  obtain ⟨-, -, -, hpos, -, -, -, -, hΔ1, -⟩ := HGParams_all k ε hk hε0 hε1
  obtain ⟨hvalid, hstop⟩ := HGPart_stage1 k ε hk hpos R₁ hR₁ H hH
  have hGnon : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
    Finset.nonempty_iff_ne_empty.mpr (fun h => hGp (h ▸ hE))
  obtain ⟨hv2, hst2⟩ := HGPart_stage2 k ε hΔ1 R₂ hR₂ (hsG k R₁ H S) hGnon
  have hST : S = T :=
    (lem_partition (V := VP V k) R₁ (hPlus k H) (hsT1 V k) hvalid hstop).2.1 (withD k I) S T
      hcl1p hsubp hindp hcl1q hsubq hindq
  rw [← hST] at hcl2q hsubq2 hindq2
  have hS'' : S'' = T'' :=
    (lem_partition (V := V) R₂ (hsG k R₁ H S) (Fintype.card V) hv2 hst2).2.1 (I \ S.toLeft) S'' T''
      hcl2p hsubp2 hindp2 hcl2q hsubq2 hindq2
  rw [hST, hS'']

/-! ## The statements -/

theorem HGPart_part (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule (hsDelta k ε) R₂) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) :
    (∀ I : Finset V,
      IsIndep H I ↔ ∃ x ∈ hsList k ε R₁ R₂ H, x.1 ⊆ I ∧ IsIndep x.2 (I \ x.1)) ∧
    (∀ (I : Finset V) (i j : ℕ) (hi : i < (hsList k ε R₁ R₂ H).length)
        (hj : j < (hsList k ε R₁ R₂ H).length),
      (hsList k ε R₁ R₂ H)[i].1 ⊆ I →
      IsIndep (hsList k ε R₁ R₂ H)[i].2 (I \ (hsList k ε R₁ R₂ H)[i].1) →
      (hsList k ε R₁ R₂ H)[j].1 ⊆ I →
      IsIndep (hsList k ε R₁ R₂ H)[j].2 (I \ (hsList k ε R₁ R₂ H)[j].1) →
      i = j) := by
  obtain ⟨-, -, -, hpos, -, hPle, -, -, hΔ1, -⟩ := HGParams_all k ε hk hε0 hε1
  obtain ⟨hvalid, hstop⟩ := HGPart_stage1 k ε hk hpos R₁ hR₁ H hH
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
    obtain ⟨hv2, hst2⟩ := HGPart_stage2 k ε hΔ1 R₂ hR₂ (hsG k R₁ H S) hGnon
    obtain ⟨S'', hcl2, hS''I, hind2⟩ :=
      ((lem_partition (V := V) R₂ (hsG k R₁ H S) (Fintype.card V) hv2 hst2).1 (I \ S.toLeft)).mp hGI
    have hS''hi : S'' ⊆ hsHi k ε R₁ H S := by
      have h1 := (HGDegRule_run (hsDelta k ε) hΔ1 R₂ hR₂ (hsG k R₁ H S) hGnon).2.2 S''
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
    have hcard := HGPart_card k ε hk hpos hPle H hH R₁ hR₁ S hcl1
    have hmem : (S, S'') ∈ hsPairs k ε R₁ R₂ H :=
      (HGPart_mem_pairs k ε R₁ R₂ H S S'').mpr ⟨⟨hcard, hcl1, hGne⟩, hS''hi, hcl2, hOutNe⟩
    exact ⟨(S.toLeft ∪ S'', hsOutH k R₁ R₂ H S S''), HGPart_mem_list k ε R₁ R₂ H S S'' hmem,
      Finset.union_subset hSl (hS''I.trans Finset.sdiff_subset), hOut⟩
  · -- (←) an entry whose family contains `I` gives an independent set
    obtain ⟨x, hx, hxI, hxInd⟩ := hL
    unfold hsList at hx
    obtain ⟨⟨S, S''⟩, hp, rfl⟩ := List.mem_map.mp hx
    have hp' : (S, S'') ∈ hsPairs k ε R₁ R₂ H := Finset.mem_toList.mp hp
    obtain ⟨hcl1, hSJ, hind1, hcl2, hS''J, hind2, hGne⟩ :=
      HGPart_entry k ε hk hε0 hε1 R₁ hR₁ R₂ hR₂ H hH S S'' hp' I hxI hxInd
    have hGnon : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
      Finset.nonempty_iff_ne_empty.mpr (fun h => hGne (h ▸ hE))
    obtain ⟨hv2, hst2⟩ := HGPart_stage2 k ε hΔ1 R₂ hR₂ (hsG k R₁ H S) hGnon
    have hGI : IsIndep (hsG k R₁ H S) (I \ S.toLeft) :=
      ((lem_partition (V := V) R₂ (hsG k R₁ H S) (Fintype.card V) hv2 hst2).1 (I \ S.toLeft)).mpr
        ⟨S'', hcl2, hS''J, hind2⟩
    have hSl : S.toLeft ⊆ I := fun x hx => hxI (Finset.mem_union_left _ hx)
    have hK : IsIndep (hsRun1 k R₁ H S).2 (withD k I) :=
      (HGPart_indep_link k (hsRun1 k R₁ H S).2 I S.toLeft hSl).mp hGI
    exact (HGPad_indep k H I).mpr
      (((lem_partition (V := VP V k) R₁ (hPlus k H) (hsT1 V k) hvalid hstop).1 (withD k I)).mpr
        ⟨S, hcl1, hSJ, hK⟩)
  · -- uniqueness of the index
    intro I i j hi hj hi1 hi2 hj1 hj2
    have hi' : i < (hsPairs k ε R₁ R₂ H).toList.length := by
      simpa [hsList] using hi
    have hj' : j < (hsPairs k ε R₁ R₂ H).toList.length := by
      simpa [hsList] using hj
    have hLi : ∀ (m : ℕ) (hm : m < (hsList k ε R₁ R₂ H).length)
        (hm' : m < (hsPairs k ε R₁ R₂ H).toList.length),
        (hsList k ε R₁ R₂ H)[m] = (fun x : Finset (VP V k) × Finset V =>
          (x.1.toLeft ∪ x.2, hsOutH k R₁ R₂ H x.1 x.2)) ((hsPairs k ε R₁ R₂ H).toList[m]'hm') := by
      intro m hm hm'
      exact List.getElem_map _
    rw [hLi i hi hi'] at hi1 hi2
    rw [hLi j hj hj'] at hj1 hj2
    have hpq : (hsPairs k ε R₁ R₂ H).toList[i]'hi' = (hsPairs k ε R₁ R₂ H).toList[j]'hj' :=
      HGPart_uniq k ε hk hε0 hε1 R₁ hR₁ R₂ hR₂ H hH _ _
        (Finset.mem_toList.mp (List.getElem_mem hi')) (Finset.mem_toList.mp (List.getElem_mem hj'))
        I hi1 hi2 hj1 hj2
    exact (List.Nodup.getElem_inj (Finset.nodup_toList _)).mp hpq

theorem HGPart_shape (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsP k ε) R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule (hsDelta k ε) R₂) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) :
    ∀ x ∈ hsList k ε R₁ R₂ H, (∀ E ∈ x.2, E.Nonempty ∧ E.card ≤ k ∧ Disjoint E x.1) ∧
      ∀ v, deg x.2 v ≤ hsDelta k ε := by
  obtain ⟨-, -, -, hpos, -, hPle, -, -, hΔ1, -⟩ := HGParams_all k ε hk hε0 hε1
  intro x hx
  unfold hsList at hx
  obtain ⟨⟨S, S''⟩, hp, rfl⟩ := List.mem_map.mp hx
  have hp' : (S, S'') ∈ hsPairs k ε R₁ R₂ H := Finset.mem_toList.mp hp
  obtain ⟨⟨-, hcl1, hGne⟩, hS''hi, hcl2, hOutNe⟩ :=
    (HGPart_mem_pairs k ε R₁ R₂ H S S'').mp hp'
  have hGnon : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
    Finset.nonempty_iff_ne_empty.mpr (fun h => hGne (h ▸ hE))
  obtain ⟨hv2, hst2⟩ := HGPart_stage2 k ε hΔ1 R₂ hR₂ (hsG k R₁ H S) hGnon
  have hfp2 := (HGDegRule_run (hsDelta k ε) hΔ1 R₂ hR₂ (hsG k R₁ H S) hGnon).2.2 S''
  have hdeg2 : ∀ v, v ∉ S'' → deg (hsRun2 k R₁ R₂ H S S'').2 v ≤ hsDelta k ε := by
    intro v hv
    have h := hfp2.2.2.1 v
    have hcl2' : (runN R₂ (hsG k R₁ H S) S'' (Fintype.card V)).1 = S'' := hcl2
    rw [hcl2'] at h
    exact h hv
  have hrun1 := HGPart_run1_card k ε hk hpos hPle H hH R₁ hR₁ S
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
    · show deg (hsOutH k R₁ R₂ H S S'') v ≤ hsDelta k ε
      rw [show deg (hsOutH k R₁ R₂ H S S'') v = 0 from HGPart_deg_image_zero _ S'' v hv]
      exact Nat.zero_le _
    · exact le_trans (HGPart_deg_image_le _ S'' v) (hdeg2 v hv)

end RingCSP.Sparse
