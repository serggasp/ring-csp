module

public import RingCSP.Sparse3.HDefs
public import RingCSP.Sparse.HGPart

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Helpers (prefix `HGPairs_`) -/

theorem HGPairs_stage1 (k : ℕ) (hk : 2 ≤ k) (p : ℚ) (hp0 : 0 < p)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (H : Hyp V)
    (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k) :
    R₁.Valid ∧ StopsWithin R₁ (hPlus k H) (hsT1 V k) :=
  ⟨CSRule_valid k p R₁ hR₁, CSSteps_stop k hk p hp0 R₁ hR₁ (hPlus k H) (HGPad_unif k hk H hH)⟩

theorem HGPairs_stage2 (k : ℕ) (Δ : ℕ) (hΔ : 1 ≤ Δ) (R₂ : QueryRule V) (hR₂ : IsDegRule Δ R₂)
    (G : Hyp V) (hG : ∀ E ∈ G, E.Nonempty) :
    R₂.Valid ∧ StopsWithin R₂ G (Fintype.card V) := by
  obtain ⟨hv, hst, -⟩ := HGDegRule_run Δ hΔ R₂ hR₂ G hG
  exact ⟨hv, hst⟩

theorem HGPairs_mem (k : ℕ) (p : ℚ) (Δ : ℕ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V)
    (H : Hyp V) (S : Finset (VP V k)) (S'' : Finset V) :
    (S, S'') ∈ hsPairsP k p Δ R₁ R₂ H ↔
      ((S.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * (p : ℝ) * Fintype.card (VP V k) ∧
        (hsRun1 k R₁ H S).1 = S ∧ ∅ ∉ hsG k R₁ H S) ∧
      (S'' ⊆ hsHiP k Δ R₁ H S ∧ (hsRun2 k R₁ R₂ H S S'').1 = S'' ∧
        ∅ ∉ hsOutH k R₁ R₂ H S S'') := by
  unfold hsPairsP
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

theorem HGPairs_entry (k : ℕ) (p : ℚ) (Δ : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (hΔ : 1 ≤ Δ)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule Δ R₂) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (S : Finset (VP V k)) (S'' : Finset V) (hpr : (S, S'') ∈ hsPairsP k p Δ R₁ R₂ H)
    (I : Finset V) (hx1 : S.toLeft ∪ S'' ⊆ I)
    (hx2 : IsIndep (hsOutH k R₁ R₂ H S S'') (I \ (S.toLeft ∪ S''))) :
    (hsRun1 k R₁ H S).1 = S ∧ S ⊆ withD k I ∧ IsIndep (hsRun1 k R₁ H S).2 (withD k I) ∧
      (hsRun2 k R₁ R₂ H S S'').1 = S'' ∧ S'' ⊆ I \ S.toLeft ∧
      IsIndep (hsRun2 k R₁ R₂ H S S'').2 (I \ S.toLeft) ∧ ∅ ∉ hsG k R₁ H S := by
  obtain ⟨⟨-, hcl1, hGne⟩, hS''hi, hcl2, -⟩ := (HGPairs_mem k p Δ R₁ R₂ H S S'').mp hpr
  have hGnon : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
    Finset.nonempty_iff_ne_empty.mpr (fun h => hGne (h ▸ hE))
  obtain ⟨hv2, hst2⟩ := HGPairs_stage2 k Δ hΔ R₂ hR₂ (hsG k R₁ H S) hGnon
  have hSl : S.toLeft ⊆ I := fun x hx => hx1 (Finset.mem_union_left _ hx)
  have hS''I : S'' ⊆ I := fun x hx => hx1 (Finset.mem_union_right _ hx)
  have hdisj : ∀ v ∈ S'', v ∉ S.toLeft := by
    intro v hv hvS
    have h1 : Δ < deg (hsG k R₁ H S) v := (Finset.mem_filter.mp (hS''hi hv)).2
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

theorem HGPairs_uniq (k : ℕ) (p : ℚ) (Δ : ℕ) (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / (8 * (k : ℚ) ^ 2)) (hΔ : 1 ≤ Δ)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k p R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule Δ R₂) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (x y : Finset (VP V k) × Finset V) (hx : x ∈ hsPairsP k p Δ R₁ R₂ H)
    (hy : y ∈ hsPairsP k p Δ R₁ R₂ H) (I : Finset V)
    (hx1 : x.1.toLeft ∪ x.2 ⊆ I)
    (hx2 : IsIndep (hsOutH k R₁ R₂ H x.1 x.2) (I \ (x.1.toLeft ∪ x.2)))
    (hy1 : y.1.toLeft ∪ y.2 ⊆ I)
    (hy2 : IsIndep (hsOutH k R₁ R₂ H y.1 y.2) (I \ (y.1.toLeft ∪ y.2))) :
    x = y := by
  obtain ⟨S, S''⟩ := x
  obtain ⟨T, T''⟩ := y
  obtain ⟨hcl1p, hsubp, hindp, hcl2p, hsubp2, hindp2, hGp⟩ :=
    HGPairs_entry k p Δ hk hp0 hp hΔ R₁ hR₁ R₂ hR₂ H hH S S'' hx I hx1 hx2
  obtain ⟨hcl1q, hsubq, hindq, hcl2q, hsubq2, hindq2, -⟩ :=
    HGPairs_entry k p Δ hk hp0 hp hΔ R₁ hR₁ R₂ hR₂ H hH T T'' hy I hy1 hy2
  obtain ⟨hvalid, hstop⟩ := HGPairs_stage1 k hk p hp0 R₁ hR₁ H hH
  have hGnon : ∀ E ∈ hsG k R₁ H S, E.Nonempty := fun E hE =>
    Finset.nonempty_iff_ne_empty.mpr (fun h => hGp (h ▸ hE))
  obtain ⟨hv2, hst2⟩ := HGPairs_stage2 k Δ hΔ R₂ hR₂ (hsG k R₁ H S) hGnon
  have hST : S = T :=
    (lem_partition (V := VP V k) R₁ (hPlus k H) (hsT1 V k) hvalid hstop).2.1 (withD k I) S T
      hcl1p hsubp hindp hcl1q hsubq hindq
  rw [← hST] at hcl2q hsubq2 hindq2
  have hS'' : S'' = T'' :=
    (lem_partition (V := V) R₂ (hsG k R₁ H S) (Fintype.card V) hv2 hst2).2.1 (I \ S.toLeft) S'' T''
      hcl2p hsubp2 hindp2 hcl2q hsubq2 hindq2
  rw [hST, hS'']

end RingCSP.Sparse3
