/-
Proof of `enc:exposure` (iii) (realisation) (Paper II, Appendix A): `EncExposureIII`, and the
general form `realise` (a tree with positive masses; no degree, priority or pin hypotheses), used
by `enc:assembly-fixed`. Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6ExpoClaim

namespace PaperII.Batch6.Exposure3

open PaperII.Batch6 Expo CentroidsProof ExpoBase ExpoClaim

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {X : Cand n}
  {Ps : Fin n → Finset (Fin n)} {Be : ℕ}

lemma Ps_single (hs : Setting F T X Ps) {h : Fin n} (hh : h ∈ X.hosts) (hc : (Ps h).card = 1) :
    Ps h = {h} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  have := host_mem hs hh; rw [ha] at this ⊢; rw [Finset.mem_singleton.mp this]

lemma cover (hs : Setting F T X Ps) : X.hosts.biUnion Ps = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨_, (pH_spec hs v).1, (pH_spec hs v).2⟩

/-- Every recursion set is the union of the sets of a passing set of hosts. -/
lemma recSet_union (hs : Setting F T X Ps) (hE2 : X.E2 Be)
    (hexp : ∀ h ∈ X.hosts, X.exposed h = true → (Ps h).card = 1) {S : Finset (Fin n)}
    (hS : RecSet F T Be S) : ∃ H ⊆ X.hosts, X.Passes Be H ∧ S = H.biUnion Ps := by
  induction hS with
  | root => exact ⟨X.hosts, subset_rfl, hE2, (cover hs).symm⟩
  | @sub S c y hSR hm hc hy ih =>
    obtain ⟨H, hH, hP, rfl⟩ := ih
    cases hP with
    | @small h hmh _ =>
      exfalso
      rw [Finset.singleton_biUnion, hs.mass h (hH (Finset.mem_singleton_self h))] at hm
      omega
    | @big _ c0 hmH hcp hmin hrest =>
      have hc0H : c0 ∈ H := hcp.1
      have hPc0 := Ps_single hs (hH hc0H) (hexp c0 (hH hc0H) hcp.2.1)
      have hlc0 := (claim hs hH hc0H hPc0 hcp.2.1 (recSet_subtree hs.h0 hSR)).mp hcp
      have := lc_unique F T hlc0 hc; subst this
      have hHe : H.erase c0 ⊆ X.hosts := (Finset.erase_subset _ _).trans hH
      have hyU : y ∈ (H.erase c0).biUnion Ps := by rw [union_erase hs hH (hH hc0H) hPc0]; exact hy
      have hy' := pH_mem_of_union hs hHe hyU
      refine ⟨comp X.quot (H.erase c0) (partHost X.hosts Ps y), (comp_subset _ _ _).trans hHe,
        hrest _ hy', ?_⟩
      rw [comp_quot_union hs hHe hy' (pH_spec hs y).2, union_erase hs hH (hH hc0H) hPc0]

/-- Every host of a passing set whose union is a recursion set has a piece as its set. -/
lemma passes_pieces (hs : Setting F T X Ps)
    (hexp : ∀ h ∈ X.hosts, X.exposed h = true → (Ps h).card = 1) {H : Finset (Fin n)}
    (hP : X.Passes Be H) : H ⊆ X.hosts → RecSet F T Be (H.biUnion Ps) → ∀ h ∈ H,
      (X.exposed h = true → ExposedPiece F T Be (Ps h)) ∧
      (X.exposed h = false → SmallPiece F T Be (Ps h)) := by
  induction hP with
  | @small h hmh hexf =>
    intro hH hR h' hh'
    rw [Finset.mem_singleton.mp hh']
    rw [Finset.singleton_biUnion] at hR
    refine ⟨fun he => by rw [hexf] at he; exact absurd he Bool.false_ne_true, fun _ => ⟨hR, ?_⟩⟩
    rw [hs.mass h (hH (Finset.mem_singleton_self h))]; exact hmh
  | @big H c hmH hcp hmin hrest ih =>
    intro hH hR h hh
    have hcH : c ∈ H := hcp.1
    have hPc := Ps_single hs (hH hcH) (hexp c (hH hcH) hcp.2.1)
    have hlc := (claim hs hH hcH hPc hcp.2.1 (recSet_subtree hs.h0 hR)).mp hcp
    have hmS : Be < F.massOf (H.biUnion Ps) := by rw [← mass_union hs hH]; exact hmH
    by_cases hhc : h = c
    · subst hhc
      refine ⟨fun _ => ⟨_, h, hR, hmS, hlc, hPc⟩, fun he => ?_⟩
      rw [hcp.2.1] at he; exact absurd he (by decide)
    · have hhe : h ∈ H.erase c := Finset.mem_erase.mpr ⟨hhc, hh⟩
      have hHe : H.erase c ⊆ X.hosts := (Finset.erase_subset _ _).trans hH
      have hhS : h ∈ (H.biUnion Ps).erase c := by
        rw [← union_erase hs hH (hH hcH) hPc]
        exact Finset.mem_biUnion.mpr ⟨h, hhe, host_mem hs (hH hh)⟩
      have hR' := RecSet.sub hR hmS hlc hhS
      rw [← union_erase hs hH (hH hcH) hPc, ← comp_quot_union hs hHe hhe (host_mem hs (hH hh))]
        at hR'
      exact ih h hhe ((comp_subset _ _ _).trans hHe) hR' h (self_mem_comp _ _ hhe)

/-- **Realisation**, in general form. -/
theorem realise (hs : Setting F T X Ps) (hE2 : X.E2 Be)
    (hexp : ∀ h ∈ X.hosts, X.exposed h = true → (Ps h).card = 1) (D : ℕ) :
    (∀ h ∈ X.hosts, IsPiece F T Be (Ps h) ∧ (ExposedPiece F T Be (Ps h) ↔ X.exposed h = true)) ∧
      X.AgreeCore (extData F T Be D) := by
  have h0 := hs.h0
  have hpc := passes_pieces hs hexp hE2 subset_rfl (by rw [cover hs]; exact RecSet.root)
  have hpiece : ∀ h ∈ X.hosts, IsPiece F T Be (Ps h) ∧
      (ExposedPiece F T Be (Ps h) ↔ X.exposed h = true) := by
    intro h hh
    obtain ⟨h1, h2⟩ := hpc h hh
    cases he : X.exposed h
    · have := h2 he
      exact ⟨Or.inl this, ⟨fun hE => absurd this (exposed_not_small h0 hE), fun h => absurd h
        Bool.false_ne_true⟩⟩
    · have := h1 he
      exact ⟨Or.inr this, ⟨fun _ => rfl, fun _ => this⟩⟩
  have hpO : ∀ v, pieceOf F T Be v = Ps (partHost X.hosts Ps v) := fun v =>
    pieceOf_eq h0 (hpiece _ (pH_spec hs v).1).1 (pH_spec hs v).2
  have hhO : ∀ v, hostOf F T Be v = partHost X.hosts Ps v := fun v =>
    hostOf_eq h0 (hpiece _ (pH_spec hs v).1).1 (pH_spec hs v).2 (hs.lc _ (pH_spec hs v).1)
  have hpOh : ∀ h ∈ X.hosts, pieceOf F T Be h = Ps h := fun h hh => by
    rw [hpO, pH_host hs hh]
  refine ⟨hpiece, ?_, ?_, ?_⟩
  · ext h
    simp only [extData, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hh; exact ⟨Ps h, (hpiece h hh).1, hs.lc h hh⟩
    · rintro ⟨P, hP, hlc⟩
      have hhP := lc_mem F T hlc
      have hq := (pH_spec hs h).1
      have hPe : P = Ps (partHost X.hosts Ps h) :=
        piece_unique h0 hP (hpiece _ hq).1 hhP (pH_spec hs h).2
      rw [hPe] at hlc
      rw [lc_unique F T hlc (hs.lc _ hq)]; exact hq
  · intro h hh
    refine ⟨?_, ?_⟩
    · show X.hmass h = F.massOf (pieceOf F T Be h)
      rw [hpOh h hh, hs.mass h hh]
    · show X.exposed h = decide (ExposedPiece F T Be (pieceOf F T Be h))
      rw [hpOh h hh]
      have := (hpiece h hh).2
      cases he : X.exposed h
      · rw [he] at this; simp only [Bool.false_eq_true, iff_false] at this; simp [this]
      · rw [he] at this; simp only [iff_true] at this; simp [this]
  · rw [hs.cuts]
    unfold cutsOfParts extData
    simp only
    have hfil : (Finset.univ.filter fun e : Fin n × Fin n =>
        e.1 < e.2 ∧ T.Adj e.1 e.2 ∧ partHost X.hosts Ps e.1 ≠ partHost X.hosts Ps e.2) =
        Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ IsCut F T Be e.1 e.2 := by
      apply Finset.filter_congr
      intro e _
      unfold IsCut
      rw [hpO e.1, hpO e.2]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun he => h3 (Ps_inj hs (pH_spec hs _).1
          (pH_spec hs _).1 he)⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun he => h3 (by rw [he])⟩
    rw [hfil]
    apply Finset.image_congr
    intro e _
    simp only [hhO]

/-- **enc:exposure (iii)**. -/
theorem encExposureIII : EncExposureIII := by
  intro n F T D Be hHyp _ X Ps _ hE2 hpart hPs hcuts
  have hs : Setting F T X Ps :=
    { h0 := ⟨hHyp.1, hHyp.2.2.1⟩
      part := hpart
      sub := fun h hh => (hPs h hh).1
      mass := fun h hh => (hPs h hh).2.1
      lc := fun h hh => (hPs h hh).2.2.1
      cuts := hcuts }
  exact realise hs hE2 (fun h hh => (hPs h hh).2.2.2) D

end PaperII.Batch6.Exposure3

#print axioms PaperII.Batch6.Exposure3.encExposureIII
