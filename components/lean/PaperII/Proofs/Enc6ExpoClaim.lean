/-
The claim in the proof of `enc:exposure` (ii), (iii) (Paper II, Appendix A): for sets `Π_h`
partitioning the vertices into subtrees whose crossing edges are the cut records of a candidate,
components of the quotient correspond to components of `T`, and an exposed host has the centroid
property exactly if it is the least centroid. Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6ExpoBase

namespace PaperII.Batch6.ExpoClaim

open PaperII.Batch6 Expo CentroidsProof ExpoBase

open Classical

variable {n : ℕ} (F : Frame n) (T : SimpleGraph (Fin n))

/-- The setting of the claim: sets `Ps h` for the hosts `h` of `X`, partitioning the vertices into
subtrees with the masses of the hosts and least centroids the hosts, and the cut records of `X`
are the edges of `T` between distinct sets. -/
structure Setting (X : Cand n) (Ps : Fin n → Finset (Fin n)) : Prop where
  h0 : H0 F T
  part : ∀ v, ∃! h, h ∈ X.hosts ∧ v ∈ Ps h
  sub : ∀ h ∈ X.hosts, IsSubtree T (Ps h)
  mass : ∀ h ∈ X.hosts, F.massOf (Ps h) = X.hmass h
  lc : ∀ h ∈ X.hosts, IsLC F T (Ps h) h
  cuts : X.cuts = cutsOfParts F T X.hosts Ps

variable {F T} {X : Cand n} {Ps : Fin n → Finset (Fin n)}

section

variable (hs : Setting F T X Ps)
include hs

lemma pH_spec (v : Fin n) : partHost X.hosts Ps v ∈ X.hosts ∧ v ∈ Ps (partHost X.hosts Ps v) := by
  have hex : ∃ h ∈ X.hosts, v ∈ Ps h := by
    obtain ⟨h, hh, _⟩ := hs.part v; exact ⟨h, hh⟩
  unfold partHost; rw [dif_pos hex]; exact hex.choose_spec

lemma pH_eq {v h : Fin n} (hh : h ∈ X.hosts) (hv : v ∈ Ps h) : partHost X.hosts Ps v = h :=
  (hs.part v).unique (pH_spec hs v) ⟨hh, hv⟩

lemma host_mem {h : Fin n} (hh : h ∈ X.hosts) : h ∈ Ps h := lc_mem F T (hs.lc h hh)

lemma pH_host {h : Fin n} (hh : h ∈ X.hosts) : partHost X.hosts Ps h = h :=
  pH_eq hs hh (host_mem hs hh)

lemma Ps_disj {h h' : Fin n} (hh : h ∈ X.hosts) (hh' : h' ∈ X.hosts) (hne : h ≠ h') :
    Disjoint (Ps h) (Ps h') :=
  Finset.disjoint_left.mpr fun _ hv hv' => hne ((pH_eq hs hh hv).symm.trans (pH_eq hs hh' hv'))

lemma Ps_inj {h h' : Fin n} (hh : h ∈ X.hosts) (hh' : h' ∈ X.hosts) (he : Ps h = Ps h') :
    h = h' := by
  have := host_mem hs hh; rw [he] at this; exact ((pH_eq hs hh' this).symm.trans (pH_host hs hh)).symm

lemma mem_cuts {e : CutRec n} : e ∈ X.cuts ↔ ∃ u v, u < v ∧ T.Adj u v ∧
    partHost X.hosts Ps u ≠ partHost X.hosts Ps v ∧
    e = ⟨F.prio s(u, v), u, v, partHost X.hosts Ps u, partHost X.hosts Ps v⟩ := by
  rw [hs.cuts]; unfold cutsOfParts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨u, v, h1, h2, h3, rfl⟩
  · rintro ⟨u, v, h1, h2, h3, rfl⟩; exact ⟨(u, v), ⟨h1, h2, h3⟩, rfl⟩

lemma quot_adj {h h' : Fin n} : X.quot.Adj h h' ↔ h ≠ h' ∧ ∃ u v, T.Adj u v ∧
    partHost X.hosts Ps u = h ∧ partHost X.hosts Ps v = h' := by
  unfold Cand.quot; rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩⟩
    · obtain ⟨u, v, -, hadj, -, rfl⟩ := (mem_cuts hs).mp he
      exact ⟨hne, u, v, hadj, h1, h2⟩
    · obtain ⟨u, v, -, hadj, -, rfl⟩ := (mem_cuts hs).mp he
      exact ⟨hne, v, u, hadj.symm, h2, h1⟩
  · rintro ⟨hne, u, v, hadj, rfl, rfl⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
    · exact Or.inl ⟨_, (mem_cuts hs).mpr ⟨u, v, hlt, hadj, hne, rfl⟩, rfl, rfl⟩
    · exact Or.inr ⟨_, (mem_cuts hs).mpr ⟨v, u, hlt, hadj.symm, hne.symm, rfl⟩, rfl, rfl⟩

lemma pH_mem_of_union {H : Finset (Fin n)} (hH : H ⊆ X.hosts) {a : Fin n}
    (ha : a ∈ H.biUnion Ps) : partHost X.hosts Ps a ∈ H := by
  obtain ⟨h, hh, hah⟩ := Finset.mem_biUnion.mp ha
  rw [pH_eq hs (hH hh) hah]; exact hh

lemma reach_fwd {H : Finset (Fin n)} (hH : H ⊆ X.hosts) {h h' : Fin n}
    (hR : (restr X.quot H).Reachable h h') (hh : h ∈ H) :
    ∀ a ∈ Ps h, ∀ b ∈ Ps h', (restr T (H.biUnion Ps)).Reachable a b := by
  obtain ⟨p⟩ := hR
  induction p with
  | nil =>
    intro a ha b hb
    exact ((hs.sub _ (hH hh)).2 a ha b hb).mono (restr_mono T (Finset.subset_biUnion_of_mem Ps hh))
  | @cons h h1 h' hadj p ih =>
    intro a ha b hb
    have hadj' := (restr_adj _ _ _ _).mp hadj
    obtain ⟨-, u, v, huv, hu, hv⟩ := (quot_adj hs).mp hadj'.1
    have huP : u ∈ Ps h := hu ▸ (pH_spec hs u).2
    have hvP : v ∈ Ps h1 := hv ▸ (pH_spec hs v).2
    have r1 : (restr T (H.biUnion Ps)).Reachable a u :=
      ((hs.sub _ (hH hh)).2 a ha u huP).mono (restr_mono T (Finset.subset_biUnion_of_mem Ps hh))
    have r2 : (restr T (H.biUnion Ps)).Reachable u v := by
      apply SimpleGraph.Adj.reachable
      rw [restr_adj]
      exact ⟨huv, Finset.mem_biUnion.mpr ⟨h, hh, huP⟩,
        Finset.mem_biUnion.mpr ⟨h1, hadj'.2.2, hvP⟩⟩
    exact r1.trans (r2.trans (ih hadj'.2.2 v hvP b hb))

lemma reach_bwd {H : Finset (Fin n)} (hH : H ⊆ X.hosts) {a b : Fin n}
    (hR : (restr T (H.biUnion Ps)).Reachable a b) (ha : a ∈ H.biUnion Ps) :
    (restr X.quot H).Reachable (partHost X.hosts Ps a) (partHost X.hosts Ps b) := by
  obtain ⟨p⟩ := hR
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a a1 b hadj p ih =>
    have hadj' := (restr_adj _ _ _ _).mp hadj
    refine SimpleGraph.Reachable.trans ?_ (ih hadj'.2.2)
    by_cases he : partHost X.hosts Ps a = partHost X.hosts Ps a1
    · rw [he]
    · apply SimpleGraph.Adj.reachable
      rw [restr_adj]
      exact ⟨(quot_adj hs).mpr ⟨he, a, a1, hadj'.1, rfl, rfl⟩, pH_mem_of_union hs hH hadj'.2.1,
        pH_mem_of_union hs hH hadj'.2.2⟩

lemma comp_quot_union {H : Finset (Fin n)} (hH : H ⊆ X.hosts) {h a : Fin n} (hh : h ∈ H)
    (ha : a ∈ Ps h) : (comp X.quot H h).biUnion Ps = comp T (H.biUnion Ps) a := by
  have haU : a ∈ H.biUnion Ps := Finset.mem_biUnion.mpr ⟨h, hh, ha⟩
  ext z
  rw [Finset.mem_biUnion, mem_comp]
  constructor
  · rintro ⟨h', hh', hz⟩
    rw [mem_comp] at hh'
    exact ⟨haU, reach_fwd hs hH hh'.2 hh a ha z hz⟩
  · rintro ⟨-, hR⟩
    have := reach_bwd hs hH hR haU
    rw [pH_eq hs (hH hh) ha] at this
    exact ⟨partHost X.hosts Ps z, (mem_comp _ _ _ _).mpr ⟨hh, this⟩, (pH_spec hs z).2⟩

lemma mass_union {H : Finset (Fin n)} (hH : H ⊆ X.hosts) :
    X.massOf H = F.massOf (H.biUnion Ps) := by
  unfold Cand.massOf Frame.massOf
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun h hh => (hs.mass h (hH hh)).symm
  · intro h hh h' hh' hne
    exact Ps_disj hs (hH hh) (hH hh') hne

lemma union_erase {H : Finset (Fin n)} (hH : H ⊆ X.hosts) {c : Fin n} (hcH : c ∈ X.hosts)
    (hPc : Ps c = {c}) :
    (H.erase c).biUnion Ps = (H.biUnion Ps).erase c := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨h, ⟨hne, hh⟩, hz⟩
    refine ⟨fun hzc => hne ?_, h, hh, hz⟩
    have hzc' : z ∈ Ps c := by rw [hPc, hzc]; exact Finset.mem_singleton_self c
    exact (pH_eq hs (hH hh) hz).symm.trans (pH_eq hs hcH hzc')
  · rintro ⟨hzc, h, hh, hz⟩
    refine ⟨h, ⟨fun hhc => hzc ?_, hh⟩, hz⟩
    subst hhc; rw [hPc] at hz; exact Finset.mem_singleton.mp hz

/-- **The claim.** -/
theorem claim {H : Finset (Fin n)} (hH : H ⊆ X.hosts) {c : Fin n} (hc : c ∈ H)
    (hPc : Ps c = {c}) (hexp : X.exposed c = true) (hS : IsSubtree T (H.biUnion Ps)) :
    X.CentroidProp H c ↔ IsLC F T (H.biUnion Ps) c := by
  set S := H.biUnion Ps with hSdef
  have hHe : H.erase c ⊆ X.hosts := (Finset.erase_subset _ _).trans hH
  have hUe : (H.erase c).biUnion Ps = S.erase c := union_erase hs hH (hH hc) hPc
  have hcS : c ∈ S := Finset.mem_biUnion.mpr ⟨c, hc, hPc ▸ Finset.mem_singleton_self c⟩
  -- components correspond
  have hW : ∀ y ∈ H.erase c, ∀ a ∈ Ps y,
      (comp X.quot (H.erase c) y).biUnion Ps = comp T (S.erase c) a := by
    intro y hy a ha
    rw [comp_quot_union hs hHe hy ha, hUe]
  have hWm : ∀ y ∈ H.erase c, ∀ a ∈ Ps y,
      X.massOf (comp X.quot (H.erase c) y) = F.massOf (comp T (S.erase c) a) := by
    intro y hy a ha
    rw [mass_union hs ((comp_subset _ _ _).trans hHe), hW y hy a ha]
  have hpz : ∀ z ∈ S.erase c, partHost X.hosts Ps z ∈ H.erase c := by
    intro z hz
    rw [← hUe] at hz
    exact pH_mem_of_union hs hHe hz
  have hmS : X.massOf H = F.massOf S := mass_union hs hH
  have cent := encCentroidsM n F T (hs.h0.tree) (hs.h0.pos) S hS
  constructor
  · rintro ⟨-, -, hcp⟩
    have hcen : IsCentroid F T S c := by
      refine ⟨hcS, fun z hz => ?_⟩
      have := (hcp _ (hpz z hz)).1
      rwa [hWm _ (hpz z hz) z (pH_spec hs z).2, hmS] at this
    refine ⟨hcen, fun c' hc' => ?_⟩
    rcases ((cent.2 c hcen).1 c').mp hc' with rfl | ⟨y, hy, hhalf, hc'y, hadj⟩
    · exact le_rfl
    · set y' := partHost X.hosts Ps y
      have hy' := hpz y hy
      have hcomp := hW y' hy' y (pH_spec hs y).2
      have hhalf' : 2 * X.massOf (comp X.quot (H.erase c) y') = X.massOf H := by
        rw [hWm y' hy' y (pH_spec hs y).2, hmS]; exact hhalf
      have hcond := (hcp y' hy').2 hhalf'
      have hc'W : partHost X.hosts Ps c' ∈ comp X.quot (H.erase c) y' := by
        rw [← hcomp] at hc'y
        obtain ⟨h, hh, hch⟩ := Finset.mem_biUnion.mp hc'y
        rw [pH_eq hs (hHe ((comp_subset _ _ _) hh)) hch]; exact hh
      have hpc : partHost X.hosts Ps c = c := pH_host hs (hH hc)
      have hne : partHost X.hosts Ps c' ≠ partHost X.hosts Ps c := by
        rw [hpc]; intro he
        have := (comp_subset _ _ _) hc'W; rw [he] at this; simp at this
      rcases lt_or_gt_of_ne hadj.ne with hlt | hlt
      · exact hlt.le
      · exfalso
        have he := (mem_cuts hs).mpr ⟨c', c, hlt, hadj.symm, hne, rfl⟩
        have := (hcond _ he).2 hpc hc'W
        exact lt_asymm hlt this
  · intro hlc
    refine ⟨hc, hexp, fun y hy => ⟨?_, fun heq e he => ?_⟩⟩
    · have hyS : y ∈ S.erase c := by
        rw [← hUe]; exact Finset.mem_biUnion.mpr ⟨y, hy, host_mem hs (hHe hy)⟩
      rw [hWm y hy y (host_mem hs (hHe hy)), hmS]
      exact hlc.1.2 y hyS
    · obtain ⟨u, v, huv, hadj, hne, rfl⟩ := (mem_cuts hs).mp he
      have hyS : y ∈ S.erase c := by
        rw [← hUe]; exact Finset.mem_biUnion.mpr ⟨y, hy, host_mem hs (hHe hy)⟩
      have heq' : 2 * F.massOf (comp T (S.erase c) y) = F.massOf S := by
        rw [← hWm y hy y (host_mem hs (hHe hy)), ← hmS]; exact heq
      have hcomp := hW y hy y (host_mem hs (hHe hy))
      constructor
      · intro hu _
        have : u ∈ Ps c := hu ▸ (pH_spec hs u).2
        rw [hPc, Finset.mem_singleton] at this
        subst this; exact huv
      · intro hv hu
        have hvc : v ∈ Ps c := hv ▸ (pH_spec hs v).2
        rw [hPc, Finset.mem_singleton] at hvc
        subst hvc
        have huW : u ∈ comp T (S.erase v) y := by
          rw [← hcomp]; exact Finset.mem_biUnion.mpr ⟨_, hu, (pH_spec hs u).2⟩
        have hcen : IsCentroid F T S u :=
          ((cent.2 v hlc.1).1 u).mpr (Or.inr ⟨y, hyS, heq', huW, hadj.symm⟩)
        have hle := hlc.2 u hcen
        have hne' : u ≠ v := (Finset.mem_erase.mp (comp_subset _ _ _ huW)).1
        exact lt_of_le_of_ne hle (Ne.symm hne')

end

end PaperII.Batch6.ExpoClaim
