import PaperII.Proofs.Enc7TreeC7
import PaperII.Proofs.Enc6Exposure5
import PaperII.Proofs.Enc7Kruskal

/-! **`enc:tree-part` (i)**: under (C5)-(C7), `T` is a spanning tree containing the copy edges,
`𝔛 = 𝔛(𝔣, T)`, `(𝔣, T)` is pin-consistent, every evaluation check holds with the names `ν_{T,e}`,
and `F_h = F_loc(Π_h)` at every host. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

section General

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ}

lemma labAbove_ext (hh : H0 F T) (D : ℕ) (θ : Cutoff) :
    labAbove (extData F T Be D).ExtEdge θ = extAbove F T Be θ := by
  ext u v
  unfold extAbove
  rw [Exposure4.labAbove_adj, Exposure4.labAbove_adj]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (⟨ℓ, hE, hA⟩ | ⟨ℓ, hE, hA⟩)
    · exact Or.inl ⟨ℓ, Exposure6.extData_extEdge hh D hE, hA⟩
    · exact Or.inr ⟨ℓ, Exposure6.extData_extEdge hh D hE, hA⟩
  · rintro (⟨ℓ, hE, hA⟩ | ⟨ℓ, hE, hA⟩)
    · rcases Exposure6.extEdge_extData hh D hE with h | h
      · exact Or.inl ⟨ℓ, h, hA⟩
      · exact Or.inr ⟨ℓ, h, hA⟩
    · rcases Exposure6.extEdge_extData hh D hE with h | h
      · exact Or.inr ⟨ℓ, h, hA⟩
      · exact Or.inl ⟨ℓ, h, hA⟩

lemma min'_congr' {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty) (h : A = B) :
    A.min' hA = B.min' hB := by subst h; rfl

end General

variable {x : RedInput} {C : ℕ}

/-- The name computed at a host is the name of the exposure (`enc:exposure` (v)). -/
lemma nuLoc_eq_nu {F : Frame (nV x)} {T : SimpleGraph (Fin (nV x))} (hh : H0 F T) {D : ℕ}
    {X : Expo.Cand (nV x)} (hcuts : X.cuts = (extData F T (Be x) D).cuts)
    (hcomps : X.comps = (extData F T (Be x) D).comps)
    {P : Finset (Fin (nV x))} (hP : IsPiece F T (Be x) P) {y : Fin (nV x)} (hy : y ∈ P)
    (θ : Cutoff) :
    nuLoc X F T P (terminalsOf F T (Be x) P) θ y = nu F T (Be x) θ y := by
  have hterms : X.terms = terminals F T (Be x) := by
    rw [← Exposure6.extData_terms_eq hh D]
    unfold Cand.terms; rw [hcuts]
  have hlab : labAbove X.ExtEdge θ = extAbove F T (Be x) θ := by
    rw [← labAbove_ext hh D θ]
    unfold Cand.ExtEdge; rw [hcuts, hcomps]
  obtain ⟨hno, hterm⟩ := (Exposure5.names hh θ).2.2 P y hP hy
  unfold nuLoc
  simp only [hterms, hlab]
  by_cases hY : (comp (Expo.above F T θ) P y ∩ terminalsOf F T (Be x) P).Nonempty
  · rw [dif_pos hY]
    set t := (comp (Expo.above F T θ) P y ∩ terminalsOf F T (Be x) P).min' hY
    have ht : t ∈ comp (Expo.above F T θ) P y ∩ terminalsOf F T (Be x) P := Finset.min'_mem _ _
    have htT : t ∈ terminals F T (Be x) := by
      simp only [terminals, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.1 (Finset.mem_inter.1 ht).2).2
    have hS : (gcomp (extAbove F T (Be x) θ) t ∩ terminals F T (Be x)).Nonempty :=
      ⟨t, Finset.mem_inter.2 ⟨(Exposure5.mem_gcomp _ _ _).2 (SimpleGraph.Reachable.refl _), htT⟩⟩
    rw [dif_pos hS]
    have h1 := hterm t ht
    unfold Expo.nu
    have hS' : (compTheta F T θ y ∩ terminals F T (Be x)).Nonempty := by rw [h1]; exact hS
    rw [dif_pos hS']
    exact min'_congr' _ _ h1.symm
  · rw [dif_neg hY]
    have hY0 : comp (Expo.above F T θ) P y ∩ terminalsOf F T (Be x) P = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 hY
    have hyY := self_mem_comp (Expo.above F T θ) P hy
    rw [dif_pos ⟨y, hyY⟩]
    have hc := hno hY0
    unfold Expo.nu
    have hn : ¬ (compTheta F T θ y ∩ terminals F T (Be x)).Nonempty := by
      rintro ⟨z, hz⟩
      rw [hc, Finset.mem_inter] at hz
      apply hY
      refine ⟨z, Finset.mem_inter.2 ⟨hz.1, Finset.mem_filter.2 ⟨comp_subset _ _ _ hz.1, ?_⟩⟩⟩
      simpa [terminals] using hz.2
    rw [dif_neg hn]
    exact min'_congr' _ _ hc.symm

lemma gr_gt_eq (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (j : ℕ) :
    gr x (gt 𝔣 T j) = Tgt (frame 𝔣) (gr x T) j := by
  ext u v
  unfold Tgt Expo.above
  rw [gr_adj_iff, SimpleGraph.fromRel_adj]
  simp only [gr_adj_iff, Above, gt, Finset.mem_filter]
  constructor
  · rintro ⟨hne, e, ⟨he, hw⟩, hends⟩
    refine ⟨hne, Or.inl ⟨⟨hne, e, he, hends⟩, ?_⟩⟩
    rw [frame_prio_ends 𝔣 hends]; simpa [prio, Prio.weight] using hw
  · rintro ⟨hne, ⟨⟨-, e, he, hends⟩, hw⟩ | ⟨⟨-, e, he, hends⟩, hw⟩⟩
    · rw [frame_prio_ends 𝔣 hends] at hw
      exact ⟨hne, e, ⟨he, by simpa [prio, Prio.weight] using hw⟩, hends⟩
    · have hends' : ends x e = (u, v) ∨ ends x e = (v, u) := hends.symm
      rw [Sym2.eq_swap, frame_prio_ends 𝔣 hends'] at hw
      exact ⟨hne, e, ⟨he, by simpa [prio, Prio.weight] using hw⟩, hends'⟩

lemma cand_ext {n : ℕ} {X Y : Expo.Cand n} (h1 : X.hosts = Y.hosts) (h2 : X.hmass = Y.hmass)
    (h3 : X.exposed = Y.exposed) (h4 : X.cuts = Y.cuts) (h5 : X.comps = Y.comps)
    (h6 : X.status = Y.status) : X = Y := by
  cases X; cases Y; simp_all

lemma normC_E3 {n : ℕ} (D : ℕ) (E : Expo.Cand n) : (normC D E).E3 D ↔ E.E3 D := by
  unfold Cand.E3
  have hg : ∀ j, (normC D E).extGt j = E.extGt j := fun j => rfl
  have ht : (normC D E).terms = E.terms := rfl
  simp only [hg, ht]
  refine forall₂_congr fun j hj => forall_congr' fun v => ?_
  rw [Exposure6.combine_congr _ (st' := fun t => E.status t j)]
  intro t htm
  simp only [normC]
  rw [Finset.mem_Icc] at hj
  rw [if_pos ⟨(Finset.mem_inter.1 htm).2, hj⟩]

variable {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C} {cp : Fin (nV x) → Comp x C}

/-- **`𝔛 = 𝔛(𝔣, T)`** under (C5)-(C7). -/
theorem X_eq_Xof (hX : X ∈ candSet x C) (hE : X.E (Be x) (D x C))
    (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp) :
    X = Xof (primData pr).1 (primData pr).2.1 := by
  obtain ⟨ht, hag, -, hout⟩ := sound_core hX hE hP hC hV
  set F := frame (primData pr).1 with hF
  set T := gr x (primData pr).2.1 with hT
  have hH : H0 F T := ⟨ht, fun _ => by simp [F, frame]⟩
  set E := extData F T (Be x) (D x C) with hEdef
  have hag' : X.AgreeCore E := hag
  obtain ⟨hfmt, hnorm1, hnorm2⟩ := candSet_spec hX
  have hhosts : ∀ h, h ∈ X.hosts ↔ hostOf F T (Be x) h = h := by
    intro h; rw [hag'.1]; exact Exposure2.hosts_mem hH _
  have hterms : X.terms = E.terms := by unfold Cand.terms; rw [hag'.2.2]
  have hcomps : X.comps = E.comps := by
    ext cr
    have key : ∀ h ∈ X.hosts, cr.host = h → (cr ∈ X.comps ↔ cr ∈ E.comps) := by
      intro h hh hcr
      have h1 := (c7_global hX hE hP hC hV hh).1
      rw [compTreeLoc_eq_ext hH (Be x) (D x C) ((hhosts h).1 hh)] at h1
      have := congrArg (fun s => cr ∈ s) h1
      simp only [Finset.mem_filter, hcr, and_true, eq_iff_iff] at this
      exact this.symm
    constructor
    · intro hcr
      exact (key _ (hfmt.2.2.2.1 cr hcr).1 rfl).1 hcr
    · intro hcr
      have hhost : cr.host ∈ X.hosts := by
        have hcr' := hcr
        simp only [E, extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hcr'
        obtain ⟨p, -, rfl⟩ := hcr'
        exact (hhosts _).2 (Exposure2.hostOf_hostOf hH p.1)
      exact (key _ hhost rfl).2 hcr
  apply cand_ext
  · exact hag'.1
  · funext h
    simp only [Xof, normC]
    by_cases hh : h ∈ X.hosts
    · rw [if_pos (hag'.1 ▸ hh)]; exact (hag'.2.1 h hh).1
    · rw [if_neg (hag'.1 ▸ hh)]; exact (hnorm1 h hh).1
  · funext h
    simp only [Xof, normC]
    by_cases hh : h ∈ X.hosts
    · rw [(hag'.2.1 h hh).2]
      have : h ∈ E.hosts := hag'.1 ▸ hh
      rw [decide_eq_true this, Bool.true_and]
    · rw [(hnorm1 h hh).2]
      have : h ∉ E.hosts := hag'.1 ▸ hh
      rw [decide_eq_false this, Bool.false_and]
  · exact hag'.2.2
  · exact hcomps
  · funext t j
    simp only [Xof, normC]
    by_cases htj : t ∈ X.terms ∧ 1 ≤ j ∧ j ≤ D x C
    · rw [if_pos (hterms ▸ htj)]
      have htE : t ∈ E.terms := hterms ▸ htj.1
      have hterm : IsTerminal F T (Be x) t := (Exposure6.extData_terms hH _ t).1 htE
      rw [Exposure6.extData_status hH _ hterm (Finset.mem_Icc.2 htj.2)]
      -- a host at which `t` is a terminal
      obtain ⟨h, hh, htm⟩ : ∃ h ∈ X.hosts, t ∈ termsAt X h := by
        have := htj.1
        simp only [Cand.terms, Finset.mem_union, Finset.mem_image] at this
        rcases this with ⟨cr, hcr, rfl⟩ | ⟨cr, hcr, rfl⟩
        · refine ⟨cr.hu, (hE.1.2.1 cr hcr).1, ?_⟩
          simp only [termsAt, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          exact Or.inl ⟨cr, ⟨hcr, rfl⟩, rfl⟩
        · refine ⟨cr.hv, (hE.1.2.1 cr hcr).2, ?_⟩
          simp only [termsAt, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          exact Or.inr ⟨cr, ⟨hcr, rfl⟩, rfl⟩
      rw [termsAt_eq hH hag' hh] at htm
      have h2 := (c7_global hX hE hP hC hV hh).2.1 t htm j (Finset.mem_Icc.2 htj.2)
      rw [← h2]
      unfold termStatus
      rw [pieceOf_eq hH (pieceOf_spec hH _ h).1 (Finset.mem_filter.1 htm).1]
    · rw [if_neg (hterms ▸ htj)]
      exact hnorm2 t j htj

/-- **`enc:tree-part` (i)** for primary and computed fields. -/
theorem part_i (hX : X ∈ candSet x C) (hE : X.E (Be x) (D x C))
    (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp) :
    let d := primData pr
    d.2.1 ∈ STC x ∧ X = Xof d.1 d.2.1 ∧ PinCons d.1 d.2.1 ∧
      (∀ e ∉ d.2.1, ∀ cd, d.2.2 e = some cd →
        cd.1.check (wν x) (νF x C d.1 d.2.1 e (ends x e).1) ∧
        cd.1.check (wν x) (νF x C d.1 d.2.1 e (ends x e).2)) ∧
      ∀ h ∈ X.hosts, ((cp h).Fv : ℕ) = Expo.Floc (frame d.1) (gr x d.2.1) (Be x) (D x C)
        (Expo.pieceOf (frame d.1) (gr x d.2.1) (Be x) h) := by
  intro d
  obtain ⟨ht, hag, -, -⟩ := sound_core hX hE hP hC hV
  set F := frame (primData pr).1 with hF
  set T := gr x (primData pr).2.1 with hT
  have hH : H0 F T := ⟨ht, fun _ => by simp [F, frame]⟩
  have hXeq := X_eq_Xof hX hE hP hC hV
  have hhosts : ∀ h, h ∈ X.hosts ↔ hostOf F T (Be x) h = h := by
    intro h; rw [hag.1]; exact Exposure2.hosts_mem hH _
  -- every vertex lies in the piece of a host of `𝔛`
  have hpiece : ∀ y, hostOf F T (Be x) y ∈ X.hosts ∧
      pieceOf F T (Be x) (hostOf F T (Be x) y) = pieceOf F T (Be x) y :=
    fun y => ⟨(hhosts _).2 (Exposure2.hostOf_hostOf hH y), Exposure2.pieceOf_hostOf hH y⟩
  have hcuts : X.cuts = (extData F T (Be x) (D x C)).cuts := by
    conv_lhs => rw [hXeq]
    rfl
  have hcomps : X.comps = (extData F T (Be x) (D x C)).comps := by
    conv_lhs => rw [hXeq]
    rfl
  refine ⟨?_, hXeq, ?_, ?_, fun h hh => (c7_global hX hE hP hC hV hh).2.2.2.1⟩
  · simp only [STC, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun e he => ?_, ht, card_of_tree _ ht⟩
    simp only [copyEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [d, primData, he]
  · -- pin-consistency, by `enc:exposure` (vi)
    have hVI := Exposure6.encExposureVI (nV x) F T (D x C) (Be x) (frameHyp _ ht) Be_pos'
    have hiff := hVI.2.1
    have hE3 : (extData F T (Be x) (D x C)).E3 (D x C) := by
      have := hE.2.2
      rw [hXeq] at this
      exact (normC_E3 _ _).1 this
    have hall := hiff.2 ⟨fun j hj Q hQ Y hY hYt => ?_, hE3⟩
    · intro j hj Y hY
      simp only [comps, Finset.mem_image, Finset.mem_univ, true_and] at hY
      obtain ⟨v, rfl⟩ := hY
      rw [gr_gt_eq]
      exact hall j hj v
    · obtain ⟨y, hyQ, rfl⟩ := Finset.mem_image.1 hY
      have hQ' : IsPiece F T (Be x) Q := (Finset.mem_filter.1 hQ).2
      have hQy : pieceOf F T (Be x) y = Q := pieceOf_eq hH hQ' hyQ
      obtain ⟨hh, hpe⟩ := hpiece y
      have h3 := (c7_global hX hE hP hC hV hh).2.2.1 j hj y
      rw [hpe, hQy] at h3
      exact h3 hyQ hYt
  · intro e he cd hcd
    have hnc : ¬ IsCopy x e := by
      intro hc; apply he; simp [d, primData, hc]
    have hcd' : (pr (ends x e).1).own.code = some cd := hcd
    have key : ∀ y, e ∈ edgesAt x y →
        cd.1.check (wν x) (νF x C d.1 d.2.1 e y) := by
      intro y hey
      obtain ⟨hh, hpe⟩ := hpiece y
      have h5 := (c7_global hX hE hP hC hV hh).2.2.2.2
      rw [hpe] at h5
      have := h5 y (pieceOf_spec hH _ y).2 e hey hnc he cd hcd'
      rw [nuLoc_eq_nu hH hcuts hcomps (pieceOf_spec hH _ y).1 (pieceOf_spec hH _ y).2] at this
      exact this
    exact ⟨key _ (mem_edgesAt_iff.2 (Or.inl rfl)), key _ (mem_edgesAt_iff.2 (Or.inr rfl))⟩

end PaperII.Batch7.Proofs.TreePart
