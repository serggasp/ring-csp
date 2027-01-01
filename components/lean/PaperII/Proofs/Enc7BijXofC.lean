import PaperII.Proofs.Enc7BijXofE
import PaperII.Proofs.Enc6Exposure1

/-! `enc:bijection-fixed`: `𝔛(𝔣, T)` is a candidate of the enumerated format (`candSet`), given that
the compressed trees are trees (`TreeClause`, proved separately). -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart PaperII.Batch6.Expo
open PaperII.Batch6.ExpoBase

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- A priority of the format of the candidates: weight at most `D + 1`, rank below `M_1`. -/
def PrioOK (C : ℕ) (p : Expo.Prio) : Prop := (ofLex p).1 ≤ D x C + 1 ∧ (ofLex p).2 < M1 x

lemma prioOK_edge (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) {a b : Fin (nV x)}
    (h : (gr x T).Adj a b) : PrioOK (x := x) C ((frame 𝔣).prio s(a, b)) := by
  obtain ⟨-, e, -, he⟩ := (gr_adj_iff T a b).1 h
  rw [frame_prio_ends 𝔣 he]
  simp only [PrioOK, prio, ofLex_toLex]
  refine ⟨?_, e.2⟩
  unfold weight
  split_ifs
  · exact le_rfl
  · unfold dn; have := (𝔣.j (itemOf x e ⟨by omega, by omega⟩)).2; omega
  · omega

lemma prioOK_cut (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) :
    ∀ cr ∈ (Xof 𝔣 T).cuts, PrioOK (x := x) C cr.prio := by
  intro cr hcr
  simp only [Xof, normC, extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hcr
  obtain ⟨⟨u, v⟩, ⟨-, hc, -⟩, rfl⟩ := hcr
  exact prioOK_edge 𝔣 T hc

lemma min?_mem' {α : Type*} [LinearOrder α] {l : List α} {a : α} (h : l.min? = some a) : a ∈ l :=
  List.min?_mem h

lemma prioOK_comp (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) :
    ∀ cr ∈ (Xof 𝔣 T).comps, PrioOK (x := x) C cr.label := by
  intro cr hcr
  simp only [Xof, normC, extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hcr
  obtain ⟨⟨u, v⟩, ⟨-, hex⟩, rfl⟩ := hcr
  simp only
  unfold compLabel
  rw [dif_pos hex]
  obtain ⟨-, -, p, -, -, -, hmin⟩ := hex.choose_spec
  have hm := min?_mem' hmin
  obtain ⟨z, hz, hzl⟩ := List.mem_map.1 hm
  rw [← hzl]
  induction z using Sym2.ind with
  | _ a b =>
    have hadj := p.adj_of_mem_edges hz
    rw [restr_adj] at hadj
    exact prioOK_edge 𝔣 T hadj.1

/-- The status as an element of `Fin 4` (inverse of `st4`). -/
def st4inv : Expo.Status → Fin 4
  | .none => 0
  | .bit false => 1
  | .bit true => 2
  | .conflict => 3

lemma st4_st4inv (s : Expo.Status) : st4 (st4inv s) = s := by
  rcases s with _ | b | _
  · rfl
  · cases b <;> rfl
  · rfl

/-- The raw record of a cut edge. -/
def rawCut (cr : Expo.CutRec (nV x)) (h : PrioOK (x := x) C cr.prio) :
    Fin (D x C + 2) × Fin (M1 x) × Fin (nV x) × Fin (nV x) × Fin (nV x) × Fin (nV x) :=
  (⟨(ofLex cr.prio).1, by have := h.1; omega⟩, ⟨(ofLex cr.prio).2, h.2⟩, cr.u, cr.v, cr.hu, cr.hv)

/-- The raw record of a compressed edge. -/
def rawComp (cr : Expo.CompRec (nV x)) (h : PrioOK (x := x) C cr.label) :
    Fin (nV x) × Fin (nV x) × Fin (nV x) × Fin (D x C + 2) × Fin (M1 x) :=
  (cr.host, cr.u, cr.v, ⟨(ofLex cr.label).1, by have := h.1; omega⟩, ⟨(ofLex cr.label).2, h.2⟩)

lemma hmass_le (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (h : Fin (nV x)) :
    (Xof 𝔣 T).hmass h ≤ nV x := by
  simp only [Xof, normC]
  split_ifs
  · simp only [extData]; rw [massOf_frame]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  · exact Nat.zero_le _

/-- The raw candidate of `𝔛(𝔣, T)`. -/
def rawXof (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) : RawCand x C :=
  ((Xof 𝔣 T).hosts, fun h => ⟨(Xof 𝔣 T).hmass h, Nat.lt_succ_of_le (hmass_le 𝔣 T h)⟩,
    (Xof 𝔣 T).exposed,
    (Xof 𝔣 T).cuts.attach.image (fun c => rawCut c.1 (prioOK_cut 𝔣 T c.1 c.2)),
    (Xof 𝔣 T).comps.attach.image (fun c => rawComp c.1 (prioOK_comp 𝔣 T c.1 c.2)),
    fun t j => st4inv ((Xof 𝔣 T).status t ((j : ℕ) + 1)))

lemma toCand_status (r : RawCand x C) (t : Fin (nV x)) (j : ℕ) :
    (toCand x C r).status t j = if h : t ∈ (toCand x C r).terms ∧ 1 ≤ j ∧ j ≤ D x C then
      st4 (r.2.2.2.2.2 t ⟨j - 1, by omega⟩) else .none := rfl

lemma toCand_hmass (r : RawCand x C) (h : Fin (nV x)) :
    (toCand x C r).hmass h = if h ∈ r.1 then (r.2.1 h : ℕ) else 0 := rfl

lemma toCand_rawXof (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) :
    toCand x C (rawXof 𝔣 T) = Xof 𝔣 T := by
  have hcuts : (toCand x C (rawXof 𝔣 T)).cuts = (Xof 𝔣 T).cuts := by
    simp only [toCand, rawXof, Finset.image_image]
    conv_rhs => rw [← Finset.attach_image_val (s := (Xof 𝔣 T).cuts)]
    refine Finset.image_congr fun c _ => ?_
    simp [rawCut]
  refine cand_ext rfl ?_ ?_ hcuts ?_ ?_
  · funext h
    rw [toCand_hmass]
    by_cases hh : h ∈ (Xof 𝔣 T).hosts
    · have hh' : h ∈ (rawXof 𝔣 T).1 := hh
      rw [if_pos hh']; rfl
    · have hh' : h ∉ (rawXof 𝔣 T).1 := hh
      rw [if_neg hh']
      simp only [Xof, normC] at hh ⊢
      rw [if_neg hh]
  · funext h
    simp only [toCand, rawXof]
    by_cases hh : h ∈ (Xof 𝔣 T).hosts
    · simp [hh]
    · simp only [Xof, normC] at hh ⊢
      simp [hh]
  · simp only [toCand, rawXof, Finset.image_image]
    conv_rhs => rw [← Finset.attach_image_val (s := (Xof 𝔣 T).comps)]
    refine Finset.image_congr fun c _ => ?_
    simp [rawComp]
  · funext t j
    have hterms : (toCand x C (rawXof 𝔣 T)).terms = (Xof 𝔣 T).terms := by
      unfold Cand.terms; rw [hcuts]
    rw [toCand_status (rawXof 𝔣 T) t j]
    by_cases h1 : t ∈ (Xof 𝔣 T).terms ∧ 1 ≤ j ∧ j ≤ D x C
    · have h1' : t ∈ (toCand x C (rawXof 𝔣 T)).terms ∧ 1 ≤ j ∧ j ≤ D x C := by
        rw [hterms]; exact h1
      rw [dif_pos h1']
      simp only [rawXof]
      rw [st4_st4inv, Nat.sub_add_cancel h1.2.1]
    · have h1' : ¬ (t ∈ (toCand x C (rawXof 𝔣 T)).terms ∧ 1 ≤ j ∧ j ≤ D x C) := by
        rw [hterms]; exact h1
      rw [dif_neg h1']
      simp only [Xof, normC]
      split_ifs with h2
      · exact absurd h2 h1
      · rfl

/-- The compressed tree at a host is a tree (on its vertices `V`), if the host has a terminal. -/
def TreeClause (X : Expo.Cand (nV x)) (h : Fin (nV x)) : Prop :=
  (termsAt X h).Nonempty →
    Asm.IsTreeOn (SimpleGraph.fromRel fun a b =>
        ∃ cr ∈ X.comps.filter (fun cr => cr.host = h), cr.u = a ∧ cr.v = b)
      (termsAt X h ∪ (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.u ∪
        (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.v)

lemma xof_agree (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) :
    (Xof 𝔣 T).AgreeCore (extData (frame 𝔣) (gr x T) (Be x) (D x C)) := by
  refine ⟨rfl, fun h hh => ⟨?_, ?_⟩, rfl⟩
  · simp only [Xof, normC]; exact if_pos hh
  · simp only [Xof, normC] at hh ⊢; simp [hh]

lemma mem_comps_xof {𝔣 : Fields x C} {T : Finset (Fin (M1 x))} (hT : T ∈ STC x)
    {cr : Expo.CompRec (nV x)} :
    cr ∈ (Xof 𝔣 T).comps ↔ ∃ u v ℓ, u < v ∧
      CompEdge (frame 𝔣) (gr x T) (Be x) (pieceOf (frame 𝔣) (gr x T) (Be x) u) u v ℓ ∧
      cr = ⟨hostOf (frame 𝔣) (gr x T) (Be x) u, u, v, ℓ⟩ := by
  have hc : (Xof 𝔣 T).comps = (extData (frame 𝔣) (gr x T) (Be x) (D x C)).comps := rfl
  rw [hc]
  simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨huv, ℓ, hℓ⟩, rfl⟩
    exact ⟨u, v, ℓ, huv, hℓ, by rw [Exposure6.compLabel_spec (h0_of 𝔣 hT) hℓ]⟩
  · rintro ⟨u, v, ℓ, huv, hℓ, rfl⟩
    exact ⟨(u, v), ⟨huv, ℓ, hℓ⟩, by rw [Exposure6.compLabel_spec (h0_of 𝔣 hT) hℓ]⟩

/-- **`𝔛(𝔣, T)` is of bounded format** (given the trees of `TreeClause`). -/
theorem boundedFmt_xof (𝔣 : Fields x C) {T : Finset (Fin (M1 x))} (hT : T ∈ STC x)
    (hTree : ∀ h ∈ (Xof 𝔣 T).hosts, TreeClause (Xof 𝔣 T) h) : BoundedFmt (Xof 𝔣 T) := by
  set F := frame 𝔣 with hFdef
  set G := gr x T with hGdef
  have hF := frameHyp 𝔣 (stc_tree hT)
  have hh : H0 F G := h0_of 𝔣 hT
  have hhosts : (Xof 𝔣 T).hosts = (extData F G (Be x) (D x C)).hosts := rfl
  have hcuts : (Xof 𝔣 T).cuts = (extData F G (Be x) (D x C)).cuts := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- number of hosts
    obtain ⟨K, hK⟩ := Exposure1.encExposureI
    obtain ⟨h1, h2, -⟩ := hK (nV x) F G (D x C) (Be x) 1 hF Be_pos' le_rfl
    have hM : F.massOf Finset.univ = nV x := by
      rw [hFdef, massOf_frame]; exact Finset.card_univ.trans (Fintype.card_fin _)
    rw [hM] at h1 h2
    rw [hhosts, Exposure2.hosts_card hh (D x C)]
    have hsplit : (pieces F G (Be x)).card ≤
        ((pieces F G (Be x)).filter (ExposedPiece F G (Be x))).card +
          ((pieces F G (Be x)).filter (SmallPiece F G (Be x))).card := by
      rw [← Finset.card_filter_add_card_filter_not (p := ExposedPiece F G (Be x))]
      refine Nat.add_le_add_left (Finset.card_le_card fun Q hQ => ?_) _
      simp only [Finset.mem_filter, pieces, Finset.mem_univ, true_and] at hQ ⊢
      rcases hQ.1 with hs | he
      · exact ⟨Or.inl hs, hs⟩
      · exact absurd he hQ.2
    have := Nat.mul_le_mul_left (Be x) hsplit
    rw [Nat.mul_add] at this
    rw [Nat.mul_comm]
    omega
  · -- cuts and hosts
    obtain ⟨h1, -, -⟩ := Exposure2.encExposureII (nV x) F G (D x C) (Be x) hF Be_pos'
    exact h1.2.2.2
  · intro cr hcr
    rw [hcuts] at hcr
    simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hcr
    obtain ⟨⟨u, v⟩, ⟨huv, -⟩, rfl⟩ := hcr
    exact huv
  · intro cr hcr
    obtain ⟨u, v, ℓ, huv, -, rfl⟩ := (mem_comps_xof hT).1 hcr
    refine ⟨?_, huv⟩
    rw [hhosts, Exposure2.hosts_mem hh]
    exact Exposure2.hostOf_hostOf hh u
  · intro cr hcr cr' hcr' h1 h2 h3
    obtain ⟨u, v, ℓ, -, hℓ, rfl⟩ := (mem_comps_xof hT).1 hcr
    obtain ⟨u', v', ℓ', -, hℓ', rfl⟩ := (mem_comps_xof hT).1 hcr'
    simp only at h2 h3
    subst h2 h3
    rw [Exposure6.compEdge_label hh hℓ hℓ']
  · intro h hhost
    have hTm := termsAt_eq hh (xof_agree 𝔣 T) hhost
    set P := pieceOf F G (Be x) h
    have hPpiece : IsPiece F G (Be x) P := (pieceOf_spec hh (Be x) h).1
    -- every compressed edge hosted at `h` joins vertices of the compressed tree of `P`
    have hE : ∀ cr ∈ (Xof 𝔣 T).comps.filter (fun cr => cr.host = h),
        cr.u ∈ compVerts F G (Be x) P ∧ cr.v ∈ compVerts F G (Be x) P := by
      intro cr hcr
      rw [Finset.mem_filter] at hcr
      obtain ⟨u, v, ℓ, -, hℓ, rfl⟩ := (mem_comps_xof hT).1 hcr.1
      have hhu : hostOf F G (Be x) u = h := hcr.2
      have hPu : pieceOf F G (Be x) u = P := by
        rw [← Exposure2.pieceOf_hostOf hh u, hhu]
      rw [hPu] at hℓ
      exact ⟨hℓ.1, hℓ.2.1⟩
    have hV : termsAt (Xof 𝔣 T) h ∪ ((Xof 𝔣 T).comps.filter fun cr => cr.host = h).image
        Expo.CompRec.u ∪ ((Xof 𝔣 T).comps.filter fun cr => cr.host = h).image Expo.CompRec.v ⊆
        compVerts F G (Be x) P := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_image] at hy
      rcases hy with (hy | ⟨cr, hcr, rfl⟩) | ⟨cr, hcr, rfl⟩
      · rw [hTm] at hy
        unfold compVerts; exact Finset.mem_union_left _ hy
      · exact (hE cr hcr).1
      · exact (hE cr hcr).2
    refine ⟨fun h0 => ?_, fun hne => ⟨hTree h hhost hne, ?_⟩⟩
    · rw [hTm] at h0
      have hcv := ExpoSteiner.compVerts_empty (F := F) (T := G) (Be := Be x) h0
      rw [Finset.eq_empty_iff_forall_notMem]
      intro cr hcr
      have := (hE cr hcr).1
      rw [hcv] at this
      exact Finset.notMem_empty _ this
    · have hne' : (terminalsOf F G (Be x) P).Nonempty := by rw [← hTm]; exact hne
      have hcard := ExpoSteiner.compVerts_card hh hF.2.1 hPpiece hne'
      have := Finset.card_le_card hV
      rw [hTm]
      rw [hTm] at this
      omega

/-- **`𝔛(𝔣, T) ∈ candSet`** (given the trees of `TreeClause`). -/
theorem xof_mem_candSet (𝔣 : Fields x C) {T : Finset (Fin (M1 x))} (hT : T ∈ STC x)
    (hTree : ∀ h ∈ (Xof 𝔣 T).hosts, TreeClause (Xof 𝔣 T) h) : Xof 𝔣 T ∈ candSet x C := by
  unfold candSet
  rw [Finset.mem_filter, Finset.mem_image]
  exact ⟨⟨rawXof 𝔣 T, Finset.mem_univ _, toCand_rawXof 𝔣 T⟩, boundedFmt_xof 𝔣 hT hTree⟩

end

end PaperII.Batch7.Proofs.Bij
