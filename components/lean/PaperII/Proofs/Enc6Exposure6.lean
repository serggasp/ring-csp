/-
Proof of `enc:exposure` (vi) (pins) (Paper II, Appendix A): `EncExposureVI`, with facts on the
exterior data (`extData`): its terminals, statuses and exterior graph.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6Exposure5

namespace PaperII.Batch6.Exposure6

open PaperII.Batch6 Expo CentroidsProof ExpoBase Exposure4 Exposure5 SimpleGraph

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ}

/-! ### Statuses -/

lemma hasF_ofFlags (f t : Bool) : (Status.ofFlags f t).hasF = f := by
  cases f <;> cases t <;> rfl

lemma hasT_ofFlags (f t : Bool) : (Status.ofFlags f t).hasT = t := by
  cases f <;> cases t <;> rfl

lemma status_biUnion {α : Type} (s : Finset α) (f : α → Finset (Fin n)) (j : ℕ) :
    status F (s.biUnion f) j = combine s (fun i => status F (f i) j) := by
  unfold status combine
  simp only [hasF_ofFlags, hasT_ofFlags, decide_eq_true_eq, Finset.mem_biUnion]
  congr 1
  · apply decide_eq_decide.mpr
    constructor
    · rintro ⟨v, ⟨i, hi, hv⟩, hp⟩; exact ⟨i, hi, v, hv, hp⟩
    · rintro ⟨i, hi, v, hv, hp⟩; exact ⟨v, ⟨i, hi, hv⟩, hp⟩
  · apply decide_eq_decide.mpr
    constructor
    · rintro ⟨v, ⟨i, hi, hv⟩, hp⟩; exact ⟨i, hi, v, hv, hp⟩
    · rintro ⟨i, hi, v, hv, hp⟩; exact ⟨v, ⟨i, hi, hv⟩, hp⟩

lemma combine_congr {α : Type} (s : Finset α) {st st' : α → Status} (h : ∀ i ∈ s, st i = st' i) :
    combine s st = combine s st' := by
  unfold combine
  congr 1
  · apply decide_eq_decide.mpr
    exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, hi, h i hi ▸ hp⟩, fun ⟨i, hi, hp⟩ => ⟨i, hi, (h i hi).symm ▸ hp⟩⟩
  · apply decide_eq_decide.mpr
    exact ⟨fun ⟨i, hi, hp⟩ => ⟨i, hi, h i hi ▸ hp⟩, fun ⟨i, hi, hp⟩ => ⟨i, hi, (h i hi).symm ▸ hp⟩⟩

lemma combine_empty {α : Type} (st : α → Status) : combine ∅ st = .none := by
  simp [combine, Status.ofFlags]

lemma combine_none {α : Type} (s : Finset α) (st : α → Status) :
    combine s st = .none ↔ ∀ i ∈ s, st i = .none := by
  unfold combine
  have key : ∀ x : Status, x = .none ↔ x.hasF = false ∧ x.hasT = false := by
    intro x; rcases x with _ | ⟨_ | _⟩ | _ <;> simp [Status.hasF, Status.hasT]
  constructor
  · intro h i hi
    rw [key] at h ⊢
    rw [hasF_ofFlags, hasT_ofFlags] at h
    simp only [decide_eq_false_iff_not, not_exists, not_and] at h
    exact ⟨by simpa using h.1 i hi, by simpa using h.2 i hi⟩
  · intro h
    rw [key, hasF_ofFlags, hasT_ofFlags]
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    exact ⟨fun i hi => by simp [((key _).mp (h i hi)).1], fun i hi => by simp [((key _).mp (h i hi)).2]⟩

/-! ### The exterior data -/

variable (hh : H0 F T)
include hh

omit hh in
lemma isCut_symm {u v : Fin n} (h : IsCut F T Be u v) : IsCut F T Be v u :=
  ⟨h.1.symm, Ne.symm h.2⟩

lemma extData_terms (D : ℕ) (t : Fin n) :
    t ∈ (extData F T Be D).terms ↔ IsTerminal F T Be t := by
  simp only [Cand.terms, extData, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨e, ⟨p, hp, rfl⟩, rfl⟩ | ⟨e, ⟨p, hp, rfl⟩, rfl⟩)
    · exact ⟨p.2, hp.2⟩
    · exact ⟨p.1, isCut_symm hp.2⟩
  · rintro ⟨u, hu⟩
    rcases lt_or_gt_of_ne hu.1.ne with hlt | hlt
    · exact Or.inl ⟨_, ⟨(t, u), ⟨hlt, hu⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨(u, t), ⟨hlt, isCut_symm hu⟩, rfl⟩, rfl⟩

lemma extData_terms_eq (D : ℕ) : (extData F T Be D).terms = terminals F T Be := by
  ext t; rw [extData_terms hh]; simp [terminals]

omit hh in
lemma compEdge_mem {P : Finset (Fin n)} {u v : Fin n} {ℓ : Prio} (h : CompEdge F T Be P u v ℓ) :
    u ∈ P := by
  have := h.1
  unfold compVerts terminalsOf steiner at this
  simp only [Finset.mem_union, Finset.mem_filter] at this
  rcases this with h1 | h1
  · exact h1.1
  · exact h1.1.1

omit hh in
lemma compEdge_ne {P : Finset (Fin n)} {u v : Fin n} {ℓ : Prio} (h : CompEdge F T Be P u v ℓ) :
    u ≠ v := by
  obtain ⟨_, _, p, hp, hlen, _, _⟩ := h
  rintro rfl
  rw [Walk.isPath_iff_eq_nil] at hp
  subst hp; simp at hlen

omit hh in
lemma compEdge_symm {P : Finset (Fin n)} {u v : Fin n} {ℓ : Prio} (h : CompEdge F T Be P u v ℓ) :
    CompEdge F T Be P v u ℓ := by
  obtain ⟨hu, hv, p, hp, hlen, hin, hmin⟩ := h
  refine ⟨hv, hu, p.reverse, hp.reverse, by simpa using hlen, ?_, ?_⟩
  · intro z hz h1 h2
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hin z hz h2 h1
  · rw [List.min?_eq_some_iff] at hmin ⊢
    rw [Walk.edges_reverse, List.map_reverse]
    simp only [List.mem_reverse]
    exact hmin

lemma compEdge_label {P : Finset (Fin n)} {u v : Fin n} {ℓ ℓ' : Prio}
    (h : CompEdge F T Be P u v ℓ) (h' : CompEdge F T Be P u v ℓ') : ℓ = ℓ' := by
  obtain ⟨_, _, p, hp, _, _, hmin⟩ := h
  obtain ⟨_, _, p', hp', _, _, hmin'⟩ := h'
  have hac : (restr T P).IsAcyclic := hh.tree.isAcyclic.anti (restr_le T P)
  have := (hac.subsingleton_path u v).elim ⟨p, hp⟩ ⟨p', hp'⟩
  have hpp : p = p' := congrArg Subtype.val this
  subst hpp
  rw [hmin] at hmin'
  exact Option.some.inj hmin'

lemma compLabel_spec {P : Finset (Fin n)} {u v : Fin n} {ℓ : Prio} (h : CompEdge F T Be P u v ℓ) :
    compLabel F T Be P u v = ℓ := by
  have hex : ∃ ℓ, CompEdge F T Be P u v ℓ := ⟨ℓ, h⟩
  unfold compLabel
  rw [dif_pos hex]
  exact compEdge_label hh hex.choose_spec h

lemma extData_extEdge (D : ℕ) {u v : Fin n} {ℓ : Prio} :
    (extData F T Be D).ExtEdge u v ℓ → ExtEdge F T Be u v ℓ := by
  rintro (⟨e, he, rfl, rfl, rfl⟩ | ⟨e, he, rfl, rfl, rfl⟩)
  · simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨p, ⟨_, ℓ, hℓ⟩, rfl⟩ := he
    left
    refine ⟨_, (pieceOf_spec hh Be p.1).1, ?_⟩
    rw [compLabel_spec hh hℓ]; exact hℓ
  · simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨p, ⟨_, hcut⟩, rfl⟩ := he
    exact Or.inr ⟨hcut, rfl⟩

lemma extEdge_extData (D : ℕ) {u v : Fin n} {ℓ : Prio} (h : ExtEdge F T Be u v ℓ) :
    (extData F T Be D).ExtEdge u v ℓ ∨ (extData F T Be D).ExtEdge v u ℓ := by
  rcases h with ⟨P, hP, hE⟩ | ⟨hcut, rfl⟩
  · have hPu : pieceOf F T Be u = P := pieceOf_eq hh hP (compEdge_mem hE)
    have hE' := compEdge_symm hE
    have hPv : pieceOf F T Be v = P := pieceOf_eq hh hP (compEdge_mem hE')
    rcases lt_or_gt_of_ne (compEdge_ne hE) with hlt | hlt
    · left; left
      refine ⟨⟨hostOf F T Be u, u, v, compLabel F T Be (pieceOf F T Be u) u v⟩, ?_, rfl, rfl, ?_⟩
      · simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(u, v), ⟨hlt, ℓ, hPu ▸ hE⟩, rfl⟩
      · show compLabel F T Be (pieceOf F T Be u) u v = ℓ
        rw [hPu]; exact compLabel_spec hh hE
    · right; left
      refine ⟨⟨hostOf F T Be v, v, u, compLabel F T Be (pieceOf F T Be v) v u⟩, ?_, rfl, rfl, ?_⟩
      · simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(v, u), ⟨hlt, ℓ, hPv ▸ hE'⟩, rfl⟩
      · show compLabel F T Be (pieceOf F T Be v) v u = ℓ
        rw [hPv]; exact compLabel_spec hh hE'
  · rcases lt_or_gt_of_ne hcut.1.ne with hlt | hlt
    · left; right
      refine ⟨⟨F.prio s(u, v), u, v, hostOf F T Be u, hostOf F T Be v⟩, ?_, rfl, rfl, rfl⟩
      simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(u, v), ⟨hlt, hcut⟩, rfl⟩
    · right; right
      refine ⟨⟨F.prio s(v, u), v, u, hostOf F T Be v, hostOf F T Be u⟩, ?_, rfl, rfl,
        by simp only; rw [Sym2.eq_swap]⟩
      simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(v, u), ⟨hlt, isCut_symm hcut⟩, rfl⟩

lemma extData_extGt (D j : ℕ) : (extData F T Be D).extGt j = extAbove F T Be (.inf j) := by
  ext u v
  unfold Cand.extGt extAbove
  rw [labAbove_adj, labAbove_adj]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (⟨ℓ, hE, hA⟩ | ⟨ℓ, hE, hA⟩)
    · exact Or.inl ⟨ℓ, extData_extEdge hh D hE, hA⟩
    · exact Or.inr ⟨ℓ, extData_extEdge hh D hE, hA⟩
  · rintro (⟨ℓ, hE, hA⟩ | ⟨ℓ, hE, hA⟩)
    · rcases extEdge_extData hh D hE with h | h
      · exact Or.inl ⟨ℓ, h, hA⟩
      · exact Or.inr ⟨ℓ, h, hA⟩
    · rcases extEdge_extData hh D hE with h | h
      · exact Or.inr ⟨ℓ, h, hA⟩
      · exact Or.inl ⟨ℓ, h, hA⟩

lemma extData_status (D : ℕ) {t : Fin n} (ht : IsTerminal F T Be t) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 D) : (extData F T Be D).status t j = termStatus F T Be t j := by
  simp only [extData]; rw [if_pos ⟨ht, hj⟩]

/-! ### Components of `T^{>θ}` -/

/-- The union of the components of the forests `T[Π]^{>θ}` containing the terminals of the
component of `t0` in `Ext(T)^{>θ}`. -/
noncomputable def unionOf (θ : Cutoff) (t0 : Fin n) : Finset (Fin n) :=
  (gcomp (extAbove F T Be θ) t0 ∩ terminals F T Be).biUnion fun t =>
    comp (above F T θ) (pieceOf F T Be t) t

lemma unionOf_eq (θ : Cutoff) {t0 : Fin n} (ht0 : IsTerminal F T Be t0) :
    unionOf (F := F) (T := T) (Be := Be) θ t0 = gcomp (above F T θ) t0 := by
  ext z
  simp only [unionOf, Finset.mem_biUnion, Finset.mem_inter, mem_gcomp, terminals,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ⟨h1, _⟩, hz⟩
    exact (ext_reach_above h1).trans (((mem_comp _ _ _ _).mp hz).2.mono (restr_le _ _))
  · intro hz
    set Q := pieceOf F T Be z
    have hQ : IsPiece F T Be Q := (pieceOf_spec hh Be z).1
    have hzQ : z ∈ Q := (pieceOf_spec hh Be z).2
    by_cases hY : comp (above F T θ) Q z ∩ terminalsOf F T Be Q = ∅
    · exfalso
      have he := comp_no_terminal hh hQ hzQ hY
      have : t0 ∈ gcomp (above F T θ) z := (mem_gcomp _ _ _).mpr hz.symm
      rw [he] at this
      have ht0Q := comp_subset _ _ _ this
      have : t0 ∈ comp (above F T θ) Q z ∩ terminalsOf F T Be Q :=
        Finset.mem_inter.mpr ⟨this, Finset.mem_filter.mpr ⟨ht0Q, ht0⟩⟩
      rw [hY] at this; simp at this
    · obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hY
      obtain ⟨htY, htT⟩ := Finset.mem_inter.mp ht
      have htT' := (Finset.mem_filter.mp htT).2
      have hzt := ((mem_comp _ _ _ _).mp htY).2.mono (restr_le _ _)
      refine ⟨t, ⟨(terminals_reach hh θ ht0 htT').mp (hz.trans hzt), htT'⟩, ?_⟩
      have htQ : t ∈ Q := comp_subset _ _ _ htY
      rw [pieceOf_eq hh hQ htQ, comp_eq_of_mem _ _ htY]
      exact self_mem_comp _ _ hzQ

/-- **Pins**, in general form (all of (vi)). -/
theorem pins (D : ℕ) :
    let P := pieces F T Be
    let unionOf : ℕ → Fin n → Finset (Fin n) := fun j t0 =>
      (gcomp (extAbove F T Be (.inf j)) t0 ∩ terminals F T Be).biUnion fun t =>
        comp (Tgt F T j) (pieceOf F T Be t) t
    (∀ j ∈ Finset.Icc 1 D,
      Finset.univ.image (gcomp (Tgt F T j)) =
        (P.biUnion fun Q => (Q.image (comp (Tgt F T j) Q)).filter fun Y =>
          Y ∩ terminalsOf F T Be Q = ∅) ∪ (terminals F T Be).image (unionOf j) ∧
      ∀ t0 ∈ terminals F T Be, status F (unionOf j t0) j =
        combine (gcomp (extAbove F T Be (.inf j)) t0 ∩ terminals F T Be)
          (fun t => termStatus F T Be t j)) ∧
    ((∀ j ∈ Finset.Icc 1 D, ∀ v, status F (gcomp (Tgt F T j) v) j ≠ .conflict) ↔
      (∀ j ∈ Finset.Icc 1 D, ∀ Q ∈ P, ∀ Y ∈ Q.image (comp (Tgt F T j) Q),
        Y ∩ terminalsOf F T Be Q = ∅ → status F Y j ≠ .conflict) ∧ (extData F T Be D).E3 D) ∧
    ((∀ j ∈ Finset.Icc 1 D, ∀ v, status F (gcomp (Tgt F T j) v) j ≠ .conflict) →
      ∑ j ∈ Finset.Icc 1 D, ((Finset.univ.image (gcomp (Tgt F T j))).filter fun Y =>
          status F Y j = .none).card =
        ∑ Q ∈ P, Floc F T Be D Q + (extData F T Be D).Fext D) := by
  intro P U
  have hTgt : ∀ j, Tgt F T j = above F T (.inf j) := fun _ => rfl
  simp only [hTgt]
  have hU : ∀ j t0, U j t0 = unionOf (F := F) (T := T) (Be := Be) (.inf j) t0 := fun _ _ => rfl
  have hUeq : ∀ j t0, IsTerminal F T Be t0 → U j t0 = gcomp (above F T (.inf j)) t0 := fun j t0 ht0 =>
    (hU j t0).trans (unionOf_eq hh _ ht0)
  have hmemT : ∀ t, t ∈ terminals F T Be ↔ IsTerminal F T Be t := fun t => by simp [terminals]
  -- the decomposition of the components
  have himg : ∀ j, Finset.univ.image (gcomp (above F T (.inf j))) =
      (P.biUnion fun Q => (Q.image (comp (above F T (.inf j)) Q)).filter fun Y =>
        Y ∩ terminalsOf F T Be Q = ∅) ∪ (terminals F T Be).image (U j) := by
    intro j
    ext Y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter]
    constructor
    · rintro ⟨z, rfl⟩
      set Q := pieceOf F T Be z
      have hQ : IsPiece F T Be Q := (pieceOf_spec hh Be z).1
      have hzQ : z ∈ Q := (pieceOf_spec hh Be z).2
      by_cases hY : comp (above F T (.inf j)) Q z ∩ terminalsOf F T Be Q = ∅
      · left
        refine ⟨Q, by simp [P, pieces, hQ], ⟨z, hzQ, ?_⟩, ?_⟩
        · exact (comp_no_terminal hh hQ hzQ hY).symm
        · rw [comp_no_terminal hh hQ hzQ hY]; exact hY
      · right
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hY
        obtain ⟨htY, htT⟩ := Finset.mem_inter.mp ht
        have htT' := (Finset.mem_filter.mp htT).2
        refine ⟨t, (hmemT t).mpr htT', ?_⟩
        rw [hUeq j t htT']
        apply gcomp_eq_of_mem
        exact (mem_gcomp _ _ _).mpr (((mem_comp _ _ _ _).mp htY).2.mono (restr_le _ _))
    · rintro (⟨Q, hQ, ⟨y, hy, rfl⟩, hY⟩ | ⟨t0, ht0, rfl⟩)
      · have hQ' : IsPiece F T Be Q := by simpa [P, pieces] using hQ
        exact ⟨y, comp_no_terminal hh hQ' hy hY⟩
      · exact ⟨t0, (hUeq j t0 ((hmemT t0).mp ht0)).symm⟩
  have hstat : ∀ j t0, status F (U j t0) j =
      combine (gcomp (extAbove F T Be (.inf j)) t0 ∩ terminals F T Be)
        (fun t => termStatus F T Be t j) := by
    intro j t0
    exact status_biUnion _ _ j
  have hE3 : ∀ j ∈ Finset.Icc 1 D, ∀ v,
      combine (gcomp ((extData F T Be D).extGt j) v ∩ (extData F T Be D).terms)
        (fun t => (extData F T Be D).status t j) =
      combine (gcomp (extAbove F T Be (.inf j)) v ∩ terminals F T Be)
        (fun t => termStatus F T Be t j) := by
    intro j hj v
    rw [extData_extGt hh, extData_terms_eq hh]
    apply combine_congr
    intro t ht
    exact extData_status hh D ((hmemT t).mp (Finset.mem_inter.mp ht).2) hj
  refine ⟨fun j _ => ⟨himg j, fun t0 _ => hstat j t0⟩, ?_, ?_⟩
  · constructor
    · intro h
      refine ⟨fun j hj Q hQ Y hY hYt => ?_, fun j hj v => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hY
        have hQ' : IsPiece F T Be Q := by simpa [P, pieces] using hQ
        rw [← comp_no_terminal hh hQ' hy hYt]
        exact h j hj y
      · rw [hE3 j hj v]
        by_cases hs : (gcomp (extAbove F T Be (.inf j)) v ∩ terminals F T Be).Nonempty
        · obtain ⟨t0, ht0⟩ := hs
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ht0
          rw [← gcomp_eq_of_mem _ h1, ← hstat, hUeq j t0 ((hmemT t0).mp h2)]
          exact h j hj t0
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs, combine_empty]; simp
    · rintro ⟨h1, h2⟩ j hj v
      have hv : gcomp (above F T (.inf j)) v ∈ Finset.univ.image (gcomp (above F T (.inf j))) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ v)
      rw [himg j] at hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨Q, hQ, hY⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨hY1, hY2⟩ := Finset.mem_filter.mp hY
        exact h1 j hj Q hQ _ hY1 hY2
      · obtain ⟨t0, ht0, he⟩ := Finset.mem_image.mp hv
        rw [← he, hstat, ← hE3 j hj t0]
        exact h2 j hj t0
  · intro _
    unfold Floc Cand.Fext
    simp only [hTgt]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [himg j, Finset.filter_union, Finset.card_union_of_disjoint]
    · congr 1
      · rw [Finset.filter_biUnion, Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro Q _
          rw [Finset.filter_filter]
        · intro Q hQ Q' hQ' hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro Y hY hY'
          obtain ⟨y, hy, hyY⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).1
          obtain ⟨y', hy', he⟩ :=
            Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hY').1).1
          have hQp : IsPiece F T Be Q := by simpa [P, pieces] using hQ
          have hQp' : IsPiece F T Be Q' := by simpa [P, pieces] using hQ'
          have hyY' : y ∈ Y := hyY ▸ self_mem_comp _ _ hy
          rw [← he] at hyY'
          exact hne (piece_unique hh hQp hQp' hy (comp_subset _ _ _ hyY'))
      · rw [extData_extGt hh, extData_terms_eq hh]
        have hfilt : ((terminals F T Be).image (gcomp (extAbove F T Be (.inf j)))).filter
            (fun Y => ∀ t ∈ Y ∩ terminals F T Be, (extData F T Be D).status t j = .none) =
            ((terminals F T Be).image (gcomp (extAbove F T Be (.inf j)))).filter
            (fun Y => status F ((Y ∩ terminals F T Be).biUnion fun t =>
              comp (above F T (.inf j)) (pieceOf F T Be t) t) j = .none) := by
          apply Finset.filter_congr
          intro Y _
          rw [status_biUnion, combine_none]
          constructor
          · intro h t ht
            have := h t ht
            rw [extData_status hh D ((hmemT t).mp (Finset.mem_inter.mp ht).2) hj] at this
            exact this
          · intro h t ht; rw [extData_status hh D ((hmemT t).mp (Finset.mem_inter.mp ht).2) hj]
            exact h t ht
        rw [hfilt]
        have hBimg : (terminals F T Be).image (U j) =
            ((terminals F T Be).image (gcomp (extAbove F T Be (.inf j)))).image
              (fun Y => (Y ∩ terminals F T Be).biUnion fun t =>
                comp (above F T (.inf j)) (pieceOf F T Be t) t) := by
          rw [Finset.image_image]; rfl
        rw [hBimg, Finset.filter_image, Finset.card_image_of_injOn]
        intro Y hY Y' hY' he
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_image] at hY hY'
        obtain ⟨⟨t0, ht0, rfl⟩, _⟩ := hY
        obtain ⟨⟨t1, ht1, rfl⟩, _⟩ := hY'
        have e0 := hUeq j t0 ((hmemT t0).mp ht0)
        have e1 := hUeq j t1 ((hmemT t1).mp ht1)
        simp only at he
        change U j t0 = U j t1 at he
        rw [e0, e1] at he
        have : (above F T (.inf j)).Reachable t0 t1 := by
          rw [← mem_gcomp, he]; exact (mem_gcomp _ _ _).mpr (Reachable.refl _)
        have := (terminals_reach hh (.inf j) ((hmemT t0).mp ht0) ((hmemT t1).mp ht1)).mp this
        exact (gcomp_eq_of_mem _ ((mem_gcomp _ _ _).mpr this)).symm
    · rw [Finset.disjoint_left]
      intro Y hY hY'
      obtain ⟨hY, -⟩ := Finset.mem_filter.mp hY
      obtain ⟨hY', -⟩ := Finset.mem_filter.mp hY'
      obtain ⟨Q, hQ, hYQ⟩ := Finset.mem_biUnion.mp hY
      obtain ⟨hYQ1, hYt⟩ := Finset.mem_filter.mp hYQ
      obtain ⟨y, hy, hyY⟩ := Finset.mem_image.mp hYQ1
      obtain ⟨t0, ht0, he⟩ := Finset.mem_image.mp hY'
      have ht0' := (hmemT t0).mp ht0
      rw [hUeq j t0 ht0'] at he
      have h0 : t0 ∈ Y := he ▸ (mem_gcomp _ _ _).mpr (Reachable.refl _)
      have h0Q : t0 ∈ Q := by rw [← hyY] at h0; exact comp_subset _ _ _ h0
      have : t0 ∈ Y ∩ terminalsOf F T Be Q :=
        Finset.mem_inter.mpr ⟨h0, Finset.mem_filter.mpr ⟨h0Q, ht0'⟩⟩
      rw [hYt] at this; simp at this

end PaperII.Batch6.Exposure6

namespace PaperII.Batch6.Exposure6

open PaperII.Batch6 Expo

/-- **enc:exposure (vi)**. -/
theorem encExposureVI : EncExposureVI := by
  intro n F T D Be hHyp _
  exact pins ⟨hHyp.1, hHyp.2.2.1⟩ D

end PaperII.Batch6.Exposure6

#print axioms PaperII.Batch6.Exposure6.encExposureVI
