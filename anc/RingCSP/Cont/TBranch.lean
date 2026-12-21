module

public import RingCSP.Cont.TDefs
public import RingCSP.Cont.HSparsify

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

private lemma t02_cons_mem (o : List ℕ) (os : List (List ℕ)) (x : ℕ) (xs : List ℕ) :
    x :: xs ∈ choiceLists (o :: os) ↔ x ∈ o ∧ xs ∈ choiceLists os := by
  simp [choiceLists, List.mem_flatMap]

private lemma t02_nil_mem (c : List ℕ) : c ∈ choiceLists ([] : List (List ℕ)) ↔ c = [] := by
  simp [choiceLists]

private lemma t02_mem_choice (Os : List (List ℕ)) :
    ∀ c : List ℕ, c ∈ choiceLists Os → ∀ x ∈ c, ∃ o ∈ Os, x ∈ o := by
  induction Os with
  | nil =>
    intro c hc x hx
    rw [t02_nil_mem] at hc
    subst hc
    simp at hx
  | cons o os ih =>
    intro c hc x hx
    cases c with
    | nil => simp [choiceLists] at hc
    | cons y ys =>
      rw [t02_cons_mem] at hc
      rcases List.mem_cons.1 hx with h | hx'
      · exact ⟨o, List.mem_cons_self, h ▸ hc.1⟩
      · obtain ⟨o', ho', hx''⟩ := ih ys hc.2 x hx'
        exact ⟨o', List.mem_cons_of_mem _ ho', hx''⟩

private lemma t02_choice_eq (Os : List (List ℕ)) : ∀ c φ : List ℕ,
    c ∈ choiceLists Os → φ ∈ choiceLists Os →
    Os.Pairwise (fun o o' => ∀ x ∈ o, ∀ y ∈ o', x ≠ y) → (∀ x ∈ φ, x ∈ c) → c = φ := by
  induction Os with
  | nil =>
    intro c φ hc hφ _ _
    rw [t02_nil_mem] at hc hφ
    rw [hc, hφ]
  | cons o os ih =>
    intro c φ hc hφ hP hsub
    cases c with
    | nil => simp [choiceLists] at hc
    | cons i c' =>
      cases φ with
      | nil => simp [choiceLists] at hφ
      | cons p ps =>
        have hc' := (t02_cons_mem o os i c').1 hc
        have hφ' := (t02_cons_mem o os p ps).1 hφ
        have hPo : ∀ o' ∈ os, ∀ x ∈ o, ∀ y ∈ o', x ≠ y := (List.pairwise_cons.1 hP).1
        have hPos := (List.pairwise_cons.1 hP).2
        have key : ∀ x ∈ ps, x ∉ o := by
          intro x hx hxo
          obtain ⟨o', ho', hxo'⟩ := t02_mem_choice os ps hφ'.2 x hx
          exact hPo o' ho' x hxo x hxo' rfl
        have hpi : p = i := by
          have hp : p ∈ i :: c' := hsub p List.mem_cons_self
          rcases List.mem_cons.1 hp with h | h
          · exact h
          · obtain ⟨o', ho', hpo'⟩ := t02_mem_choice os c' hc'.2 p h
            exact (hPo o' ho' p hφ'.1 p hpo' rfl).elim
        have hio : i ∈ o := by rw [← hpi]; exact hφ'.1
        have hsub' : ∀ x ∈ ps, x ∈ c' := by
          intro x hx
          rcases List.mem_cons.1 (hsub x (List.mem_cons_of_mem _ hx)) with h | h
          · exact absurd (by rw [h]; exact hio) (key x hx)
          · exact h
        rw [ih c' ps hc'.2 hφ'.2 hPos hsub', hpi]

private lemma t02_choice_nodup (Os : List (List ℕ)) (hO : ∀ o ∈ Os, o.Nodup) :
    (choiceLists Os).Nodup := by
  induction Os with
  | nil => simp [choiceLists]
  | cons o os ih =>
    simp only [choiceLists]
    rw [List.nodup_flatMap]
    refine ⟨fun i hi => ?_, ?_⟩
    · exact (ih fun o' ho' => hO o' (List.mem_cons_of_mem _ ho')).map List.cons_injective
    · have hon : o.Nodup := hO o List.mem_cons_self
      refine hon.imp ?_
      intro a b hab
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro _ ⟨c, _, rfl⟩ ⟨d, _, hcd⟩
      exact hab (List.cons.inj hcd).1.symm

private lemma t02_succN (G : Digraph) (s : Fin G.n → Fin G.n) (v : Fin G.n) :
    succN G s (v : ℕ) = (s v : ℕ) := by
  simp [succN, v.isLt]

private lemma t02_succN_nat (G : Digraph) (s : Fin G.n → Fin G.n) (v : ℕ) (h : v < G.n) :
    succN G s v = (s ⟨v, h⟩ : ℕ) := by
  simp [succN, h]

private lemma t02_arcAt_eq (G : Digraph) (i : ℕ) (hi : i < G.arcs.length) :
    arcAt G i = ((G.arcs[i]).1, (G.arcs[i]).2.1) := by
  simp only [arcAt]
  rw [List.getD_eq_getElem _ _ hi]

private lemma t02_isArc_restrict (G : Digraph) (A : Finset ℕ) (u v : ℕ) :
    (restrictG G A).IsArc u v ↔ ∃ i ∈ A, i < G.arcs.length ∧ arcAt G i = (u, v) := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [restrictG, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hw
    obtain ⟨i, ⟨hi, hiA⟩, hieq⟩ := hw
    refine ⟨i, hiA, hi, ?_⟩
    have : G.arcs[i] = (u, v, w) := by
      rw [List.getD_eq_getElem _ _ hi] at hieq
      exact hieq
    rw [t02_arcAt_eq G i hi, this]
  · rintro ⟨i, hiA, hi, hia⟩
    refine ⟨(G.arcs.getD i (0, 0, 0)).2.2, ?_⟩
    simp only [restrictG, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨i, ⟨hi, hiA⟩, ?_⟩
    rw [t02_arcAt_eq G i hi] at hia
    obtain ⟨h1, h2⟩ := Prod.mk.inj hia
    rw [← h1, ← h2, List.getD_eq_getElem _ _ hi]

private lemma t02_isArc_idx (G : Digraph) (u v : ℕ) (h : G.IsArc u v) :
    ∃ i, i < G.arcs.length ∧ arcAt G i = (u, v) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.1 hw
  refine ⟨i, hi, ?_⟩
  rw [t02_arcAt_eq G i hi, hgi]

private lemma t02_arc_eq (G : Digraph) (hwf : G.WellFormed) {i j : ℕ} (hi : i < G.arcs.length)
    (hj : j < G.arcs.length) (h : arcAt G i = arcAt G j) : i = j := by
  have hnd := hwf.2
  have hi' : i < (G.arcs.map fun a => (a.1, a.2.1)).length := by simpa using hi
  have hj' : j < (G.arcs.map fun a => (a.1, a.2.1)).length := by simpa using hj
  refine (List.Nodup.getElem_inj_iff (hi := hi') (hj := hj') hnd).1 ?_
  rw [List.getElem_map, List.getElem_map]
  rw [t02_arcAt_eq G i hi, t02_arcAt_eq G j hj] at h
  exact h

/-- A branch `low ∪ c` is Hamiltonian for `s` iff `c` contains an arc `(v, s v)` for each high `v`. -/
private lemma t02_ham_iff (G : Digraph) (s : Fin G.n → Fin G.n) (hs : G.IsHam s) (c : List ℕ) :
    (restrictG G (((range G.arcs.length).filter fun i => (arcAt G i).1 ∉ highV G) ∪
        c.toFinset)).IsHam s ↔
      ∀ v ∈ highV G, ∃ i ∈ c, i < G.arcs.length ∧ arcAt G i = (v, succN G s v) := by
  constructor
  · rintro ⟨h1, _⟩ v hv
    have hvn : v < G.n := by
      simp only [highV, List.mem_filter, List.mem_range] at hv
      exact hv.1
    have hA := (t02_isArc_restrict G _ v (s ⟨v, hvn⟩ : ℕ)).1 (h1 ⟨v, hvn⟩)
    obtain ⟨i, hiA, hi, hia⟩ := hA
    rw [t02_succN_nat G s v hvn]
    refine ⟨i, ?_, hi, ?_⟩
    · rcases Finset.mem_union.1 hiA with h | h
      · exfalso
        simp only [Finset.mem_filter, Finset.mem_range] at h
        have : (arcAt G i).1 = v := by rw [hia]
        exact h.2 (this ▸ hv)
      · exact List.mem_toFinset.1 h
    · rw [hia]
  · intro hc
    refine ⟨fun v => ?_, hs.2⟩
    have hvn := v.isLt
    by_cases hv : (v : ℕ) ∈ highV G
    · obtain ⟨i, hic, hi, hia⟩ := hc v hv
      rw [t02_isArc_restrict]
      refine ⟨i, Finset.mem_union_right _ (List.mem_toFinset.2 hic), hi, ?_⟩
      rw [hia, t02_succN G s v]
    · obtain ⟨i, hi, hia⟩ := t02_isArc_idx G v (s v) (hs.1 v)
      rw [t02_isArc_restrict]
      refine ⟨i, Finset.mem_union_left _ ?_, hi, hia⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hi, ?_⟩
      have : (arcAt G i).1 = v := by rw [hia]
      rw [this]
      exact hv

/-- A family of choices hitting the arcs `(v, s v)` for all `v ∈ vs`. -/
private lemma t02_exists_phi (G : Digraph) (s : ℕ → ℕ) : ∀ vs : List ℕ,
    (∀ v ∈ vs, ∃ i, i < G.arcs.length ∧ arcAt G i = (v, s v)) →
    ∃ φ ∈ choiceLists (vs.map (outIdx G)),
      (∀ v ∈ vs, ∃ i ∈ φ, i < G.arcs.length ∧ arcAt G i = (v, s v)) ∧
      ∀ x ∈ φ, ∃ v ∈ vs, arcAt G x = (v, s v) := by
  intro vs
  induction vs with
  | nil => intro _; exact ⟨[], by simp [choiceLists], by simp, by simp⟩
  | cons v vs ih =>
    intro h
    obtain ⟨i, hi, hia⟩ := h v List.mem_cons_self
    obtain ⟨φ, hφ, hhit, hmem⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨i :: φ, ?_, ?_, ?_⟩
    · rw [List.map_cons, t02_cons_mem]
      refine ⟨?_, hφ⟩
      simp only [outIdx, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hi, by rw [hia]⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact ⟨i, List.mem_cons_self, hi, hia⟩
      · obtain ⟨j, hj, hj1, hj2⟩ := hhit u hu'
        exact ⟨j, List.mem_cons_of_mem _ hj, hj1, hj2⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨v, List.mem_cons_self, hia⟩
      · obtain ⟨u, hu, hxu⟩ := hmem x hx'
        exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩

private lemma t02_sum_ite (L : List (List ℕ)) (a : List ℕ) :
    (L.map fun c => if c = a then 1 else 0).sum = L.count a := by
  induction L with
  | nil => simp
  | cons b L ih =>
    by_cases h : b = a
    · simp [h, List.count_cons, ih] <;> omega
    · simp [h, List.count_cons, ih]

private lemma t02_mem_outIdx (G : Digraph) (x v : ℕ) :
    x ∈ outIdx G v ↔ x < G.arcs.length ∧ (arcAt G x).1 = v := by
  simp [outIdx]

theorem branch_hamCount (G : Digraph) (hwf : G.WellFormed) (w : ℕ) :
    ((tBranches G).map fun A => (restrictG G A).hamCount w).sum = G.hamCount w := by
  classical
  have hF : ∀ A : Finset ℕ, (restrictG G A).hamCount w = ∑ s : Fin G.n → Fin G.n,
      if (restrictG G A).IsHam s ∧ (restrictG G A).hamWt s = w then 1 else 0 := by
    intro A
    simp only [Digraph.hamCount, Finset.card_filter]
    rfl
  have hG : G.hamCount w = ∑ s : Fin G.n → Fin G.n,
      if G.IsHam s ∧ G.hamWt s = w then 1 else 0 := by
    simp only [Digraph.hamCount, Finset.card_filter]
  rw [hG]
  simp only [hF]
  have hswap : ∀ (L : List (Finset ℕ)) (F : Finset ℕ → (Fin G.n → Fin G.n) → ℕ),
      (L.map fun A => ∑ s, F A s).sum = ∑ s, (L.map fun A => F A s).sum := by
    intro L F
    induction L with
    | nil => simp
    | cons a L ih => simp [ih, Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hQ : G.IsHam s ∧ G.hamWt s = w
  · rw [if_pos hQ]
    have hs : G.IsHam s := hQ.1
    have hex : ∀ v ∈ highV G, ∃ i, i < G.arcs.length ∧ arcAt G i = (v, succN G s v) := by
      intro v hv
      have hvn : v < G.n := by
        simp only [highV, List.mem_filter, List.mem_range] at hv
        exact hv.1
      rw [t02_succN_nat G s v hvn]
      exact t02_isArc_idx G _ _ (hs.1 ⟨v, hvn⟩)
    obtain ⟨φ, hφ, hhit, hφmem⟩ := t02_exists_phi G (succN G s) (highV G) hex
    have hHnd : (highV G).Nodup := by
      unfold highV
      exact (List.nodup_range).filter _
    have hOnd : ∀ o ∈ (highV G).map (outIdx G), o.Nodup := by
      intro o ho
      obtain ⟨v, _, rfl⟩ := List.mem_map.1 ho
      unfold outIdx
      exact (List.nodup_range).filter _
    have hPw : ((highV G).map (outIdx G)).Pairwise
        (fun o o' => ∀ x ∈ o, ∀ y ∈ o', x ≠ y) := by
      rw [List.pairwise_map]
      refine hHnd.imp ?_
      intro a b hab x hx y hy hxy
      subst hxy
      rw [t02_mem_outIdx] at hx hy
      exact hab (hx.2.symm.trans hy.2)
    have hPiff : ∀ c ∈ choiceLists ((highV G).map (outIdx G)),
        ((restrictG G (((range G.arcs.length).filter fun i => (arcAt G i).1 ∉ highV G) ∪
            c.toFinset)).IsHam s ∧
          (restrictG G (((range G.arcs.length).filter fun i => (arcAt G i).1 ∉ highV G) ∪
            c.toFinset)).hamWt s = w) ↔ c = φ := by
      intro c hc
      constructor
      · rintro ⟨hH, _⟩
        have hit := (t02_ham_iff G s hs c).1 hH
        apply t02_choice_eq _ c φ hc hφ hPw
        intro x hx
        obtain ⟨v, hv, hxv⟩ := hφmem x hx
        obtain ⟨o, ho, hxo⟩ := t02_mem_choice _ φ hφ x hx
        obtain ⟨v', _, rfl⟩ := List.mem_map.1 ho
        have hxlt : x < G.arcs.length := ((t02_mem_outIdx G x v').1 hxo).1
        obtain ⟨i, hic, hi, hia⟩ := hit v hv
        have : x = i := t02_arc_eq G hwf hxlt hi (hxv.trans hia.symm)
        rw [this]
        exact hic
      · intro h
        rw [h] at hc ⊢
        have hH := (t02_ham_iff G s hs φ).2 hhit
        exact ⟨hH, by rw [(isHam_restrict G hwf _ s hH).2]; exact hQ.2⟩
    unfold tBranches
    simp only [List.map_map, Function.comp_def]
    have hmap : ∀ c ∈ choiceLists ((highV G).map (outIdx G)),
        (if (restrictG G (((range G.arcs.length).filter fun i => (arcAt G i).1 ∉ highV G) ∪
            c.toFinset)).IsHam s ∧
          (restrictG G (((range G.arcs.length).filter fun i => (arcAt G i).1 ∉ highV G) ∪
            c.toFinset)).hamWt s = w then 1 else 0) = if c = φ then 1 else 0 := by
      intro c hc
      by_cases h : c = φ
      · rw [if_pos h, if_pos ((hPiff c hc).2 h)]
      · rw [if_neg h, if_neg (fun h' => h ((hPiff c hc).1 h'))]
    rw [List.map_congr_left hmap, t02_sum_ite,
      List.count_eq_one_of_mem (t02_choice_nodup _ hOnd) hφ]
  · have hzero : ∀ A ∈ tBranches G,
        (if (restrictG G A).IsHam s ∧ (restrictG G A).hamWt s = w then 1 else 0) = 0 := by
      intro A _
      rw [if_neg]
      intro hP
      have h := isHam_restrict G hwf A s hP.1
      exact hQ ⟨h.1, by rw [← h.2]; exact hP.2⟩
    rw [List.map_congr_left hzero, if_neg hQ]
    simp

private lemma t02_filter_getD {β : Type} (q : β → Bool) (d : β) : ∀ (l : List β),
    ((List.range l.length).filter fun j => q (l.getD j d)).length = (l.filter q).length := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.filter_cons, List.filter_map, List.length_cons, List.getD_cons_zero]
    simp only [Function.comp_def, List.getD_cons_succ]
    split_ifs <;> simpa [List.getD_eq_getElem?_getD] using ih

private lemma t02_one (Os : List (List ℕ)) : ∀ c : List ℕ, c ∈ choiceLists Os →
    Os.Pairwise (fun o o' => ∀ x ∈ o, ∀ y ∈ o', x ≠ y) →
    ∀ o ∈ Os, ∀ x ∈ c, ∀ y ∈ c, x ∈ o → y ∈ o → x = y := by
  induction Os with
  | nil => intro c _ _ o ho; simp at ho
  | cons o0 os ih =>
    intro c hc hP o ho x hx y hy hxo hyo
    cases c with
    | nil => simp [choiceLists] at hc
    | cons i c' =>
      have hc' := (t02_cons_mem o0 os i c').1 hc
      have hPo : ∀ o' ∈ os, ∀ x ∈ o0, ∀ y ∈ o', x ≠ y := (List.pairwise_cons.1 hP).1
      have hPos := (List.pairwise_cons.1 hP).2
      have tail_not : ∀ z ∈ c', z ∉ o0 := by
        intro z hz hzo
        obtain ⟨o', ho', hzo'⟩ := t02_mem_choice os c' hc'.2 z hz
        exact hPo o' ho' z hzo z hzo' rfl
      have head_only : ∀ z ∈ i :: c', z ∈ o0 → z = i := by
        intro z hz hzo
        rcases List.mem_cons.1 hz with h | h
        · exact h
        · exact absurd hzo (tail_not z h)
      rcases List.mem_cons.1 ho with h | ho'
      · rw [h] at hxo hyo
        rw [head_only x hx hxo, head_only y hy hyo]
      · have notin_o0 : ∀ z ∈ o, z ∉ o0 := fun z hz hz0 => hPo o ho' z hz0 z hz rfl
        have hxc : x ∈ c' := by
          rcases List.mem_cons.1 hx with h | h
          · exact (notin_o0 x hxo (by rw [h]; exact hc'.1)).elim
          · exact h
        have hyc : y ∈ c' := by
          rcases List.mem_cons.1 hy with h | h
          · exact (notin_o0 y hyo (by rw [h]; exact hc'.1)).elim
          · exact h
        exact ih c' hc'.2 hPos o ho' x hxc y hyc hxo hyo

private lemma t02_len_le_one (L : List ℕ) (hL : L.Nodup) (h : ∀ x ∈ L, ∀ y ∈ L, x = y) :
    L.length ≤ 1 := by
  match L, hL, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: t, hL, h =>
    exfalso
    have hab := h a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    subst hab
    exact (List.nodup_cons.1 hL).1 List.mem_cons_self

private lemma t02_tail_lt (G : Digraph) (hG : G.WellFormed) (i : ℕ) (hi : i < G.arcs.length) :
    (arcAt G i).1 < G.n := by
  rw [t02_arcAt_eq G i hi]
  exact (hG.1 _ (List.getElem_mem hi)).1

theorem branch_deg (G : Digraph) (hG : G.WellFormed) (A : Finset ℕ) (hA : A ∈ tBranches G) (v : ℕ) :
    (outIdx (restrictG G A) v).length ≤ tDeg G.n := by
  classical
  have hcount : (outIdx (restrictG G A) v).length =
      (((List.range G.arcs.length).filter fun i => decide (i ∈ A)).filter
        fun i => decide ((arcAt G i).1 = v)).length := by
    have h := t02_filter_getD (fun x : ℕ × ℕ × ℕ => decide (x.1 = v)) (0, 0, 0)
      (((List.range G.arcs.length).filter fun i => decide (i ∈ A)).map
        fun i => G.arcs.getD i (0, 0, 0))
    simp only [outIdx, restrictG, arcAt, List.filter_map, List.length_map,
      Function.comp_def] at h ⊢
    exact h
  rw [hcount]
  by_cases hv : v ∈ highV G
  · -- a high vertex: at most one out-arc survives the branch
    unfold tBranches at hA
    obtain ⟨c, hc, hAc⟩ := List.mem_map.1 hA
    have hPw : ((highV G).map (outIdx G)).Pairwise
        (fun o o' => ∀ x ∈ o, ∀ y ∈ o', x ≠ y) := by
      have hHnd : (highV G).Nodup := by
        unfold highV
        exact (List.nodup_range).filter _
      rw [List.pairwise_map]
      refine hHnd.imp ?_
      intro a b hab x hx y hy hxy
      subst hxy
      rw [t02_mem_outIdx] at hx hy
      exact hab (hx.2.symm.trans hy.2)
    have hone : ∀ x ∈ ((List.range G.arcs.length).filter fun i => decide (i ∈ A)).filter
        (fun i => decide ((arcAt G i).1 = v)), ∀ y ∈ ((List.range G.arcs.length).filter
        fun i => decide (i ∈ A)).filter (fun i => decide ((arcAt G i).1 = v)), x = y := by
      intro x hx y hy
      have key : ∀ z ∈ ((List.range G.arcs.length).filter fun i => decide (i ∈ A)).filter
          (fun i => decide ((arcAt G i).1 = v)), z ∈ c ∧ z ∈ outIdx G v := by
        intro z hz
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hz
        obtain ⟨⟨hzm, hzA⟩, hzv⟩ := hz
        have hzA' := hzA
        rw [← hAc] at hzA'
        rcases Finset.mem_union.1 hzA' with hl | hr
        · exfalso
          simp only [Finset.mem_filter, Finset.mem_range] at hl
          exact hl.2 (by rw [hzv]; exact hv)
        · refine ⟨List.mem_toFinset.1 hr, ?_⟩
          rw [t02_mem_outIdx]
          exact ⟨hzm, hzv⟩
      obtain ⟨hxc, hxo⟩ := key x hx
      obtain ⟨hyc, hyo⟩ := key y hy
      exact t02_one (((highV G).map (outIdx G))) c hc hPw (outIdx G v)
        (List.mem_map.2 ⟨v, hv, rfl⟩) x hxc y hyc hxo hyo
    have hnd : (((List.range G.arcs.length).filter fun i => decide (i ∈ A)).filter
        (fun i => decide ((arcAt G i).1 = v))).Nodup :=
      (((List.nodup_range).filter _)).filter _
    have hle := t02_len_le_one _ hnd hone
    have h1 : 1 ≤ tDeg G.n := by
      unfold tDeg
      exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  · -- a low vertex: the branch keeps all its out-arcs
    have hsub : (((List.range G.arcs.length).filter fun i => decide (i ∈ A)).filter
        (fun i => decide ((arcAt G i).1 = v))).length ≤
        ((List.range G.arcs.length).filter fun i => decide ((arcAt G i).1 = v)).length :=
      ((List.filter_sublist).filter _).length_le
    have hbound : (outIdx G v).length ≤ tDeg G.n := by
      by_cases hvn : v < G.n
      · by_contra hcon
        apply hv
        simp only [highV, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hvn, by unfold outIdx at hcon ⊢; omega⟩
      · have h0 : outIdx G v = [] := by
          unfold outIdx
          rw [List.filter_eq_nil_iff]
          intro i hi hP
          have hiL := List.mem_range.1 hi
          have := t02_tail_lt G hG i hiL
          simp only [decide_eq_true_eq] at hP
          omega
        rw [h0]
        simp
    unfold outIdx at hbound
    exact le_trans hsub hbound

end RingCSP.Cont
