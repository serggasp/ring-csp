module

public import RingCSP.Cont.SCGen

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

private lemma optMin_isOptMin {α : Type} (f : α → ℕ) {o1 o2 : Option ℕ} {P1 P2 : α → Prop}
    (h1 : IsOptMin o1 P1 f) (h2 : IsOptMin o2 P2 f) :
    IsOptMin (optMin o1 o2) (fun x => P1 x ∨ P2 x) f := by
  unfold IsOptMin at *
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases o1 with _ | a <;> rcases o2 with _ | b
  · refine ⟨⟨fun _ x h => h.elim (fun hp => h1a.mp rfl x hp) (fun hp => h2a.mp rfl x hp),
      fun _ => rfl⟩, fun w hw => by simp [optMin] at hw⟩
  · have hex : ∃ x, P2 x := by
      by_contra hc
      push_neg at hc
      exact absurd (h2a.mpr hc) (by simp)
    obtain ⟨x, hx⟩ := hex
    refine ⟨Iff.intro (fun h => by cases h) (fun h => (h x (Or.inr hx)).elim), ?_⟩
    intro w hw
    cases hw
    obtain ⟨⟨y, hy, hf⟩, hmin⟩ := h2b b rfl
    refine ⟨⟨y, Or.inr hy, hf⟩, fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact (h1a.mp rfl z hz).elim
    · exact hmin z hz
  · have hex : ∃ x, P1 x := by
      by_contra hc
      push_neg at hc
      exact absurd (h1a.mpr hc) (by simp)
    obtain ⟨x, hx⟩ := hex
    refine ⟨Iff.intro (fun h => by cases h) (fun h => (h x (Or.inl hx)).elim), ?_⟩
    intro w hw
    cases hw
    obtain ⟨⟨y, hy, hf⟩, hmin⟩ := h1b a rfl
    refine ⟨⟨y, Or.inl hy, hf⟩, fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact hmin z hz
    · exact (h2a.mp rfl z hz).elim
  · obtain ⟨⟨x, hx, _⟩, _⟩ := h1b a rfl
    refine ⟨Iff.intro (fun h => by cases h) (fun h => (h x (Or.inl hx)).elim), ?_⟩
    intro w hw
    cases hw
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]
      obtain ⟨⟨y, hy, hf⟩, hmin⟩ := h1b a rfl
      refine ⟨⟨y, Or.inl hy, hf⟩, fun z hz => ?_⟩
      rcases hz with hz | hz
      · exact hmin z hz
      · exact le_trans hab ((h2b b rfl).2 z hz)
    · rw [min_eq_right hab]
      obtain ⟨⟨y, hy, hf⟩, hmin⟩ := h2b b rfl
      refine ⟨⟨y, Or.inr hy, hf⟩, fun z hz => ?_⟩
      rcases hz with hz | hz
      · exact le_trans hab ((h1b a rfl).2 z hz)
      · exact hmin z hz

private lemma isOptMin_congr {α : Type} {f : α → ℕ} {o : Option ℕ} {P P' : α → Prop}
    (h : ∀ x, P x ↔ P' x) : IsOptMin o P f → IsOptMin o P' f := by
  have hP : P = P' := funext fun x => propext (h x)
  subst hP
  exact id

private lemma foldl_optMin_isOptMin {α β : Type} (f : α → ℕ) (g : β → Option ℕ)
    (Q : β → α → Prop) (L : List β) :
    ∀ (acc : Option ℕ) (Q0 : α → Prop), IsOptMin acc Q0 f →
      (∀ b ∈ L, IsOptMin (g b) (Q b) f) →
      IsOptMin (L.foldl (fun acc b => optMin acc (g b)) acc) (fun x => Q0 x ∨ ∃ b ∈ L, Q b x) f := by
  induction L with
  | nil => intro acc Q0 h0 _; simpa using h0
  | cons b L ih =>
    intro acc Q0 h0 hL
    simp only [List.foldl_cons]
    have h1 := optMin_isOptMin f h0 (hL b (by simp))
    have ih' := ih (optMin acc (g b)) (fun x => Q0 x ∨ Q b x) h1
      (fun b' hb' => hL b' (by simp [hb']))
    refine isOptMin_congr ?_ ih'
    intro x
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private lemma wtOf_le_W (I : SCInst) (hwf : I.WellFormed) (i : ℕ) : I.wtOf i ≤ I.W := by
  unfold SCInst.wtOf
  have hw : ∀ w ∈ I.wt, w ≤ I.W := hwf.2.2
  by_cases h : i < I.wt.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hw _ (List.getElem_mem h)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : I.wt.length ≤ i)]

private lemma semiWt_le (I : SCInst) (hwf : I.WellFormed) (σ : Fin I.n → Fin I.m) :
    semiWt I σ ≤ I.n * I.W := by
  unfold semiWt SCInst.weight
  calc ∑ i ∈ univ.image (fun u => (σ u : ℕ)), I.wtOf i
      ≤ (univ.image (fun u => (σ u : ℕ))).card • I.W :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => wtOf_le_W I hwf i)
    _ ≤ I.n * I.W := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_image_le).trans (by simp))

private lemma mem_boundedLists_iff : ∀ (l bs : List ℕ),
    l ∈ boundedLists bs ↔ List.Forall₂ (· ≤ ·) l bs
  | l, [] => by
    cases l <;> simp [boundedLists]
  | l, b :: bs => by
    cases l with
    | nil => simp [boundedLists]
    | cons x t =>
      simp only [boundedLists, List.mem_flatMap, List.mem_range, List.mem_map,
        List.forall₂_cons]
      constructor
      · rintro ⟨y, hy, t', ht', h⟩
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, (mem_boundedLists_iff t' bs).1 ht'⟩
      · rintro ⟨hx, ht⟩
        exact ⟨x, by omega, t, (mem_boundedLists_iff t bs).2 ht, rfl⟩

/-- The list of block counts of a semi-matching (`b = p z + q`). -/
private def cntList (I : SCInst) (σ : Fin I.n → Fin I.m) : List ℕ :=
  (List.range (scZ I * scZ I)).map fun b => semiCnt I σ (b / scZ I) (b % scZ I)

private lemma cntList_length (I : SCInst) (σ : Fin I.n → Fin I.m) :
    (cntList I σ).length = scZ I * scZ I := by
  simp [cntList]

private lemma cntList_getD (I : SCInst) (σ : Fin I.n → Fin I.m) (p q : ℕ)
    (hp : p < scZ I) (hq : q < scZ I) :
    (cntList I σ).getD (p * scZ I + q) 0 = semiCnt I σ p q := by
  have hz : 0 < scZ I := by unfold scZ; omega
  have hlt : p * scZ I + q < scZ I * scZ I := by
    have : p + 1 ≤ scZ I := hp
    nlinarith
  rw [List.getD_eq_getElem _ _ (by rw [cntList_length]; exact hlt)]
  unfold cntList
  rw [List.getElem_map, List.getElem_range]
  have hdiv : (p * scZ I + q) / scZ I = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hz, Nat.div_eq_of_lt hq, zero_add]
  have hmod : (p * scZ I + q) % scZ I = q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  rw [hdiv, hmod]

private lemma semiCnt_le_pairs (I : SCInst) (σ : Fin I.n → Fin I.m) (hσ : IsSemi I σ) (p q : ℕ) :
    semiCnt I σ p q ≤ (scPairs I p q).length := by
  unfold semiCnt
  refine le_trans ?_ (List.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn (fun u : Fin I.n => ((σ u : ℕ), (u : ℕ))) ?_ ?_
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu
    simp only [Finset.mem_coe, List.mem_toFinset]
    unfold scPairs
    refine List.mem_flatMap.2 ⟨(σ u : ℕ), ?_, ?_⟩
    · exact List.mem_filter.2 ⟨List.mem_range.2 (σ u).isLt, by simpa using hu.2⟩
    · exact List.mem_map.2 ⟨(u : ℕ), List.mem_filter.2 ⟨(Finset.mem_sort _).2 (hσ u),
        by simpa using hu.1⟩, rfl⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext h.2

private lemma card_fin_filter_eq (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter fun u : Fin n => p u).card = ((List.range n).filter fun u => decide (p u)).length := by
  have h : (univ.filter fun u : Fin n => p u).map Fin.valEmbedding =
      (Finset.range n).filter p := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.isLt, hu⟩
    · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h]
  simp [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]

private lemma sum_semiCnt (I : SCInst) (σ : Fin I.n → Fin I.m) (q : ℕ) :
    ∑ p ∈ range (scZ I), semiCnt I σ p q =
      ((List.range I.n).filter fun u => u % scZ I = q).length := by
  have hz : 0 < scZ I := by unfold scZ; omega
  have hmaps : Set.MapsTo (fun u : Fin I.n => (σ u : ℕ) % scZ I)
      ↑(univ.filter fun u : Fin I.n => (u : ℕ) % scZ I = q) ↑(range (scZ I)) := by
    intro u _
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt _ hz
  have h1 : (univ.filter fun u : Fin I.n => (u : ℕ) % scZ I = q).card =
      ∑ p ∈ range (scZ I), semiCnt I σ p q := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro p _
    unfold semiCnt
    rw [Finset.filter_filter]
  rw [← h1]
  exact card_fin_filter_eq I.n (fun u => u % scZ I = q)

private lemma list_range_sum (g : ℕ → ℕ) : ∀ n : ℕ, ((List.range n).map g).sum = ∑ i ∈ range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
      list_range_sum g n]
    simp

private lemma cntList_mem (I : SCInst) (σ : Fin I.n → Fin I.m)
    (hσ : IsSemi I σ) : cntList I σ ∈ scGuesses I := by
  unfold scGuesses
  rw [List.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [mem_boundedLists_iff, List.forall₂_iff_get]
    refine ⟨by simp [cntList], fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem, cntList, List.getElem_map, List.getElem_range]
    exact semiCnt_le_pairs I σ hσ _ _
  · simp only [decide_eq_true_eq]
    intro q hq
    refine Eq.trans ?_ (sum_semiCnt I σ q)
    rw [list_range_sum]
    apply Finset.sum_congr rfl
    intro p hp
    exact cntList_getD I σ p q (Finset.mem_range.1 hp) hq

private lemma guess_length (I : SCInst) (r : List ℕ) (hr : r ∈ scGuesses I) :
    r.length = scZ I * scZ I := by
  unfold scGuesses at hr
  rw [List.mem_filter] at hr
  have h := (List.forall₂_iff_get.1 ((mem_boundedLists_iff _ _).1 hr.1)).1
  simpa using h

private lemma lowestCoeff_isOptMin (I : SCInst) (hwf : I.WellFormed) (r : List ℕ)
    (hr : r.length = scZ I * scZ I) :
    IsOptMin (lowestCoeff (scCsp I r) (I.n * I.W))
      (fun σ : Fin I.n → Fin I.m => IsSemi I σ ∧
        ∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0)
      (semiWt I) := by
  classical
  have hcoeff : ∀ e, (scCsp I r).coeff e ≠ 0 ↔ ∃ σ : Fin I.n → Fin I.m,
      (IsSemi I σ ∧ ∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0) ∧
        semiWt I σ = e := by
    intro e
    rw [scCsp_coeff I hwf r hr e, ← Nat.pos_iff_ne_zero, Finset.card_pos,
      Finset.filter_nonempty_iff]
    simp only [Finset.mem_univ, true_and, and_assoc]
  unfold lowestCoeff
  by_cases hex : ∃ σ : Fin I.n → Fin I.m, (IsSemi I σ ∧
      ∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0)
  · obtain ⟨σ0, hσ0⟩ := hex
    have hex' : ∃ e, ∃ σ : Fin I.n → Fin I.m, (IsSemi I σ ∧
        ∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0) ∧
          semiWt I σ = e := ⟨_, σ0, hσ0, rfl⟩
    have hspec : ∃ σ : Fin I.n → Fin I.m, (IsSemi I σ ∧
        ∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0) ∧
          semiWt I σ = Nat.find hex' := Nat.find_spec hex'
    obtain ⟨σ1, hσ1, he1⟩ := hspec
    have hle : Nat.find hex' ≤ I.n * I.W := by
      rw [← he1]; exact semiWt_le I hwf σ1
    have hfind : (List.range (I.n * I.W + 1)).find?
        (fun e => decide ((scCsp I r).coeff e ≠ 0)) = some (Nat.find hex') := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simpa using (hcoeff _).2 ⟨σ1, hσ1, he1⟩, Nat.find hex', by rw [List.length_range]; omega,
        by simp, fun j hj => ?_⟩
      have hzero : (scCsp I r).coeff j = 0 := by
        by_contra hc
        exact Nat.find_min hex' (by simpa using hj) ((hcoeff j).1 hc)
      simp [hzero]
    rw [hfind]
    refine ⟨Iff.intro (fun h => by cases h) (fun h => (h σ0 hσ0).elim), ?_⟩
    intro w hw
    cases hw
    exact ⟨⟨σ1, hσ1, he1⟩, fun x hx => Nat.find_min' hex' ⟨x, hx, rfl⟩⟩
  · have hnone : (List.range (I.n * I.W + 1)).find?
        (fun e => decide ((scCsp I r).coeff e ≠ 0)) = none := by
      rw [List.find?_eq_none]
      intro e _ he
      simp only [decide_eq_true_eq] at he
      obtain ⟨σ, hσ, _⟩ := (hcoeff e).1 he
      exact hex ⟨σ, hσ⟩
    rw [hnone]
    exact ⟨Iff.intro (fun _ x hx => hex ⟨x, hx⟩) (fun _ => rfl), fun w hw => by cases hw⟩

theorem scSparse_correct (I : SCInst) (hwf : I.WellFormed) :
    IsOptMin (scSparse I) (IsSemi I) (semiWt I) := by
  classical
  have hfold := foldl_optMin_isOptMin (semiWt I) (fun r => lowestCoeff (scCsp I r) (I.n * I.W))
    (fun r σ => IsSemi I σ ∧
      ∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0)
    (scGuesses I) none (fun _ => False)
    (by
      unfold IsOptMin
      exact ⟨Iff.intro (fun _ x h => h) (fun _ => rfl), fun w hw => by cases hw⟩)
    (fun r hr => lowestCoeff_isOptMin I hwf r (guess_length I r hr))
  have hwhole := isOptMin_congr (f := semiWt I)
    (P := fun σ => (fun _ => False) σ ∨ ∃ r ∈ scGuesses I, IsSemi I σ ∧
      ∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0)
    (P' := IsSemi I) ?_ hfold
  · unfold scSparse
    exact hwhole
  · intro σ
    simp only [false_or]
    constructor
    · rintro ⟨r, _, h, _⟩
      exact h
    · intro h
      exact ⟨cntList I σ, cntList_mem I σ h, h,
        fun p hp q hq => (cntList_getD I σ p q hp hq).symm⟩

end RingCSP.Cont.SC
