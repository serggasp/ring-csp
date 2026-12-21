module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RCode

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

private theorem RSatOfMatch_tZ_pos (n : ℕ) (hn : 1 ≤ n) : 0 < tZ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simp; omega
  | some z =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    simp only [Option.getD_some]
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at this; omega
    · exact hz

private theorem RSatOfMatch_rDom_mem (P : Digraph) (p q : ℕ) (x : ℕ × Bool) :
    x ∈ rDom P p q ↔ x.1 < P.arcs.length ∧ (arcAt P x.1).1 % tZ P.n = p ∧
      (arcAt P x.1).2 % tZ P.n = q := by
  obtain ⟨i, c⟩ := x
  simp only [rDom, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, h1, h2⟩, h⟩
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨hj, h1, h2⟩
  · rintro ⟨hj, h1, h2⟩
    refine ⟨i, ⟨hj, h1, h2⟩, ?_⟩
    cases c <;> simp

private theorem RSatOfMatch_arcAt_eq (P : Digraph) {i : ℕ} (hi : i < P.arcs.length) :
    arcAt P i = (P.arcs[i].1, P.arcs[i].2.1) := by
  simp [arcAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem RSatOfMatch_idx_inj (P : Digraph) (hwf : P.WellFormed) {i j : ℕ}
    (hi : i < P.arcs.length) (hj : j < P.arcs.length) (h : arcAt P i = arcAt P j) : i = j := by
  have hnd := hwf.2
  rw [RSatOfMatch_arcAt_eq P hi, RSatOfMatch_arcAt_eq P hj] at h
  exact (List.Nodup.getElem_inj_iff hnd (hi := by simpa using hi) (hj := by simpa using hj)).1
    (by simpa using h)

private theorem RSatOfMatch_exists_idx (P : Digraph) {u v : ℕ} (h : P.IsArc u v) :
    ∃ i, i < P.arcs.length ∧ arcAt P i = (u, v) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hw
  exact ⟨i, hi, by rw [RSatOfMatch_arcAt_eq P hi, he]⟩

private theorem RSatOfMatch_arcC (P : Digraph) (hwf : P.WellFormed) {i : ℕ}
    (hi : i < P.arcs.length) : arcC P i = P.arcWt (arcAt P i).1 (arcAt P i).2 := by
  have hpred : (fun a : ℕ × ℕ × ℕ => decide (a.1 = (arcAt P i).1 ∧ a.2.1 = (arcAt P i).2))
      P.arcs[i] = true := by
    simp [RSatOfMatch_arcAt_eq P hi]
  have hsome : (P.arcs.find? fun a => decide (a.1 = (arcAt P i).1 ∧ a.2.1 = (arcAt P i).2)).isSome :=
    List.find?_isSome.2 ⟨_, List.getElem_mem hi, hpred⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
  have hym := List.mem_of_find?_eq_some hy
  have hyp := List.find?_some hy
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 hym
  have hak : arcAt P k = arcAt P i := by
    rw [RSatOfMatch_arcAt_eq P hk, hke]
    simp only [decide_eq_true_eq] at hyp
    rw [hyp.1, hyp.2]
  have hki := RSatOfMatch_idx_inj P hwf hk hi hak
  subst hki
  unfold Digraph.arcWt
  rw [hy, ← hke]
  simp [arcC, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem RSatOfMatch_countP {α : Type*} [DecidableEq α] {l : List α} {p : α → Bool}
    (hl : l.Nodup) (x0 : α) (H : ∀ y, (y ∈ l ∧ p y = true) ↔ y = x0) : l.countP p = 1 := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter p)]
  have : (l.filter p).toFinset = {x0} := by
    ext y; simp [H]
  rw [this, Finset.card_singleton]

private theorem RSatOfMatch_getD_mem (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ)
    (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool) (hm : RMatch P r φ s κ) (b : ℕ × ℕ)
    (hb : b ∈ rBList (tZ P.n)) (x : ℕ × Bool) :
    x ∈ (rBSet P r φ b).getD [] ↔ x ∈ rDom P b.1 b.2 ∧
      ∃ v : Fin P.n, arcAt P x.1 = ((v : ℕ), (s v : ℕ)) ∧ x.2 = κ v := by
  obtain ⟨L, hL, hLs⟩ := hm b hb
  rw [hL, Option.getD_some, ← List.mem_toFinset, hLs]
  simp [coverBlock]

private theorem RSatOfMatch_nodup (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ)
    (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool) (hm : RMatch P r φ s κ) (f : ℕ → ℕ × ℕ)
    (hf : ∀ q < tZ P.n, f q ∈ rBList (tZ P.n))
    (hdet : ∀ q q' x, q < tZ P.n → q' < tZ P.n → x ∈ rDom P (f q).1 (f q).2 →
      x ∈ rDom P (f q').1 (f q').2 → q = q') :
    ((List.range (tZ P.n)).flatMap fun q => (rBSet P r φ (f q)).getD []).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro q hq
    rw [List.mem_range] at hq
    obtain ⟨L, hL, -⟩ := hm _ (hf q hq)
    rw [hL, Option.getD_some]
    exact (rBSet_some P r φ _ L hL).2.1
  · refine List.nodup_range.pairwise_of_forall_ne ?_
    intro q hq q' hq' hne x hx hx'
    rw [List.mem_range] at hq hq'
    have h1 := ((RSatOfMatch_getD_mem P r φ s κ hm _ (hf q hq) x).1 hx).1
    have h2 := ((RSatOfMatch_getD_mem P r φ s κ hm _ (hf q' hq') x).1 hx').1
    exact hne (hdet q q' x hq hq' h1 h2)

/-- **M05.** -/
theorem sat_of_match (P : Digraph) (hwf : P.WellFormed) (r : List ℕ) (φ : ℕ → ℕ)
    (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool) (hc : ColCover P s κ) (hm : RMatch P r φ s κ) :
    rSat P r φ (P.hamWt s) := by
  classical
  set z := tZ P.n with hz
  choose idx hidx using fun v : Fin P.n => RSatOfMatch_exists_idx P (hc.1 v)
  have hidxv : ∀ v w : Fin P.n, idx v = idx w → v = w := by
    intro v w h
    have h1 := (hidx v).2
    rw [h, (hidx w).2] at h1
    exact Fin.ext (Prod.mk.inj h1).1.symm
  -- a pair of the cover
  have hpair : ∀ x : ℕ × Bool, (x.1 < P.arcs.length ∧
      ∃ v : Fin P.n, arcAt P x.1 = ((v : ℕ), (s v : ℕ)) ∧ x.2 = κ v) ↔
      ∃ v : Fin P.n, x = (idx v, κ v) := by
    rintro ⟨i, c⟩
    constructor
    · rintro ⟨hi, v, hv, hc'⟩
      refine ⟨v, ?_⟩
      have := RSatOfMatch_idx_inj P hwf hi (hidx v).1 (by rw [hv, (hidx v).2])
      simp only at this hc'
      rw [this, hc']
    · rintro ⟨v, hv⟩
      simp only [Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact ⟨(hidx v).1, v, (hidx v).2, rfl⟩
  have hmemO : ∀ h < z, ∀ x : ℕ × Bool,
      x ∈ ((List.range z).flatMap fun q => (rBSet P r φ (h, q)).getD []) ↔
      ∃ v : Fin P.n, (v : ℕ) % z = h ∧ x = (idx v, κ v) := by
    intro h hh x
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨q, hq, hx⟩
      rw [RSatOfMatch_getD_mem P r φ s κ hm _ ((rBList_mem _ _).2 ⟨hh, hq⟩),
        RSatOfMatch_rDom_mem] at hx
      obtain ⟨⟨hi, ht, -⟩, hv⟩ := hx
      obtain ⟨v, rfl⟩ := (hpair x).1 ⟨hi, hv⟩
      refine ⟨v, ?_, rfl⟩
      rw [(hidx v).2] at ht
      exact ht
    · rintro ⟨v, hv, rfl⟩
      have hz0 : 0 < z := by omega
      refine ⟨(s v : ℕ) % z, Nat.mod_lt _ hz0, ?_⟩
      rw [RSatOfMatch_getD_mem P r φ s κ hm _ ((rBList_mem _ _).2 ⟨hh, Nat.mod_lt _ hz0⟩),
        RSatOfMatch_rDom_mem]
      refine ⟨⟨(hidx v).1, ?_, ?_⟩, v, (hidx v).2, rfl⟩ <;> simp [(hidx v).2, hv, ← hz]
  have hmemI : ∀ h < z, ∀ x : ℕ × Bool,
      x ∈ ((List.range z).flatMap fun p => (rBSet P r φ (p, h)).getD []) ↔
      ∃ v : Fin P.n, (s v : ℕ) % z = h ∧ x = (idx v, κ v) := by
    intro h hh x
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨q, hq, hx⟩
      rw [RSatOfMatch_getD_mem P r φ s κ hm _ ((rBList_mem _ _).2 ⟨hq, hh⟩),
        RSatOfMatch_rDom_mem] at hx
      obtain ⟨⟨hi, -, ht⟩, hv⟩ := hx
      obtain ⟨v, rfl⟩ := (hpair x).1 ⟨hi, hv⟩
      refine ⟨v, ?_, rfl⟩
      rw [(hidx v).2] at ht
      exact ht
    · rintro ⟨v, hv, rfl⟩
      have hz0 : 0 < z := by omega
      refine ⟨(v : ℕ) % z, Nat.mod_lt _ hz0, ?_⟩
      rw [RSatOfMatch_getD_mem P r φ s κ hm _ ((rBList_mem _ _).2 ⟨Nat.mod_lt _ hz0, hh⟩),
        RSatOfMatch_rDom_mem]
      refine ⟨⟨(hidx v).1, ?_, ?_⟩, v, (hidx v).2, rfl⟩ <;> simp [(hidx v).2, hv, ← hz]
  have hndO : ∀ h < z,
      ((List.range z).flatMap fun q => (rBSet P r φ (h, q)).getD []).Nodup := by
    intro h hh
    refine RSatOfMatch_nodup P r φ s κ hm (fun q => (h, q))
      (fun q hq => (rBList_mem _ _).2 ⟨hh, hq⟩) ?_
    intro q q' x _ _ h1 h2
    rw [RSatOfMatch_rDom_mem] at h1 h2
    exact h1.2.2.symm.trans h2.2.2
  have hndI : ∀ h < z,
      ((List.range z).flatMap fun p => (rBSet P r φ (p, h)).getD []).Nodup := by
    intro h hh
    refine RSatOfMatch_nodup P r φ s κ hm (fun p => (p, h))
      (fun q hq => (rBList_mem _ _).2 ⟨hq, hh⟩) ?_
    intro q q' x _ _ h1 h2
    rw [RSatOfMatch_rDom_mem] at h1 h2
    exact h1.2.1.symm.trans h2.2.1
  -- the value of each constraint
  have hval : ∀ h < z, rCval P r φ h =
      some ((((List.range z).flatMap fun q => (rBSet P r φ (h, q)).getD []).map
        fun x => arcC P x.1).sum) := by
    intro h hh
    simp only [rCval]
    split_ifs with hcond
    · rfl
    exfalso
    refine hcond ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro b hb
      have hb' : b ∈ rBList (tZ P.n) := (List.mem_filter.1 hb).1
      obtain ⟨L, hL, -⟩ := hm b hb'
      simp [hL]
    · intro a ha hah
      rw [List.mem_range] at ha
      set a' : Fin P.n := ⟨a, ha⟩ with ha'
      obtain ⟨w, hw⟩ := hc.2.1.2 a'
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine RSatOfMatch_countP (hndO h hh) (idx a', κ a') ?_
        intro y
        rw [hmemO h hh]
        constructor
        · rintro ⟨⟨v, -, rfl⟩, hy⟩
          simp only [(hidx v).2, decide_eq_true_eq] at hy
          have : v = a' := Fin.ext hy
          rw [this]
        · rintro rfl
          exact ⟨⟨a', hah, rfl⟩, by simp only [(hidx a').2, decide_eq_true_eq]; rfl⟩
      · refine RSatOfMatch_countP (hndI h hh) (idx w, κ w) ?_
        intro y
        rw [hmemI h hh]
        constructor
        · rintro ⟨⟨v, -, rfl⟩, hy⟩
          simp only [(hidx v).2, decide_eq_true_eq] at hy
          have : s v = s w := by rw [hw]; exact Fin.ext hy
          rw [hc.2.1.1 this]
        · rintro rfl
          refine ⟨⟨w, ?_, rfl⟩, ?_⟩
          · rw [hw]; exact hah
          · simp [(hidx w).2, hw, ha']
      · intro x hx y hy hxa hya
        obtain ⟨v, -, rfl⟩ := (hmemO h hh x).1 hx
        obtain ⟨u, -, rfl⟩ := (hmemI h hh y).1 hy
        simp only [(hidx v).2, (hidx u).2] at hxa hya ⊢
        have hv : v = s u := Fin.ext (hxa.trans hya.symm)
        rw [hv, hc.2.2.1 u]
      · intro h0 x hx hxa
        obtain ⟨v, -, rfl⟩ := (hmemO h hh x).1 hx
        simp only [(hidx v).2] at hxa ⊢
        exact hc.2.2.2 v (hxa.trans h0)
  refine ⟨fun h hh => by rw [hval h hh]; rfl, ?_⟩
  -- the total weight
  have hsumh : ∀ h ∈ range z, (rCval P r φ h).getD 0 =
      ∑ v ∈ univ.filter (fun v : Fin P.n => (v : ℕ) % z = h), P.arcWt (v : ℕ) (s v : ℕ) := by
    intro h hh
    rw [Finset.mem_range] at hh
    rw [hval h hh, Option.getD_some, ← List.sum_toFinset _ (hndO h hh)]
    have hset : ((List.range z).flatMap fun q => (rBSet P r φ (h, q)).getD []).toFinset =
        (univ.filter (fun v : Fin P.n => (v : ℕ) % z = h)).image fun v => (idx v, κ v) := by
      ext x
      rw [List.mem_toFinset, hmemO h hh]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
    rw [hset, Finset.sum_image]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [RSatOfMatch_arcC P hwf (hidx v).1, (hidx v).2]
    · intro v _ w _ hvw
      exact hidxv v w (Prod.mk.inj hvw).1
  rw [Finset.sum_congr rfl hsumh]
  unfold Digraph.hamWt
  rcases Nat.eq_zero_or_pos P.n with h0 | h0
  · have : IsEmpty (Fin P.n) := by rw [h0]; infer_instance
    simp
  · have hz0 : 0 < z := RSatOfMatch_tZ_pos _ h0
    exact Finset.sum_fiberwise_of_maps_to (g := fun v : Fin P.n => (v : ℕ) % z)
      (fun v _ => Finset.mem_range.2 (Nat.mod_lt _ hz0)) _

end RingCSP.TspRand
