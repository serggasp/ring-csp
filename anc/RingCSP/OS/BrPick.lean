module

public import RingCSP.OS.Rep

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify Groundwork.Sparsify

/-! ## Helpers (prefix `BrPick_`) -/

theorem BrPick_pw_all {β : Type} {R : β → β → Prop} :
    ∀ (l : List β), (∀ x ∈ l, ∀ y ∈ l, R x y) → l.Pairwise R
  | [], _ => by simp
  | a :: l, h => by
    rw [List.pairwise_cons]
    exact ⟨fun b hb => h a (by simp) b (by simp [hb]),
      BrPick_pw_all l (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))⟩

theorem BrPick_step (a : Lit) (L : Clause) (k s : ℕ) :
    (((a :: L).zip (List.range (k + 1))).filter (fun p => s.testBit p.2)).map Prod.fst =
      (if s.testBit 0 then [a] else []) ++
        (((L.zip (List.range k)).filter (fun p => (s / 2).testBit p.2)).map Prod.fst) := by
  rw [List.range_succ_eq_map, List.zip_cons_cons, List.zip_map_right]
  simp [List.filter_cons, List.filter_map, Nat.testBit_succ, Function.comp_def]
  split <;> simp

theorem BrPick_cover : ∀ (L : Clause) (k : ℕ), L.Nodup → L.length ≤ k →
    ∀ Hf : FCl, (∀ x ∈ Hf, x ∈ L) →
      ∃ s, s < 2 ^ k ∧ ∀ x, x ∈ ((L.zip (List.range k)).filter (fun p => s.testBit p.2)).map Prod.fst
        ↔ x ∈ Hf
  | [], k, _, _, Hf, hHf => by
    refine ⟨0, by positivity, fun x => ?_⟩
    have : x ∉ Hf := fun h => by simpa using hHf x h
    simp [this]
  | a :: L, k, hnd, hlen, Hf, hHf => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hlen; omega⟩
    have hnd' := List.nodup_cons.1 hnd
    have hlen' : L.length ≤ k' := by simp at hlen; omega
    obtain ⟨s', hs', hmem⟩ := BrPick_cover L k' hnd'.2 hlen' (Hf.erase a) (fun x hx => by
      have h1 := Finset.mem_erase.1 hx
      have h2 := hHf x h1.2
      rcases List.mem_cons.1 h2 with h | h
      · exact absurd h h1.1
      · exact h)
    have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ]; ring
    by_cases ha : a ∈ Hf
    · refine ⟨2 * s' + 1, by omega, fun x => ?_⟩
      have hb : (2 * s' + 1).testBit 0 = true := by
        rw [Nat.testBit_zero]; simp
      have hd : (2 * s' + 1) / 2 = s' := by omega
      rw [BrPick_step, hb, hd]
      simp only [ite_true, List.mem_append, List.mem_singleton]
      constructor
      · rintro (rfl | h)
        · exact ha
        · exact (Finset.mem_erase.1 ((hmem x).1 h)).2
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ((hmem x).2 (Finset.mem_erase.2 ⟨hxa, hx⟩))
    · refine ⟨2 * s', by omega, fun x => ?_⟩
      have hb : (2 * s').testBit 0 = false := by
        rw [Nat.testBit_zero]; simp
      have hd : (2 * s') / 2 = s' := by omega
      rw [BrPick_step, hb, hd]
      simp only [Bool.false_eq_true, ite_false, List.nil_append]
      rw [hmem x]
      constructor
      · intro h
        exact (Finset.mem_erase.1 h).2
      · intro hx
        exact Finset.mem_erase.2 ⟨fun h => ha (h ▸ hx), hx⟩

theorem BrPick_subsK_sub (k : ℕ) (C : Clause) (s : ℕ) :
    List.Sublist ((((C.take k).zip (List.range k)).filter fun p => s.testBit p.2).map Prod.fst) C := by
  refine List.Sublist.trans ((List.filter_sublist).map Prod.fst) ?_
  rw [List.map_fst_zip (by simp)]
  exact List.take_sublist _ _

theorem BrPick_subsK_mem (k : ℕ) (C : Clause) (hC : C.Nodup) (H : Clause) (hH : H ∈ subsK k C) :
    H.Nodup ∧ ∀ x ∈ H, x ∈ C := by
  unfold subsK at hH
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 hH
  have hs := BrPick_subsK_sub k C s
  exact ⟨hC.sublist hs, fun x hx => hs.subset hx⟩

theorem BrPick_subsK_cover (k : ℕ) (C : Clause) (hC : C.Nodup) (hlen : C.length ≤ k)
    (Hf : FCl) (hHf : ∀ x ∈ Hf, x ∈ C) : ∃ H ∈ subsK k C, ∀ x, x ∈ H ↔ x ∈ Hf := by
  have hT : C.take k = C := List.take_of_length_le hlen
  obtain ⟨s, hs, hmem⟩ := BrPick_cover (C.take k) k (by rw [hT]; exact hC)
    (by rw [List.length_take]; omega) Hf (fun x hx => by rw [hT]; exact hHf x hx)
  refine ⟨_, List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩, ?_⟩
  intro x
  exact hmem x

theorem BrPick_chList_mem {k c h : ℕ} (hch : (c, h) ∈ chList k) :
    1 ≤ h ∧ h < c ∧ c ≤ k := by
  unfold chList at hch
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range,
    Prod.mk.injEq, decide_eq_true_eq, Bool.and_eq_true] at hch
  obtain ⟨c', hc', h', ⟨hh', hh1, hh2⟩, rfl, rfl⟩ := hch
  omega

theorem BrPick_chList_intro {k c h : ℕ} (h1 : 1 ≤ h) (h2 : h < c) (h3 : c ≤ k) :
    (c, h) ∈ chList k := by
  unfold chList
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range,
    Prod.mk.injEq, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨c, by omega, h, ⟨by omega, h1, h2⟩, rfl, rfl⟩

theorem BrPick_chList_pw (k : ℕ) :
    (chList k).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)) := by
  unfold chList
  rw [List.pairwise_flatMap]
  constructor
  · intro c _
    rw [List.pairwise_map]
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_reverse]
    exact (List.pairwise_lt_range).imp (fun {a b} h => Or.inr ⟨rfl, h.le⟩)
  · refine (List.pairwise_lt_range).imp (fun {a b} hab x hx y hy => ?_)
    simp only [List.mem_map] at hx hy
    obtain ⟨h, _, rfl⟩ := hx
    obtain ⟨h', _, rfl⟩ := hy
    exact Or.inl hab

theorem BrPick_cands_key {k : ℕ} {G : CNF} (ch : ℕ × ℕ) (x : ℕ × Clause)
    (hx : x ∈ (G.filter fun C => C.length == ch.1).flatMap fun C =>
      ((subsK k C).filter fun H => H.length == ch.2).map fun H => (ch.1, H)) :
    x.1 = ch.1 ∧ x.2.length = ch.2 := by
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  obtain ⟨C, _, H, ⟨_, hH⟩, rfl⟩ := hx
  exact ⟨rfl, hH⟩

theorem BrPick_cands_pw (k : ℕ) (G : CNF) :
    (cands k G).Pairwise (fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ y.2.length ≤ x.2.length)) := by
  unfold cands
  rw [List.pairwise_flatMap]
  constructor
  · intro ch _
    refine BrPick_pw_all _ (fun x hx y hy => ?_)
    obtain ⟨hx1, hx2⟩ := BrPick_cands_key ch x hx
    obtain ⟨hy1, hy2⟩ := BrPick_cands_key ch y hy
    exact Or.inr ⟨hx1.trans hy1.symm, by omega⟩
  · refine (BrPick_chList_pw k).imp (fun {a b} hab x hx y hy => ?_)
    obtain ⟨hx1, hx2⟩ := BrPick_cands_key a x hx
    obtain ⟨hy1, hy2⟩ := BrPick_cands_key b y hy
    rw [hx1, hx2, hy1, hy2]
    exact hab

theorem BrPick_cands_mem {k : ℕ} {G : CNF} {c : ℕ} {H : Clause} (h : (c, H) ∈ cands k G) :
    (c, H.length) ∈ chList k ∧ ∃ C ∈ G, C.length = c ∧ H ∈ subsK k C := by
  unfold cands at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨⟨c', h'⟩, hch, C, ⟨hC, hCl⟩, H', ⟨hH', hHl⟩, hc, hHH⟩ := h
  have hc' : c' = c := hc
  have hH'' : H' = H := hHH
  subst hc' hH''
  refine ⟨?_, C, hC, hCl, hH'⟩
  show (c', H'.length) ∈ chList k
  rw [hHl]
  exact hch

theorem BrPick_mem_cands {k : ℕ} {G : CNF} {c : ℕ} {H C : Clause} (hC : C ∈ G)
    (hCl : C.length = c) (hH : H ∈ subsK k C) (hch : (c, H.length) ∈ chList k) :
    (c, H) ∈ cands k G := by
  unfold cands
  refine List.mem_flatMap.2 ⟨(c, H.length), hch, List.mem_flatMap.2 ⟨C, ?_, ?_⟩⟩
  · simp [hC, hCl]
  · exact List.mem_map.2 ⟨H, List.mem_filter.2 ⟨hH, by simp⟩, rfl⟩

theorem BrPick_subP_iff (D C : Clause) : subP D C = true ↔ ∀ a ∈ D, a ∈ C := by
  simp [subP]

theorem BrPick_deg {G : CNF} (hG : NormalL G) {c : ℕ} {H : Clause} :
    deg (rep G) c H.toFinset = (overP G c H).length := by
  have hsub : List.Sublist (overP G c H) G := List.filter_sublist
  have hN : ((overP G c H).map List.toFinset).Nodup := hG.2.1.sublist (hsub.map _)
  have hset : (rep G).filter (fun C => C.card = c ∧ H.toFinset ⊆ C) =
      ((overP G c H).map List.toFinset).toFinset := by
    ext D
    simp only [Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hD, hcard, hsub'⟩
      obtain ⟨C, hC, rfl⟩ := (Rep_mem G D).1 hD
      have hClen : C.toFinset.card = C.length := List.toFinset_card_of_nodup (hG.1 C hC)
      refine List.mem_map.2 ⟨C, ?_, rfl⟩
      unfold overP
      refine List.mem_filter.2 ⟨hC, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, (BrPick_subP_iff H C).2 (fun a ha => ?_)⟩
      exact List.mem_toFinset.1 (hsub' (List.mem_toFinset.2 ha))
    · intro hD
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hD
      unfold overP at hC
      obtain ⟨hCG, hp⟩ := List.mem_filter.1 hC
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      have hp2 := (BrPick_subP_iff H C).1 hp.2
      refine ⟨(Rep_mem G _).2 ⟨C, hCG, rfl⟩, ?_, ?_⟩
      · rw [List.toFinset_card_of_nodup (hG.1 C hCG), hp.1]
      · intro x hx
        exact List.mem_toFinset.2 (hp2 x (List.mem_toFinset.1 hx))
  unfold deg
  rw [hset, List.toFinset_card_of_nodup hN, List.length_map]

theorem BrPick_violB_iff {G : CNF} (hG : NormalL G) {M c : ℕ} (hM : 2 ≤ M) {H : Clause}
    (hH : H.Nodup) (h1 : 1 ≤ H.length) (h2 : H.length < c) :
    violB M G c H = true ↔ Viol M (rep G) c H.toFinset := by
  unfold violB Viol
  rw [BrPick_deg hG, List.toFinset_card_of_nodup hH]
  simp only [decide_eq_true_eq]
  have hMpos : 0 < M ^ (c - H.length) := pow_pos (by omega) _
  have hne : H.toFinset.Nonempty := by
    cases H with
    | nil => simp at h1
    | cons x H => exact ⟨x, by simp⟩
  constructor
  · intro h
    have h' := (Nat.le_div_iff_mul_le hMpos).1 h
    rw [one_mul] at h'
    exact ⟨hne, h2, by omega, h'⟩
  · rintro ⟨_, _, _, hle⟩
    exact (Nat.le_div_iff_mul_le hMpos).2 (by rw [one_mul]; exact hle)

theorem BrPick_cand_of_viol {k M c : ℕ} {G : CNF} (hG : NormalL G) (hk : IsK k G) {Hf : FCl}
    (hV : Viol M (rep G) c Hf) : ∃ H : Clause, (c, H) ∈ cands k G ∧ H.toFinset = Hf := by
  obtain ⟨hne, hlt, hpos, _⟩ := hV
  unfold deg at hpos
  obtain ⟨D, hD⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter] at hD
  obtain ⟨hDrep, hDcard, hDsub⟩ := hD
  obtain ⟨C, hC, rfl⟩ := (Rep_mem G D).1 hDrep
  have hCnd := hG.1 C hC
  have hClen : C.length = c := by
    rw [← List.toFinset_card_of_nodup hCnd]
    exact hDcard
  have hkC : C.length ≤ k := hk C hC
  obtain ⟨H, hHmem, hHiff⟩ := BrPick_subsK_cover k C hCnd hkC Hf
    (fun x hx => List.mem_toFinset.1 (hDsub hx))
  have hHfin : H.toFinset = Hf := by
    ext x
    rw [List.mem_toFinset]
    exact hHiff x
  have hHnd := (BrPick_subsK_mem k C hCnd H hHmem).1
  have hHlen : H.length = Hf.card := by
    rw [← hHfin, List.toFinset_card_of_nodup hHnd]
  have hpos' : 0 < Hf.card := Finset.card_pos.2 hne
  refine ⟨H, BrPick_mem_cands hC hClen hHmem ?_, hHfin⟩
  exact BrPick_chList_intro (by omega) (by omega) (by omega)

theorem BrPick_pick_order {k M c : ℕ} {G : CNF} {H : Clause} {as bs : List (ℕ × Clause)}
    (hG : NormalL G) (hM : 2 ≤ M)
    (hsplit : cands k G = as ++ (c, H) :: bs)
    (hbefore : ∀ a ∈ as, !(violB M G a.1 a.2))
    {c' : ℕ} {H'' : Clause} (hmem : (c', H'') ∈ cands k G)
    (hV : Viol M (rep G) c' H''.toFinset) :
    H''.Nodup ∧ c ≤ c' ∧ (c' = c → H''.length ≤ H.length) := by
  have hsorted := BrPick_cands_pw k G
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsorted
  obtain ⟨hch, C, hC, hCl, hHs⟩ := BrPick_cands_mem hmem
  obtain ⟨hnd, _⟩ := BrPick_subsK_mem k C (hG.1 C hC) H'' hHs
  obtain ⟨h1, h2, _⟩ := BrPick_chList_mem hch
  have hvb : violB M G c' H'' = true := (BrPick_violB_iff hG hM hnd h1 h2).2 hV
  rw [hsplit, List.mem_append, List.mem_cons] at hmem
  rcases hmem with hin | heq | hin
  · exfalso
    have := hbefore _ hin
    simp [hvb] at this
  · simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hnd, le_refl _, fun _ => le_refl _⟩
  · have hR := hsorted.2.1.1 _ hin
    simp only at hR
    exact ⟨hnd, by omega, fun hc => by omega⟩

theorem pick_none {k M : ℕ} {G : CNF} (hG : NormalL G) (hk : IsK k G) (hM : 2 ≤ M) :
    pick k M G = none ↔ ∀ c H, ¬ Viol M (rep G) c H := by
  unfold pick
  rw [List.find?_eq_none]
  constructor
  · intro h c Hf hV
    obtain ⟨H, hmem, hHf⟩ := BrPick_cand_of_viol hG hk hV
    obtain ⟨hch, C, hC, hCl, hHs⟩ := BrPick_cands_mem hmem
    obtain ⟨hnd, _⟩ := BrPick_subsK_mem k C (hG.1 C hC) H hHs
    obtain ⟨h1, h2, _⟩ := BrPick_chList_mem hch
    have hvb : violB M G c H = true := (BrPick_violB_iff hG hM hnd h1 h2).2 (hHf ▸ hV)
    exact absurd hvb (h (c, H) hmem)
  · rintro h ⟨c, H⟩ hx hv
    change violB M G c H = true at hv
    obtain ⟨hch, C, hC, hCl, hHs⟩ := BrPick_cands_mem hx
    obtain ⟨hnd, _⟩ := BrPick_subsK_mem k C (hG.1 C hC) H hHs
    obtain ⟨h1, h2, _⟩ := BrPick_chList_mem hch
    exact h c H.toFinset ((BrPick_violB_iff hG hM hnd h1 h2).1 hv)

theorem pick_some {k M c : ℕ} {G : CNF} {H : Clause} (hG : NormalL G) (hk : IsK k G) (hM : 2 ≤ M)
    (h : pick k M G = some (c, H)) : H.Nodup ∧ Chosen M (rep G) c H.toFinset := by
  unfold pick at h
  rw [List.find?_eq_some_iff_append] at h
  obtain ⟨hp, as, bs, hsplit, hbefore⟩ := h
  have hpc : violB M G c H = true := hp
  have hmem : (c, H) ∈ cands k G := by rw [hsplit]; simp
  obtain ⟨hch, C, hC, hCl, hHs⟩ := BrPick_cands_mem hmem
  obtain ⟨hnd, _⟩ := BrPick_subsK_mem k C (hG.1 C hC) H hHs
  obtain ⟨h1, h2, _⟩ := BrPick_chList_mem hch
  have hV : Viol M (rep G) c H.toFinset := (BrPick_violB_iff hG hM hnd h1 h2).1 hpc
  refine ⟨hnd, hV, ?_, ?_⟩
  · intro c' H' hV'
    obtain ⟨H'', hmem', hH''⟩ := BrPick_cand_of_viol hG hk hV'
    exact (BrPick_pick_order hG hM hsplit hbefore hmem' (by rw [hH'']; exact hV')).2.1
  · intro H' hV'
    obtain ⟨H'', hmem', hH''⟩ := BrPick_cand_of_viol hG hk hV'
    obtain ⟨hnd'', _, hle⟩ := BrPick_pick_order hG hM hsplit hbefore hmem'
      (by rw [hH'']; exact hV')
    rw [← hH'', List.toFinset_card_of_nodup hnd'', List.toFinset_card_of_nodup hnd]
    exact hle rfl

end RingCSP.OS
