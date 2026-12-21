module

public import RingCSP.OS.NormSpec
public import RingCSP.OS.BrPick

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify Groundwork.Sparsify

theorem BrSpec_nontaut_mono {C D : FCl} (hC : nontaut C) (hDC : D ⊆ C) : nontaut D :=
  fun l hl hn => hC l (hDC hl) (hDC hn)

theorem BrSpec_nontaut_single (l : Lit) : nontaut ({negL l} : FCl) := by
  intro x hx hn
  rw [Finset.mem_singleton] at hx hn
  subst hx
  obtain ⟨v, b⟩ := l
  cases b <;> simp [negL] at hn

theorem BrSpec_rep_append (X Y : CNF) : rep (X ++ Y) = rep X ∪ rep Y := by
  ext D
  simp only [Rep_mem, Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨C, hC | hC, rfl⟩
    · exact Or.inl ⟨C, hC, rfl⟩
    · exact Or.inr ⟨C, hC, rfl⟩
  · rintro (⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩)
    · exact ⟨C, Or.inl hC, rfl⟩
    · exact ⟨C, Or.inr hC, rfl⟩

theorem BrSpec_rep_single (H : Clause) : rep [H] = {H.toFinset} := by
  unfold rep
  simp

theorem BrSpec_minusP_toFinset (H C : Clause) : (minusP H C).toFinset = C.toFinset \ H.toFinset := by
  ext a
  simp [minusP]

theorem BrSpec_mem_overP {G : CNF} {c : ℕ} {H C : Clause} :
    C ∈ overP G c H ↔ C ∈ G ∧ C.length = c ∧ H.toFinset ⊆ C.toFinset := by
  simp only [overP, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, NormSpec_subP_iff_fin]

theorem BrSpec_mem_sel {F : Fm} {c : ℕ} {H S : FCl} :
    S ∈ sel F c H ↔ S ∈ F ∧ S.card = c ∧ H ⊆ S := by
  unfold sel
  exact Finset.mem_filter

theorem BrSpec_mem_restL {G : CNF} (c : ℕ) (H : Clause) (hG : NormalL G) (D : FCl) :
    D ∈ rep (restL G c H) ↔ ∃ C ∈ G, C.toFinset = D ∧ ¬ (D.card = c ∧ H.toFinset ⊆ D) := by
  have key : ∀ C ∈ G, (C.length = c ∧ subP H C = true) ↔
      (C.toFinset.card = c ∧ H.toFinset ⊆ C.toFinset) := by
    intro C hC
    rw [NormSpec_subP_iff_fin, List.toFinset_card_of_nodup (hG.1 C hC)]
  rw [Rep_mem]
  constructor
  · rintro ⟨C, hC, rfl⟩
    unfold restL at hC
    rw [List.mem_filter] at hC
    refine ⟨C, hC.1, rfl, fun hk => ?_⟩
    have hk' : (decide (C.length = c) && subP H C) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact (key C hC.1).2 hk
    simp [hk'] at hC
  · rintro ⟨C, hC, rfl, hn⟩
    refine ⟨C, ?_, rfl⟩
    unfold restL
    rw [List.mem_filter]
    refine ⟨hC, ?_⟩
    cases hb : (decide (C.length = c) && subP H C)
    · rfl
    · exfalso
      rw [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hn ((key C hC).1 hb)

theorem BrSpec_rep_restL {G : CNF} (c : ℕ) (H : Clause) (hG : NormalL G) :
    rep (restL G c H) = rep G \ sel (rep G) c H.toFinset := by
  ext D
  rw [BrSpec_mem_restL c H hG D, Finset.mem_sdiff, BrSpec_mem_sel, Rep_mem]
  constructor
  · rintro ⟨C, hC, hCD, hn⟩
    exact ⟨⟨C, hC, hCD⟩, fun ⟨_, hk⟩ => hn hk⟩
  · rintro ⟨⟨C, hC, hCD⟩, hn⟩
    exact ⟨C, hC, hCD, fun hk => hn ⟨⟨C, hC, hCD⟩, hk⟩⟩

theorem BrSpec_rep_overP {G : CNF} (c : ℕ) (H : Clause) (hG : NormalL G) :
    rep ((overP G c H).map (minusP H)) = (sel (rep G) c H.toFinset).image (· \ H.toFinset) := by
  ext D
  constructor
  · intro hD
    rw [Rep_mem] at hD
    obtain ⟨E, hE, rfl⟩ := hD
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hE
    obtain ⟨hCG, hlen, hsub⟩ := BrSpec_mem_overP.1 hC
    rw [BrSpec_minusP_toFinset] at *
    refine Finset.mem_image.2 ⟨C.toFinset, ?_, rfl⟩
    simp only [sel, Finset.mem_filter]
    refine ⟨Rep_mem_of G hCG, ?_, hsub⟩
    rw [List.toFinset_card_of_nodup (hG.1 C hCG), hlen]
  · intro hD
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hD
    simp only [sel, Finset.mem_filter] at hS
    obtain ⟨hSr, hScard, hHS⟩ := hS
    obtain ⟨C, hCG, rfl⟩ := (Rep_mem G S).1 hSr
    rw [Rep_mem]
    refine ⟨minusP H C, List.mem_map.2 ⟨C, ?_, rfl⟩, BrSpec_minusP_toFinset H C⟩
    refine BrSpec_mem_overP.2 ⟨hCG, ?_, hHS⟩
    rw [← List.toFinset_card_of_nodup (hG.1 C hCG)]
    exact hScard

theorem BrSpec_rep_units (H : Clause) : rep (H.map fun l => [negL l]) = units H.toFinset := by
  ext D
  simp only [rep, units, List.mem_toFinset, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨E, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, by simp⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨[negL l], ⟨l, hl, rfl⟩, by simp⟩

theorem guardB_iff (k M : ℕ) (G : CNF) : guardB k M G = true ↔ 2 ≤ M ∧ IsK k G ∧ NormalL G := by
  unfold guardB IsK
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, normalB_iff]
  simp only [decide_eq_true_eq]
  tauto

theorem rep_kidAL {M c : ℕ} {G : CNF} {H : Clause} (hG : NormalL G) (hH : H.Nodup)
    (hV : Viol M (rep G) c H.toFinset) : rep (kidAL G c H) = kidA (rep G) c H.toFinset := by
  obtain ⟨C, hC⟩ := Finset.card_pos.1 hV.2.2.1
  obtain ⟨hCr, -, hHC⟩ := Finset.mem_filter.1 hC
  have hnt : nontaut H.toFinset := BrSpec_nontaut_mono (hG.2.2.2 C hCr) hHC
  have hnt' : ∀ x ∈ rep G \ sel (rep G) c H.toFinset ∪ {H.toFinset}, nontaut x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hG.2.2.2 x (Finset.mem_sdiff.1 hx).1
    · rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hnt
  unfold kidAL kidA
  rw [rep_normF, BrSpec_rep_append, BrSpec_rep_restL c H hG, BrSpec_rep_single,
    Finset.filter_true_of_mem hnt']

theorem rep_kidBL {M c : ℕ} {G : CNF} {H : Clause} (hG : NormalL G) (hH : H.Nodup)
    (hV : Viol M (rep G) c H.toFinset) : rep (kidBL G c H) = kidB (rep G) c H.toFinset := by
  have hnt' : ∀ x ∈ rep G \ sel (rep G) c H.toFinset ∪
      (sel (rep G) c H.toFinset).image (· \ H.toFinset) ∪ units H.toFinset, nontaut x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hG.2.2.2 x (Finset.mem_sdiff.1 hx).1
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hx
        exact BrSpec_nontaut_mono (hG.2.2.2 S (BrSpec_mem_sel.1 hS).1)
          (fun a ha => (Finset.mem_sdiff.1 ha).1)
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact BrSpec_nontaut_single l
  unfold kidBL kidB
  rw [rep_normF, BrSpec_rep_append, BrSpec_rep_append, BrSpec_rep_restL c H hG,
    BrSpec_rep_overP c H hG, BrSpec_rep_units, Finset.filter_true_of_mem hnt']

theorem br_none_iff {k M : ℕ} {G : CNF} (hG : NormalL G) (hk : IsK k G) (hM : 2 ≤ M) :
    br k M G = none ↔ ∀ c H, ¬ Viol M (rep G) c H := by
  have hg : guardB k M G = true := (guardB_iff k M G).2 ⟨hM, hk, hG⟩
  unfold br
  simp only [hg, Bool.cond_true, Option.map_eq_none_iff]
  exact pick_none hG hk hM

theorem br_some {k M : ℕ} {G A B : CNF} (h : br k M G = some (A, B)) :
    NormalL G ∧ IsK k G ∧ 2 ≤ M ∧ ∃ c H, Chosen M (rep G) c H ∧ NormalL A ∧ NormalL B ∧
      rep A = kidA (rep G) c H ∧ rep B = kidB (rep G) c H := by
  have hg : guardB k M G = true := by
    cases hb : guardB k M G
    · simp [br, hb] at h
    · rfl
  obtain ⟨hM, hk, hG⟩ := (guardB_iff k M G).1 hg
  unfold br at h
  simp only [hg, Bool.cond_true] at h
  rcases hp : pick k M G with _ | ⟨c, H⟩
  · rw [hp] at h
    simp at h
  · rw [hp] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hHn, hch⟩ := pick_some hG hk hM hp
    refine ⟨hG, hk, hM, c, H.toFinset, hch, ?_, ?_, rep_kidAL hG hHn hch.1,
      rep_kidBL hG hHn hch.1⟩
    · unfold kidAL
      exact normalL_normF _
    · unfold kidBL
      exact normalL_normF _

end RingCSP.OS
