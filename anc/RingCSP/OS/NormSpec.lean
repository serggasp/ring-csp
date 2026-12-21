module

public import RingCSP.OS.Rep
public import RingCSP.OS.KidSem

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify Groundwork.Sparsify

theorem NormSpec_subP_iff (D C : Clause) : subP D C = true ↔ ∀ a ∈ D, a ∈ C := by
  simp [subP]

theorem NormSpec_subP_iff_fin (D C : Clause) : subP D C = true ↔ D.toFinset ⊆ C.toFinset := by
  simp [subP, Finset.subset_iff]

theorem NormSpec_subP_self (C : Clause) : subP C C = true :=
  (NormSpec_subP_iff C C).2 fun _ h => h

theorem NormSpec_taut_iff (C : Clause) : tautB C = false ↔ nontaut C.toFinset := by
  simp [tautB, nontaut, List.any_eq_false]

theorem NormSpec_redP_eq (s : CNF) : redP s = redLL s := by
  rw [redP, redLL]
  apply List.filter_congr
  intro C _
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine forall₂_congr fun D _ => ?_
  rw [← Bool.not_eq_true, NormSpec_subP_iff, NormSpec_subP_iff]
  tauto

theorem NormSpec_mem_litsOf {Y : CNF} {C : Clause} (hC : C ∈ Y) {a : Lit} (ha : a ∈ C) :
    a ∈ litsOf Y := by
  simp only [litsOf, List.mem_dedup, List.mem_flatMap, id]
  exact ⟨C, hC, ha⟩

theorem NormSpec_canon_toFinset (Y : CNF) {C : Clause} (hC : C ∈ Y) :
    (canonP (litsOf Y) C).toFinset = C.toFinset := by
  ext a
  simp only [canonP, List.mem_toFinset, List.mem_filter, List.elem_eq_mem, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨NormSpec_mem_litsOf hC h, h⟩⟩

theorem NormSpec_canon_eq (Y : CNF) {C D : Clause} (h : C.toFinset = D.toFinset) :
    canonP (litsOf Y) C = canonP (litsOf Y) D := by
  unfold canonP
  apply List.filter_congr
  intro a _
  have hCD : a ∈ C ↔ a ∈ D := by
    rw [← List.mem_toFinset, ← List.mem_toFinset, h]
  rw [List.elem_eq_mem, List.elem_eq_mem]
  exact decide_eq_decide.2 hCD

theorem NormSpec_Z_inj (Y : CNF) :
    ∀ A ∈ (Y.map fun C => canonP (litsOf Y) C).dedup,
      ∀ B ∈ (Y.map fun C => canonP (litsOf Y) C).dedup, A.toFinset = B.toFinset → A = B := by
  intro A hA B hB h
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hA)
  obtain ⟨D, hD, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hB)
  exact NormSpec_canon_eq Y
    ((NormSpec_canon_toFinset Y hC).symm.trans (h.trans (NormSpec_canon_toFinset Y hD)))

theorem NormSpec_rep_dedup (Y : CNF) :
    rep (Y.map fun C => canonP (litsOf Y) C).dedup = rep Y := by
  ext D
  simp only [Rep_mem]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hA)
    exact ⟨C, hC, (NormSpec_canon_toFinset Y hC).symm⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨canonP (litsOf Y) C, List.mem_dedup.2 (List.mem_map.2 ⟨C, hC, rfl⟩),
      NormSpec_canon_toFinset Y hC⟩

theorem NormSpec_rep_filter (X : CNF) :
    rep (X.filter fun C => !tautB C) = (rep X).filter nontaut := by
  ext D
  simp only [Rep_mem, Finset.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨C, ⟨hC, hT⟩, rfl⟩
    exact ⟨⟨C, hC, rfl⟩, (NormSpec_taut_iff C).1 (by simpa using hT)⟩
  · rintro ⟨⟨C, hC, rfl⟩, hn⟩
    exact ⟨C, ⟨hC, by simpa [NormSpec_taut_iff] using hn⟩, rfl⟩

theorem NormSpec_rep_redP (Z : CNF) : rep (redP Z) = minimals (rep Z) := by
  unfold rep
  rw [NormSpec_redP_eq, map_redLL, toFinset_redL]
  rfl

theorem NormSpec_normalL (Y : CNF) (hY : ∀ C ∈ Y, nontaut C.toFinset) :
    NormalL (redP (Y.map fun C => canonP (litsOf Y) C).dedup) := by
  have hZn : (Y.map fun C => canonP (litsOf Y) C).dedup.Nodup := List.nodup_dedup _
  have hsub : ∀ A ∈ redP (Y.map fun C => canonP (litsOf Y) C).dedup,
      A ∈ (Y.map fun C => canonP (litsOf Y) C).dedup := fun A hA => List.mem_of_mem_filter hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨D, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 (hsub C hC))
    exact List.Nodup.filter _ (List.nodup_dedup _)
  · exact List.Nodup.map_on (fun A hA B hB h => NormSpec_Z_inj Y A (hsub A hA) B (hsub B hB) h)
      (hZn.filter _)
  · intro C hC D hD hDC
    rw [NormSpec_rep_redP, NormSpec_rep_dedup] at hC
    rw [NormSpec_rep_redP, NormSpec_rep_dedup] at hD
    exact (Finset.mem_filter.1 hC).2 D (Finset.mem_filter.1 hD).1 hDC
  · intro C hC
    rw [NormSpec_rep_redP, NormSpec_rep_dedup] at hC
    obtain ⟨D, hD, rfl⟩ := (Rep_mem Y C).1 (Finset.mem_filter.1 hC).1
    exact hY D hD

theorem NormSpec_filter_nontaut (X : CNF) :
    ∀ C ∈ X.filter (fun C => !tautB C), nontaut C.toFinset := by
  intro C hC
  exact (NormSpec_taut_iff C).1 (by simpa using (List.mem_filter.1 hC).2)

theorem NormSpec_satF_filter (a : ℕ → Bool) (R : Fm) :
    SatF a (R.filter nontaut) ↔ SatF a R := by
  constructor
  · intro h C hC
    by_cases hn : nontaut C
    · exact h C (Finset.mem_filter.2 ⟨hC, hn⟩)
    · unfold nontaut at hn
      push_neg at hn
      obtain ⟨l, hl, hnl⟩ := hn
      obtain ⟨v, b⟩ := l
      by_cases hv : a v = b
      · exact ⟨(v, b), hl, hv⟩
      · refine ⟨(v, !b), hnl, ?_⟩
        show a v = !b
        generalize a v = x at hv ⊢
        cases x <;> cases b <;> simp_all
  · intro h C hC
    exact h C (Finset.mem_filter.1 hC).1

theorem normalL_normF (X : CNF) : NormalL (normF X) :=
  NormSpec_normalL (X.filter fun C => !tautB C) (NormSpec_filter_nontaut X)

theorem rep_normF (X : CNF) : rep (normF X) = minimals ((rep X).filter nontaut) := by
  unfold normF rootP
  rw [NormSpec_rep_redP, NormSpec_rep_dedup, NormSpec_rep_filter]

theorem sat_normF (a : ℕ → Bool) (X : CNF) : Sat a (normF X) ↔ Sat a X := by
  rw [sat_rep a (normF X), sat_rep a X, rep_normF, satF_minimals, NormSpec_satF_filter]

theorem onVars_normF {n : ℕ} {X : CNF} (hX : OnVars n X) : OnVars n (normF X) := by
  rw [onVars_rep] at hX ⊢
  intro C hC l hl
  rw [rep_normF] at hC
  exact hX C (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).1 l hl

theorem isK_normF {k : ℕ} {X : CNF} (hX : IsK k X) : IsK k (normF X) := by
  refine (isK_rep k (normF X) (normalL_normF X).1).2 ?_
  intro C hC
  rw [rep_normF] at hC
  obtain ⟨D, hD, rfl⟩ := (Rep_mem X C).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hC).1).1
  exact (List.toFinset_card_le D).trans (hX D hD)

theorem NormSpec_antiB_eq {G : CNF} (h : antiB G = true) {C D : Clause} (hC : C ∈ G)
    (hD : D ∈ G) (hDC : subP D C = true) : D = C := by
  unfold antiB at h
  have h1 : (G.filter fun E => subP E C).length = 1 := beq_iff_eq.1 (List.all_eq_true.1 h C hC)
  obtain ⟨X, hX⟩ := List.length_eq_one_iff.1 h1
  have hCm : C ∈ G.filter fun E => subP E C := List.mem_filter.2 ⟨hC, NormSpec_subP_self C⟩
  have hDm : D ∈ G.filter fun E => subP E C := List.mem_filter.2 ⟨hD, hDC⟩
  rw [hX, List.mem_singleton] at hCm hDm
  exact hDm.trans hCm.symm

theorem NormSpec_nodup_of_antiB {G : CNF} (h : antiB G = true) : G.Nodup := by
  unfold antiB at h
  rw [List.nodup_iff_count_le_one]
  intro C
  by_cases hC : C ∈ G
  · have h1 : (G.filter fun D => subP D C).length = 1 :=
      beq_iff_eq.1 (List.all_eq_true.1 h C hC)
    have key : G.count C ≤ (G.filter fun D => subP D C).length := by
      rw [← List.countP_eq_length_filter]
      exact List.countP_mono_left fun x _ hx => by
        have hxC := beq_iff_eq.1 hx
        subst hxC
        exact NormSpec_subP_self _
    exact key.trans h1.le
  · rw [List.count_eq_zero.2 hC]
    exact Nat.zero_le _

theorem normalB_iff (G : CNF) : normalB G = true ↔ NormalL G := by
  unfold normalB
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hall, hanti⟩
    have hdn : ∀ C ∈ G, C.Nodup := by
      intro C hC
      have hh := hall C hC
      rw [Bool.and_eq_true] at hh
      have h1 : C.dedup.length = C.length := beq_iff_eq.1 hh.1
      have h2 : C.dedup = C := (List.dedup_sublist C).eq_of_length h1
      have h3 := List.nodup_dedup C
      rwa [h2] at h3
    have hGn : G.Nodup := NormSpec_nodup_of_antiB hanti
    refine ⟨hdn, ?_, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ hGn
      intro C hC D hD h
      exact (NormSpec_antiB_eq hanti hC hD
        ((NormSpec_subP_iff_fin D C).2 (by intro x hx; rw [h]; exact hx))).symm
    · intro C hC D hD hDC
      obtain ⟨C0, hC0, rfl⟩ := (Rep_mem G C).1 hC
      obtain ⟨D0, hD0, rfl⟩ := (Rep_mem G D).1 hD
      rw [NormSpec_antiB_eq hanti hC0 hD0 ((NormSpec_subP_iff_fin D0 C0).2 hDC)]
    · intro C hC
      obtain ⟨D, hD, rfl⟩ := (Rep_mem G C).1 hC
      have hh := hall D hD
      rw [Bool.and_eq_true] at hh
      exact (NormSpec_taut_iff D).1 (by simpa using hh.2)
  · rintro ⟨hdn, hmap, hanti, hnt⟩
    refine ⟨fun C hC => ?_, ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨beq_iff_eq.2 ?_, ?_⟩
      · rw [(hdn C hC).dedup]
      · exact by simpa using (NormSpec_taut_iff C).2 (hnt _ (Rep_mem_of G hC))
    · unfold antiB
      rw [List.all_eq_true]
      intro C hC
      have hGn : G.Nodup := List.Nodup.of_map _ hmap
      have hinj := List.inj_on_of_nodup_map hmap
      have hall : ∀ D ∈ G.filter (fun D => subP D C), D = C := by
        intro D hD
        obtain ⟨hDG, hDC⟩ := List.mem_filter.1 hD
        exact hinj hDG hC (hanti _ (Rep_mem_of G hC) _ (Rep_mem_of G hDG)
          ((NormSpec_subP_iff_fin D C).1 hDC))
      have hLn : (G.filter fun D => subP D C).Nodup := hGn.filter _
      have hCL : C ∈ G.filter fun D => subP D C := List.mem_filter.2 ⟨hC, NormSpec_subP_self C⟩
      have hrep : G.filter (fun D => subP D C) =
          List.replicate (G.filter fun D => subP D C).length C :=
        List.eq_replicate_iff.2 ⟨rfl, hall⟩
      have hnd : (List.replicate (G.filter fun D => subP D C).length C).Nodup := by
        rw [← hrep]
        exact hLn
      have hle := List.nodup_replicate.1 hnd
      have hpos := List.length_pos_of_mem hCL
      apply beq_iff_eq.2
      omega

end RingCSP.OS
