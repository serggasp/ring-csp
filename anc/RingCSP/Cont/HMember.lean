module

public import RingCSP.Cont.HDefs

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

/-- In a linkage of class `k`, the number of arcs is `|X| + |I|`. -/
private theorem card_of_linkElig (G : Digraph) (k : HClass) (S : Finset ℕ)
    (h : LinkElig G k S) : S.card = k.1.card + k.2.1.card := by
  obtain ⟨hL, hX, hI, -, -, -⟩ := h
  have h1 : (tailsOf G S).card = S.card := by
    unfold tailsOf
    rw [Finset.card_image_of_injOn]
    intro i hi j hj hij
    exact hL.2.1 i hi j hj hij
  have h2 : (tailsOf G S).card = (lkX G S).card + (lkI G S).card :=
    (Finset.card_sdiff_add_card_inter _ _).symm
  rw [← h1, h2, hX, hI]

/-- A perfect matching is the zip of the sorted `Y` with a permutation of the sorted `X`. -/
private theorem pm_mem_pmList (X Y : Finset ℕ) (M : Finset (ℕ × ℕ)) (hM : IsPM X Y M) :
    M ∈ pmList X Y := by
  obtain ⟨hsub, hY1, hX1⟩ := hM
  have hpart : ∀ y ∈ Y, ∃ x, (y, x) ∈ M ∧ ∀ x', (y, x') ∈ M → x' = x := by
    intro y hy
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hY1 y hy)
    have hpM : p ∈ M.filter (fun q => q.1 = y) := by
      rw [hp]; exact Finset.mem_singleton_self p
    rw [Finset.mem_filter] at hpM
    refine ⟨p.2, ?_, ?_⟩
    · have : (y, p.2) = p := Prod.ext hpM.2.symm rfl
      rw [this]; exact hpM.1
    · intro x' hx'
      have hmem : (y, x') ∈ M.filter (fun q => q.1 = y) := Finset.mem_filter.mpr ⟨hx', rfl⟩
      rw [hp, Finset.mem_singleton] at hmem
      exact congrArg Prod.snd hmem
  choose! g hg hguniq using hpart
  have hmemM : ∀ p ∈ M, p.1 ∈ Y ∧ g p.1 = p.2 := by
    intro p hp
    have hp' := Finset.mem_product.mp (hsub hp)
    exact ⟨hp'.1, (hguniq p.1 hp'.1 p.2 (by rw [Prod.mk.eta]; exact hp)).symm⟩
  have hginj : ∀ y ∈ Y, ∀ y' ∈ Y, g y = g y' → y = y' := by
    intro y hy y' hy' h
    have hxX : g y ∈ X := (Finset.mem_product.mp (hsub (hg y hy))).2
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hX1 (g y) hxX)
    have h1 : (y, g y) ∈ M.filter (fun q => q.2 = g y) :=
      Finset.mem_filter.mpr ⟨hg y hy, rfl⟩
    have h2 : (y', g y) ∈ M.filter (fun q => q.2 = g y) :=
      Finset.mem_filter.mpr ⟨by rw [h]; exact hg y' hy', rfl⟩
    rw [ha, Finset.mem_singleton] at h1 h2
    exact congrArg Prod.fst (h1.trans h2.symm)
  have hys : (Y.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hnd : ((Y.sort (· ≤ ·)).map g).Nodup :=
    hys.map_on fun y hy y' hy' h =>
      hginj y ((Finset.mem_sort _).mp hy) y' ((Finset.mem_sort _).mp hy') h
  have hperm : ((Y.sort (· ≤ ·)).map g).Perm (X.sort (· ≤ ·)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hnd (Finset.sort_nodup _ _)
    rw [Finset.sort_toFinset]
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (Finset.mem_product.mp (hsub (hg y hy))).2
    · intro hx
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hX1 x hx)
      have hpM : p ∈ M.filter (fun q => q.2 = x) := by
        rw [hp]; exact Finset.mem_singleton_self p
      rw [Finset.mem_filter] at hpM
      refine ⟨p.1, (hmemM p hpM.1).1, ?_⟩
      rw [(hmemM p hpM.1).2, hpM.2]
  have hzip : ∀ l : List ℕ, l.zip (l.map g) = l.map (fun y => (y, g y)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  unfold pmList
  rw [List.mem_map]
  refine ⟨(Y.sort (· ≤ ·)).map g, List.mem_permutations.mpr hperm, ?_⟩
  rw [hzip]
  ext p
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hg y hy
  · intro hp
    exact ⟨p.1, (hmemM p hp).1, Prod.ext rfl (hmemM p hp).2⟩

theorem memHOracle_eq (G : Digraph) (S : Finset ℕ) : memHOracle G S = memH G S := by
  classical
  have hH : memH G S = true ↔
      (S = ∅ ∨ ∃ k, LinkElig G k S ∧ ∀ S', LinkElig G k S' →
        setWt (hWt G) S ≤ setWt (hWt G) S') := by
    unfold memH IsCanon
    exact decide_eq_true_iff
  rw [Bool.eq_iff_iff, hH]
  unfold memHOracle
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hL, M, hMmem, hel, hbound⟩)
    · exact Or.inl h
    · refine Or.inr ⟨(lkX G S, lkI G S, lkY G S, M), hel, ?_⟩
      intro S' hS'
      exact hbound S' (Finset.mem_powersetCard.mpr
        ⟨hS'.1.1, (card_of_linkElig G _ S' hS').trans (card_of_linkElig G _ S hel).symm⟩) hS'
  · rintro (h | ⟨k, hk1, hk2⟩)
    · exact Or.inl h
    · obtain ⟨hL, hX, hI, hY, hPM, hC⟩ := hk1
      have hk : (lkX G S, lkI G S, lkY G S, k.2.2.2) = k := by
        rw [hX, hI, hY]
      have hmemP : k.2.2.2 ∈ pmList (lkX G S) (lkY G S) := by
        rw [hX, hY]; exact pm_mem_pmList _ _ _ hPM
      refine Or.inr ⟨hL, k.2.2.2, hmemP, ?_, ?_⟩
      · rw [hk]; exact ⟨hL, hX, hI, hY, hPM, hC⟩
      · intro S' _ hS'
        rw [hk] at hS'
        exact hk2 S' hS'

end RingCSP.Cont
