module

public import RingCSP.Cont.HDown
public import RingCSP.Cont.HSize
public import RingCSP.Cont.KLemma

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

theorem hConts_card (G : Digraph) (hwf : G.WellFormed) (hn : 1 ≤ G.n) :
    (hConts G).card < hD G.n ^ hEll G.n ∧
      ∀ C ∈ hConts G, C.card < 2 * hEll G.n * hD G.n ∧ C ⊆ range G.arcs.length := by
  have hl : 1 ≤ hEll G.n := by unfold hEll; exact Nat.le_add_left 1 _
  obtain ⟨-, h2, h3⟩ := container_lemma G.arcs.length (hEll G.n) (hD G.n) (memH G)
    (memH_downClosed G hwf) hl (famLe_memH_lt G hwf hn)
  exact ⟨h2, h3⟩

/-- Arcs of a restriction are arcs of the digraph. -/
private theorem mem_restrictG_arcs (G : Digraph) (A : Finset ℕ) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ (restrictG G A).arcs) : x ∈ G.arcs := by
  unfold restrictG at hx
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨hi, -⟩, rfl⟩ := hx
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

/-- Two arcs of a well-formed digraph with the same ends are equal. -/
private theorem arc_eq_of_ends (G : Digraph) (hwf : G.WellFormed) {a b : ℕ × ℕ × ℕ}
    (ha : a ∈ G.arcs) (hb : b ∈ G.arcs) (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b :=
  List.inj_on_of_nodup_map hwf.2 ha hb (Prod.ext h1 h2)

/-- The weight of an arc, read off the digraph, when the arc is listed. -/
private theorem arcWt_of_mem (G : Digraph) (hwf : G.WellFormed) {u v w : ℕ}
    (h : (u, v, w) ∈ G.arcs) : G.arcWt u v = w := by
  unfold Digraph.arcWt
  cases hf : G.arcs.find? (fun a => a.1 = u ∧ a.2.1 = v) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (u, v, w) h
    simp at this
  | some a =>
    have hpa := List.find?_some hf
    have hamem := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hpa
    have hab : a = (u, v, w) := arc_eq_of_ends G hwf hamem h hpa.1 hpa.2
    simp [hab]

theorem restrictG_wellFormed (G : Digraph) (hwf : G.WellFormed) (A : Finset ℕ) :
    (restrictG G A).WellFormed ∧ (restrictG G A).arcs.length = (A ∩ range G.arcs.length).card := by
  have hnd : G.arcs.Nodup := hwf.2.of_map _
  have hL : ((List.range G.arcs.length).filter fun i => decide (i ∈ A)).Nodup :=
    List.nodup_range.filter _
  have hmem : ∀ i, i < G.arcs.length → G.arcs.getD i (0, 0, 0) ∈ G.arcs := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  refine ⟨⟨fun a ha => hwf.1 a (mem_restrictG_arcs G A ha), ?_⟩, ?_⟩
  · unfold restrictG
    simp only [List.map_map]
    refine List.Nodup.map_on ?_ hL
    intro x hx y hy hxy
    have hx' := List.mem_range.mp (List.mem_filter.mp hx).1
    have hy' := List.mem_range.mp (List.mem_filter.mp hy).1
    simp only [Function.comp_apply, Prod.mk.injEq] at hxy
    have hxy' : G.arcs.getD x (0, 0, 0) = G.arcs.getD y (0, 0, 0) :=
      arc_eq_of_ends G hwf (hmem x hx') (hmem y hy') hxy.1 hxy.2
    rw [List.getD_eq_getElem _ _ hx', List.getD_eq_getElem _ _ hy'] at hxy'
    exact (hnd.getElem_inj_iff).mp hxy'
  · unfold restrictG
    simp only [List.length_map]
    rw [← List.toFinset_card_of_nodup hL]
    congr 1
    ext x
    simp [Finset.mem_inter, and_comm]

theorem isHam_restrict (G : Digraph) (hwf : G.WellFormed) (A : Finset ℕ)
    (s : Fin G.n → Fin G.n) (hs : (restrictG G A).IsHam s) :
    G.IsHam s ∧ (restrictG G A).hamWt s = G.hamWt s := by
  have hwf' := (restrictG_wellFormed G hwf A).1
  refine ⟨⟨fun v => ?_, hs.2⟩, ?_⟩
  · obtain ⟨w, hw⟩ := hs.1 v
    exact ⟨w, mem_restrictG_arcs G A hw⟩
  · unfold Digraph.hamWt
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨w, hw⟩ := hs.1 v
    have h1 := arcWt_of_mem (restrictG G A) hwf' hw
    have h2 := arcWt_of_mem G hwf (mem_restrictG_arcs G A hw)
    rw [h1, h2]

private theorem mem_tailsOf7 {G : Digraph} {S : Finset ℕ} {v : ℕ} :
    v ∈ tailsOf G S ↔ ∃ i ∈ S, (arcAt G i).1 = v := mem_image

private theorem mem_headsOf7 {G : Digraph} {S : Finset ℕ} {v : ℕ} :
    v ∈ headsOf G S ↔ ∃ i ∈ S, (arcAt G i).2 = v := mem_image

private theorem reach_bound7 (f : ℕ → ℕ) (V : Finset ℕ) (hV : ∀ v ∈ V, f v ∈ V) (v w : ℕ)
    (hv : v ∈ V) (h : ∃ j, f^[j] v = w) : ∃ j ≤ V.card, f^[j] v = w := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  have hmap : Set.MapsTo f (V : Set ℕ) V := fun x hx => hV x hx
  have hc := Finset.card_le_card_of_injOn (s := range (Nat.find h)) (t := V)
    (fun i => f^[i] v) (fun i _ => hmap.iterate i hv) ?_
  · simpa using hc
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : f^[Nat.find h - b + a] v = w := by
      rw [Function.iterate_add_apply]; simp only at hab; rw [hab, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hb.le]; exact Nat.find_spec h
    exact Nat.find_min h (by omega) this
  · have : f^[Nat.find h - a + b] v = w := by
      rw [Function.iterate_add_apply]; simp only at hab; rw [← hab, ← Function.iterate_add_apply,
        Nat.sub_add_cancel ha.le]; exact Nat.find_spec h
    exact Nat.find_min h (by omega) this

private theorem lkSucc_arc7 (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ))
    (hout : ∀ i ∈ S, ∀ j ∈ S, (arcAt G i).1 = (arcAt G j).1 → i = j) (i : ℕ) (hi : i ∈ S) :
    lkSucc G S M (arcAt G i).1 = (arcAt G i).2 := by
  have hfilt : (S.filter fun j => (arcAt G j).1 = (arcAt G i).1) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hj, he⟩ => hout j hj i hi he, fun h => by subst h; exact ⟨hi, rfl⟩⟩
  unfold lkSucc
  rw [hfilt]
  simp

private theorem lkSucc_none7 (G : Digraph) (S : Finset ℕ) (x y : ℕ) (h : x ∉ tailsOf G S) :
    lkSucc G S {(x, y)} x = y := by
  have hf : (S.filter fun j => (arcAt G j).1 = x) = ∅ := by
    ext j
    simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hj hx
    exact h (mem_tailsOf7.mpr ⟨j, hj, hx⟩)
  unfold lkSucc
  rw [hf]
  simp [Finset.filter_singleton]

/-- A set of vertices containing a tail of a cycle and closed along its arcs contains all its
tails. -/
private theorem cycle_closed (G : Digraph) (A : Finset ℕ) (hA : IsCycleArcs G A) (U : Set ℕ)
    (hne : ∃ a ∈ A, (arcAt G a).1 ∈ U)
    (hcl : ∀ a ∈ A, (arcAt G a).1 ∈ U → (arcAt G a).2 ∈ U) :
    ∀ a ∈ A, (arcAt G a).1 ∈ U := by
  classical
  obtain ⟨-, -, -, -, hht, hmin⟩ := hA
  have hT := hmin (A.filter fun a => (arcAt G a).1 ∈ U) (mem_powerset.mpr (filter_subset _ _))
    (by obtain ⟨a, ha, hu⟩ := hne; exact ⟨a, mem_filter.mpr ⟨ha, hu⟩⟩) ?_
  · intro a ha
    rw [← hT] at ha
    exact (mem_filter.mp ha).2
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_headsOf7.mp hv
    rw [mem_filter] at ha
    have : (arcAt G a).2 ∈ headsOf G A := mem_headsOf7.mpr ⟨a, ha.1, rfl⟩
    rw [hht] at this
    obtain ⟨b, hb, hbv⟩ := mem_tailsOf7.mp this
    exact mem_tailsOf7.mpr ⟨b, mem_filter.mpr ⟨hb, hbv ▸ hcl a ha.1 ha.2⟩, hbv⟩

/-- Along a cycle, every tail reaches every tail. -/
private theorem cycle_orbit (G : Digraph) (A : Finset ℕ) (hA : IsCycleArcs G A) (f : ℕ → ℕ)
    (hf : ∀ a ∈ A, f (arcAt G a).1 = (arcAt G a).2) (v w : ℕ) (hv : v ∈ tailsOf G A)
    (hw : w ∈ tailsOf G A) : ∃ j, f^[j] v = w := by
  obtain ⟨a0, ha0, rfl⟩ := mem_tailsOf7.mp hv
  obtain ⟨b, hb, rfl⟩ := mem_tailsOf7.mp hw
  refine cycle_closed G A hA {u | ∃ j, f^[j] (arcAt G a0).1 = u} ⟨a0, ha0, 0, rfl⟩ ?_ b hb
  rintro a ha ⟨j, hj⟩
  exact ⟨j + 1, by rw [Function.iterate_succ_apply', hj, hf a ha]⟩

/-- `tails = X ∪ I`, `heads = Y ∪ I` for linkages of the same class. -/
private theorem tails_eq7 {G : Digraph} {T T' : Finset ℕ} (hX : lkX G T' = lkX G T)
    (hI : lkI G T' = lkI G T) : tailsOf G T' = tailsOf G T := by
  rw [← sdiff_union_inter (tailsOf G T') (headsOf G T'),
    ← sdiff_union_inter (tailsOf G T) (headsOf G T)]
  exact congrArg₂ (· ∪ ·) hX hI

private theorem heads_eq7 {G : Digraph} {T T' : Finset ℕ} (hY : lkY G T' = lkY G T)
    (hI : lkI G T' = lkI G T) : headsOf G T' = headsOf G T := by
  rw [← sdiff_union_inter (headsOf G T') (tailsOf G T'),
    ← sdiff_union_inter (headsOf G T) (tailsOf G T), inter_comm (headsOf G T'),
    inter_comm (headsOf G T)]
  exact congrArg₂ (· ∪ ·) hY hI

/-- Removing one arc from a least-`hWt` cycle on its vertex set leaves a member of `𝒮`. -/
private theorem memH_erase (G : Digraph) (A' : Finset ℕ) (hA : IsCycleArcs G A')
    (hmin : ∀ B, IsCycleArcs G B → cycVerts G B = cycVerts G A' →
      setWt (hWt G) A' ≤ setWt (hWt G) B)
    (i : ℕ) (hi : i ∈ A') : memH G (A'.erase i) = true := by
  classical
  unfold memH
  simp only [decide_eq_true_eq]
  set P := A'.erase i with hP
  by_cases hP0 : P = ∅
  · exact Or.inl hP0
  right
  obtain ⟨hAr, -, hAo, hAi, hht, hmn⟩ := hA
  set x := (arcAt G i).1 with hxdef
  set y := (arcAt G i).2 with hydef
  have hAeq : A' = insert i P := (insert_erase hi).symm
  have hiP : i ∉ P := notMem_erase i A'
  have hPA : P ⊆ A' := erase_subset i A'
  have hxy : x ≠ y := by
    intro h
    apply hP0
    have h1 := hmn {i} (by simpa using hi) (singleton_nonempty i)
      (by simp [headsOf, tailsOf, ← hxdef, ← hydef, h])
    rw [hP, ← h1]
    simp
  have htP : tailsOf G A' = insert x (tailsOf G P) := by
    rw [hAeq]; simp [tailsOf, image_insert, x]
  have hhP : headsOf G A' = insert y (headsOf G P) := by
    rw [hAeq]; simp [headsOf, image_insert, y]
  have hxtP : x ∉ tailsOf G P := by
    intro h
    obtain ⟨a, ha, hax⟩ := mem_tailsOf7.mp h
    exact hiP (hAo a (hPA ha) i hi hax ▸ ha)
  have hyhP : y ∉ headsOf G P := by
    intro h
    obtain ⟨a, ha, hay⟩ := mem_headsOf7.mp h
    exact hiP (hAi a (hPA ha) i hi hay ▸ ha)
  have hy_t : y ∈ tailsOf G P := by
    have : y ∈ tailsOf G A' := hht ▸ (hhP ▸ mem_insert_self y _)
    rw [htP] at this
    rcases mem_insert.mp this with h | h
    · exact absurd h.symm hxy
    · exact h
  have hx_h : x ∈ headsOf G P := by
    have : x ∈ headsOf G A' := hht.symm ▸ (htP ▸ mem_insert_self x _)
    rw [hhP] at this
    rcases mem_insert.mp this with h | h
    · exact absurd h hxy
    · exact h
  have hXP : lkX G P = {y} := by
    ext v
    simp only [lkX, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨hv, hv'⟩
      have : v ∈ headsOf G A' := hht ▸ (htP ▸ mem_insert_of_mem hv)
      rw [hhP] at this
      rcases mem_insert.mp this with h | h
      · exact h
      · exact absurd h hv'
    · rintro rfl; exact ⟨hy_t, hyhP⟩
  have hYP : lkY G P = {x} := by
    ext v
    simp only [lkY, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨hv, hv'⟩
      have : v ∈ tailsOf G A' := hht.symm ▸ (hhP ▸ mem_insert_of_mem hv)
      rw [htP] at this
      rcases mem_insert.mp this with h | h
      · exact h
      · exact absurd h hv'
    · rintro rfl; exact ⟨hx_h, hxtP⟩
  set M : Finset (ℕ × ℕ) := {(x, y)} with hMdef
  have hPM : IsPM {y} {x} M := by
    refine ⟨?_, ?_, ?_⟩
    · simp [hMdef]
    · intro v hv; rw [mem_singleton] at hv; subst hv; simp [hMdef, Finset.filter_singleton]
    · intro v hv; rw [mem_singleton] at hv; subst hv; simp [hMdef, Finset.filter_singleton]
  have hlinkP : IsLinkage G P := by
    refine ⟨hPA.trans hAr, fun a ha b hb => hAo a (hPA ha) b (hPA hb),
      fun a ha b hb => hAi a (hPA ha) b (hPA hb), ?_⟩
    intro T hT hTne hcl
    have hTA : T ⊆ A' := (mem_powerset.mp hT).trans hPA
    have h1 := hmn T (mem_powerset.mpr hTA) hTne hcl
    exact hiP (mem_powerset.mp hT (h1 ▸ hi))
  have hVP : vertsOf G P = tailsOf G A' := by
    unfold vertsOf
    rw [htP]
    ext v
    simp only [mem_union, mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · have : v ∈ tailsOf G A' := hht ▸ (hhP ▸ mem_insert_of_mem h)
        rwa [htP, mem_insert] at this
    · rintro (h | h)
      · exact Or.inr (h ▸ hx_h)
      · exact Or.inl h
  have hfA : ∀ a ∈ A', lkSucc G P M (arcAt G a).1 = (arcAt G a).2 := by
    intro a ha
    by_cases hai : a = i
    · subst hai; exact lkSucc_none7 G P x y hxtP
    · exact lkSucc_arc7 G P M (fun a ha b hb => hAo a (hPA ha) b (hPA hb)) a
        (mem_erase.mpr ⟨hai, ha⟩)
  have hAc : IsCycleArcs G A' := ⟨hAr, ⟨i, hi⟩, hAo, hAi, hht, hmn⟩
  have hCP : Compat G P M := by
    intro v hv w hw
    apply reach_bound7
    · intro u hu
      rw [hVP] at hu ⊢
      obtain ⟨a, ha, rfl⟩ := mem_tailsOf7.mp hu
      rw [hfA a ha, ← hht]
      exact mem_headsOf7.mpr ⟨a, ha, rfl⟩
    · exact hv
    · rw [hVP] at hv hw
      exact cycle_orbit G A' hAc _ hfA v w hv hw
  refine ⟨({y}, lkI G P, {x}, M), ⟨hlinkP, hXP, rfl, hYP, hPM, hCP⟩, ?_⟩
  rintro P' ⟨hl', hX', hI', hY', -, hC'⟩
  have htt : tailsOf G P' = tailsOf G P := tails_eq7 (hX'.trans hXP.symm) hI'
  have hhh : headsOf G P' = headsOf G P := heads_eq7 (hY'.trans hYP.symm) hI'
  have hxt' : x ∉ tailsOf G P' := htt ▸ hxtP
  have hyh' : y ∉ headsOf G P' := hhh ▸ hyhP
  have hiP' : i ∉ P' := fun h => hxt' (mem_tailsOf7.mpr ⟨i, h, rfl⟩)
  obtain ⟨hr', ho', hi', hac'⟩ := hl'
  set B := insert i P' with hB
  have htB : tailsOf G B = tailsOf G A' := by
    rw [hB, htP, ← htt]; simp [tailsOf, image_insert, x]
  have hhB : headsOf G B = headsOf G A' := by
    rw [hB, hhP, ← hhh]; simp [headsOf, image_insert, y]
  have hoB : ∀ a ∈ B, ∀ b ∈ B, (arcAt G a).1 = (arcAt G b).1 → a = b := by
    intro a ha b hb h
    rcases mem_insert.mp ha with ha2 | ha2 <;> rcases mem_insert.mp hb with hb2 | hb2
    · rw [ha2, hb2]
    · subst ha2; exact absurd (mem_tailsOf7.mpr ⟨b, hb2, h.symm⟩) hxt'
    · subst hb2; exact absurd (mem_tailsOf7.mpr ⟨a, ha2, h⟩) hxt'
    · exact ho' a ha2 b hb2 h
  have hiB : ∀ a ∈ B, ∀ b ∈ B, (arcAt G a).2 = (arcAt G b).2 → a = b := by
    intro a ha b hb h
    rcases mem_insert.mp ha with ha2 | ha2 <;> rcases mem_insert.mp hb with hb2 | hb2
    · rw [ha2, hb2]
    · subst ha2; exact absurd (mem_headsOf7.mpr ⟨b, hb2, h.symm⟩) hyh'
    · subst hb2; exact absurd (mem_headsOf7.mpr ⟨a, ha2, h⟩) hyh'
    · exact hi' a ha2 b hb2 h
  have hBc : IsCycleArcs G B := by
    refine ⟨insert_subset (hAr hi) hr', ⟨i, mem_insert_self i _⟩, hoB, hiB,
      by rw [htB, hhB, hht], ?_⟩
    intro T hT hTne hcl
    have hTB := mem_powerset.mp hT
    by_cases hiT : i ∈ T
    · -- all of `vertsOf P'` lies in `tails T`
      have hreach : ∀ j, (lkSucc G P' M)^[j] x ∈ tailsOf G T := by
        intro j
        induction j with
        | zero => exact mem_tailsOf7.mpr ⟨i, hiT, rfl⟩
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          obtain ⟨a, ha, hax⟩ := mem_tailsOf7.mp ih
          rw [← hax]
          have hfa : lkSucc G P' M (arcAt G a).1 = (arcAt G a).2 := by
            rcases mem_insert.mp (hTB ha) with rfl | ha'
            · exact lkSucc_none7 G P' x y hxt'
            · exact lkSucc_arc7 G P' M ho' a ha'
          rw [hfa]
          exact hcl (mem_headsOf7.mpr ⟨a, ha, rfl⟩)
      have hxV : x ∈ vertsOf G P' := mem_union_right _ (hhh ▸ hx_h)
      have hVT : vertsOf G P' ⊆ tailsOf G T := by
        intro w hw
        obtain ⟨j, -, hj⟩ := hC' x hxV w hw
        exact hj ▸ hreach j
      refine subset_antisymm hTB fun a ha => ?_
      have hta : (arcAt G a).1 ∈ tailsOf G T := by
        rcases mem_insert.mp ha with rfl | ha'
        · exact mem_tailsOf7.mpr ⟨a, hiT, rfl⟩
        · exact hVT (mem_union_left _ (mem_tailsOf7.mpr ⟨a, ha', rfl⟩))
      obtain ⟨b, hb, hba⟩ := mem_tailsOf7.mp hta
      exact hoB b (hTB hb) a ha hba ▸ hb
    · exfalso
      have hTP : T ⊆ P' := fun a ha => by
        rcases mem_insert.mp (hTB ha) with rfl | h
        · exact absurd ha hiT
        · exact h
      exact hac' T (mem_powerset.mpr hTP) hTne hcl
  have hle := hmin B hBc htB
  rw [hAeq, hB] at hle
  unfold setWt at hle ⊢
  rw [sum_insert hiP, sum_insert hiP'] at hle
  omega

theorem cycle_in_container (G : Digraph) (hwf : G.WellFormed) (hn : 1 ≤ G.n) (A : Finset ℕ)
    (hA : IsCycleArcs G A) :
    ∃ A', IsCycleArcs G A' ∧ cycVerts G A' = cycVerts G A ∧
      setWt (arcC G) A' ≤ setWt (arcC G) A ∧
      ∃ C ∈ hConts G, ∃ i < G.arcs.length, A' ⊆ insert i C := by
  classical
  have hl : 1 ≤ hEll G.n := by unfold hEll; exact Nat.le_add_left 1 _
  set 𝒞 := (range G.arcs.length).powerset.filter
    fun B => IsCycleArcs G B ∧ cycVerts G B = cycVerts G A with h𝒞
  have hne : 𝒞.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hA.1, hA, rfl⟩⟩
  obtain ⟨A', hA'm, hmin⟩ := exists_min_image 𝒞 (setWt (hWt G)) hne
  obtain ⟨-, hA'c, hA'v⟩ := mem_filter.mp hA'm
  have hmin' : ∀ B, IsCycleArcs G B → cycVerts G B = cycVerts G A' →
      setWt (hWt G) A' ≤ setWt (hWt G) B :=
    fun B hB hv => hmin B (mem_filter.mpr ⟨mem_powerset.mpr hB.1, hB, hv.trans hA'v⟩)
  obtain ⟨i, hi⟩ := hA'c.2.1
  have hmem := memH_erase G A' hA'c hmin' i hi
  obtain ⟨hcov, -, -⟩ := container_lemma G.arcs.length (hEll G.n) (hD G.n) (memH G)
    (memH_downClosed G hwf) hl (famLe_memH_lt G hwf hn)
  obtain ⟨C, hC, hPC⟩ := hcov (A'.erase i) ((erase_subset _ _).trans hA'c.1) hmem
  refine ⟨A', hA'c, hA'v, ?_, C, hC, i, mem_range.mp (hA'c.1 hi), ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := (lexWt_lt_iff _ _ (arcC G) le_rfl A A' hA.1 hA'c.1).mpr (Or.inl hlt)
    have h2 := hmin A (mem_filter.mpr ⟨mem_powerset.mpr hA.1, hA, rfl⟩)
    unfold hWt at h2
    omega
  · intro a ha
    by_cases h : a = i
    · rw [h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hPC (mem_erase.mpr ⟨h, ha⟩))

/-- Ends of listed arcs are vertices. -/
private theorem arcAt_lt (G : Digraph) (hwf : G.WellFormed) {a : ℕ} (ha : a < G.arcs.length) :
    (arcAt G a).1 < G.n ∧ (arcAt G a).2 < G.n := by
  have hmem : G.arcs.getD a (0, 0, 0) ∈ G.arcs := by
    rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem _
  exact ⟨(hwf.1 _ hmem).1, (hwf.1 _ hmem).2.1⟩

/-- The weight of a successor function as the weight of its arc indices. -/
private theorem hamWt_eq_setWt (G : Digraph) (hwf : G.WellFormed) (s : Fin G.n → Fin G.n)
    (g : Fin G.n → ℕ) (hgm : ∀ v, g v < G.arcs.length)
    (hga : ∀ v, arcAt G (g v) = ((v : ℕ), (s v : ℕ))) :
    G.hamWt s = setWt (arcC G) (univ.image g) := by
  classical
  unfold Digraph.hamWt setWt
  rw [sum_image]
  · refine sum_congr rfl fun v _ => ?_
    have hmem : G.arcs.getD (g v) (0, 0, 0) ∈ G.arcs := by
      rw [List.getD_eq_getElem _ _ (hgm v)]; exact List.getElem_mem _
    have he : G.arcs.getD (g v) (0, 0, 0) = ((v : ℕ), (s v : ℕ), arcC G (g v)) := by
      have h := hga v
      simp only [arcAt, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2 rfl)
    rw [he] at hmem
    exact arcWt_of_mem G hwf hmem
  · intro v _ w _ h
    have h1 := congrArg (fun a => (arcAt G a).1) h
    simp only [hga] at h1
    exact Fin.ext h1

theorem ham_in_container (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n)
    (s : Fin G.n → Fin G.n) (hs : G.IsHam s) :
    ∃ C ∈ hConts G, ∃ i < G.arcs.length, ∃ s' : Fin G.n → Fin G.n,
      (restrictG G (insert i C)).IsHam s' ∧ (restrictG G (insert i C)).hamWt s' ≤ G.hamWt s := by
  classical
  have hn1 : 1 ≤ G.n := by omega
  have hex : ∀ v : Fin G.n, ∃ a, a < G.arcs.length ∧ arcAt G a = ((v : ℕ), (s v : ℕ)) := by
    intro v
    obtain ⟨w, hw⟩ := hs.1 v
    obtain ⟨a, ha, he⟩ := List.getElem_of_mem hw
    refine ⟨a, ha, ?_⟩
    unfold arcAt
    rw [List.getD_eq_getElem _ _ ha, he]
  choose g hgm hga using hex
  have hsurj : Function.Surjective s := fun w => by
    obtain ⟨j, hj⟩ := hs.2 (s w) w
    exact ⟨s^[j] w, by rw [← Function.iterate_succ_apply' s j w, Function.iterate_succ_apply]; exact hj⟩
  have hsinj : Function.Injective s := Finite.injective_iff_surjective.mpr hsurj
  set A := univ.image g with hAdef
  have hgt : ∀ v, (arcAt G (g v)).1 = v := fun v => by rw [hga]
  have hgh : ∀ v, (arcAt G (g v)).2 = s v := fun v => by rw [hga]
  have hA : IsCycleArcs G A := by
    refine ⟨image_subset_iff.mpr fun v _ => mem_range.mpr (hgm v),
      ⟨g ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb h
      obtain ⟨v, -, rfl⟩ := mem_image.mp ha
      obtain ⟨w, -, rfl⟩ := mem_image.mp hb
      rw [hgt, hgt] at h
      rw [Fin.ext h]
    · intro a ha b hb h
      obtain ⟨v, -, rfl⟩ := mem_image.mp ha
      obtain ⟨w, -, rfl⟩ := mem_image.mp hb
      rw [hgh, hgh] at h
      rw [hsinj (Fin.ext h)]
    · ext u
      simp only [headsOf, tailsOf, hAdef, image_image, mem_image, mem_univ, true_and,
        Function.comp_apply, hgt, hgh]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨s v, rfl⟩
      · rintro ⟨v, rfl⟩
        obtain ⟨w, rfl⟩ := hsurj v
        exact ⟨w, rfl⟩
    · intro T hT hTne hcl
      have hTA := mem_powerset.mp hT
      obtain ⟨t, ht⟩ := hTne
      obtain ⟨v0, -, rfl⟩ := mem_image.mp (hTA ht)
      have hstep : ∀ v, g v ∈ T → g (s v) ∈ T := by
        intro v hv
        have : (s v : ℕ) ∈ tailsOf G T := hcl (mem_headsOf7.mpr ⟨g v, hv, hgh v⟩)
        obtain ⟨b, hb, hbv⟩ := mem_tailsOf7.mp this
        obtain ⟨w, -, rfl⟩ := mem_image.mp (hTA hb)
        rw [hgt] at hbv
        rwa [← Fin.ext hbv]
      have hall : ∀ j, g (s^[j] v0) ∈ T := by
        intro j
        induction j with
        | zero => exact ht
        | succ j ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
      refine subset_antisymm hTA fun a ha => ?_
      obtain ⟨w, -, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj⟩ := hs.2 v0 w
      exact hj ▸ hall j
  obtain ⟨A', hA'c, hA'v, hwt, C, hC, i, hi, hsub⟩ := cycle_in_container G hwf hn1 A hA
  have hvA' : ∀ v : Fin G.n, ∃ a ∈ A', (arcAt G a).1 = v := by
    intro v
    have : (v : ℕ) ∈ cycVerts G A := mem_tailsOf7.mpr ⟨g v, mem_image_of_mem _ (mem_univ _), hgt v⟩
    rw [← hA'v] at this
    exact mem_tailsOf7.mp this
  choose g' hg'A hg't using hvA'
  have hg'm : ∀ v, g' v < G.arcs.length := fun v => mem_range.mp (hA'c.1 (hg'A v))
  let s' : Fin G.n → Fin G.n := fun v => ⟨(arcAt G (g' v)).2, (arcAt_lt G hwf (hg'm v)).2⟩
  have hg'a : ∀ v, arcAt G (g' v) = ((v : ℕ), (s' v : ℕ)) := fun v => Prod.ext (hg't v) rfl
  have himg : univ.image g' = A' := by
    ext a
    constructor
    · rintro h
      obtain ⟨v, -, rfl⟩ := mem_image.mp h
      exact hg'A v
    · intro ha
      have hlt := (arcAt_lt G hwf (mem_range.mp (hA'c.1 ha))).1
      refine mem_image.mpr ⟨⟨_, hlt⟩, mem_univ _, ?_⟩
      exact hA'c.2.2.1 _ (hg'A _) a ha (hg't _)
  have hHam : (restrictG G (insert i C)).IsHam s' := by
    refine ⟨fun v => ⟨arcC G (g' v), ?_⟩, fun (v w : Fin G.n) => ?_⟩
    · unfold restrictG
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨g' v, ⟨hg'm v, hsub (hg'A v)⟩, Prod.ext (hg't v) (Prod.ext rfl rfl)⟩
    · have hU := cycle_closed G A' hA'c {u | ∃ j, ((s'^[j] v : Fin G.n) : ℕ) = u}
        ⟨g' v, hg'A v, 0, (hg't v).symm⟩ ?_ (g' w) (hg'A w)
      · obtain ⟨j, hj⟩ := hU
        exact ⟨j, Fin.ext (hj.trans (hg't w))⟩
      · rintro a ha ⟨j, hj⟩
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        have heq : g' (s'^[j] v) = a := hA'c.2.2.1 _ (hg'A _) a ha ((hg't _).trans hj)
        show (arcAt G (g' (s'^[j] v))).2 = _
        rw [heq]
  have hw1 := (isHam_restrict G hwf (insert i C) s' hHam).2
  have hw2 := hamWt_eq_setWt G hwf s' g' hg'm hg'a
  have hw3 := hamWt_eq_setWt G hwf s g hgm hga
  rw [himg] at hw2
  refine ⟨C, hC, i, hi, s', hHam, ?_⟩
  rw [hw1, hw2, hw3]
  exact hwt

end RingCSP.Cont
