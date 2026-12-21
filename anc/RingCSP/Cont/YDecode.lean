module

public import RingCSP.Cont.YBij

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpecCont RingCSP.Cont

/-! ## Folds of optional numbers -/

private theorem foldl_optMax (L : List (Option ℕ)) : ∀ acc : Option ℕ,
    (L.foldl optMax acc = none ↔ acc = none ∧ ∀ o ∈ L, o = none) ∧
    ∀ w, L.foldl optMax acc = some w →
      (acc = some w ∨ some w ∈ L) ∧ (∀ a, acc = some a → a ≤ w) ∧ ∀ w', some w' ∈ L → w' ≤ w := by
  induction L with
  | nil =>
    intro acc
    refine ⟨by simp, ?_⟩
    rintro w rfl
    exact ⟨Or.inl rfl, fun a ha => by simp at ha; omega, by simp⟩
  | cons o L ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (optMax acc o)
    simp only [List.foldl_cons]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [h1]
      rcases acc with _ | a <;> rcases o with _ | b <;> simp [optMax]
    · obtain ⟨g1, g2, g3⟩ := h2 w hw
      refine ⟨?_, ?_, ?_⟩
      · rcases g1 with g | g
        · rcases acc with _ | a <;> rcases o with _ | b <;> simp only [optMax] at g
          · simp at g
          · simp [g]
          · simp [g]
          · simp only [Option.some.injEq] at g
            rcases max_choice a b with h | h <;> rw [h] at g <;> simp [g]
        · simp [g]
      · intro a ha
        subst ha
        rcases o with _ | b
        · exact g2 a rfl
        · exact le_trans (le_max_left a b) (g2 _ rfl)
      · intro w' hw'
        rcases List.mem_cons.mp hw' with h | h
        · subst h
          rcases acc with _ | a
          · exact g2 _ rfl
          · exact le_trans (le_max_right a w') (g2 _ rfl)
        · exact g3 w' h

private theorem foldl_optMin (L : List (Option ℕ)) : ∀ acc : Option ℕ,
    (L.foldl optMin acc = none ↔ acc = none ∧ ∀ o ∈ L, o = none) ∧
    ∀ w, L.foldl optMin acc = some w →
      (acc = some w ∨ some w ∈ L) ∧ (∀ a, acc = some a → w ≤ a) ∧ ∀ w', some w' ∈ L → w ≤ w' := by
  induction L with
  | nil =>
    intro acc
    refine ⟨by simp, ?_⟩
    rintro w rfl
    exact ⟨Or.inl rfl, fun a ha => by simp at ha; omega, by simp⟩
  | cons o L ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (optMin acc o)
    simp only [List.foldl_cons]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [h1]
      rcases acc with _ | a <;> rcases o with _ | b <;> simp [optMin]
    · obtain ⟨g1, g2, g3⟩ := h2 w hw
      refine ⟨?_, ?_, ?_⟩
      · rcases g1 with g | g
        · rcases acc with _ | a <;> rcases o with _ | b <;> simp only [optMin] at g
          · simp at g
          · simp [g]
          · simp [g]
          · simp only [Option.some.injEq] at g
            rcases min_choice a b with h | h <;> rw [h] at g <;> simp [g]
        · simp [g]
      · intro a ha
        subst ha
        rcases o with _ | b
        · exact g2 a rfl
        · exact le_trans (g2 _ rfl) (min_le_left a b)
      · intro w' hw'
        rcases List.mem_cons.mp hw' with h | h
        · subst h
          rcases acc with _ | a
          · exact g2 _ rfl
          · exact le_trans (g2 _ rfl) (min_le_right a w')
        · exact g3 w' h

private theorem isOptMax_fold {α : Type} (L : List (Option ℕ)) (P : α → Prop) (f : α → ℕ)
    (hs : ∀ w, some w ∈ L → ∃ x, P x ∧ f x = w)
    (hc : ∀ x, P x → ∃ w, some w ∈ L ∧ f x ≤ w) :
    IsOptMax (L.foldl optMax none) P f := by
  obtain ⟨h1, h2⟩ := foldl_optMax L none
  refine ⟨⟨fun h x hx => ?_, fun h => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨w, hw, -⟩ := hc x hx
    exact absurd ((h1.mp h).2 _ hw) (by simp)
  · refine h1.mpr ⟨rfl, fun o ho => ?_⟩
    rcases o with _ | w
    · rfl
    · obtain ⟨x, hx, -⟩ := hs w ho; exact absurd hx (h x)
  · obtain ⟨g1, -, g3⟩ := h2 w hw
    have g1' : some w ∈ L := by simpa using g1
    refine ⟨hs w g1', fun x hx => ?_⟩
    obtain ⟨w', hw', hle⟩ := hc x hx
    exact le_trans hle (g3 w' hw')

private theorem isOptMin_fold {α : Type} (L : List (Option ℕ)) (P : α → Prop) (f : α → ℕ)
    (hs : ∀ w, some w ∈ L → ∃ x, P x ∧ f x = w)
    (hc : ∀ x, P x → ∃ w, some w ∈ L ∧ w ≤ f x) :
    IsOptMin (L.foldl optMin none) P f := by
  obtain ⟨h1, h2⟩ := foldl_optMin L none
  refine ⟨⟨fun h x hx => ?_, fun h => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨w, hw, -⟩ := hc x hx
    exact absurd ((h1.mp h).2 _ hw) (by simp)
  · refine h1.mpr ⟨rfl, fun o ho => ?_⟩
    rcases o with _ | w
    · rfl
    · obtain ⟨x, hx, -⟩ := hs w ho; exact absurd hx (h x)
  · obtain ⟨g1, -, g3⟩ := h2 w hw
    have g1' : some w ∈ L := by simpa using g1
    refine ⟨hs w g1', fun x hx => ?_⟩
    obtain ⟨w', hw', hle⟩ := hc x hx
    exact le_trans (g3 w' hw') hle

/-! ## Counts -/

private theorem arcWt_le (G : Digraph) (hwf : G.WellFormed) (u v : ℕ) : G.arcWt u v ≤ G.W := by
  unfold Digraph.arcWt
  cases hf : G.arcs.find? (fun a => a.1 = u ∧ a.2.1 = v) with
  | none => exact Nat.zero_le _
  | some a => exact (hwf.1 a (List.mem_of_find?_eq_some hf)).2.2.2

private theorem hamWt_le (G : Digraph) (hwf : G.WellFormed) (s : Fin G.n → Fin G.n) :
    G.hamWt s ≤ G.n * G.W := by
  unfold Digraph.hamWt
  have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin G.n))
    (fun v => G.arcWt (v : ℕ) (s v : ℕ)) G.W (fun v _ => arcWt_le G hwf _ _)
  simpa using this

private theorem counts_ne_zero (D : Digraph) (hD : D.WellFormed) (e : ℕ) :
    D.hamCounts.getD e 0 ≠ 0 ↔ ∃ s, D.IsHam s ∧ D.hamWt s = e := by
  classical
  unfold Digraph.hamCounts
  by_cases he : e < D.n * D.W + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using he)]
    simp only [List.getElem_map, List.getElem_range]
    unfold Digraph.hamCount
    rw [Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty, Finset.filter_nonempty_iff]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using he)]
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro s _ hs
    have := hamWt_le D hD s
    omega

private theorem lt_of_getD_ne_zero {l : List ℕ} {e : ℕ} (h : l.getD e 0 ≠ 0) : e < l.length := by
  by_contra h'
  exact h (List.getD_eq_default _ _ (by omega))

/-! ## Cycles -/

private theorem cyc_length_le (I : VDigraph) {c : List ℕ} (hc : (noDep I).IsCycle c) :
    c.length ≤ I.G.n := by
  rw [← List.toFinset_card_of_nodup hc.2.1]
  calc c.toFinset.card ≤ (range I.G.n).card :=
        Finset.card_le_card fun v hv => Finset.mem_range.mpr (hc.2.2.1 v (by simpa using hv))
    _ = I.G.n := Finset.card_range _

private theorem prize_eq (I : VDigraph) {c : List ℕ} (hnd : c.Nodup) :
    I.prize c = ∑ u ∈ c.toFinset, I.vw.getD u 0 := by
  unfold VDigraph.prize; rw [List.sum_toFinset _ hnd]

private theorem sum_vw_range (I : VDigraph) (hwf : I.WellFormed) :
    ∑ u ∈ range I.G.n, I.vw.getD u 0 = vwSum I := by
  unfold vwSum
  rw [← hwf.2.1, Finset.sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

private theorem prize_le (I : VDigraph) (hwf : I.WellFormed) {c : List ℕ}
    (hc : (noDep I).IsCycle c) : I.prize c ≤ vwSum I := by
  rw [prize_eq I hc.2.1, ← sum_vw_range I hwf]
  exact Finset.sum_le_sum_of_subset fun v hv =>
    Finset.mem_range.mpr (hc.2.2.1 v (by simpa using hv))

private theorem same_verts (I : VDigraph) {c x : List ℕ} (hc : c.Nodup) (hx : x.Nodup)
    (h : c.toFinset = x.toFinset) :
    c.length = x.length ∧ I.prize c = I.prize x ∧
      I.pcCost c - I.cycWt c = I.pcCost x - I.cycWt x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← List.toFinset_card_of_nodup hc, ← List.toFinset_card_of_nodup hx, h]
  · rw [prize_eq I hc, prize_eq I hx, h]
  · unfold VDigraph.pcCost
    have : ((List.range I.G.n).filter fun v => decide (v ∉ c)) =
        ((List.range I.G.n).filter fun v => decide (v ∉ x)) := by
      apply List.filter_congr
      intro v _
      have : v ∈ c ↔ v ∈ x := by
        rw [← List.mem_toFinset, h, List.mem_toFinset]
      simp [this]
    rw [this]; omega

/-! ## Correctness -/

theorem yAnswer_correct (I : VDigraph) (hwf : I.WellFormed) (sets : List (Finset ℕ))
    (hcov : ∀ c, (noDep I).IsCycle c → ∀ r ∈ c, ∃ A ∈ sets, ∃ c', (noDep I).IsCycle c' ∧
      c'.head? = some r ∧ c'.toFinset = c.toFinset ∧ I.cycWt c' ≤ I.cycWt c ∧ ArcsIn I A c')
    (b : ℕ) :
    IsOptMax (yAnswer I .long b sets) I.IsCycle List.length ∧
      IsOptMin (yAnswer I .pc b sets) I.IsCycle I.pcCost ∧
      IsOptMax (yAnswer I .orient b sets) (fun c => I.IsCycle c ∧ I.cycWt c ≤ b) I.prize := by
  set roots := (yRoots I).1 with hroots_def
  set ab := (yRoots I).2 with hab_def
  have hroots : ∀ r ∈ roots, r < I.G.n ∧
      ∀ c : List ℕ, c.head? = some r → (I.dep = 0 ∨ I.dep - 1 ∈ c) := by
    intro r hr
    simp only [hroots_def, yRoots] at hr
    split_ifs at hr with h
    · exact ⟨List.mem_range.mp hr, fun _ _ => Or.inl h⟩
    · rw [List.mem_singleton] at hr
      subst hr
      refine ⟨by have := hwf.2.2.2; omega, fun c hc => Or.inr (List.mem_of_mem_head? hc)⟩
  have hvalid : ∀ x, I.IsCycle x → ∃ r ∈ roots, r ∈ x ∧ (ab = true ∨ ∀ v ∈ x, r ≤ v) := by
    intro x hx
    by_cases h : I.dep = 0
    · have hne : x.toFinset.Nonempty := ⟨x.getD 0 0, by
        rw [List.mem_toFinset, List.getD_eq_getElem _ _ (by have := hx.1; omega)]
        exact List.getElem_mem _⟩
      refine ⟨x.toFinset.min' hne, ?_, by simpa using x.toFinset.min'_mem hne, Or.inr
        fun v hv => x.toFinset.min'_le v (by simpa using hv)⟩
      simp only [hroots_def, yRoots, if_pos h, List.mem_range]
      exact hx.2.2.1 _ (by simpa using x.toFinset.min'_mem hne)
    · refine ⟨I.dep - 1, ?_, ?_, Or.inl ?_⟩
      · simp [hroots_def, yRoots, h]
      · rcases hx.2.2.2.2 with h' | h'
        · exact absurd h' h
        · exact h'
      · simp [hab_def, yRoots, h]
  have hnoDep : ∀ x, I.IsCycle x → (noDep I).IsCycle x :=
    fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, Or.inl rfl⟩
  have hcyc : ∀ r ∈ roots, ∀ c, (noDep I).IsCycle c → c.head? = some r → I.IsCycle c :=
    fun r hr c hc hh => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, (hroots r hr).2 c hh⟩
  have hnz : ∀ mode, ∀ r ∈ roots, ∀ A e,
      ((yD I mode r ab A).hamCounts.getD e 0 ≠ 0 ↔ ∃ c, (noDep I).IsCycle c ∧
        c.head? = some r ∧ (ab = true ∨ ∀ v ∈ c, r ≤ v) ∧ ArcsIn I A c ∧
        yModeWt I mode c = e) := by
    intro mode r hr A e
    rw [counts_ne_zero _ (yD_wf I hwf mode r (hroots r hr).1 ab A).1 e]
    exact yD_ham_iff I hwf mode r (hroots r hr).1 ab A e
  have hcomp : ∀ x, I.IsCycle x → ∃ r ∈ roots, ∃ A ∈ sets, ∃ c', (noDep I).IsCycle c' ∧
      c'.head? = some r ∧ (ab = true ∨ ∀ v ∈ c', r ≤ v) ∧ ArcsIn I A c' ∧
      c'.toFinset = x.toFinset ∧ I.cycWt c' ≤ I.cycWt x := by
    intro x hx
    obtain ⟨r, hr, hrx, hab⟩ := hvalid x hx
    obtain ⟨A, hA, c', hc', hh, hfs, hwt, hin⟩ := hcov x (hnoDep x hx) r hrx
    refine ⟨r, hr, A, hA, c', hc', hh, ?_, hin, hfs, hwt⟩
    rcases hab with h | h
    · exact Or.inl h
    · refine Or.inr fun v hv => h v ?_
      rw [← List.mem_toFinset, ← hfs, List.mem_toFinset]; exact hv
  have hmemL : ∀ mode (o : Option ℕ), o ∈ (roots.flatMap fun r => sets.map fun A =>
      yComb I mode b (yD I mode r ab A).hamCounts) ↔
      ∃ r ∈ roots, ∃ A ∈ sets, yComb I mode b (yD I mode r ab A).hamCounts = o := by
    intro mode o
    simp only [List.mem_flatMap, List.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · -- Longest Cycle
    have e : yAnswer I .long b sets = (roots.flatMap fun r => sets.map fun A =>
        yComb I .long b (yD I .long r ab A).hamCounts).foldl optMax none := by
      unfold yAnswer; simp only [reduceCtorEq, if_false]; rfl
    rw [e]
    apply isOptMax_fold
    · intro w hw
      obtain ⟨r, hr, A, -, hco⟩ := (hmemL _ _).mp hw
      simp only [yComb] at hco
      cases hf : (List.range (yD I .long r ab A).hamCounts.length).find?
          (fun e => decide ((yD I .long r ab A).hamCounts.getD e 0 ≠ 0)) with
      | none => rw [hf] at hco; simp at hco
      | some e =>
        rw [hf] at hco
        simp only [Option.map_some, Option.some.injEq] at hco
        obtain ⟨hp, -, -⟩ := List.find?_range_eq_some.mp hf
        obtain ⟨c, hc, hh, -, -, hwc⟩ := (hnz _ r hr A e).mp (by simpa using hp)
        refine ⟨c, hcyc r hr c hc hh, ?_⟩
        simp only [yModeWt] at hwc
        have := cyc_length_le I hc
        omega
    · intro x hx
      obtain ⟨r, hr, A, hA, c', hc', hh, hab, hin, hfs, -⟩ := hcomp x hx
      have hlen := (same_verts I hc'.2.1 hx.2.1 hfs).1
      have hnz0 := (hnz .long r hr A (I.G.n - c'.length)).mpr ⟨c', hc', hh, hab, hin, rfl⟩
      have hlt := lt_of_getD_ne_zero hnz0
      cases hf : (List.range (yD I .long r ab A).hamCounts.length).find?
          (fun e => decide ((yD I .long r ab A).hamCounts.getD e 0 ≠ 0)) with
      | none =>
        have := (List.find?_range_eq_none.mp hf) _ hlt
        rw [decide_eq_true hnz0] at this
        exact absurd this (by decide)
      | some e =>
        obtain ⟨-, -, hmin⟩ := List.find?_range_eq_some.mp hf
        have hle : e ≤ I.G.n - c'.length := by
          by_contra h
          have := hmin _ (show I.G.n - c'.length < e by omega)
          rw [decide_eq_true hnz0] at this
          exact absurd this (by decide)
        refine ⟨I.G.n - e, (hmemL _ _).mpr ⟨r, hr, A, hA, ?_⟩, ?_⟩
        · simp only [yComb]; rw [hf]; rfl
        · have := cyc_length_le I hc'
          omega
  · -- Prize-Collecting TSP
    have e : yAnswer I .pc b sets = (roots.flatMap fun r => sets.map fun A =>
        yComb I .pc b (yD I .pc r ab A).hamCounts).foldl optMin none := by
      unfold yAnswer; simp only [if_true]; rfl
    rw [e]
    apply isOptMin_fold
    · intro w hw
      obtain ⟨r, hr, A, -, hco⟩ := (hmemL _ _).mp hw
      simp only [yComb] at hco
      obtain ⟨hp, -, -⟩ := List.find?_range_eq_some.mp hco
      obtain ⟨c, hc, hh, -, -, hwc⟩ := (hnz _ r hr A w).mp (by simpa using hp)
      exact ⟨c, hcyc r hr c hc hh, hwc⟩
    · intro x hx
      obtain ⟨r, hr, A, hA, c', hc', hh, hab, hin, hfs, hwt⟩ := hcomp x hx
      have hsv := (same_verts I hc'.2.1 hx.2.1 hfs).2.2
      have hpc : I.pcCost c' ≤ I.pcCost x := by
        have h1 : I.cycWt c' ≤ I.pcCost c' := by unfold VDigraph.pcCost; omega
        have h2 : I.cycWt x ≤ I.pcCost x := by unfold VDigraph.pcCost; omega
        omega
      have hnz0 := (hnz .pc r hr A (I.pcCost c')).mpr ⟨c', hc', hh, hab, hin, rfl⟩
      have hlt := lt_of_getD_ne_zero hnz0
      cases hf : (List.range (yD I .pc r ab A).hamCounts.length).find?
          (fun e => decide ((yD I .pc r ab A).hamCounts.getD e 0 ≠ 0)) with
      | none =>
        have := (List.find?_range_eq_none.mp hf) _ hlt
        rw [decide_eq_true hnz0] at this
        exact absurd this (by decide)
      | some e =>
        obtain ⟨-, -, hmin⟩ := List.find?_range_eq_some.mp hf
        have hle : e ≤ I.pcCost c' := by
          by_contra h
          have := hmin _ (show I.pcCost c' < e by omega)
          rw [decide_eq_true hnz0] at this
          exact absurd this (by decide)
        refine ⟨e, (hmemL _ _).mpr ⟨r, hr, A, hA, ?_⟩, by omega⟩
        simp only [yComb]; rw [hf]
  · -- Orienteering
    set S := vwSum I with hS
    have e : yAnswer I .orient b sets = (roots.flatMap fun r => sets.map fun A =>
        yComb I .orient b (yD I .orient r ab A).hamCounts).foldl optMax none := by
      unfold yAnswer; simp only [reduceCtorEq, if_false]; rfl
    have hdec : ∀ c, (noDep I).IsCycle c →
        ((S + 1) * I.cycWt c + (S - I.prize c)) / (S + 1) = I.cycWt c ∧
        S - ((S + 1) * I.cycWt c + (S - I.prize c)) % (S + 1) = I.prize c := by
      intro c hc
      have hp := prize_le I hwf hc
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hcomb : ∀ (cs : List ℕ), yComb I .orient b cs =
        (((List.range cs.length).filter fun e => decide (cs.getD e 0 ≠ 0 ∧ e / (S + 1) ≤ b)).map
          fun e => some (S - e % (S + 1))).foldl optMax none := by
      intro cs
      simp only [yComb, List.foldl_map, hS]
    rw [e]
    apply isOptMax_fold
    · intro w hw
      obtain ⟨r, hr, A, -, hco⟩ := (hmemL _ _).mp hw
      rw [hcomb] at hco
      obtain ⟨g1, -, -⟩ := (foldl_optMax _ none).2 w hco
      have g1' := g1.resolve_left (by simp)
      obtain ⟨e, he, hew⟩ := List.mem_map.mp g1'
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at he
      obtain ⟨c, hc, hh, -, -, hwc⟩ := (hnz _ r hr A e).mp he.2.1
      simp only [yModeWt] at hwc
      obtain ⟨d1, d2⟩ := hdec c hc
      rw [← hS] at hwc
      rw [← hwc] at he hew
      simp only [Option.some.injEq] at hew
      exact ⟨c, ⟨hcyc r hr c hc hh, by omega⟩, by omega⟩
    · rintro x ⟨hx, hxb⟩
      obtain ⟨r, hr, A, hA, c', hc', hh, hab, hin, hfs, hwt⟩ := hcomp x hx
      have hpr := (same_verts I hc'.2.1 hx.2.1 hfs).2.1
      set e0 := (S + 1) * I.cycWt c' + (S - I.prize c') with he0
      have hnz0 := (hnz .orient r hr A e0).mpr ⟨c', hc', hh, hab, hin, by simp [yModeWt, he0, hS]⟩
      have hlt := lt_of_getD_ne_zero hnz0
      obtain ⟨d1, d2⟩ := hdec c' hc'
      rw [← he0] at d1 d2
      have hmem : some (S - e0 % (S + 1)) ∈ (((List.range (yD I .orient r ab A).hamCounts.length).filter
          fun e => decide ((yD I .orient r ab A).hamCounts.getD e 0 ≠ 0 ∧ e / (S + 1) ≤ b)).map
          fun e => some (S - e % (S + 1))) := by
        refine List.mem_map.mpr ⟨e0, ?_, rfl⟩
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hlt, hnz0, by omega⟩
      obtain ⟨h1, h2⟩ := foldl_optMax (((List.range (yD I .orient r ab A).hamCounts.length).filter
          fun e => decide ((yD I .orient r ab A).hamCounts.getD e 0 ≠ 0 ∧ e / (S + 1) ≤ b)).map
          fun e => some (S - e % (S + 1))) none
      cases hf : (((List.range (yD I .orient r ab A).hamCounts.length).filter
          fun e => decide ((yD I .orient r ab A).hamCounts.getD e 0 ≠ 0 ∧ e / (S + 1) ≤ b)).map
          fun e => some (S - e % (S + 1))).foldl optMax none with
      | none => exact absurd ((h1.mp hf).2 _ hmem) (by simp)
      | some w =>
        obtain ⟨-, -, g3⟩ := h2 w hf
        refine ⟨w, (hmemL _ _).mpr ⟨r, hr, A, hA, by rw [hcomb, hf]⟩, ?_⟩
        have := g3 _ hmem
        omega

end RingCSP.Cont.Y
