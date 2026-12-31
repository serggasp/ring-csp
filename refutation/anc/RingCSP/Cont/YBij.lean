module

public import RingCSP.Cont.YSparse

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpecCont RingCSP.Cont

/-- The weight of an arc of a well-formed digraph. -/
private theorem dg_arcWt_of_mem (G : Digraph) (hwf : G.WellFormed) {u v w : ℕ}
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
    have hab : a = (u, v, w) :=
      List.inj_on_of_nodup_map hwf.2 hamem h (Prod.ext hpa.1 hpa.2)
    simp [hab]

/-- A successor function on `Fin N`, extended by the identity to `ℕ`. -/
private def sN {N : ℕ} (s : Fin N → Fin N) (x : ℕ) : ℕ := if h : x < N then (s ⟨x, h⟩ : ℕ) else x

private theorem sN_fin {N : ℕ} (s : Fin N → Fin N) (v : Fin N) : sN s v = s v := by
  simp [sN, v.2]

private theorem sN_iterate {N : ℕ} (s : Fin N → Fin N) (k : ℕ) (v : Fin N) :
    ((s^[k] v : Fin N) : ℕ) = (sN s)^[k] v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, sN_fin]

private theorem sum_range_two_mul (f : ℕ → ℕ) (k : ℕ) :
    ∑ x ∈ range (2 * k), f x = ∑ u ∈ range k, (f (2 * u) + f (2 * u + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

private theorem getD_mem_arcs (G : Digraph) {i : ℕ} (hi : i < G.arcs.length) :
    G.arcs.getD i (0, 0, 0) ∈ G.arcs := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

private theorem hamWt_eq (I : VDigraph) (hwf : I.WellFormed) (mode : YMode) (r : ℕ) (hr : r < I.G.n)
    (ab : Bool) (A : Finset ℕ)
    (s : Fin (yD I mode r ab A).n → Fin (yD I mode r ab A).n)
    (hs : ∀ v : Fin (yD I mode r ab A).n, (yD I mode r ab A).IsArc v (s v)) :
    (yD I mode r ab A).hamWt s =
      ∑ u ∈ range I.G.n, (if sN s (2 * u + 1) < 2 * I.G.n then
        yArcWt I mode (I.G.arcWt u (sN s (2 * u + 1) / 2)) else 0) +
      ∑ i ∈ range I.G.n, (if i + 1 < I.G.n ∧ sN s (2 * I.G.n + i) < 2 * I.G.n then
        yDetWt I mode (sN s (2 * I.G.n + i) / 2) else 0) := by
  have hDwf := (yD_wf I hwf mode r hr ab A).1
  have harc : ∀ x < 3 * I.G.n, ∃ w, (x, sN s x, w) ∈ (yD I mode r ab A).arcs ∧
      (yD I mode r ab A).arcWt x (sN s x) = w := by
    intro x hx
    obtain ⟨w, hw⟩ := hs ⟨x, hx⟩
    rw [← sN_fin] at hw
    exact ⟨w, hw, dg_arcWt_of_mem _ hDwf hw⟩
  unfold Digraph.hamWt
  rw [show (∑ v : Fin (yD I mode r ab A).n, (yD I mode r ab A).arcWt v (s v)) =
      ∑ v : Fin (3 * I.G.n), (yD I mode r ab A).arcWt v (sN s v) from
      Finset.sum_congr rfl fun v _ => by rw [sN_fin]]
  rw [Fin.sum_univ_eq_sum_range (fun x => (yD I mode r ab A).arcWt x (sN s x)),
    show 3 * I.G.n = 2 * I.G.n + I.G.n by ring, Finset.sum_range_add, sum_range_two_mul]
  congr 1
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    obtain ⟨w0, h0, e0⟩ := harc (2 * u) (by omega)
    obtain ⟨w1, h1, e1⟩ := harc (2 * u + 1) (by omega)
    rw [e0, e1]
    generalize sN s (2 * u) = y0 at h0
    generalize sN s (2 * u + 1) = y1 at h1 ⊢
    rw [mem_yD_arcs] at h0 h1
    have hw0 : w0 = 0 := by
      rcases h0 with ⟨_, _, _, _, _, h⟩ | ⟨i, _, _, h, _, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩ |
        ⟨j, _, _, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _, _⟩⟩ <;> first | exact h | omega
    rw [hw0, zero_add]
    rcases h1 with ⟨_, _, _, h, _, _⟩ | ⟨i, hi, _, hx, rfl, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
        ⟨j, h1, hj, ⟨h, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h, _, _⟩⟩
    · omega
    · have hm := getD_mem_arcs I.G hi
      have hb := hwf.1.1 _ hm
      rw [if_pos (by omega), show 2 * (I.G.arcs.getD i (0, 0, 0)).2.1 / 2 =
        (I.G.arcs.getD i (0, 0, 0)).2.1 by omega, show u = (I.G.arcs.getD i (0, 0, 0)).1 by omega,
        dg_arcWt_of_mem (u := (I.G.arcs.getD i (0, 0, 0)).1)
          (v := (I.G.arcs.getD i (0, 0, 0)).2.1) (w := (I.G.arcs.getD i (0, 0, 0)).2.2) _ hwf.1 hm]
    · omega
    · omega
    · omega
    · rw [if_neg (by omega)]
    · omega
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    obtain ⟨w, h, e⟩ := harc (2 * I.G.n + i) (by omega)
    rw [e]
    generalize sN s (2 * I.G.n + i) = y at h ⊢
    rw [mem_yD_arcs] at h
    rcases h with ⟨_, _, _, h, _, _⟩ | ⟨i, hi, _, hx, _, _⟩ | ⟨h, _, _⟩ | ⟨h, rfl, rfl⟩ |
        ⟨j, h1, hj, ⟨h, rfl, rfl⟩ | ⟨h, _, _⟩ | ⟨_, h, rfl, rfl⟩⟩
    · omega
    · have hb := hwf.1.1 _ (getD_mem_arcs I.G hi); omega
    · omega
    · rw [if_neg (by omega)]
    · have := yOther_lt hr h1 hj
      rw [if_pos (by omega), show 2 * yOther r j / 2 = yOther r j by omega]
    · have := yOther_lt hr h1 hj; omega
    · rw [if_neg (by omega)]

private theorem yArcWt_sum (I : VDigraph) (mode : YMode) (l : List ℕ) (g : ℕ → ℕ) :
    (l.map fun i => yArcWt I mode (g i)).sum = yArcWt I mode (l.map g).sum := by
  cases mode <;> simp [yArcWt, List.sum_map_mul_left]

private theorem map_eq_range (c : List ℕ) (h : ℕ → ℕ) :
    c.map h = (List.range c.length).map fun i => h (c.getD i 0) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

private theorem filter_mem_range (n : ℕ) (c : List ℕ) (hlt : ∀ v ∈ c, v < n) :
    (range n).filter (· ∈ c) = c.toFinset := by
  ext v; simp only [mem_filter, mem_range, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨hlt v h, h⟩⟩

private theorem sum_vw_range (I : VDigraph) (hwf : I.WellFormed) :
    ∑ u ∈ range I.G.n, I.vw.getD u 0 = vwSum I := by
  unfold vwSum
  rw [← hwf.2.1, Finset.sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

private theorem wt_of_match (I : VDigraph) (hwf : I.WellFormed) (mode : YMode) (r : ℕ)
    (hr : r < I.G.n) (c : List ℕ) (hnd : c.Nodup) (hlt : ∀ v ∈ c, v < I.G.n) (hrc : r ∈ c)
    (f : ℕ → ℕ)
    (ha : ∀ u < I.G.n, (f (2 * u + 1) < 2 * I.G.n ↔ u ∈ c))
    (hb : ∀ i < c.length, f (2 * c.getD i 0 + 1) = 2 * c.getD ((i + 1) % c.length) 0)
    (hc : ∀ i, i + 1 < I.G.n → (f (2 * I.G.n + i) < 2 * I.G.n ↔ yOther r (i + 1) ∉ c))
    (hd : ∀ i, i + 1 < I.G.n → f (2 * I.G.n + i) < 2 * I.G.n →
      f (2 * I.G.n + i) = 2 * yOther r (i + 1)) :
    (∑ u ∈ range I.G.n, (if f (2 * u + 1) < 2 * I.G.n then
        yArcWt I mode (I.G.arcWt u (f (2 * u + 1) / 2)) else 0)) +
      (∑ i ∈ range I.G.n, (if i + 1 < I.G.n ∧ f (2 * I.G.n + i) < 2 * I.G.n then
        yDetWt I mode (f (2 * I.G.n + i) / 2) else 0)) = yModeWt I mode c := by
  have S1 : (∑ u ∈ range I.G.n, (if f (2 * u + 1) < 2 * I.G.n then
      yArcWt I mode (I.G.arcWt u (f (2 * u + 1) / 2)) else 0)) = yArcWt I mode (I.cycWt c) := by
    rw [show (∑ u ∈ range I.G.n, (if f (2 * u + 1) < 2 * I.G.n then
        yArcWt I mode (I.G.arcWt u (f (2 * u + 1) / 2)) else 0)) =
        ∑ u ∈ range I.G.n, (if u ∈ c then
        yArcWt I mode (I.G.arcWt u (f (2 * u + 1) / 2)) else 0) from
      Finset.sum_congr rfl fun u hu => by
        rw [Finset.mem_range] at hu
        by_cases h : u ∈ c
        · rw [if_pos ((ha u hu).mpr h), if_pos h]
        · rw [if_neg (fun h' => h ((ha u hu).mp h')), if_neg h]]
    rw [← Finset.sum_filter, filter_mem_range _ _ hlt, List.sum_toFinset _ hnd, map_eq_range]
    unfold VDigraph.cycWt
    rw [← yArcWt_sum]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [hb i hi, Nat.mul_div_cancel_left _ (by norm_num)]
  have S2 : (∑ i ∈ range I.G.n, (if i + 1 < I.G.n ∧ f (2 * I.G.n + i) < 2 * I.G.n then
      yDetWt I mode (f (2 * I.G.n + i) / 2) else 0)) =
      ∑ u ∈ (range I.G.n).filter (· ∉ c), yDetWt I mode u := by
    rw [show (∑ i ∈ range I.G.n, (if i + 1 < I.G.n ∧ f (2 * I.G.n + i) < 2 * I.G.n then
      yDetWt I mode (f (2 * I.G.n + i) / 2) else 0)) =
      ∑ i ∈ range I.G.n, (if i + 1 < I.G.n ∧ yOther r (i + 1) ∉ c then
      yDetWt I mode (yOther r (i + 1)) else 0) from
      Finset.sum_congr rfl fun i hi => by
        by_cases h : i + 1 < I.G.n
        · by_cases h' : f (2 * I.G.n + i) < 2 * I.G.n
          · rw [if_pos ⟨h, h'⟩, if_pos ⟨h, (hc i h).mp h'⟩, hd i h h',
              Nat.mul_div_cancel_left _ (by norm_num)]
          · rw [if_neg (fun h2 => h' h2.2), if_neg (fun h2 => h' ((hc i h).mpr h2.2))]
        · rw [if_neg (fun h2 => h h2.1), if_neg (fun h2 => h h2.1)]]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun i => yOther r (i + 1)) (fun u => (if u < r then u + 1 else u) - 1)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      have := yOther_lt hr (j := i + 1) (by omega) hi.2.1
      exact ⟨this.1, hi.2.2⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      have hur : u ≠ r := fun h => hu.2 (h ▸ hrc)
      have e : yOther r ((if u < r then u + 1 else u) - 1 + 1) = u := by
        unfold yOther; split_ifs <;> omega
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
      rw [e]; exact hu.2
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      unfold yOther; split_ifs <;> omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      have hur : u ≠ r := fun h => hu.2 (h ▸ hrc)
      unfold yOther; split_ifs <;> omega
  rw [S1, S2]
  have hsplit := Finset.sum_filter_add_sum_filter_not (range I.G.n) (· ∈ c)
    (fun u => I.vw.getD u 0)
  rw [filter_mem_range _ _ hlt, sum_vw_range I hwf] at hsplit
  have hprize : I.prize c = ∑ u ∈ c.toFinset, I.vw.getD u 0 := by
    unfold VDigraph.prize; rw [List.sum_toFinset _ hnd]
  have hcard : ((range I.G.n).filter (· ∉ c)).card = I.G.n - c.length := by
    have := Finset.card_filter_add_card_filter_not (s := range I.G.n) (· ∈ c)
    rw [filter_mem_range _ _ hlt, List.toFinset_card_of_nodup hnd, card_range] at this
    omega
  have hpc : (((List.range I.G.n).filter fun v => decide (v ∉ c)).map
      fun v => I.vw.getD v 0).sum = ∑ u ∈ (range I.G.n).filter (· ∉ c), I.vw.getD u 0 := by
    rw [← List.sum_toFinset _ (List.nodup_range.filter _)]
    congr 1
    ext v; simp
  cases mode
  · simp only [yArcWt, yDetWt, yModeWt, Finset.sum_const, smul_eq_mul, mul_one, zero_add, hcard]
  · simp only [yArcWt, yDetWt, yModeWt, VDigraph.pcCost, hpc]
  · simp only [yArcWt, yDetWt, yModeWt]
    rw [hprize]
    omega

private theorem yOther_inj {r j j' : ℕ} (h1 : 1 ≤ j) (h1' : 1 ≤ j') (h : yOther r j = yOther r j') :
    j = j' := by
  unfold yOther at h; split_ifs at h <;> omega

private theorem forward_core (I : VDigraph) (hwf : I.WellFormed) (mode : YMode) (r : ℕ)
    (hr : r < I.G.n) (ab : Bool) (A : Finset ℕ) (f : ℕ → ℕ)
    (hinj : ∀ x < 3 * I.G.n, ∀ y < 3 * I.G.n, f x = f y → x = y)
    (hpre : ∀ y < 3 * I.G.n, ∃ x < 3 * I.G.n, f x = y)
    (harc : ∀ x < 3 * I.G.n, ∃ w, (x, f x, w) ∈ (yD I mode r ab A).arcs)
    (hreach : ∀ P : ℕ → Prop, (∀ x < 3 * I.G.n, P x → P (f x)) →
      ∀ x0 < 3 * I.G.n, P x0 → ∀ y < 3 * I.G.n, P y) :
    ∃ c, (noDep I).IsCycle c ∧ c.head? = some r ∧ (ab = true ∨ ∀ v ∈ c, r ≤ v) ∧
      ArcsIn I A c ∧
      (∀ u < I.G.n, (f (2 * u + 1) < 2 * I.G.n ↔ u ∈ c)) ∧
      (∀ i < c.length, f (2 * c.getD i 0 + 1) = 2 * c.getD ((i + 1) % c.length) 0) ∧
      (∀ i, i + 1 < I.G.n → (f (2 * I.G.n + i) < 2 * I.G.n ↔ yOther r (i + 1) ∉ c)) ∧
      (∀ i, i + 1 < I.G.n → f (2 * I.G.n + i) < 2 * I.G.n →
        f (2 * I.G.n + i) = 2 * yOther r (i + 1)) := by
  have hGb : ∀ i < I.G.arcs.length, (I.G.arcs.getD i (0, 0, 0)).1 < I.G.n ∧
      (I.G.arcs.getD i (0, 0, 0)).2.1 < I.G.n ∧
      (I.G.arcs.getD i (0, 0, 0)).1 ≠ (I.G.arcs.getD i (0, 0, 0)).2.1 := by
    intro i hi
    have := hwf.1.1 _ (getD_mem_arcs I.G hi)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  -- the out-arcs
  have E1 : ∀ u < I.G.n, u ≠ r → f (2 * u) = 2 * u + 1 := by
    intro u hu hur
    obtain ⟨w, h⟩ := harc (2 * u) (by omega)
    rw [mem_yD_arcs] at h
    rcases h with ⟨_, _, _, h1, h2, _⟩ | ⟨i, _, _, h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
      ⟨j, _, _, ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _, _⟩⟩ <;> omega
  have E3 : ∀ u < I.G.n, (∃ i < I.G.arcs.length, i ∈ A ∧ (I.G.arcs.getD i (0, 0, 0)).1 = u ∧
      f (2 * u + 1) = 2 * (I.G.arcs.getD i (0, 0, 0)).2.1) ∨
      (∃ j, 1 ≤ j ∧ j < I.G.n ∧ yOther r j = u ∧ f (2 * u + 1) = 2 * I.G.n + j) := by
    intro u hu
    obtain ⟨w, h⟩ := harc (2 * u + 1) (by omega)
    rw [mem_yD_arcs] at h
    rcases h with ⟨_, _, _, h, _, _⟩ | ⟨i, hi, hiA, h1, h2, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
      ⟨j, hj1, hj, ⟨h, _, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h, _, _⟩⟩
    · omega
    · exact Or.inl ⟨i, hi, hiA, by omega, h2⟩
    · omega
    · omega
    · omega
    · exact Or.inr ⟨j, hj1, hj, by omega, h2⟩
    · omega
  have E4 : ∀ i, i + 1 < I.G.n → f (2 * I.G.n + i) = 2 * yOther r (i + 1) ∨
      ((ab = true ∨ r < yOther r (i + 1)) ∧ f (2 * I.G.n + i) = 2 * I.G.n + (i + 1)) := by
    intro i hi
    obtain ⟨w, h⟩ := harc (2 * I.G.n + i) (by omega)
    rw [mem_yD_arcs] at h
    rcases h with ⟨_, _, _, h, _, _⟩ | ⟨k, hk, _, h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
      ⟨j, hj1, hj, ⟨h1, h2, _⟩ | ⟨h, _, _⟩ | ⟨hab, h1, h2, _⟩⟩
    · omega
    · have := hGb k hk; omega
    · omega
    · omega
    · obtain rfl : j = i + 1 := by omega
      exact Or.inl h2
    · have := yOther_lt hr hj1 hj; omega
    · obtain rfl : j = i + 1 := by omega
      exact Or.inr ⟨hab, h2⟩
  have Epre : ∀ j, 1 ≤ j → j < I.G.n → ∀ x < 3 * I.G.n, f x = 2 * I.G.n + j →
      x = 2 * yOther r j + 1 ∨ x = 2 * I.G.n + (j - 1) := by
    intro j hj1 hj x hx hfx
    obtain ⟨w, h⟩ := harc x hx
    rw [hfx, mem_yD_arcs] at h
    rcases h with ⟨_, _, _, _, h, _⟩ | ⟨k, hk, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ |
      ⟨j', hj1', hj', ⟨_, h, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h1, h2, _⟩⟩
    · omega
    · have := hGb k hk; omega
    · omega
    · omega
    · have := yOther_lt hr hj1' hj'; omega
    · obtain rfl : j' = j := by omega
      exact Or.inl h1
    · obtain rfl : j' = j := by omega
      exact Or.inr h1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ u, g u = f (2 * u + 1) / 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨VC, hVC⟩ : ∃ VC : ℕ → Prop, ∀ u, VC u ↔ u < I.G.n ∧ f (2 * u + 1) < 2 * I.G.n :=
    ⟨_, fun _ => Iff.rfl⟩
  have hg1 : ∀ u, VC u → f (2 * u + 1) = 2 * g u ∧ g u < I.G.n ∧ g u ≠ u ∧
      ∃ i < I.G.arcs.length, i ∈ A ∧ arcAt I.G i = (u, g u) := by
    intro u hu
    rw [hVC] at hu
    rcases E3 u hu.1 with ⟨i, hi, hiA, h1, h2⟩ | ⟨j, _, _, _, h⟩
    · have := hGb i hi
      have hgu : g u = (I.G.arcs.getD i (0, 0, 0)).2.1 := by rw [hg]; omega
      refine ⟨by omega, by omega, by omega, i, hi, hiA, ?_⟩
      unfold arcAt; rw [h1, hgu]
    · omega
  have hVCr : VC r := by
    rw [hVC]
    refine ⟨hr, ?_⟩
    rcases E3 r hr with ⟨i, hi, _, _, h2⟩ | ⟨j, hj1, hj, h, _⟩
    · have := hGb i hi; omega
    · exact absurd h (yOther_lt hr hj1 hj).2
  have hg2 : ∀ u, VC u → VC (g u) := by
    intro u hu
    obtain ⟨h1, h2, -, -⟩ := hg1 u hu
    have hu' := (hVC u).mp hu
    rw [hVC]
    refine ⟨h2, ?_⟩
    by_contra hc
    rcases E3 (g u) h2 with ⟨i, hi, _, _, h⟩ | ⟨j, hj1, hj, hv, h⟩
    · have := hGb i hi; omega
    · rcases E4 (j - 1) (by omega) with h' | ⟨_, h'⟩
      · rw [show j - 1 + 1 = j by omega, hv] at h'
        have := hinj _ (by omega) _ (by omega) (h'.trans h1.symm)
        omega
      · rw [show j - 1 + 1 = j by omega] at h'
        have := hinj _ (by omega) _ (by omega) (h'.trans h.symm)
        omega
  have hC2 : ∀ i, i + 1 < I.G.n → ((f (2 * I.G.n + i) < 2 * I.G.n ↔ ¬ VC (yOther r (i + 1))) ∧
      (f (2 * I.G.n + i) < 2 * I.G.n → f (2 * I.G.n + i) = 2 * yOther r (i + 1))) := by
    intro i hi
    have hv := yOther_lt hr (j := i + 1) (by omega) hi
    rcases E4 i hi with h | ⟨_, h⟩
    · refine ⟨⟨fun _ hc => ?_, fun _ => by omega⟩, fun _ => h⟩
      rw [hVC] at hc
      obtain ⟨x, hx, hfx⟩ := hpre (2 * I.G.n + (i + 1)) (by omega)
      rcases Epre (i + 1) (by omega) hi x hx hfx with rfl | rfl
      · omega
      · rw [show i + 1 - 1 = i by omega] at hfx; omega
    · refine ⟨⟨fun h' => by omega, fun hc => ?_⟩, fun h' => by omega⟩
      exfalso; apply hc
      rw [hVC]
      refine ⟨hv.1, ?_⟩
      by_contra hc'
      rcases E3 _ hv.1 with ⟨k, hk, _, _, h2⟩ | ⟨j, hj1, hj, hjv, h2⟩
      · have := hGb k hk; omega
      · obtain rfl : j = i + 1 := yOther_inj hj1 (by omega) hjv
        have := hinj _ (by omega) _ (by omega) (h2.trans h.symm)
        omega
  have hroot : ∀ u, VC u → u ≠ r → ab = true ∨ r < u := by
    intro u hu hur
    have hu' := (hVC u).mp hu
    have e : yOther r ((if u < r then u + 1 else u) - 1 + 1) = u := by
      unfold yOther; split_ifs <;> omega
    have hi : (if u < r then u + 1 else u) - 1 + 1 < I.G.n := by split_ifs <;> omega
    have := hC2 _ hi
    rw [e] at this
    rcases E4 _ hi with h | ⟨hab, _⟩
    · rw [e] at h; exact absurd hu (this.1.mp (by omega))
    · rw [e] at hab; exact hab
  have hginj : ∀ u u', VC u → VC u' → g u = g u' → u = u' := by
    intro u u' hu hu' h
    have h1 := (hg1 u hu).1
    have h2 := (hg1 u' hu').1
    have := hinj (2 * u + 1) (by have := (hVC u).mp hu; omega) (2 * u' + 1)
      (by have := (hVC u').mp hu'; omega)
      (by rw [h1, h2, h])
    omega
  have hVCit : ∀ k, VC (g^[k] r) := by
    intro k
    induction k with
    | zero => exact hVCr
    | succ k ih => rw [Function.iterate_succ_apply']; exact hg2 _ ih
  have hper : ∃ k, 0 < k ∧ g^[k] r = r := by
    by_contra H
    push_neg at H
    have := hreach (fun x => ∃ k, x = 2 * g^[k] r + 1 ∨ (0 < k ∧ x = 2 * g^[k] r)) ?_
      (2 * r + 1) (by omega) ⟨0, Or.inl rfl⟩ (2 * I.G.n) (by omega)
    · obtain ⟨k, h | ⟨_, h⟩⟩ := this
      · omega
      · have := (hVC _).mp (hVCit k); omega
    · rintro x - ⟨k, rfl | ⟨hk, rfl⟩⟩
      · refine ⟨k + 1, Or.inr ⟨by omega, ?_⟩⟩
        rw [(hg1 _ (hVCit k)).1, Function.iterate_succ_apply']
      · refine ⟨k, Or.inl ?_⟩
        exact E1 _ ((hVC _).mp (hVCit k)).1 (H k hk)
  obtain ⟨k0, hk0, hk0r⟩ := hper
  set P := Function.minimalPeriod g r with hP
  have hPpos : 0 < P := Function.IsPeriodicPt.minimalPeriod_pos hk0 hk0r
  have hgr : g r ≠ r := (hg1 r hVCr).2.2.1
  have hP1 : P ≠ 1 := by
    intro h
    rw [hP, Function.minimalPeriod_eq_one_iff_isFixedPt] at h
    exact hgr h
  have hPr : g^[P] r = r := Function.iterate_minimalPeriod
  have hcmem : ∀ v, VC v → ∃ k, g^[k] r = v := by
    intro v hv
    by_contra H
    push_neg at H
    have := hreach (fun x => ∃ w, VC w ∧ (∀ k, g^[k] r ≠ w) ∧ (x = 2 * w ∨ x = 2 * w + 1)) ?_
      (2 * v + 1) (by have := (hVC v).mp hv; omega) ⟨v, hv, H, Or.inr rfl⟩ (2 * I.G.n) (by omega)
    · obtain ⟨w, hw, -, h | h⟩ := this <;> have := (hVC w).mp hw <;> omega
    · rintro x - ⟨w, hw, hwk, rfl | rfl⟩
      · refine ⟨w, hw, hwk, Or.inr ?_⟩
        exact E1 _ ((hVC w).mp hw).1 (fun h => hwk 0 h.symm)
      · refine ⟨g w, hg2 w hw, fun k hk => ?_, Or.inl (hg1 w hw).1⟩
        have e : g^[k] r = g (g^[k + P - 1] r) := by
          rw [← Function.iterate_succ_apply' g, show (k + P - 1).succ = k + P by omega,
            Function.iterate_add_apply, hPr]
        rw [e] at hk
        exact hwk _ (hginj _ _ (hVCit _) hw hk)
  have hiter : ∀ k, g^[k % P] r = g^[k] r := fun k => Function.iterate_mod_minimalPeriod_eq
  refine ⟨(List.range P).map (fun k => g^[k] r), ?_⟩
  set c := (List.range P).map (fun k => g^[k] r) with hc
  have hlen : c.length = P := by simp [hc]
  have hget : ∀ k < P, c.getD k 0 = g^[k] r := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simpa [hc] using hk)]
    simp [hc]
  have hnext : ∀ k < P, c.getD ((k + 1) % P) 0 = g (c.getD k 0) := by
    intro k hk
    rw [hget _ (Nat.mod_lt _ hPpos), hiter, hget k hk, Function.iterate_succ_apply']
  have hmemc : ∀ v, v ∈ c ↔ VC v := by
    intro v
    constructor
    · intro h
      simp only [hc, List.mem_map, List.mem_range] at h
      obtain ⟨k, -, rfl⟩ := h
      exact hVCit k
    · intro h
      obtain ⟨k, rfl⟩ := hcmem v h
      simp only [hc, List.mem_map, List.mem_range]
      exact ⟨k % P, Nat.mod_lt _ hPpos, hiter k⟩
  have hnd : c.Nodup := List.Nodup.map_on (fun x hx y hy hxy =>
    Function.iterate_injOn_Iio_minimalPeriod (by simpa using hx) (by simpa using hy) hxy)
    List.nodup_range
  have hcr : c.head? = some r := by
    rw [List.head?_eq_getElem?]
    simp [hc, hPpos]
  have hci : ∀ i < c.length, VC (c.getD i 0) := by
    intro i hi
    rw [← hmemc, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  refine ⟨⟨by omega, hnd, fun v hv => ((hVC v).mp ((hmemc v).mp hv)).1, fun i hi => ?_,
    Or.inl rfl⟩, hcr, ?_, fun i hi => ?_, fun u hu => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi h => (hC2 i hi).2 h⟩
  · obtain ⟨-, -, -, j, hj, -, hja⟩ := hg1 _ (hci i hi)
    rw [hlen] at hi ⊢
    rw [hnext i hi]
    have hm := getD_mem_arcs I.G hj
    unfold arcAt at hja
    rw [Prod.mk.injEq] at hja
    refine ⟨(I.G.arcs.getD j (0, 0, 0)).2.2, ?_⟩
    have e : I.G.arcs.getD j (0, 0, 0) = (c.getD i 0, g (c.getD i 0),
        (I.G.arcs.getD j (0, 0, 0)).2.2) := Prod.ext hja.1 (Prod.ext hja.2 rfl)
    rw [← e]
    exact hm
  · by_cases hab : ab = true
    · exact Or.inl hab
    · refine Or.inr fun v hv => ?_
      rcases eq_or_ne v r with h | h
      · omega
      · rcases hroot v ((hmemc v).mp hv) h with h' | h'
        · exact absurd h' hab
        · omega
  · obtain ⟨-, -, -, j, hj, hjA, hja⟩ := hg1 _ (hci i hi)
    rw [hlen] at hi ⊢
    rw [hnext i hi]
    exact ⟨j, hjA, hj, hja⟩
  · rw [hmemc, hVC]
    exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · have h1 := (hg1 _ (hci i hi)).1
    rw [hlen] at hi ⊢
    rw [hnext i hi, h1]
  · rw [(hC2 i hi).1, hmemc]

/-- The successor of `u` on the cycle `c`. -/
private def yNx (c : List ℕ) (u : ℕ) : ℕ := c.getD ((c.idxOf u + 1) % c.length) 0

/-- The index `j` with `yOther r j = u`. -/
private def yIdx (r u : ℕ) : ℕ := if u < r then u + 1 else u

private theorem yOther_yIdx {r u : ℕ} (h : u ≠ r) : yOther r (yIdx r u) = u := by
  unfold yOther yIdx; split_ifs <;> omega

private theorem yIdx_yOther {r j : ℕ} (h : 1 ≤ j) : yIdx r (yOther r j) = j := by
  unfold yOther yIdx; split_ifs <;> omega

/-- The successor function on `D_r` of a cycle `c` of `G` rooted at `r`. -/
private def yS (n r : ℕ) (c : List ℕ) (x : ℕ) : ℕ :=
  if x < 2 * n then
    (if x % 2 = 0 then (if x / 2 = r then 2 * n else x + 1)
     else (if x / 2 ∈ c then 2 * yNx c (x / 2) else 2 * n + yIdx r (x / 2)))
  else if x < 3 * n then
    (if x - 2 * n + 1 = n then 2 * r + 1
     else if yOther r (x - 2 * n + 1) ∈ c then x + 1 else 2 * yOther r (x - 2 * n + 1))
  else x

private theorem yS_even {n r : ℕ} (c : List ℕ) {u : ℕ} (hu : u < n) :
    yS n r c (2 * u) = if u = r then 2 * n else 2 * u + 1 := by
  unfold yS
  rw [if_pos (by omega), if_pos (by omega), show 2 * u / 2 = u by omega]

private theorem yS_odd {n r : ℕ} (c : List ℕ) {u : ℕ} (hu : u < n) :
    yS n r c (2 * u + 1) = if u ∈ c then 2 * yNx c u else 2 * n + yIdx r u := by
  unfold yS
  rw [if_pos (by omega), if_neg (by omega), show (2 * u + 1) / 2 = u by omega]

private theorem yS_a {n r : ℕ} (c : List ℕ) {i : ℕ} (hi : i < n) :
    yS n r c (2 * n + i) = if i + 1 = n then 2 * r + 1
      else if yOther r (i + 1) ∈ c then 2 * n + i + 1 else 2 * yOther r (i + 1) := by
  unfold yS
  rw [if_neg (by omega), if_pos (by omega), show 2 * n + i - 2 * n = i by omega]

private theorem yS_ge {n r : ℕ} (c : List ℕ) {x : ℕ} (hx : 3 * n ≤ x) : yS n r c x = x := by
  unfold yS; rw [if_neg (by omega), if_neg (by omega)]

private theorem backward_core (I : VDigraph) (hwf : I.WellFormed) (mode : YMode) (r : ℕ)
    (hr : r < I.G.n) (ab : Bool) (A : Finset ℕ) (c : List ℕ) (hc : (noDep I).IsCycle c)
    (hcr : c.head? = some r) (hroot : ab = true ∨ ∀ v ∈ c, r ≤ v) (hA : ArcsIn I A c) :
    (∀ x < 3 * I.G.n, yS I.G.n r c x < 3 * I.G.n) ∧
    (∀ x < 3 * I.G.n, ∃ w, (x, yS I.G.n r c x, w) ∈ (yD I mode r ab A).arcs) ∧
    (∀ x < 3 * I.G.n, ∀ y < 3 * I.G.n, ∃ k, (yS I.G.n r c)^[k] x = y) ∧
      (∀ u < I.G.n, (yS I.G.n r c (2 * u + 1) < 2 * I.G.n ↔ u ∈ c)) ∧
      (∀ i < c.length, yS I.G.n r c (2 * c.getD i 0 + 1) = 2 * c.getD ((i + 1) % c.length) 0) ∧
      (∀ i, i + 1 < I.G.n → (yS I.G.n r c (2 * I.G.n + i) < 2 * I.G.n ↔ yOther r (i + 1) ∉ c)) ∧
      (∀ i, i + 1 < I.G.n → yS I.G.n r c (2 * I.G.n + i) < 2 * I.G.n →
        yS I.G.n r c (2 * I.G.n + i) = 2 * yOther r (i + 1)) := by
  obtain ⟨hL, hnd, hlt, -, -⟩ := hc
  replace hlt : ∀ v ∈ c, v < I.G.n := hlt
  set n := I.G.n with hn
  set f := yS n r c with hf
  set L := c.length with hLdef
  have hL0 : 0 < L := by omega
  have hc0 : c.getD 0 0 = r := by
    rw [List.getD_eq_getElem _ _ hL0]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL0] at hcr
    simpa using hcr
  have hrc : r ∈ c := by
    rw [← hc0, List.getD_eq_getElem _ _ hL0]; exact List.getElem_mem hL0
  have hcget : ∀ k < L, c.getD k 0 ∈ c := by
    intro k hk; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hcne : ∀ k < L, k ≠ 0 → c.getD k 0 ≠ r := by
    intro k hk hk0 h
    rw [← hc0, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hL0] at h
    exact hk0 ((hnd.getElem_inj_iff).mp h)
  have hnx : ∀ k < L, yNx c (c.getD k 0) = c.getD ((k + 1) % L) 0 := by
    intro k hk
    unfold yNx
    rw [List.getD_eq_getElem _ _ hk, hnd.idxOf_getElem k hk]
  have hmemk : ∀ u ∈ c, ∃ k < L, c.getD k 0 = u := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]⟩
  have hnxlt : ∀ u ∈ c, yNx c u < n := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := hmemk u hu
    rw [hnx k hk]
    exact hlt _ (hcget _ (Nat.mod_lt _ hL0))
  have hIdx : ∀ u < n, u ≠ r → 1 ≤ yIdx r u ∧ yIdx r u < n := by
    intro u hu hur; unfold yIdx; split_ifs <;> omega
  have hOl := fun j (h1 : 1 ≤ j) (hj : j < n) => yOther_lt hr h1 hj
  -- bounds
  have hbd : ∀ x < 3 * n, f x < 3 * n := by
    intro x hx
    rcases Nat.lt_or_ge x (2 * n) with h | h
    · obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' x
      · rw [hf, yS_even c (by omega)]; split_ifs <;> omega
      · rw [hf, yS_odd c (by omega)]
        split_ifs with h1
        · have := hnxlt u h1; omega
        · have := hIdx u (by omega) (fun h => h1 (h ▸ hrc)); omega
    · obtain ⟨i, rfl⟩ : ∃ i, x = 2 * n + i := ⟨x - 2 * n, by omega⟩
      rw [hf, yS_a c (by omega)]
      split_ifs with h1 h2
      · omega
      · omega
      · have := hOl (i + 1) (by omega) (by omega); omega
  -- arcs
  have harc : ∀ x < 3 * n, ∃ w, (x, f x, w) ∈ (yD I mode r ab A).arcs := by
    intro x hx
    simp only [mem_yD_arcs]
    rcases Nat.lt_or_ge x (2 * n) with h | h
    · obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' x
      · rw [hf, yS_even c (by omega)]
        split_ifs with h1
        · exact ⟨0, Or.inr (Or.inr (Or.inl ⟨by rw [h1], rfl, rfl⟩))⟩
        · exact ⟨0, Or.inl ⟨u, by omega, h1, rfl, rfl, rfl⟩⟩
      · rw [hf, yS_odd c (by omega)]
        split_ifs with h1
        · obtain ⟨k, hk, rfl⟩ := hmemk u h1
          obtain ⟨j, hjA, hj, hja⟩ := hA k hk
          unfold arcAt at hja
          rw [Prod.mk.injEq] at hja
          refine ⟨_, Or.inr (Or.inl ⟨j, hj, hjA, by rw [hja.1], ?_, rfl⟩)⟩
          rw [hja.2, hnx k hk]
        · have hur : u ≠ r := fun h => h1 (h ▸ hrc)
          obtain ⟨h1', h2'⟩ := hIdx u (by omega) hur
          refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr ⟨yIdx r u, h1', h2', Or.inr (Or.inl
            ⟨by rw [yOther_yIdx hur], rfl, rfl⟩)⟩)))⟩
    · obtain ⟨i, rfl⟩ : ∃ i, x = 2 * n + i := ⟨x - 2 * n, by omega⟩
      rw [hf, yS_a c (by omega)]
      split_ifs with h1 h2
      · exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)))⟩
      · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr ⟨i + 1, by omega, by omega, Or.inr (Or.inr
          ⟨?_, by omega, by omega, rfl⟩)⟩)))⟩
        rcases hroot with h | h
        · exact Or.inl h
        · have := hOl (i + 1) (by omega) (by omega)
          have := h _ h2
          exact Or.inr (by omega)
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨i + 1, by omega, by omega, Or.inl
          ⟨by omega, rfl, rfl⟩⟩)))⟩
  -- reachability
  have Rt : ∀ x y z, (∃ k, f^[k] x = y) → (∃ k, f^[k] y = z) → ∃ k, f^[k] x = z := by
    rintro x y z ⟨k1, rfl⟩ ⟨k2, rfl⟩
    exact ⟨k2 + k1, Function.iterate_add_apply f k2 k1 x⟩
  have Rs : ∀ x y, f x = y → ∃ k, f^[k] x = y := fun x y h => ⟨1, h⟩
  have fev : ∀ u < n, u ≠ r → f (2 * u) = 2 * u + 1 := by
    intro u hu hur; rw [hf, yS_even c hu, if_neg hur]
  have fr : f (2 * r) = 2 * n := by rw [hf, yS_even c hr, if_pos rfl]
  have fodd : ∀ k < L, f (2 * c.getD k 0 + 1) = 2 * c.getD ((k + 1) % L) 0 := by
    intro k hk
    rw [hf, yS_odd c (hlt _ (hcget k hk)), if_pos (hcget k hk), hnx k hk]
  have fout : ∀ u < n, u ∉ c → f (2 * u + 1) = 2 * n + yIdx r u := by
    intro u hu h; rw [hf, yS_odd c hu, if_neg h]
  have flast : f (2 * n + (n - 1)) = 2 * r + 1 := by
    rw [hf, yS_a c (by omega), if_pos (by omega)]
  have chain : ∀ d i, i + d < n → ∃ k, f^[k] (2 * n + i) = 2 * n + (i + d) := by
    intro d
    induction d with
    | zero => intro i _; exact ⟨0, rfl⟩
    | succ d ih =>
      intro i hi
      refine Rt _ _ _ (ih i (by omega)) ?_
      have hv := hOl (i + d + 1) (by omega) (by omega)
      by_cases hvc : yOther r (i + d + 1) ∈ c
      · refine Rs _ _ ?_
        rw [hf, yS_a c (by omega), if_neg (by omega), if_pos hvc]; omega
      · refine Rt _ (2 * yOther r (i + d + 1)) _ (Rs _ _ ?_) (Rt _ _ _ (Rs _ _
          (fev _ hv.1 hv.2)) (Rs _ _ ?_))
        · rw [hf, yS_a c (by omega), if_neg (by omega), if_neg hvc]
        · rw [fout _ hv.1 hvc, yIdx_yOther (by omega)]; omega
  have cwalk : ∀ d k, k + d < L → ∃ j, f^[j] (2 * c.getD k 0 + 1) = 2 * c.getD (k + d) 0 + 1 := by
    intro d
    induction d with
    | zero => intro k _; exact ⟨0, rfl⟩
    | succ d ih =>
      intro k hk
      refine Rt _ _ _ (ih k (by omega)) (Rt _ (2 * c.getD (k + (d + 1)) 0) _ (Rs _ _ ?_)
        (Rs _ _ ?_))
      · rw [fodd _ (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
      · exact fev _ (hlt _ (hcget _ hk)) (hcne _ hk (by omega))
  have hlastc : f (2 * c.getD (L - 1) 0 + 1) = 2 * r := by
    rw [fodd _ (by omega), show L - 1 + 1 = L by omega, Nat.mod_self, hc0]
  have H1 : ∀ k < L, ∃ j, f^[j] (2 * c.getD k 0 + 1) = 2 * n := by
    intro k hk
    have := cwalk (L - 1 - k) k (by omega)
    rw [show k + (L - 1 - k) = L - 1 by omega] at this
    exact Rt _ _ _ this (Rt _ _ _ (Rs _ _ hlastc) (Rs _ _ fr))
  have H2 : ∀ i < n, ∃ j, f^[j] (2 * n + i) = 2 * n := by
    intro i hi
    have := chain (n - 1 - i) i (by omega)
    rw [show i + (n - 1 - i) = n - 1 by omega] at this
    refine Rt _ _ _ this (Rt _ _ _ (Rs _ _ flast) ?_)
    have := H1 0 hL0
    rwa [hc0] at this
  have G1 : ∀ i < n, ∃ j, f^[j] (2 * n) = 2 * n + i := by
    intro i hi
    have := chain i 0 (by omega)
    simpa using this
  have G2 : ∀ k < L, ∃ j, f^[j] (2 * n) = 2 * c.getD k 0 + 1 := by
    intro k hk
    refine Rt _ _ _ (G1 (n - 1) (by omega)) (Rt _ _ _ (Rs _ _ flast) ?_)
    have := cwalk k 0 (by omega)
    rwa [zero_add, hc0] at this
  have hreach : ∀ x < 3 * n, ∀ y < 3 * n, ∃ k, f^[k] x = y := by
    intro x hx y hy
    refine Rt _ (2 * n) _ ?_ ?_
    · rcases Nat.lt_or_ge x (2 * n) with h | h
      · obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' x
        · by_cases hur : u = r
          · subst hur; exact Rs _ _ fr
          · refine Rt _ (2 * u + 1) _ (Rs _ _ (fev u (by omega) hur)) ?_
            by_cases huc : u ∈ c
            · obtain ⟨k, hk, rfl⟩ := hmemk u huc
              exact H1 k hk
            · have := hIdx u (by omega) hur
              exact Rt _ _ _ (Rs _ _ (fout u (by omega) huc)) (H2 _ this.2)
        · by_cases huc : u ∈ c
          · obtain ⟨k, hk, rfl⟩ := hmemk u huc
            exact H1 k hk
          · have := hIdx u (by omega) (fun h => huc (h ▸ hrc))
            exact Rt _ _ _ (Rs _ _ (fout u (by omega) huc)) (H2 _ this.2)
      · have := H2 (x - 2 * n) (by omega)
        rwa [show 2 * n + (x - 2 * n) = x by omega] at this
    · rcases Nat.lt_or_ge y (2 * n) with h | h
      · have hnot : ∀ u < n, u ∉ c → ∃ j, f^[j] (2 * n) = 2 * u := by
          intro u hu huc
          have hur : u ≠ r := fun h => huc (h ▸ hrc)
          have := hIdx u hu hur
          refine Rt _ _ _ (G1 (yIdx r u - 1) (by omega)) (Rs _ _ ?_)
          rw [hf, yS_a c (by omega), if_neg (by omega), show yIdx r u - 1 + 1 = yIdx r u by omega,
            yOther_yIdx hur, if_neg huc]
        obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' y
        · by_cases huc : u ∈ c
          · obtain ⟨k, hk, rfl⟩ := hmemk u huc
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · rw [hc0]
              exact Rt _ _ _ (G2 (L - 1) (by omega)) (Rs _ _ hlastc)
            · refine Rt _ _ _ (G2 (k - 1) (by omega)) (Rs _ _ ?_)
              rw [fodd _ (by omega), show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk]
          · exact hnot u (by omega) huc
        · by_cases huc : u ∈ c
          · obtain ⟨k, hk, rfl⟩ := hmemk u huc
            exact G2 k hk
          · exact Rt _ _ _ (hnot u (by omega) huc) (Rs _ _ (fev u (by omega)
              (fun h => huc (h ▸ hrc))))
      · have := G1 (y - 2 * n) (by omega)
        rwa [show 2 * n + (y - 2 * n) = y by omega] at this
  refine ⟨hbd, harc, hreach, fun u hu => ?_, fodd, fun i hi => ?_, fun i hi h => ?_⟩
  · by_cases huc : u ∈ c
    · rw [hf, yS_odd c hu, if_pos huc]
      have := hnxlt u huc
      exact ⟨fun _ => huc, fun _ => by omega⟩
    · rw [fout u hu huc]
      exact ⟨fun h => by omega, fun h => absurd h huc⟩
  · have hv := hOl (i + 1) (by omega) hi
    rw [hf, yS_a c (by omega), if_neg (by omega)]
    split_ifs with h1
    · exact ⟨fun h => by omega, fun h => absurd h1 h⟩
    · exact ⟨fun _ => h1, fun _ => by omega⟩
  · rw [hf, yS_a c (by omega), if_neg (by omega)] at h ⊢
    split_ifs at h ⊢ with h1
    · omega
    · rfl

theorem yD_ham_iff (I : VDigraph) (hwf : I.WellFormed) (mode : YMode) (r : ℕ) (hr : r < I.G.n)
    (ab : Bool) (A : Finset ℕ) (e : ℕ) :
    (∃ s, (yD I mode r ab A).IsHam s ∧ (yD I mode r ab A).hamWt s = e) ↔
      ∃ c, (noDep I).IsCycle c ∧ c.head? = some r ∧ (ab = true ∨ ∀ v ∈ c, r ≤ v) ∧
        ArcsIn I A c ∧ yModeWt I mode c = e := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsurj : Function.Surjective s := fun w => by
      obtain ⟨j, hj⟩ := hs.2 (s w) w
      exact ⟨s^[j] w, by rw [← Function.iterate_succ_apply' s j w, Function.iterate_succ_apply]; exact hj⟩
    have hinjs : Function.Injective s := Finite.injective_iff_surjective.mpr hsurj
    have hinj : ∀ x < 3 * I.G.n, ∀ y < 3 * I.G.n, sN s x = sN s y → x = y := by
      intro x hx y hy h
      have := @hinjs ⟨x, hx⟩ ⟨y, hy⟩ (Fin.ext (by
        rw [← sN_fin, ← sN_fin]; exact h))
      exact Fin.mk.inj_iff.mp this
    have hpre : ∀ y < 3 * I.G.n, ∃ x < 3 * I.G.n, sN s x = y := by
      intro y hy
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      exact ⟨x, x.2, by rw [sN_fin, hx]⟩
    have harc : ∀ x < 3 * I.G.n, ∃ w, (x, sN s x, w) ∈ (yD I mode r ab A).arcs := by
      intro x hx
      obtain ⟨w, h⟩ := hs.1 ⟨x, hx⟩
      refine ⟨w, ?_⟩
      rw [show sN s x = (s ⟨x, hx⟩ : ℕ) from sN_fin s ⟨x, hx⟩]
      exact h
    have hreach : ∀ P : ℕ → Prop, (∀ x < 3 * I.G.n, P x → P (sN s x)) →
        ∀ x0 < 3 * I.G.n, P x0 → ∀ y < 3 * I.G.n, P y := by
      intro P hP x0 hx0 hPx0 y hy
      obtain ⟨j, hj⟩ := hs.2 ⟨x0, hx0⟩ ⟨y, hy⟩
      have e := sN_iterate s j ⟨x0, hx0⟩
      rw [hj] at e
      have key : ∀ j, (sN s)^[j] x0 < 3 * I.G.n ∧ P ((sN s)^[j] x0) := by
        intro j
        induction j with
        | zero => exact ⟨hx0, hPx0⟩
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          refine ⟨?_, hP _ ih.1 ih.2⟩
          have := sN_fin s ⟨_, ih.1⟩
          rw [this]; exact (s _).2
      have := (key j).2
      rwa [← e] at this
    obtain ⟨c, hc1, hc2, hc3, hc4, ha, hb, hcc, hd⟩ :=
      forward_core I hwf mode r hr ab A (sN s) hinj hpre harc hreach
    refine ⟨c, hc1, hc2, hc3, hc4, ?_⟩
    rw [hamWt_eq I hwf mode r hr ab A s hs.1,
      wt_of_match I hwf mode r hr c hc1.2.1 hc1.2.2.1 (List.mem_of_mem_head? hc2) (sN s)
        ha hb hcc hd]
  · rintro ⟨c, hc, hcr, hroot, hA, rfl⟩
    obtain ⟨hbd, harc, hreach, ha, hb, hcc, hd⟩ :=
      backward_core I hwf mode r hr ab A c hc hcr hroot hA
    let s : Fin (yD I mode r ab A).n → Fin (yD I mode r ab A).n :=
      fun v => ⟨yS I.G.n r c v, hbd v v.2⟩
    have hsN : sN s = yS I.G.n r c := funext fun x => by
      unfold sN
      split_ifs with h
      · rfl
      · exact (yS_ge c (by change ¬ x < 3 * I.G.n at h; omega)).symm
    have harc' : ∀ v : Fin (yD I mode r ab A).n, (yD I mode r ab A).IsArc v (s v) :=
      fun v => harc v v.2
    refine ⟨s, ⟨harc', fun v w => ?_⟩, ?_⟩
    · obtain ⟨k, hk⟩ := hreach v v.2 w w.2
      exact ⟨k, Fin.ext (by rw [sN_iterate, hsN, hk])⟩
    · rw [hamWt_eq I hwf mode r hr ab A s harc', hsN,
        wt_of_match I hwf mode r hr c hc.2.1 hc.2.2.1 (List.mem_of_mem_head? hcr) _ ha hb hcc hd]

end RingCSP.Cont.Y
