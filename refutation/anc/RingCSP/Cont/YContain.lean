module

public import RingCSP.Cont.YDefs
public import RingCSP.Cont.HSparsify

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpecCont RingCSP.Cont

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

private theorem getD_mem_arcs (G : Digraph) {i : ℕ} (hi : i < G.arcs.length) :
    G.arcs.getD i (0, 0, 0) ∈ G.arcs := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

private theorem arcAt_inj (G : Digraph) (hwf : G.WellFormed) {j j' : ℕ} (hj : j < G.arcs.length)
    (hj' : j' < G.arcs.length) (h : arcAt G j = arcAt G j') : j = j' := by
  unfold arcAt at h
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
  have hnd := hwf.2
  rw [List.nodup_iff_injective_get] at hnd
  have := @hnd ⟨j, by simpa using hj⟩ ⟨j', by simpa using hj'⟩ (by simpa using h)
  simpa using this

private theorem arcWt_arcAt (G : Digraph) (hwf : G.WellFormed) {j : ℕ}
    (hj : j < G.arcs.length) : G.arcWt (arcAt G j).1 (arcAt G j).2 = arcC G j := by
  unfold arcAt arcC
  exact dg_arcWt_of_mem G hwf (getD_mem_arcs G hj)

private theorem exists_idx (G : Digraph) {u v w : ℕ} (h : (u, v, w) ∈ G.arcs) :
    ∃ j < G.arcs.length, arcAt G j = (u, v) := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  refine ⟨j, hj, ?_⟩
  unfold arcAt; rw [List.getD_eq_getElem _ _ hj, e]

private theorem getD_inj {c : List ℕ} (hnd : c.Nodup) {k k' : ℕ} (hk : k < c.length)
    (hk' : k' < c.length) (h : c.getD k 0 = c.getD k' 0) : k = k' := by
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at h
  exact (hnd.getElem_inj_iff).mp h

private theorem succ_mod {k L : ℕ} (hk : k < L) : (k + 1) % L = if k + 1 = L then 0 else k + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem getD_mem {c : List ℕ} {k : ℕ} (hk : k < c.length) : c.getD k 0 ∈ c := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

private theorem mem_getD {c : List ℕ} {v : ℕ} (hv : v ∈ c) : ∃ k < c.length, c.getD k 0 = v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]⟩

open Classical in
/-- The arc indices of a list cycle. -/
private noncomputable def arcSet (G : Digraph) (c : List ℕ) : Finset ℕ :=
  (range G.arcs.length).filter fun j =>
    ∃ k < c.length, arcAt G j = (c.getD k 0, c.getD ((k + 1) % c.length) 0)

private theorem mem_arcSet {G : Digraph} {c : List ℕ} {j : ℕ} :
    j ∈ arcSet G c ↔ j < G.arcs.length ∧
      ∃ k < c.length, arcAt G j = (c.getD k 0, c.getD ((k + 1) % c.length) 0) := by
  unfold arcSet; simp

private theorem arcSet_isCycleArcs (G : Digraph) (hwf : G.WellFormed) (c : List ℕ)
    (hnd : c.Nodup) (hL : 2 ≤ c.length)
    (harc : ∀ k < c.length, G.IsArc (c.getD k 0) (c.getD ((k + 1) % c.length) 0)) :
    IsCycleArcs G (arcSet G c) ∧ tailsOf G (arcSet G c) = c.toFinset := by
  set L := c.length with hLd
  have hpos : ∀ k < L, ∃ j ∈ arcSet G c, arcAt G j = (c.getD k 0, c.getD ((k + 1) % L) 0) := by
    intro k hk
    obtain ⟨w, hw⟩ := harc k hk
    obtain ⟨j, hj, e⟩ := exists_idx G hw
    exact ⟨j, mem_arcSet.mpr ⟨hj, k, hk, e⟩, e⟩
  have htails : tailsOf G (arcSet G c) = c.toFinset := by
    ext v
    simp only [tailsOf, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨-, k, hk, e⟩ := mem_arcSet.mp hj
      rw [e]; exact getD_mem hk
    · intro hv
      obtain ⟨k, hk, rfl⟩ := mem_getD hv
      obtain ⟨j, hj, e⟩ := hpos k hk
      exact ⟨j, hj, by rw [e]⟩
  have hheads : headsOf G (arcSet G c) = c.toFinset := by
    ext v
    simp only [headsOf, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨-, k, hk, e⟩ := mem_arcSet.mp hj
      rw [e]; exact getD_mem (Nat.mod_lt _ (by omega))
    · intro hv
      obtain ⟨k, hk, rfl⟩ := mem_getD hv
      obtain ⟨j, hj, e⟩ := hpos (if k = 0 then L - 1 else k - 1) (by split_ifs <;> omega)
      refine ⟨j, hj, ?_⟩
      rw [e]
      simp only
      congr 1
      rw [succ_mod (by split_ifs <;> omega)]
      split_ifs <;> omega
  have htinj : ∀ i ∈ arcSet G c, ∀ j ∈ arcSet G c, (arcAt G i).1 = (arcAt G j).1 → i = j := by
    intro i hi j hj h
    obtain ⟨hi1, k, hk, e⟩ := mem_arcSet.mp hi
    obtain ⟨hj1, k', hk', e'⟩ := mem_arcSet.mp hj
    rw [e, e'] at h
    obtain rfl := getD_inj hnd hk hk' h
    exact arcAt_inj G hwf hi1 hj1 (e.trans e'.symm)
  refine ⟨⟨Finset.filter_subset _ _, ?_, htinj, ?_, hheads.trans htails.symm, ?_⟩, htails⟩
  · obtain ⟨j, hj, -⟩ := hpos 0 (by omega)
    exact ⟨j, hj⟩
  · intro i hi j hj h
    obtain ⟨hi1, k, hk, e⟩ := mem_arcSet.mp hi
    obtain ⟨hj1, k', hk', e'⟩ := mem_arcSet.mp hj
    rw [e, e'] at h
    have := getD_inj hnd (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
    rw [succ_mod hk, succ_mod hk'] at this
    obtain rfl : k = k' := by split_ifs at this <;> omega
    exact arcAt_inj G hwf hi1 hj1 (e.trans e'.symm)
  · intro T hT hTne hcl
    rw [Finset.mem_powerset] at hT
    obtain ⟨j0, hj0⟩ := hTne
    obtain ⟨-, k0, hk0, e0⟩ := mem_arcSet.mp (hT hj0)
    have key : ∀ d, ∃ j ∈ T, (arcAt G j).1 = c.getD ((k0 + d) % L) 0 := by
      intro d
      induction d with
      | zero => exact ⟨j0, hj0, by
        rw [e0]; simp [L, Nat.mod_eq_of_lt hk0]⟩
      | succ d ih =>
        obtain ⟨j, hj, hjt⟩ := ih
        obtain ⟨-, q, hq, e⟩ := mem_arcSet.mp (hT hj)
        rw [e] at hjt
        obtain rfl := getD_inj hnd hq (Nat.mod_lt _ (by omega)) hjt
        have hh : (arcAt G j).2 ∈ tailsOf G T :=
          hcl (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        obtain ⟨j', hj', hj't⟩ := Finset.mem_image.mp hh
        refine ⟨j', hj', ?_⟩
        rw [hj't, e]
        simp only
        rw [← Nat.add_assoc, Nat.add_mod (k0 + d) 1, Nat.add_mod ((k0 + d) % L) 1,
          Nat.mod_mod]
    refine Finset.Subset.antisymm hT fun j hj => ?_
    obtain ⟨-, k, hk, e⟩ := mem_arcSet.mp hj
    obtain ⟨j', hj', ht⟩ := key (k + L - k0)
    rw [show (k0 + (k + L - k0)) % L = k by
      rw [show k0 + (k + L - k0) = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]] at ht
    rw [htinj j' (hT hj') j hj (by rw [ht, e])] at hj'
    exact hj'

private theorem cycWt_arcSet (I : VDigraph) (hwf : I.G.WellFormed) (c : List ℕ)
    (hnd : c.Nodup) (hL : 2 ≤ c.length)
    (harc : ∀ k < c.length, I.G.IsArc (c.getD k 0) (c.getD ((k + 1) % c.length) 0)) :
    I.cycWt c = setWt (arcC I.G) (arcSet I.G c) := by
  unfold VDigraph.cycWt setWt
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  symm
  refine Finset.sum_nbij (fun j => c.idxOf (arcAt I.G j).1) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨-, k, hk, e⟩ := mem_arcSet.mp hj
    rw [Finset.mem_range, e]
    exact List.idxOf_lt_length_of_mem (getD_mem hk)
  · intro i hi j hj h
    obtain ⟨hi1, k, hk, e⟩ := mem_arcSet.mp hi
    obtain ⟨hj1, k', hk', e'⟩ := mem_arcSet.mp hj
    simp only [e, e'] at h
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk', hnd.idxOf_getElem,
      hnd.idxOf_getElem] at h
    subst h
    exact arcAt_inj I.G hwf hi1 hj1 (e.trans e'.symm)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    obtain ⟨w, hw⟩ := harc k hk
    obtain ⟨j, hj, e⟩ := exists_idx I.G hw
    refine ⟨j, mem_arcSet.mpr ⟨hj, k, hk, e⟩, ?_⟩
    simp only [e]
    rw [List.getD_eq_getElem _ _ hk, hnd.idxOf_getElem]
  · intro j hj
    obtain ⟨hj1, k, hk, e⟩ := mem_arcSet.mp hj
    rw [← arcWt_arcAt I.G hwf hj1, e]
    simp only
    rw [List.getD_eq_getElem _ _ hk, hnd.idxOf_getElem, ← List.getD_eq_getElem _ 0 hk]

theorem cycle_listed (I : VDigraph) (hwf : I.WellFormed) (c : List ℕ) (hc : (noDep I).IsCycle c)
    (r : ℕ) (hr : r ∈ c) :
    ∃ A ∈ yListed I.G, ∃ c', (noDep I).IsCycle c' ∧ c'.head? = some r ∧
      c'.toFinset = c.toFinset ∧ I.cycWt c' ≤ I.cycWt c ∧ ArcsIn I A c' := by
  classical
  obtain ⟨hL, hnd, hlt, harc, -⟩ := hc
  replace hlt : ∀ v ∈ c, v < I.G.n := hlt
  have hGwf := hwf.1
  obtain ⟨hAc, htails⟩ := arcSet_isCycleArcs I.G hGwf c hnd hL harc
  have hn : 1 ≤ I.G.n := by have := hlt _ hr; omega
  obtain ⟨A', hA', hV, hwt, C, hC, i, hi, hsub⟩ := cycle_in_container I.G hGwf hn _ hAc
  obtain ⟨hA'sub, -, hA't, -, hA'ht, hA'cl⟩ := hA'
  have hV' : tailsOf I.G A' = c.toFinset := by rw [← htails]; exact hV
  set nxt : ℕ → ℕ := fun v =>
    if h : ∃ j ∈ A', (arcAt I.G j).1 = v then (arcAt I.G h.choose).2 else v with hnxtd
  have hnxt : ∀ j ∈ A', nxt (arcAt I.G j).1 = (arcAt I.G j).2 := by
    intro j hj
    have h : ∃ j' ∈ A', (arcAt I.G j').1 = (arcAt I.G j).1 := ⟨j, hj, rfl⟩
    simp only [hnxtd, dif_pos h]
    rw [hA't _ h.choose_spec.1 _ hj h.choose_spec.2]
  have hVarc : ∀ v ∈ tailsOf I.G A', ∃ j ∈ A', (arcAt I.G j).1 = v :=
    fun v hv => Finset.mem_image.mp hv
  have hheadV : ∀ j ∈ A', (arcAt I.G j).2 ∈ tailsOf I.G A' := by
    intro j hj; rw [← hA'ht]; exact Finset.mem_image_of_mem _ hj
  have hnxtV : ∀ v ∈ tailsOf I.G A', nxt v ∈ tailsOf I.G A' := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hVarc v hv
    rw [hnxt j hj]; exact hheadV j hj
  have hrV : r ∈ tailsOf I.G A' := by rw [hV']; simpa using hr
  have hitV : ∀ k, nxt^[k] r ∈ tailsOf I.G A' := by
    intro k
    induction k with
    | zero => exact hrV
    | succ k ih => rw [Function.iterate_succ_apply']; exact hnxtV _ ih
  have hall : ∀ j ∈ A', ∃ k, nxt^[k] r = (arcAt I.G j).1 := by
    have := hA'cl (A'.filter fun j => ∃ k, nxt^[k] r = (arcAt I.G j).1)
      (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) ?_ ?_
    · intro j hj
      rw [← this] at hj
      exact (Finset.mem_filter.mp hj).2
    · obtain ⟨j0, hj0, h0⟩ := hVarc r hrV
      exact ⟨j0, Finset.mem_filter.mpr ⟨hj0, 0, h0.symm⟩⟩
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hjA, k, hk⟩ := Finset.mem_filter.mp hj
      obtain ⟨j', hj', e⟩ := hVarc _ (hheadV j hjA)
      refine Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨hj', k + 1, ?_⟩, e⟩
      rw [Function.iterate_succ_apply', hk, hnxt j hjA, e]
  have hper : ∃ k, 0 < k ∧ nxt^[k] r = r := by
    have : r ∈ headsOf I.G A' := by rw [hA'ht]; exact hrV
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp this
    obtain ⟨k, hk⟩ := hall j hj
    exact ⟨k + 1, by omega, by rw [Function.iterate_succ_apply', hk, hnxt j hj, e]⟩
  obtain ⟨k0, hk0, hk0r⟩ := hper
  set P := Function.minimalPeriod nxt r with hP
  have hPpos : 0 < P := Function.IsPeriodicPt.minimalPeriod_pos hk0 hk0r
  have hnr : nxt r ≠ r := by
    obtain ⟨j0, hj0, h0⟩ := hVarc r hrV
    have hj0m : j0 < I.G.arcs.length := Finset.mem_range.mp (hA'sub hj0)
    have := (hGwf.1 _ (getD_mem_arcs I.G hj0m)).2.2.1
    rw [← h0, hnxt j0 hj0]
    unfold arcAt; exact fun h => this h.symm
  have hP1 : P ≠ 1 := by
    intro h
    rw [hP, Function.minimalPeriod_eq_one_iff_isFixedPt] at h
    exact hnr h
  have hiter : ∀ k, nxt^[k % P] r = nxt^[k] r := fun k => Function.iterate_mod_minimalPeriod_eq
  refine ⟨insert i C, ?_, (List.range P).map (fun k => nxt^[k] r), ?_⟩
  · unfold yListed
    simp only [List.mem_flatMap, Finset.mem_toList, List.mem_map, List.mem_range]
    exact ⟨C, hC, i, hi, rfl⟩
  set c' := (List.range P).map (fun k => nxt^[k] r) with hc'
  have hlen : c'.length = P := by simp [hc']
  have hget : ∀ k < P, c'.getD k 0 = nxt^[k] r := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by simpa [hc'] using hk)]
    simp [hc']
  have hnext : ∀ k < P, c'.getD ((k + 1) % P) 0 = nxt (c'.getD k 0) := by
    intro k hk
    rw [hget _ (Nat.mod_lt _ hPpos), hiter, hget k hk, Function.iterate_succ_apply']
  have hmem : ∀ v, v ∈ c' ↔ v ∈ tailsOf I.G A' := by
    intro v
    constructor
    · intro h
      simp only [hc', List.mem_map, List.mem_range] at h
      obtain ⟨k, -, rfl⟩ := h
      exact hitV k
    · intro h
      obtain ⟨j, hj, rfl⟩ := hVarc v h
      obtain ⟨k, hk⟩ := hall j hj
      simp only [hc', List.mem_map, List.mem_range]
      exact ⟨k % P, Nat.mod_lt _ hPpos, by rw [hiter, hk]⟩
  have hnd' : c'.Nodup := List.Nodup.map_on (fun x hx y hy hxy =>
    Function.iterate_injOn_Iio_minimalPeriod (by simpa using hx) (by simpa using hy) hxy)
    List.nodup_range
  have hcV : ∀ k < P, c'.getD k 0 ∈ tailsOf I.G A' := by
    intro k hk
    rw [← hmem, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have harcs : ∀ k < P, ∃ j ∈ A', arcAt I.G j = (c'.getD k 0, c'.getD ((k + 1) % P) 0) := by
    intro k hk
    obtain ⟨j, hj, e⟩ := hVarc _ (hcV k hk)
    refine ⟨j, hj, ?_⟩
    rw [hnext k hk, ← e, hnxt j hj]
  have harc' : ∀ k < c'.length, I.G.IsArc (c'.getD k 0) (c'.getD ((k + 1) % c'.length) 0) := by
    intro k hk
    rw [hlen] at hk ⊢
    obtain ⟨j, hj, e⟩ := harcs k hk
    have hm := getD_mem_arcs I.G (Finset.mem_range.mp (hA'sub hj))
    unfold arcAt at e
    rw [Prod.mk.injEq] at e
    refine ⟨(I.G.arcs.getD j (0, 0, 0)).2.2, ?_⟩
    have e' : I.G.arcs.getD j (0, 0, 0) = (c'.getD k 0, c'.getD ((k + 1) % P) 0,
        (I.G.arcs.getD j (0, 0, 0)).2.2) := Prod.ext e.1 (Prod.ext e.2 rfl)
    rw [← e']
    exact hm
  have hA'eq : A' = arcSet I.G c' := by
    ext j
    rw [mem_arcSet, hlen]
    constructor
    · intro hj
      refine ⟨Finset.mem_range.mp (hA'sub hj), ?_⟩
      obtain ⟨k, hk⟩ := hall j hj
      refine ⟨k % P, Nat.mod_lt _ hPpos, ?_⟩
      rw [hnext _ (Nat.mod_lt _ hPpos), hget _ (Nat.mod_lt _ hPpos), hiter, hk, hnxt j hj]
    · rintro ⟨hjm, k, hk, e⟩
      obtain ⟨j', hj', e'⟩ := harcs k hk
      rw [arcAt_inj I.G hGwf hjm (Finset.mem_range.mp (hA'sub hj')) (e.trans e'.symm)]
      exact hj'
  have hL' : 2 ≤ c'.length := by omega
  refine ⟨⟨hL', hnd', fun v hv => ?_, harc', Or.inl rfl⟩, ?_, ?_, ?_, ?_⟩
  · have : v ∈ c.toFinset := by rw [← hV', ← hmem]; exact hv
    exact hlt v (by simpa using this)
  · rw [List.head?_eq_getElem?]
    simp [hc', hPpos]
  · ext v
    rw [List.mem_toFinset, hmem, hV']
  · rw [cycWt_arcSet I hGwf c' hnd' hL' harc', cycWt_arcSet I hGwf c hnd hL harc, ← hA'eq]
    exact hwt
  · intro k hk
    rw [hlen] at hk ⊢
    obtain ⟨j, hj, e⟩ := harcs k hk
    exact ⟨j, hsub hj, Finset.mem_range.mp (hA'sub hj), e⟩

end RingCSP.Cont.Y
