module

public import RingCSP.Cont.EDefs
public import RingCSP.Value.SdV

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Rcsp RingCSP.Value

private theorem EShape_mem_keptV (b : BCsp) (x : ℕ) :
    x ∈ keptV b ↔ x < b.n ∧ 2 ≤ b.domAt x ∧ ∃ s ∈ b.sc, x ∈ s := by
  simp [keptV, List.any_eq_true]

private theorem EShape_mem_keptC (b : BCsp) (k : ℕ) :
    k ∈ keptC b ↔ k < b.m ∧ ∃ x ∈ b.scope k, 2 ≤ b.domAt x := by
  simp [keptC, effSc, List.filter_eq_nil_iff, BCsp.domAt]
  exact fun _ => Iff.rfl

private theorem EShape_scope_mem (b : BCsp) (k : ℕ) (hk : k < b.m) : b.scope k ∈ b.sc := by
  unfold BCsp.scope; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

private theorem EShape_scope_lt (b : BCsp) (hb : b.WF) (k x : ℕ) (hx : x ∈ b.scope k) : x < b.n := by
  unfold BCsp.scope at hx
  by_cases hk : k < b.sc.length
  · rw [List.getD_eq_getElem _ _ hk] at hx
    exact (hb.2 _ (List.getElem_mem hk)).2 x hx
  · rw [List.getD_eq_default _ _ (by omega)] at hx; simp at hx

private theorem EShape_redSD_valid (b : BCsp) (hb : b.WF) (hk : keptC b ≠ []) : (redSD b).Valid := by
  refine ⟨by simp [redSD], by simp [redSD], ?_, ?_, ?_⟩
  · simpa [redSD, List.length_pos_iff] using hk
  · intro c hc
    simp only [redSD] at hc
    have hsc : (redSD b).scope c = (List.range (keptV b).length).filter
        fun i => (b.scope ((keptC b)[c])).contains ((keptV b).getD i 0) := by
      simp [redSD, SData.scope, List.getElem?_eq_getElem hc]
    rw [hsc]
    refine ⟨(List.pairwise_lt_range).filter _, ?_, ?_⟩
    · have hmem := (EShape_mem_keptC b _).1 (List.getElem_mem hc)
      obtain ⟨x, hx, hx2⟩ := hmem.2
      have hxv : x ∈ keptV b := (EShape_mem_keptV b x).2
        ⟨EShape_scope_lt b hb _ x hx, hx2, _, EShape_scope_mem b _ hmem.1, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxv
      intro hnil
      have : i ∈ (List.range (keptV b).length).filter
          fun i => (b.scope ((keptC b)[c])).contains ((keptV b).getD i 0) := by
        simp [hi, hx]
      rw [hnil] at this; simp at this
    · intro x hx
      simp only [List.mem_filter, List.mem_range] at hx
      simpa [redSD] using hx.1
  · intro i hi
    replace hi : i < (keptV b).length := by simpa [redSD] using hi
    have hxv := (EShape_mem_keptV b _).1 (List.getElem_mem hi)
    refine ⟨?_, ?_⟩
    · simpa [redSD, SData.d, List.getElem?_eq_getElem hi] using hxv.2.1
    · obtain ⟨s, hs, hxs⟩ := hxv.2.2
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
      have hkc : k ∈ keptC b := (EShape_mem_keptC b k).2
        ⟨hk, _, by simpa [BCsp.scope, List.getElem?_eq_getElem hk] using hxs, hxv.2.1⟩
      obtain ⟨c, hc, hck⟩ := List.getElem_of_mem hkc
      refine ⟨c, by simpa [redSD] using hc, ?_⟩
      simp [redSD, SData.scope, List.getElem?_eq_getElem hc, hck, hi,
        BCsp.scope, List.getElem?_eq_getElem hk, hxs]

private theorem EShape_domAt_pos (b : BCsp) (hb : b.WF) (y : ℕ) : 1 ≤ b.domAt y := by
  unfold BCsp.domAt
  by_cases hy : y < b.dom.length
  · rw [List.getD_eq_getElem _ _ hy]; exact hb.1 _ (List.getElem_mem hy)
  · rw [List.getD_eq_default _ _ (by omega)]

private theorem EShape_cwidth_le (b : BCsp) (hb : b.WF) (j : Fin (shapeOfSD (redSD b)).m) :
    (shapeOfSD (redSD b)).cwidth j ≤ bCw b ((keptC b)[j.val]'(by simpa [shapeOfSD, redSD] using j.2)) := by
  have hj : j.val < (keptC b).length := by simpa [shapeOfSD, redSD] using j.2
  set k := (keptC b)[j.val] with hkdef
  have hkm : k < b.m := ((EShape_mem_keptC b k).1 (List.getElem_mem hj)).1
  have hnd : (b.scope k).Nodup := (hb.2 _ (EShape_scope_mem b k hkm)).1
  have hSn : (shapeOfSD (redSD b)).n = (keptV b).length := by simp [shapeOfSD, redSD]
  let g : Fin (shapeOfSD (redSD b)).n → ℕ := fun x => (keptV b).getD x.val 0
  let f : ℕ → ℝ := fun y => Real.logb 2 (b.domAt y : ℝ)
  have hf0 : ∀ y, 0 ≤ f y := fun y =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast EShape_domAt_pos b hb y)
  have hw : ∀ x : Fin (shapeOfSD (redSD b)).n, (shapeOfSD (redSD b)).width x = f (g x) := by
    intro x
    have hx : x.val < (keptV b).length := hSn ▸ x.2
    have h2 := ((EShape_mem_keptV b _).1 (List.getElem_mem hx)).2.1
    simp only [Shape.width, f, g, shapeOfSD, SData.d, redSD]
    rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getD_eq_getElem _ _ hx]
    simp only [List.getElem_map]
    congr 2
    exact max_eq_right (by omega)
  have hmem : ∀ x : Fin (shapeOfSD (redSD b)).n, x ∈ (shapeOfSD (redSD b)).scope j ↔ (b.scope k).contains (g x) := by
    intro x
    have hx : x.val < (keptV b).length := hSn ▸ x.2
    have hsc : (redSD b).scope j = (List.range (keptV b).length).filter
        fun i => (b.scope k).contains ((keptV b).getD i 0) := by
      simp [redSD, SData.scope, List.getElem?_eq_getElem hj, k]
    show x ∈ (((List.finRange _).filter fun x => ((redSD b).scope j).contains x.val).toFinset) ↔ _
    rw [List.mem_toFinset, List.mem_filter, hsc]
    simp [hx, g]
  have hinj : Set.InjOn g ((shapeOfSD (redSD b)).scope j : Set (Fin (shapeOfSD (redSD b)).n)) := by
    intro x _ y _ hxy
    have hx : x.val < (keptV b).length := hSn ▸ x.2
    have hy : y.val < (keptV b).length := hSn ▸ y.2
    simp only [g, List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at hxy
    have hXnd : (keptV b).Nodup := List.Nodup.filter _ List.nodup_range
    exact Fin.ext ((hXnd.getElem_inj_iff).1 hxy)
  calc (shapeOfSD (redSD b)).cwidth j = ∑ x ∈ (shapeOfSD (redSD b)).scope j, f (g x) := Finset.sum_congr rfl fun x _ => hw x
    _ = ∑ y ∈ ((shapeOfSD (redSD b)).scope j).image g, f y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ (b.scope k).toFinset, f y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          simpa using (hmem x).1 hx
        · intro y _ _; exact hf0 y
    _ = bCw b k := by rw [List.sum_toFinset _ hnd]; rfl

private theorem EShape_bCw_nonneg (b : BCsp) (hb : b.WF) (k : ℕ) : 0 ≤ bCw b k := by
  unfold bCw
  apply List.sum_nonneg
  intro r hr
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hr
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast EShape_domAt_pos b hb y)

/-- **E03.** The prepared data of the `inr` case. -/
theorem eSel_inr_data (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (p : EPrep)
    (h : eSel ev b = .inr p) :
    a0 ev b = some p.a0 ∧ p.a0 ≤ b.D ∧ keptC b ≠ [] ∧
      p = (redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b),
        KV (redSD b) * (b.D - p.a0 + 1), b.deg, p.a0, freeF b) := by
  unfold eSel at h
  split at h
  · simp at h
  · rename_i a ha
    split_ifs at h with h1 h2
    cases h
    exact ⟨ha, by simp only [EPrep.a0]; omega, h2, rfl⟩

/-- **E03.** The reduced shape data are valid. -/
theorem eSel_valid (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (p : EPrep)
    (h : eSel ev b = .inr p) : p.sd.Valid := by
  obtain ⟨_, _, hk, hp⟩ := eSel_inr_data ev b p h
  have hsd : p.sd = redSD b := by rw [hp]; rfl
  rw [hsd]; exact EShape_redSD_valid b hb hk

/-- **E03.** The reduced shape is reduced, with data `p.sd`. -/
theorem redShape_reduced (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (p : EPrep) (h : eSel ev b = .inr p) :
    (redShape p).Reduced ∧ sdata (redShape p) = p.sd := by
  have hv := eSel_valid ev b hb p h
  exact ⟨shapeOfSD_reduced _ hv, sdata_shapeOfSD _ hv⟩

/-- **E03.** The widths of the reduced shape are bounded by those of the instance. -/
theorem redShape_widths (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (p : EPrep) (h : eSel ev b = .inr p) :
    (redShape p).totalWidth ≤ bTw b ∧
      ∀ B : ℝ, (∀ k < b.m, bCw b k ≤ B) → ∀ j, (redShape p).cwidth j ≤ B := by
  obtain ⟨_, _, _, hp⟩ := eSel_inr_data ev b p h
  have hS : redShape p = shapeOfSD (redSD b) := by
    unfold redShape; rw [hp]; rfl
  rw [hS]
  refine ⟨?_, ?_⟩
  · calc (shapeOfSD (redSD b)).totalWidth
          ≤ ∑ j : Fin (keptC b).length, bCw b (keptC b)[j.val] :=
            Finset.sum_le_sum fun j _ => EShape_cwidth_le b hb j
      _ = ((keptC b).map (bCw b)).sum := by
            rw [← List.sum_ofFn]; congr 1; exact List.ofFn_getElem_eq_map _ _
      _ ≤ bTw b := by
            apply List.Sublist.sum_le_sum ((List.filter_sublist).map _)
            intro a ha
            obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
            exact EShape_bCw_nonneg b hb k
  · intro B hB j
    refine (EShape_cwidth_le b hb j).trans (hB _ ?_)
    exact ((EShape_mem_keptC b _).1 (List.getElem_mem _)).1

end RingCSP.Cont
