module

public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem SdV_scopeList (sd : SData) (h : sd.Valid) (c : Fin (shapeOfSD sd).m) :
    (scopeList (shapeOfSD sd) c).map Fin.val = sd.scope c := by
  obtain ⟨_, _, _, hsc, _⟩ := h
  have hc : (c : ℕ) < sd.m := c.2
  obtain ⟨hp, _, hlt⟩ := hsc c hc
  have hfp : ((List.finRange (shapeOfSD sd).n).filter fun x => (sd.scope c).contains x.val).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange (shapeOfSD sd).n).filter _
  have hs : scopeList (shapeOfSD sd) c =
      (List.finRange (shapeOfSD sd).n).filter fun x => (sd.scope c).contains x.val := by
    unfold scopeList
    simp only [shapeOfSD]
    rw [List.toFinset_sort]
    · exact hfp.imp (fun h => le_of_lt h)
    · exact hfp.imp (fun h => ne_of_lt h)
  rw [hs]
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (hfp.map Fin.val (fun a b h => h))
  · exact hp
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using (List.mem_filter.1 hy).2
    · intro hx
      exact ⟨⟨x, hlt x hx⟩, List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hx⟩, rfl⟩

private theorem SdV_remV_mem (dom : List ℕ) (C : List VCon) (h' : ℕ) (hwf : VWF dom C)
    (c : VCon) (hc : c ∈ remV h' dom C) :
    c.1 ≠ [] ∧ ∀ x ∈ c.1, 2 ≤ domL dom x ∧ x < dom.length := by
  unfold remV at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hdC, hdp⟩ := List.mem_filter.1 hd
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdp
  refine ⟨?_, ?_⟩
  · intro h0
    have h0' : effScope dom d.1 = [] := h0
    have : isConst dom d = true := by simp [isConst, h0']
    simp [this] at hdp
  · intro x hx
    have hx' := List.mem_filter.1 hx
    exact ⟨by simpa using hx'.2, (hwf.2 d hdC).1 x hx'.1⟩

/-- The shape description is the description of its data. -/
theorem shapeNats_sdNats (S : Shape) : shapeNats S = sdNats (sdata S) := by
  simp [shapeNats, sdNats, sdata, List.map_ofFn, Function.comp_def]

/-- **V02.** The reduced shape data are valid. -/
theorem sdV_valid (dom : List ℕ) (C : List VCon) (h' : ℕ) (hwf : VWF dom C)
    (hR : remV h' dom C ≠ []) : (sdV dom (remV h' dom C)).Valid := by
  have hRm := SdV_remV_mem dom C h' hwf
  generalize remV h' dom C = R at hR hRm
  have hXmem : ∀ x, x ∈ kvars dom R ↔ x < dom.length ∧ ∃ c ∈ R, x ∈ c.1 := by
    intro x
    simp [kvars, List.mem_filter, List.mem_range, List.any_eq_true]
  have hscope : ∀ c, (hc : c < R.length) → (sdV dom R).scope c =
      (List.range (kvars dom R).length).filter fun i => R[c].1.contains ((kvars dom R).getD i 0) := by
    intro c hc
    simp [sdV, SData.scope, List.getElem?_map, List.getElem?_eq_getElem hc]
  refine ⟨by simp [sdV], by simp [sdV], ?_, ?_, ?_⟩
  · simp only [sdV]; exact List.length_pos_iff.2 hR
  · intro c hc
    have hc' : c < R.length := hc
    rw [hscope c hc']
    refine ⟨(List.pairwise_lt_range).filter _, ?_, ?_⟩
    · obtain ⟨hne, hall⟩ := hRm R[c] (List.getElem_mem hc')
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      have hxX : x ∈ kvars dom R := (hXmem x).2 ⟨(hall x hx).2, R[c], List.getElem_mem hc', hx⟩
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hxX
      apply List.ne_nil_of_mem (a := i)
      refine List.mem_filter.2 ⟨List.mem_range.2 hi, ?_⟩
      rw [List.getD_eq_getElem _ _ hi, hix]
      simpa using hx
    · intro i hi
      exact List.mem_range.1 (List.mem_filter.1 hi).1
  · intro i hi
    have hi' : i < (kvars dom R).length := by simpa [sdV] using hi
    obtain ⟨_, c', hc'R, hxc'⟩ := (hXmem _).1 (List.getElem_mem hi')
    refine ⟨?_, ?_⟩
    · simp only [sdV, SData.d]
      rw [List.getD_eq_getElem _ _ (by simpa using hi')]
      simpa using ((hRm c' hc'R).2 _ hxc').1
    · obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hc'R
      refine ⟨c, by simpa [sdV] using hc, ?_⟩
      rw [hscope c hc]
      refine List.mem_filter.2 ⟨List.mem_range.2 hi', ?_⟩
      rw [List.getD_eq_getElem _ _ hi']
      simpa using hxc'

/-- **V02.** Valid data are the data of their shape. -/
theorem sdata_shapeOfSD (sd : SData) (h : sd.Valid) : sdata (shapeOfSD sd) = sd := by
  have hs := SdV_scopeList sd h
  obtain ⟨hdl, hscl, _, _, hd⟩ := h
  obtain ⟨n, m, dom, sc⟩ := sd
  simp only at hdl hscl hd
  unfold sdata
  congr 1
  · apply List.ext_get
    · simp [shapeOfSD, hdl]
    · intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      have hi : i < n := by simpa [shapeOfSD] using h1
      have h2' := (hd i hi).1
      show max 1 (SData.d _ i) = _
      simp only [SData.d] at h2' ⊢
      rw [List.getD_eq_getElem _ _ (by omega)] at h2' ⊢
      omega
  · apply List.ext_get
    · simp [shapeOfSD, hscl]
    · intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rw [hs]
      simp [SData.scope, List.getElem?_eq_getElem h2]

/-- **V02.** The shape of valid data is reduced. -/
theorem shapeOfSD_reduced (sd : SData) (h : sd.Valid) : (shapeOfSD sd).Reduced := by
  obtain ⟨hdl, hscl, hm, hsc, hd⟩ := h
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨_, hne, hlt⟩ := hsc c c.2
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨⟨x, hlt x hx⟩, ?_⟩
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hx⟩)
  · intro x
    exact le_trans (hd x x.2).1 (le_max_right _ _)
  · intro x
    obtain ⟨c, hc, hx⟩ := (hd x x.2).2
    refine ⟨⟨c, hc⟩, ?_⟩
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_finRange _, by simpa using hx⟩)

end RingCSP.Value
