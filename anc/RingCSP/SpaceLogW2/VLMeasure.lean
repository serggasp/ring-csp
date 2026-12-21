module

public import RingCSP.SpaceLogW2.VLGf

@[expose] public section

namespace RingCSP.SpaceLogW2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Cont RingCSP.Value RingCSP.WFree

/-- Helper: the range filtered by membership in a sorted list of numbers below the bound. -/
theorem VLMeasure_filter_range (N : ℕ) (s : List ℕ) (hs : s.Pairwise (· < ·))
    (hlt : ∀ x ∈ s, x < N) : (List.range N).filter (fun i => s.contains i) = s := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.Pairwise.filter _ List.pairwise_lt_range
  · exact hs
  · intro x
    simp only [List.mem_filter, List.mem_range, List.elem_eq_mem, decide_eq_true_eq]
    constructor
    · intro hx; exact hx.2
    · intro hx; exact ⟨hlt x hx, hx⟩

/-- Helper: every constraint of the engine instance keeps a variable of domain `≥ 2`. -/
theorem VLMeasure_eff (p : VPrep) (hV : p.sd.Valid) (k : ℕ) (hk : k < p.sd.m) :
    effSc (vlBC p).dom ((vlBC p).scope k) ≠ [] := by
  obtain ⟨-, -, -, hsc, hdd⟩ := hV
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hsc k hk).2.1
  have hxn : x < p.sd.n := (hsc k hk).2.2 x hx
  exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true (hdd x hxn).1⟩)

/-- Helper: the kept constraints of the engine instance are all of them. -/
theorem VLMeasure_keptC (p : VPrep) (hV : p.sd.Valid) : keptC (vlBC p) = List.range p.sd.m := by
  have hm : (vlBC p).m = p.sd.m := hV.2.1
  have hall : ∀ k ∈ List.range (vlBC p).m,
      (!(effSc (vlBC p).dom ((vlBC p).scope k)).isEmpty) = true := by
    intro k hk
    rw [List.mem_range, hm] at hk
    simp [VLMeasure_eff p hV k hk]
  unfold keptC
  rw [List.filter_eq_self.2 hall, hm]

/-- Helper: the kept variables of the engine instance are all of them. -/
theorem VLMeasure_keptV (p : VPrep) (hV : p.sd.Valid) : keptV (vlBC p) = List.range p.sd.n := by
  obtain ⟨hdl, hscl, -, -, hdd⟩ := hV
  have hn : (vlBC p).n = p.sd.n := hdl
  have hall : ∀ x ∈ List.range (vlBC p).n,
      (decide (2 ≤ (vlBC p).domAt x) && (vlBC p).sc.any fun s => s.contains x) = true := by
    intro x hx
    rw [List.mem_range, hn] at hx
    obtain ⟨h2, c, hc, hxc⟩ := hdd x hx
    rw [Bool.and_eq_true, List.any_eq_true]
    refine ⟨decide_eq_true h2, p.sd.scope c, ?_, ?_⟩
    · unfold SData.scope
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    · simpa using hxc
  unfold keptV
  rw [List.filter_eq_self.2 hall, hn]

/-- Helper: the reduced shape data of the engine instance of valid prepared data is the data
itself. -/
theorem VLMeasure_redSD (p : VPrep) (hV : p.sd.Valid) : redSD (vlBC p) = p.sd := by
  obtain ⟨hdl, hscl, hm0, hsc, hdd⟩ := hV
  unfold redSD
  rw [VLMeasure_keptV p ⟨hdl, hscl, hm0, hsc, hdd⟩, VLMeasure_keptC p ⟨hdl, hscl, hm0, hsc, hdd⟩]
  show SData.mk _ _ _ _ = SData.mk p.sd.n p.sd.m p.sd.dom p.sd.sc
  congr 1
  · exact List.length_range
  · exact List.length_range
  · apply List.ext_getElem
    · simp [hdl]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      show p.sd.dom.getD i 1 = p.sd.dom[i]
      rw [List.getD_eq_getElem _ _ (by omega)]
  · apply List.ext_getElem
    · simp [hscl]
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hk : k < p.sd.m := by omega
      have hpw : (p.sd.scope k).Pairwise (· < ·) := (hsc k hk).1
      have hlt : ∀ x ∈ p.sd.scope k, x < p.sd.n := (hsc k hk).2.2
      have hcongr : ∀ i ∈ List.range (List.range p.sd.n).length,
          ((vlBC p).scope k).contains ((List.range p.sd.n).getD i 0) = (p.sd.scope k).contains i := by
        intro i hi
        rw [List.length_range, List.mem_range] at *
        have hi' : i < p.sd.n := hi
        rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_range]
        rfl
      have hsk : p.sd.scope k = p.sd.sc[k] := by
        unfold SData.scope
        rw [List.getD_eq_getElem _ _ h2]
      rw [← hsk, List.filter_congr hcongr, List.length_range]
      exact VLMeasure_filter_range _ _ hpw hlt

/-- **V4.** The measure of one round is at most the measure `vLam` of `Value`. -/
theorem vlBC_ptLam (c : ℝ) (h : ℕ) (I : VInst) (hI : I.WellFormed) (p : VPrep)
    (hp : vPrepT (h, toVT I) = .inr p) (e : ℕ) :
    ptLam c vlEv (vlBC p) e ≤ vLam c h I := by
  have hV := VLGf_valid hI hp
  have hred := VLMeasure_redSD p hV
  have hm : (vlBC p).m = p.sd.m := hV.2.1
  have hcC : constC (vlBC p) = [] := by
    apply List.filter_eq_nil_iff.2
    intro k hk
    rw [List.mem_range, hm] at hk
    simp [List.isEmpty_iff, VLMeasure_eff p hV k hk]
  have ha : a0 vlEv (vlBC p) = some 0 := by
    unfold a0
    rw [hcC]
    rfl
  have hkne : ¬ keptC (vlBC p) = [] := by
    rw [VLMeasure_keptC p hV]
    intro h0
    have := congrArg List.length h0
    simp only [List.length_range, List.length_nil] at this
    have := hV.2.2.1
    omega
  unfold ptLam ptSel
  dsimp only
  rw [ha]
  dsimp only
  rw [if_neg (Nat.not_lt_zero e), if_neg hkne]
  dsimp only
  rw [vLam_inr hp]
  show ⌈TsqU c (shapeOfSD (redSD (vlBC p)))⌉₊ ≤ ⌈TsqU c (shapeOfSD p.sd)⌉₊ * (p.N + 1)
  rw [hred]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

end RingCSP.SpaceLogW2
