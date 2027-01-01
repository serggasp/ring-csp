module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RCode

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

private theorem RDecode_tZ_pos (n : ℕ) (hn : 1 ≤ n) : 0 < tZ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simp; omega
  | some z =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    simp only [Option.getD_some]
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at this; omega
    · exact hz

private theorem RDecode_countP_unique {α : Type*} {l : List α} {p : α → Bool} (h : l.countP p = 1)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (px : p x = true) (py : p y = true) : x = y := by
  rw [List.countP_eq_length_filter, List.length_eq_one_iff] at h
  obtain ⟨w, hw⟩ := h
  have hx' : x ∈ l.filter p := List.mem_filter.2 ⟨hx, px⟩
  have hy' : y ∈ l.filter p := List.mem_filter.2 ⟨hy, py⟩
  rw [hw, List.mem_singleton] at hx' hy'
  rw [hx', hy']

private theorem RDecode_arc (P : Digraph) (hwf : P.WellFormed) (i : ℕ) (hi : i < P.arcs.length) :
    (arcAt P i).1 < P.n ∧ (arcAt P i).2 < P.n ∧
      ((arcAt P i).1, (arcAt P i).2, (P.arcs.getD i (0, 0, 0)).2.2) ∈ P.arcs := by
  have hmem : P.arcs.getD i (0, 0, 0) ∈ P.arcs := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have := hwf.1 _ hmem
  exact ⟨this.1, this.2.1, by simpa [arcAt] using hmem⟩

private theorem RDecode_arc_inj (P : Digraph) (hwf : P.WellFormed) (i i' : ℕ) (hi : i < P.arcs.length)
    (hi' : i' < P.arcs.length) (h : arcAt P i = arcAt P i') : i = i' := by
  have hnd := hwf.2
  have hl : i < (P.arcs.map fun a => (a.1, a.2.1)).length := by simpa using hi
  have hl' : i' < (P.arcs.map fun a => (a.1, a.2.1)).length := by simpa using hi'
  refine (List.Nodup.getElem_inj_iff hnd (i := i) (j := i') (hi := hl) (hj := hl')).1 ?_
  simp only [List.getElem_map]
  unfold arcAt at h
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
  exact h

private theorem RDecode_mem_rDom (P : Digraph) (p q : ℕ) (x : ℕ × Bool) (hx : x ∈ rDom P p q) :
    x.1 < P.arcs.length ∧ (arcAt P x.1).1 % tZ P.n = p ∧ (arcAt P x.1).2 % tZ P.n = q := by
  unfold rDom at hx
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨hi, h1, h2⟩, hx⟩ := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact ⟨hi, h1, h2⟩

/-- The pairs of block `b` (empty if invalid). -/
private def RDecode_L (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ) : List (ℕ × Bool) :=
  (rBSet P r φ b).getD []

private def RDecode_outs (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (h : ℕ) : List (ℕ × Bool) :=
  (List.range (tZ P.n)).flatMap fun q => RDecode_L P r φ (h, q)

private def RDecode_ins (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (h : ℕ) : List (ℕ × Bool) :=
  (List.range (tZ P.n)).flatMap fun p => RDecode_L P r φ (p, h)

private theorem RDecode_cond (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (h : ℕ)
    (hs : (rCval P r φ h).isSome) :
    (rScBlocks P h).all (fun b => (rBSet P r φ b).isSome) ∧
      ∀ a ∈ List.range P.n, a % tZ P.n = h →
        (RDecode_outs P r φ h).countP (fun x => (arcAt P x.1).1 = a) = 1 ∧
        (RDecode_ins P r φ h).countP (fun x => (arcAt P x.1).2 = a) = 1 ∧
        (∀ x ∈ RDecode_outs P r φ h, ∀ y ∈ RDecode_ins P r φ h,
          (arcAt P x.1).1 = a → (arcAt P y.1).2 = a → x.2 = y.2) ∧
        (a = 0 → ∀ x ∈ RDecode_outs P r φ h, (arcAt P x.1).1 = a → x.2 = false) := by
  unfold rCval at hs
  simp only at hs
  split_ifs at hs with hc
  · exact hc
  · simp at hs

private theorem RDecode_mem_L (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ) (x : ℕ × Bool)
    (hx : x ∈ RDecode_L P r φ b) : x ∈ rDom P b.1 b.2 := by
  unfold RDecode_L at hx
  cases hb : rBSet P r φ b with
  | none => simp [hb] at hx
  | some L => rw [hb] at hx; exact (rBSet_some P r φ b L hb).2.2 x hx

/-- **M04.** -/
theorem colCover_of_sat (P : Digraph) (hwf : P.WellFormed) (hn : 1 ≤ P.n) (r : List ℕ)
    (φ : ℕ → ℕ) (j : ℕ) (h : rSat P r φ j) :
    ∃ s κ, ColCover P s κ ∧ RMatch P r φ s κ := by
  classical
  set z := tZ P.n with hz
  have hz0 : 0 < z := RDecode_tZ_pos _ hn
  have hC : ∀ a : Fin P.n, _ := fun a =>
    RDecode_cond P r φ ((a : ℕ) % z) (h.1 _ (Nat.mod_lt _ hz0))
  have hA : ∀ a : Fin P.n, _ := fun a =>
    (hC a).2 a (List.mem_range.2 a.2) rfl
  have hex : ∀ a : Fin P.n, ∃ x ∈ RDecode_outs P r φ ((a : ℕ) % z),
      (arcAt P x.1).1 = (a : ℕ) := fun a => by
    have := (hA a).1
    have hp : 0 < (RDecode_outs P r φ ((a : ℕ) % z)).countP
        (fun x => (arcAt P x.1).1 = (a : ℕ)) := by omega
    obtain ⟨x, hx, hpx⟩ := List.countP_pos_iff.1 hp
    exact ⟨x, hx, by simpa using hpx⟩
  choose X hXo hXt using hex
  -- facts about `X a`
  have hXL : ∀ a : Fin P.n, X a ∈ RDecode_L P r φ ((a : ℕ) % z, (arcAt P (X a).1).2 % z) ∧
      X a ∈ rDom P ((a : ℕ) % z) ((arcAt P (X a).1).2 % z) := fun a => by
    have := hXo a
    unfold RDecode_outs at this
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.1 this
    have hd := RDecode_mem_L P r φ _ _ hq
    have hd' := RDecode_mem_rDom P _ _ _ hd
    simp only at hd'
    rw [hd'.2.2]
    exact ⟨hq, hd⟩
  have hXi : ∀ a : Fin P.n, (X a).1 < P.arcs.length := fun a =>
    (RDecode_mem_rDom P _ _ _ (hXL a).2).1
  have hXn : ∀ a : Fin P.n, (arcAt P (X a).1).2 < P.n := fun a =>
    (RDecode_arc P hwf _ (hXi a)).2.1
  let s : Fin P.n → Fin P.n := fun a => ⟨(arcAt P (X a).1).2, hXn a⟩
  let κ : Fin P.n → Bool := fun a => (X a).2
  -- `X a` lies in the ins of the group of `s a`
  have hXin : ∀ a : Fin P.n, X a ∈ RDecode_ins P r φ ((s a : ℕ) % z) := fun a => by
    unfold RDecode_ins
    exact List.mem_flatMap.2 ⟨(a : ℕ) % z, List.mem_range.2 (Nat.mod_lt _ hz0), (hXL a).1⟩
  -- uniqueness in outs
  have hXuniq : ∀ (a : Fin P.n) (y : ℕ × Bool), y ∈ RDecode_outs P r φ ((a : ℕ) % z) →
      (arcAt P y.1).1 = (a : ℕ) → y = X a := fun a y hy hyt =>
    RDecode_countP_unique (hA a).1 hy (hXo a) (by simpa using hyt) (by simpa using hXt a)
  have hsinj : Function.Injective s := by
    intro a a' hss
    have hss' : (arcAt P (X a).1).2 = (arcAt P (X a').1).2 := congrArg Fin.val hss
    have h1 := hXin a
    have h2 := hXin a'
    rw [show s a = s a' from hss] at h1
    have hcnt := (hA (s a')).2.1
    have := RDecode_countP_unique hcnt h1 h2 (by simpa [s] using hss') (by simp [s])
    apply Fin.ext
    rw [← hXt a, ← hXt a', this]
  refine ⟨s, κ, ⟨fun v => ?_, Finite.injective_iff_bijective.1 hsinj, ?_, ?_⟩, ?_⟩
  · have := (RDecode_arc P hwf _ (hXi v)).2.2
    rw [hXt v] at this
    exact ⟨_, this⟩
  · intro v
    have hc := (hA (s v)).2.2.1 (X (s v)) (hXo (s v)) (X v) (hXin v) (hXt (s v)) rfl
    exact hc
  · intro v hv
    exact (hA v).2.2.2 hv (X v) (hXo v) (hXt v)
  · intro b hb
    have hb' := (rBList_mem z b).1 hb
    have hsome : (rBSet P r φ b).isSome := by
      have hall := (RDecode_cond P r φ b.1 (h.1 _ hb'.1)).1
      rw [List.all_eq_true] at hall
      refine hall b ?_
      unfold rScBlocks
      exact List.mem_filter.2 ⟨hb, by simp⟩
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 hsome
    have hLb : RDecode_L P r φ b = L := by simp [RDecode_L, hL]
    refine ⟨L, hL, ?_⟩
    ext y
    simp only [List.mem_toFinset, coverBlock, Finset.mem_filter]
    constructor
    · intro hy
      have hyd := (rBSet_some P r φ b L hL).2.2 y hy
      have hyr := RDecode_mem_rDom P _ _ _ hyd
      have hya := RDecode_arc P hwf _ hyr.1
      set a : Fin P.n := ⟨(arcAt P y.1).1, hya.1⟩ with ha
      have hyo : y ∈ RDecode_outs P r φ ((a : ℕ) % z) := by
        unfold RDecode_outs
        refine List.mem_flatMap.2 ⟨b.2, List.mem_range.2 hb'.2, ?_⟩
        have : ((a : ℕ) % z, b.2) = b := by
          rw [ha]; simp only; rw [hyr.2.1]
        rw [this, hLb]; exact hy
      have hyX := hXuniq a y hyo rfl
      refine ⟨hyd, a, ?_, ?_⟩
      · rw [hyX]; exact Prod.ext (hXt a) rfl
      · rw [hyX]
    · rintro ⟨hyd, v, hv, hyc⟩
      have hyr := RDecode_mem_rDom P _ _ _ hyd
      have hXv : arcAt P (X v).1 = ((v : ℕ), (s v : ℕ)) := Prod.ext (hXt v) rfl
      have hi := RDecode_arc_inj P hwf _ _ hyr.1 (hXi v) (hv.trans hXv.symm)
      have hyX : y = X v := Prod.ext hi hyc
      have hbX : b = ((v : ℕ) % z, (arcAt P (X v).1).2 % z) := by
        refine Prod.ext ?_ ?_
        · rw [← hyr.2.1, hyX, hXt v]
        · rw [← hyr.2.2, hyX]
      have := (hXL v).1
      rw [← hbX, hLb] at this
      rw [hyX]; exact this

end RingCSP.TspRand
