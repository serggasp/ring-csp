module

public import RingCSP.Cont.YMDefs
public import RingCSP.Cont.YSparse
public import RingCSP.Cont.TMCountRuns
public import RingCSP.Cont.TMMemRuns
public import RingCSP.Cont.TMLink
public import RingCSP.Cont.TCount
public import RingCSP.Cont.KMFoldRuns
public import RingCSP.Cont.KMConts
public import RingCSP.Cont.HDown
public import RingCSP.Cont.IODecode
public import RingCSP.Unif.UNodeMean

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif Groundwork

/-! ## Helpers -/

private theorem Y_size_replicate (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  rw [size_list]
  simp [List.map_replicate, List.sum_replicate]
  ring

private theorem Y_unary_fold (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit) = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih]; rfl

private theorem Y_pad_runs (t : ℕ × VDigT) :
    yPadLoop.Runs t (2 * yPadLen t) (2 * size t + 4 * yPadLen t + 6)
      (List.replicate (yPadLen t) ()) := by
  have h := Stepped.foldRange_runs (N := yPadLen) (M := Stepped.ofFun fun _ : (ℕ × VDigT) × ℕ => ())
    (g := fun acc _ _ => () :: acc) (c₀ := fun _ => ([] : List Unit)) (a := t)
    (fun _ => 1) (fun _ => ()) (2 * yPadLen t + 1) (size t + size (yPadLen t) + 2)
    (fun y hy => (Stepped.ofFun_runs _ (t, y)).mono le_rfl (by
      have := Nat.size_le_size hy.le
      simp only [size_prod, size_nat, size_unit]; omega))
    (fun k hk => by rw [Y_unary_fold, Y_size_replicate]; omega)
  rw [Y_unary_fold] at h
  refine h.mono ?_ ?_
  · simp; omega
  · have := size_nat_le' (yPadLen t); omega

/-- An option value bounded by `N` (or none). -/
private def OptBound (N : ℕ) (o : Option ℕ) : Prop := o = none ∨ ∃ v, v ≤ N ∧ o = some v

private theorem optBound_min {N : ℕ} {a b : Option ℕ} (ha : OptBound N a) (hb : OptBound N b) :
    OptBound N (optMin a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨min v w, le_trans (min_le_left _ _) hv, rfl⟩

private theorem optBound_max {N : ℕ} {a b : Option ℕ} (ha : OptBound N a) (hb : OptBound N b) :
    OptBound N (optMax a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨max v w, max_le hv hw, rfl⟩

private theorem optBound_yOp (mode : YMode) {N : ℕ} {a b : Option ℕ} (ha : OptBound N a)
    (hb : OptBound N b) : OptBound N (yOp mode a b) := by
  unfold yOp
  split
  · exact optBound_min ha hb
  · exact optBound_max ha hb

private theorem optBound_foldl {α : Type} {N : ℕ} (op : Option ℕ → Option ℕ → Option ℕ)
    (hop : ∀ a b, OptBound N a → OptBound N b → OptBound N (op a b)) (f : α → Option ℕ) :
    ∀ (l : List α) (acc : Option ℕ), OptBound N acc → (∀ x ∈ l, OptBound N (f x)) →
      OptBound N (l.foldl (fun a x => op a (f x)) acc)
  | [], _, hacc, _ => hacc
  | x :: l, acc, hacc, hf => by
    rw [List.foldl_cons]
    exact optBound_foldl op hop f l _ (hop _ _ hacc (hf x List.mem_cons_self))
      (fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem optBound_size {N : ℕ} {o : Option ℕ} (h : OptBound N o) : size o ≤ N + 2 := by
  rcases h with rfl | ⟨v, hv, rfl⟩
  · simp
  · simp only [size_some]
    have := size_nat_le' v
    omega

private theorem optBound_mono {N N' : ℕ} {o : Option ℕ} (h : OptBound N o) (hN : N ≤ N') :
    OptBound N' o := by
  rcases h with h | ⟨v, hv, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨v, hv.trans hN, h⟩

private theorem yComb_bound (I : VDigraph) (mode : YMode) (b : ℕ) (cs : List ℕ) :
    OptBound (cs.length + I.G.n + vwSum I) (yComb I mode b cs) := by
  cases mode with
  | pc =>
    unfold yComb
    cases h : (List.range cs.length).find? (fun e => cs.getD e 0 ≠ 0) with
    | none => exact Or.inl rfl
    | some e =>
      right
      have := List.mem_range.1 (List.mem_of_find?_eq_some h)
      exact ⟨e, by omega, rfl⟩
  | long =>
    unfold yComb
    cases h : (List.range cs.length).find? (fun e => cs.getD e 0 ≠ 0) with
    | none => exact Or.inl rfl
    | some e => exact Or.inr ⟨I.G.n - e, by omega, rfl⟩
  | orient =>
    unfold yComb
    exact optBound_foldl optMax (fun a b ha hb => optBound_max ha hb)
      (fun e => some (vwSum I - e % (vwSum I + 1))) _ none (Or.inl rfl)
      (fun e _ => Or.inr ⟨_, by omega, rfl⟩)

private theorem Y_hamCount_le (G : Digraph) (a : ℕ) : G.hamCount a ≤ G.n ^ G.n := by
  classical
  unfold Digraph.hamCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp

private theorem Y_size_hamCounts (G : Digraph) :
    size G.hamCounts ≤ (G.n * G.W + 1) * (G.n * G.n + 3) + 1 := by
  have hl : G.hamCounts.length = G.n * G.W + 1 := by simp [Digraph.hamCounts]
  refine (size_list_le' G.hamCounts (G.n * G.W + 1) (G.n * G.n + 2) hl.le ?_)
  intro x hx
  simp only [Digraph.hamCounts, List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  have h1 := Y_hamCount_le G a
  have h2 : G.n ^ G.n < 2 ^ (G.n * G.n + 1) := by
    calc G.n ^ G.n ≤ (2 ^ G.n) ^ G.n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (G.n * G.n) := by rw [← pow_mul]
      _ < 2 ^ (G.n * G.n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have := Nat.size_le.2 (lt_of_le_of_lt h1 h2)
  simp only [size_nat]
  omega

private theorem Y_size_ofDig (D : Digraph) (hwf : D.WellFormed) :
    size (ofDig D) ≤ (D.n + 1) + (D.W + 1) + (D.arcs.length * (2 * D.n + D.W + 2) + 1) := by
  have h1 := size_nat_le' D.n
  have h2 := size_nat_le' D.W
  have h3 : size D.arcs ≤ D.arcs.length * (2 * D.n + D.W + 1 + 1) + 1 := by
    refine size_list_le' D.arcs D.arcs.length (2 * D.n + D.W + 1) le_rfl ?_
    intro a ha
    obtain ⟨hx, hy, -, hw⟩ := hwf.1 a ha
    have e : size a = size a.1 + (size a.2.1 + size a.2.2) := rfl
    have := size_nat_le hx
    have := size_nat_le hy
    have := size_nat_le' a.2.2
    omega
  rw [show 2 * D.n + D.W + 1 + 1 = 2 * D.n + D.W + 2 by ring] at h3
  have e : size (ofDig D) = size D.n + (size D.W + size D.arcs) := rfl
  omega

private theorem yRoots_lt (I : VDigraph) (hwf : I.WellFormed) :
    ∀ r ∈ (yRoots I).1, r < I.G.n := by
  intro r hr
  unfold yRoots at hr
  split at hr
  · exact List.mem_range.1 hr
  · simp only [List.mem_singleton] at hr
    have := hwf.2.2.2
    omega

private theorem yRoots_length (I : VDigraph) (hwf : I.WellFormed) :
    (yRoots I).1.length ≤ I.G.n := by
  unfold yRoots
  split
  · simp
  · have := hwf.2.2.2
    simp only [List.length_singleton]
    omega

private theorem Y_foldl_range_getD {β : Type} (f : β → List ℕ → β) (L : List (List ℕ)) (c : β) :
    (List.range L.length).foldl (fun a y => f a (L.getD y [])) c = L.foldl f c := by
  have key : ∀ k, k ≤ L.length →
      (List.range k).foldl (fun a y => f a (L.getD y [])) c = (L.take k).foldl f c := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega), List.take_add_one, List.foldl_append]
      have hk' : k < L.length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  have := key L.length le_rfl
  rwa [List.take_length] at this

/-! ## The context -/

/-- The context of a run. -/
private abbrev xC (bb : ℕ) (vt : VDigT) : YC := ((bb, vt), List.replicate (yPadLen (bb, vt)) ())

private theorem n_le_pad (bb : ℕ) (vt : VDigT) : vt.1.1 ≤ yPadLen (bb, vt) := by
  unfold yPadLen
  simp only
  nlinarith

private theorem yOK_xC (bb : ℕ) (vt : VDigT) : yOK (xC bb vt) = true := by
  unfold yOK
  simp only [List.length_replicate, decide_eq_true_eq]
  exact n_le_pad bb vt

private theorem yRootsG_xC (bb : ℕ) (vt : VDigT) : yRootsG (xC bb vt) = yRoots (toVDig vt) := by
  unfold yRootsG
  rw [yOK_xC]
  rfl

private theorem tPadLen_yD (bb : ℕ) (vt : VDigT) (mode : YMode) (r : ℕ) (ab : Bool)
    (A : Finset ℕ) : tPadLen (ofDig (yD (toVDig vt) mode r ab A)) = yPadLen (bb, vt) := by
  show (2 * (3 * vt.1.1) + 2) * (yW (toVDig vt) + 1) = (6 * vt.1.1 + 2) * (yWT (bb, vt) + 1)
  have : yW (toVDig vt) = yWT (bb, vt) := rfl
  rw [this]
  ring

private theorem yCtxAt_xC (bb : ℕ) (vt : VDigT) (mode : YMode) (K : List ℕ) (y : ℕ)
    (hm : 0 < vt.1.2.2.length) :
    yCtxAt mode ((xC bb vt, K), y) = (ofDig (yDAt (toVDig vt) mode K.toFinset y),
      List.replicate (tPadLen (ofDig (yDAt (toVDig vt) mode K.toFinset y))) ()) := by
  unfold yDAt
  rw [tPadLen_yD bb]
  unfold yCtxAt
  simp only
  rw [if_pos ⟨yOK_xC bb vt, hm⟩, yRootsG_xC]
  rfl

/-! ## The body -/

private theorem yDAt_wf (vt : VDigT) (hwf : (toVDig vt).WellFormed) (mode : YMode) (K : Finset ℕ)
    (y : ℕ) (hy : y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length) :
    (yDAt (toVDig vt) mode K y).WellFormed ∧ 2 ≤ (yDAt (toVDig vt) mode K y).n ∧
      (yDAt (toVDig vt) mode K y).n = 3 * vt.1.1 := by
  have hm : 0 < vt.1.2.2.length := by
    rcases Nat.eq_zero_or_pos vt.1.2.2.length with h | h
    · rw [h] at hy; omega
    · exact h
  have hq : y / vt.1.2.2.length < (yRoots (toVDig vt)).1.length := by
    rw [Nat.div_lt_iff_lt_mul hm]; exact hy
  have hr : ((yRoots (toVDig vt)).1.getD (y / vt.1.2.2.length) 0) < (toVDig vt).G.n := by
    rw [List.getD_eq_getElem _ _ hq]
    exact yRoots_lt _ hwf _ (List.getElem_mem _)
  obtain ⟨h1, h2, -⟩ := yD_wf (toVDig vt) hwf mode _ hr (yRoots (toVDig vt)).2
    (insert (y % (toVDig vt).G.arcs.length) K)
  refine ⟨h1, ?_, h2⟩
  have : 0 < (toVDig vt).G.n := by omega
  show 2 ≤ 3 * (toVDig vt).G.n
  omega

private theorem step_runs (mode : YMode) (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (countM c1 cp x0).Runs (t, List.replicate (tPadLen t) ()) T S (tspCountL (toDig t)) ∧
        T ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ ε ∧
        S ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ ε)
    (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) (K : List ℕ) (M Q SH Nb : ℕ) (y : ℕ)
    (hy : y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length)
    (hM : tCountLam c' (padG (yDAt (toVDig vt) mode K.toFinset y)) ≤ M)
    (hQ : size (ofDig (yDAt (toVDig vt) mode K.toFinset y)) + yPadLen (bb, vt) + 2 ≤ Q)
    (hSH : size (yDAt (toVDig vt) mode K.toFinset y).hamCounts ≤ SH)
    (hNb : OptBound Nb (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts)) :
    (Stepped.bind (Stepped.mapIn (yCtxAt mode) (countM c1 cp x0))
      (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
        yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2)).Runs ((xC bb vt, K), y)
      (κ * (M * Q) ^ ε + 2)
      (size (xC bb vt) + size K + (y + 1) + κ * (M * Q) ^ ε + SH + Nb + 4)
      (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts) := by
  set D := yDAt (toVDig vt) mode K.toFinset y with hD
  obtain ⟨hDwf, hD2, -⟩ := yDAt_wf vt hwf mode K.toFinset y hy
  have hm : 0 < vt.1.2.2.length := by
    rcases Nat.eq_zero_or_pos vt.1.2.2.length with h | h
    · rw [h] at hy; omega
    · exact h
  obtain ⟨T, S, hr, hT, hS⟩ := hcnt (ofDig D) hDwf hD2
  have htc : tspCountL (toDig (ofDig D)) = D.hamCounts := tspCountL_eq D hDwf hD2
  rw [htc] at hr
  have hpl : tPadLen (ofDig D) = yPadLen (bb, vt) := tPadLen_yD bb vt mode _ _ _
  have hB : κ * (tCountLam c' (padG (toDig (ofDig D))) *
      (size (ofDig D) + tPadLen (ofDig D) + 2)) ^ ε ≤ κ * (M * Q) ^ ε := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [hpl]
    exact Nat.mul_le_mul hM hQ
  have h1 : (Stepped.mapIn (yCtxAt mode) (countM c1 cp x0)).Runs ((xC bb vt, K), y)
      (κ * (M * Q) ^ ε) (κ * (M * Q) ^ ε) D.hamCounts := by
    apply Stepped.mapIn_runs
    rw [yCtxAt_xC bb vt mode K y hm]
    exact hr.mono (hT.trans hB) (hS.trans hB)
  have h2 := Stepped.ofFun_runs (fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
        yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2) (((xC bb vt, K), y), D.hamCounts)
  have h3 := Stepped.bind_runs h1 h2
  refine h3.mono (by omega) ?_
  have e1 : size (((xC bb vt, K), y) : (YC × List ℕ) × ℕ) = size (xC bb vt) + size K + size y := rfl
  have e2 : size ((((xC bb vt, K), y), D.hamCounts) : ((YC × List ℕ) × ℕ) × List ℕ) =
      size (xC bb vt) + size K + size y + size D.hamCounts := rfl
  have e3 := optBound_size hNb
  have e4 := size_nat_le' y
  change max (size (((xC bb vt, K), y) : (YC × List ℕ) × ℕ) + κ * (M * Q) ^ ε)
    (max (size ((((xC bb vt, K), y), D.hamCounts) : ((YC × List ℕ) × ℕ) × List ℕ))
      (size (yComb (toVDig vt) mode bb D.hamCounts)) + 1) + 1 ≤ _
  omega

private theorem body_runs (mode : YMode) (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (countM c1 cp x0).Runs (t, List.replicate (tPadLen t) ()) T S (tspCountL (toDig t)) ∧
        T ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ ε ∧
        S ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ ε)
    (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) (K : List ℕ) (M Q SH Nb : ℕ)
    (hM : ∀ y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length,
      tCountLam c' (padG (yDAt (toVDig vt) mode K.toFinset y)) ≤ M)
    (hQ : ∀ y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length,
      size (ofDig (yDAt (toVDig vt) mode K.toFinset y)) + yPadLen (bb, vt) + 2 ≤ Q)
    (hSH : ∀ y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length,
      size (yDAt (toVDig vt) mode K.toFinset y).hamCounts ≤ SH)
    (hNb : ∀ y, OptBound Nb
      (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts)) :
    (yBodyM mode c1 cp x0).Runs (xC bb vt, K)
      ((yRoots (toVDig vt)).1.length * vt.1.2.2.length * (κ * (M * Q) ^ ε + 3))
      (size (xC bb vt) + size K + ((yRoots (toVDig vt)).1.length * vt.1.2.2.length + 1) +
        ((Nb + 2) + (size (xC bb vt) + size K + ((yRoots (toVDig vt)).1.length * vt.1.2.2.length + 1) +
          κ * (M * Q) ^ ε + SH + Nb + 4)) + 1)
      ((List.range ((yRoots (toVDig vt)).1.length * vt.1.2.2.length)).foldl (fun acc idx =>
        yOp mode acc (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset idx).hamCounts))
        none) := by
  set NR := (yRoots (toVDig vt)).1.length * vt.1.2.2.length with hNR
  set Sm := size (xC bb vt) + size K + (NR + 1) + κ * (M * Q) ^ ε + SH + Nb + 4 with hSm
  have hNa : (yRootsG (xC bb vt, K).1).1.length * (xC bb vt, K).1.1.2.1.2.2.length = NR := by
    rw [hNR]
    show (yRootsG (xC bb vt)).1.length * vt.1.2.2.length = _
    rw [yRootsG_xC]
  have hstep : ∀ y < (yRootsG (xC bb vt, K).1).1.length * (xC bb vt, K).1.1.2.1.2.2.length,
      (Stepped.bind (Stepped.mapIn (yCtxAt mode) (countM c1 cp x0))
        (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
          yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2)).Runs ((xC bb vt, K), y)
        (κ * (M * Q) ^ ε + 2) Sm
        (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts) := by
    intro y hy
    rw [hNa] at hy
    exact (step_runs mode c1 cp x0 c' κ ε hcnt bb vt hwf K M Q SH Nb y hy (hM y hy) (hQ y hy)
      (hSH y hy) (hNb y)).mono le_rfl (by omega)
  have hc : ∀ k ≤ (yRootsG (xC bb vt, K).1).1.length * (xC bb vt, K).1.1.2.1.2.2.length,
      size ((List.range k).foldl (fun acc idx => yOp mode acc
        (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset idx).hamCounts)) none) ≤
        Nb + 2 :=
    fun k _ => optBound_size (optBound_foldl (yOp mode) (fun a b ha hb => optBound_yOp mode ha hb)
      _ (List.range k) none (Or.inl rfl) (fun y _ => hNb y))
  have hrun := Stepped.foldRange_runs
    (N := fun q : YC × List ℕ => (yRootsG q.1).1.length * q.1.1.2.1.2.2.length)
    (M := Stepped.bind (Stepped.mapIn (yCtxAt mode) (countM c1 cp x0))
      (Stepped.ofFun fun p : ((YC × List ℕ) × ℕ) × List ℕ =>
        yComb (toVDig p.1.1.1.1.2) mode p.1.1.1.1.1 p.2))
    (g := fun acc _ v => yOp mode acc v) (c₀ := fun _ => none) (a := (xC bb vt, K))
    (fun _ => κ * (M * Q) ^ ε + 2)
    (fun y => yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts)
    (Nb + 2) Sm hstep hc
  rw [hNa] at hrun
  unfold yBodyM
  refine hrun.mono ?_ ?_
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · have e1 : size ((xC bb vt, K) : YC × List ℕ) = size (xC bb vt) + size K := rfl
    have e2 := size_nat_le' NR
    omega

/-! ## The measure and the sizes -/

private theorem Y_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem le_yLam (c : ℝ) (I : VDigraph) (mode : YMode) (K : Finset ℕ)
    (hK : K ∈ contsSpec I.G.arcs.length (hEll I.G.n) (hD I.G.n) (memH I.G)) (idx : ℕ)
    (hi : idx < (yRoots I).1.length * I.G.arcs.length) :
    tCountLam c (padG (yDAt I mode K idx)) ≤ yLam c I mode := by
  unfold yLam
  have h1 : tCountLam c (padG (yDAt I mode K idx)) ≤
      ((List.range ((yRoots I).1.length * I.G.arcs.length)).map fun idx =>
        tCountLam c (padG (yDAt I mode K idx))).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨idx, List.mem_range.2 hi, rfl⟩)
  have h2 : ((List.range ((yRoots I).1.length * I.G.arcs.length)).map fun idx =>
        tCountLam c (padG (yDAt I mode K idx))).sum ≤
      ((contsSpec I.G.arcs.length (hEll I.G.n) (hD I.G.n) (memH I.G)).map fun K =>
        ((List.range ((yRoots I).1.length * I.G.arcs.length)).map fun idx =>
          tCountLam c (padG (yDAt I mode K idx))).sum).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨K, hK, rfl⟩)
  omega

private theorem yLam_facts (c : ℝ) (I : VDigraph) (mode : YMode) :
    1 ≤ yLam c I mode ∧
    (dfsList I.G.arcs.length (hEll I.G.n) (memH I.G)).length + 1 ≤ yLam c I mode ∧
    I.G.arcs.length + hEll I.G.n + hD I.G.n + 2 ≤ yLam c I mode ∧
    (I.G.arcs.length + 2) ^ (2 * hEll I.G.n + 2) ≤ yLam c I mode := by
  set a := (dfsList I.G.arcs.length (hEll I.G.n) (memH I.G)).length + 1
  set b := I.G.arcs.length + hEll I.G.n + hD I.G.n + 2
  set p := (I.G.arcs.length + 2) ^ (2 * hEll I.G.n + 2)
  have hP : a * b * p ≤ yLam c I mode := by
    unfold yLam
    exact Nat.le_add_right _ _
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hp : 1 ≤ p := Nat.one_le_pow _ _ (by omega)
  have hA : b ≤ a * b * p := by
    calc b = 1 * b * 1 := by ring
      _ ≤ a * b * p := by gcongr
  have hB : a ≤ a * b * p := by
    calc a = a * 1 * 1 := by ring
      _ ≤ a * b * p := by gcongr
  have hC : p ≤ a * b * p := by
    calc p = 1 * 1 * p := by ring
      _ ≤ a * b * p := by gcongr
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem card_insert_le (m i : ℕ) (K : List ℕ) (hi : i < m) (hK : ∀ x ∈ K, x < m) :
    (insert i K.toFinset).card ≤ m := by
  have : insert i K.toFinset ⊆ Finset.range m := by
    intro x hx
    rw [Finset.mem_insert, List.mem_toFinset] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | hx
    · exact hi
    · exact hK x hx
  simpa using Finset.card_le_card this

private theorem yDAt_sizes (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) (mode : YMode)
    (K : List ℕ) (hK : ∀ x ∈ K, x < vt.1.2.2.length) (y : ℕ)
    (hy : y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length) :
    size (ofDig (yDAt (toVDig vt) mode K.toFinset y)) + yPadLen (bb, vt) + 2 ≤
      (3 * vt.1.1 + 1) + (yWT (bb, vt) + 1) +
        ((4 * vt.1.1 + vt.1.2.2.length) * (6 * vt.1.1 + yWT (bb, vt) + 2) + 1) +
        yPadLen (bb, vt) + 2 ∧
    size (yDAt (toVDig vt) mode K.toFinset y).hamCounts ≤
      (3 * vt.1.1 * yWT (bb, vt) + 1) * (3 * vt.1.1 * (3 * vt.1.1) + 3) + 1 ∧
    (yDAt (toVDig vt) mode K.toFinset y).hamCounts.length = 3 * vt.1.1 * yWT (bb, vt) + 1 := by
  have hm : 0 < vt.1.2.2.length := by
    rcases Nat.eq_zero_or_pos vt.1.2.2.length with h | h
    · rw [h] at hy; omega
    · exact h
  obtain ⟨hDwf, -, hDn⟩ := yDAt_wf vt hwf mode K.toFinset y hy
  have hq : y / vt.1.2.2.length < (yRoots (toVDig vt)).1.length := by
    rw [Nat.div_lt_iff_lt_mul hm]; exact hy
  have hr : ((yRoots (toVDig vt)).1.getD (y / vt.1.2.2.length) 0) < (toVDig vt).G.n := by
    rw [List.getD_eq_getElem _ _ hq]
    exact yRoots_lt _ hwf _ (List.getElem_mem _)
  obtain ⟨-, -, hlen, -⟩ := yD_wf (toVDig vt) hwf mode _ hr (yRoots (toVDig vt)).2
    (insert (y % (toVDig vt).G.arcs.length) K.toFinset)
  have hcard := card_insert_le vt.1.2.2.length (y % vt.1.2.2.length) K (Nat.mod_lt _ hm) hK
  have hlen' : (yDAt (toVDig vt) mode K.toFinset y).arcs.length ≤ 4 * vt.1.1 + vt.1.2.2.length := by
    have : (yDAt (toVDig vt) mode K.toFinset y).arcs.length ≤
        4 * (toVDig vt).G.n + (insert (y % (toVDig vt).G.arcs.length) K.toFinset).card := hlen
    exact this.trans (by
      show 4 * vt.1.1 + (insert (y % vt.1.2.2.length) K.toFinset).card ≤ _
      omega)
  have hW : (yDAt (toVDig vt) mode K.toFinset y).W = yWT (bb, vt) := rfl
  have h1 := Y_size_ofDig _ hDwf
  rw [hDn, hW] at h1
  have h1' : (yDAt (toVDig vt) mode K.toFinset y).arcs.length * (2 * (3 * vt.1.1) + yWT (bb, vt) + 2)
      ≤ (4 * vt.1.1 + vt.1.2.2.length) * (6 * vt.1.1 + yWT (bb, vt) + 2) := by
    rw [show 2 * (3 * vt.1.1) = 6 * vt.1.1 by ring]
    exact Nat.mul_le_mul_right _ hlen'
  have h2 := Y_size_hamCounts (yDAt (toVDig vt) mode K.toFinset y)
  rw [hDn, hW] at h2
  refine ⟨by omega, h2, ?_⟩
  simp only [Digraph.hamCounts, List.length_map, List.length_range]
  rw [hDn, hW]

/-! ## Arithmetic of the core -/

private theorem pow_le_E {Y : ℕ} (hY : 1 ≤ Y) {a E : ℕ} (h : a ≤ E) : Y ^ a ≤ Y ^ E :=
  Nat.pow_le_pow_right hY h

private theorem sq_arith (w : ℕ) (h : 2 * 2 ≤ w) :
    (3 * w + 1) * (9 * w + 3) + 1 ≤ 50 * (w * w) := by nlinarith

set_option maxHeartbeats 800000 in
private theorem core_arith (αk βm κ ε Lm Z n m ℓ d D Lc NR yw Pd vs sx T S : ℕ)
    (hL1 : 1 ≤ Lm) (hZ2 : 2 ≤ Z) (hD : D + 1 ≤ Lm) (hmd : m + ℓ + d + 2 ≤ Lm)
    (hpow : (m + 2) ^ (2 * ℓ + 2) ≤ Lm) (hLc : Lc ≤ D) (hn : n ≤ Z) (hyw : yw ≤ Z) (hm : m ≤ Z)
    (hPd : Pd ≤ Z) (hvs : vs ≤ yw) (hNR : NR ≤ n * m) (hsx : sx ≤ 2 * Z)
    (hT : T ≤ αk * (D + 1) * (m + ℓ + d + 2) ^ αk * (βm * (m + 2) ^ (2 * ℓ + 2) + 1) +
      Lc * (NR * (κ * (Lm * ((3 * n + 1) + (yw + 1) + ((4 * n + m) * (6 * n + yw + 2) + 1) + Pd + 2)) ^ ε
        + 3) + 1))
    (hS : S ≤ αk * (sx + βm * (sx + (ℓ * (m + 1) + 1) + 2) ^ βm +
      (sx + (2 * m * (m + 1) + 1) + (NR + 1) + (((3 * n * yw + 1) + n + vs + 2) +
        (sx + (2 * m * (m + 1) + 1) + (NR + 1) +
          κ * (Lm * ((3 * n + 1) + (yw + 1) + ((4 * n + m) * (6 * n + yw + 2) + 1) + Pd + 2)) ^ ε +
          ((3 * n * yw + 1) * (3 * n * (3 * n) + 3) + 1) + ((3 * n * yw + 1) + n + vs) + 4)) + 1) +
      ((3 * n * yw + 1) + n + vs + 2) + (D + 1) * (m + ℓ + d + 2) ^ αk)) :
    T ≤ (αk * (βm + 1) + κ * 50 ^ ε + 4) * (Lm * Z) ^ (αk + βm + 2 * ε + 6) ∧
    S ≤ αk * (βm * 7 ^ βm + κ * 50 ^ ε + 200) * (Lm * Z) ^ (αk + βm + 2 * ε + 6) := by
  set E := αk + βm + 2 * ε + 6 with hE
  set Q := (3 * n + 1) + (yw + 1) + ((4 * n + m) * (6 * n + yw + 2) + 1) + Pd + 2 with hQ
  set Y := Lm * Z with hYdef
  have hZY : Z ≤ Y := Nat.le_mul_of_pos_left _ hL1
  have hLY : Lm ≤ Y := Nat.le_mul_of_pos_right _ (by omega)
  have hY1 : 1 ≤ Y := by omega
  have hZZ : Z * Z ≤ Y * Y := Nat.mul_le_mul hZY hZY
  have hY2 : Y ^ 2 = Y * Y := by ring
  -- Q and B0
  have hnm : n * m ≤ Z * Z := Nat.mul_le_mul hn hm
  have hQ1 : (4 * n + m) * (6 * n + yw + 2) ≤ (5 * Z) * (8 * Z) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hQZ : Q ≤ 50 * (Z * Z) := by
    have : 2 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ2
    nlinarith
  have hLQ : Lm * Q ≤ 50 * Y ^ 2 := by
    rw [hY2, hYdef]
    calc Lm * Q ≤ Lm * (50 * (Z * Z)) := Nat.mul_le_mul_left _ hQZ
      _ = 50 * (Lm * Z * Z) := by ring
      _ ≤ 50 * (Lm * Z * (Lm * Z)) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_left _ hZY
  set B0 := κ * (Lm * Q) ^ ε with hB0
  set K0 := κ * 50 ^ ε with hK0
  have hB0Y : B0 ≤ K0 * Y ^ (2 * ε) := by
    calc B0 ≤ κ * (50 * Y ^ 2) ^ ε := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLQ _)
      _ = K0 * Y ^ (2 * ε) := by rw [hK0, mul_pow, ← pow_mul]; ring
  -- small quantities
  have hNRY : NR ≤ Y * Y := by omega
  have hnyw : 3 * n * yw ≤ 3 * (Z * Z) := by
    have := Nat.mul_le_mul hn hyw; nlinarith
  have hNb : (3 * n * yw + 1) + n + vs ≤ 6 * (Y * Y) := by
    have : 2 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ2
    have : 1 ≤ Z * Z := by nlinarith
    omega
  have hSK : 2 * m * (m + 1) + 1 ≤ 5 * (Y * Y) := by
    have : m * (m + 1) ≤ Z * (Z + 1) := Nat.mul_le_mul hm (by omega)
    have : 2 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ2
    have e : 2 * m * (m + 1) = 2 * (m * (m + 1)) := by ring
    have e2 : Z * (Z + 1) = Z * Z + Z := by ring
    omega
  have hYYYY : Y * Y ≤ Y ^ 4 := by
    calc Y * Y = Y ^ 2 := by ring
      _ ≤ Y ^ 4 := Nat.pow_le_pow_right hY1 (by omega)
  have hYle : Y ≤ Y * Y := Nat.le_mul_of_pos_left _ hY1
  have hSH : (3 * n * yw + 1) * (3 * n * (3 * n) + 3) + 1 ≤ 50 * Y ^ 4 := by
    have h1 : 3 * n * (3 * n) ≤ 9 * (Z * Z) := by
      have := Nat.mul_le_mul hn hn; nlinarith
    have h2 : (3 * n * yw + 1) * (3 * n * (3 * n) + 3) ≤ (3 * (Z * Z) + 1) * (9 * (Z * Z) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : Z * Z ≤ Y * Y := hZZ
    have h4 : 2 * 2 ≤ Z * Z := Nat.mul_le_mul hZ2 hZ2
    have h5 : (3 * (Z * Z) + 1) * (9 * (Z * Z) + 3) + 1 ≤ 50 * ((Z * Z) * (Z * Z)) :=
      sq_arith (Z * Z) h4
    have h6 : (Z * Z) * (Z * Z) ≤ Y ^ 4 := by
      calc (Z * Z) * (Z * Z) ≤ (Y * Y) * (Y * Y) := Nat.mul_le_mul h3 h3
        _ = Y ^ 4 := by ring
    omega
  have hE4 : Y ^ 4 ≤ Y ^ (2 * ε + 4) := pow_le_E hY1 (by omega)
  have hE2e : Y ^ (2 * ε) ≤ Y ^ (2 * ε + 4) := pow_le_E hY1 (by omega)
  have hSB : sx + (2 * m * (m + 1) + 1) + (NR + 1) + (((3 * n * yw + 1) + n + vs + 2) +
        (sx + (2 * m * (m + 1) + 1) + (NR + 1) + B0 +
          ((3 * n * yw + 1) * (3 * n * (3 * n) + 3) + 1) + ((3 * n * yw + 1) + n + vs) + 4)) + 1 ≤
      (K0 + 100) * Y ^ (2 * ε + 4) := by
    have h1 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY1
    have h2 : K0 * Y ^ (2 * ε) ≤ K0 * Y ^ (2 * ε + 4) := Nat.mul_le_mul_left _ hE2e
    have e : (K0 + 100) * Y ^ (2 * ε + 4) = K0 * Y ^ (2 * ε + 4) + 100 * Y ^ (2 * ε + 4) := by ring
    omega
  -- the time
  have hEa : Y ^ (αk + 2) ≤ Y ^ E := pow_le_E hY1 (by omega)
  have hEb : Y ^ (2 * ε + 3) ≤ Y ^ E := pow_le_E hY1 (by omega)
  have hEc : Y ^ (2 * ε + 4) ≤ Y ^ E := pow_le_E hY1 (by omega)
  have hEd : Y ^ βm ≤ Y ^ E := pow_le_E hY1 (by omega)
  have hEe : Y ^ (αk + 1) ≤ Y ^ E := pow_le_E hY1 (by omega)
  have hE1 : Y ≤ Y ^ E := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ E := pow_le_E hY1 (by omega)
  constructor
  · have h1 : αk * (D + 1) * (m + ℓ + d + 2) ^ αk * (βm * (m + 2) ^ (2 * ℓ + 2) + 1) ≤
        αk * (βm + 1) * Y ^ (αk + 2) := by
      calc αk * (D + 1) * (m + ℓ + d + 2) ^ αk * (βm * (m + 2) ^ (2 * ℓ + 2) + 1)
          ≤ αk * Y * Y ^ αk * (βm * Y + 1) := by
            gcongr
            · omega
            · omega
            · omega
        _ ≤ αk * Y * Y ^ αk * ((βm + 1) * Y) := by
            gcongr
            rw [add_mul, one_mul]; omega
        _ = αk * (βm + 1) * Y ^ (αk + 2) := by ring
    have h2 : Lc * (NR * (B0 + 3) + 1) ≤ (K0 + 4) * Y ^ (2 * ε + 3) := by
      have hb : B0 + 3 ≤ (K0 + 3) * Y ^ (2 * ε) := by
        have : 1 ≤ Y ^ (2 * ε) := Nat.one_le_pow _ _ hY1
        rw [add_mul]
        have := Nat.mul_le_mul_left 3 this
        omega
      calc Lc * (NR * (B0 + 3) + 1) ≤ Y * (Y * Y * ((K0 + 3) * Y ^ (2 * ε)) + 1) := by
            gcongr
            omega
        _ ≤ Y * ((K0 + 4) * Y ^ (2 * ε + 2)) := by
            gcongr
            have : 1 ≤ Y ^ (2 * ε + 2) := Nat.one_le_pow _ _ hY1
            have e : Y * Y * ((K0 + 3) * Y ^ (2 * ε)) = (K0 + 3) * Y ^ (2 * ε + 2) := by ring
            rw [e]
            have e2 : (K0 + 4) * Y ^ (2 * ε + 2) = (K0 + 3) * Y ^ (2 * ε + 2) + Y ^ (2 * ε + 2) := by
              ring
            omega
        _ = (K0 + 4) * Y ^ (2 * ε + 3) := by ring
    have h3 : αk * (βm + 1) * Y ^ (αk + 2) ≤ αk * (βm + 1) * Y ^ E := Nat.mul_le_mul_left _ hEa
    have h4 : (K0 + 4) * Y ^ (2 * ε + 3) ≤ (K0 + 4) * Y ^ E := Nat.mul_le_mul_left _ hEb
    have e : (αk * (βm + 1) + K0 + 4) * Y ^ E = αk * (βm + 1) * Y ^ E + (K0 + 4) * Y ^ E := by ring
    rw [e]
    omega
  · have hSO : βm * (sx + (ℓ * (m + 1) + 1) + 2) ^ βm ≤ βm * 7 ^ βm * Y ^ βm := by
      have hlm : ℓ * (m + 1) ≤ 2 * Y := by
        calc ℓ * (m + 1) ≤ Lm * (2 * Z) := Nat.mul_le_mul (by omega) (by omega)
          _ = 2 * Y := by rw [hYdef]; ring
      calc βm * (sx + (ℓ * (m + 1) + 1) + 2) ^ βm ≤ βm * (7 * Y) ^ βm := by
            gcongr; omega
        _ = βm * 7 ^ βm * Y ^ βm := by rw [mul_pow]; ring
    have hDA : (D + 1) * (m + ℓ + d + 2) ^ αk ≤ Y ^ (αk + 1) := by
      calc (D + 1) * (m + ℓ + d + 2) ^ αk ≤ Y * Y ^ αk :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
        _ = Y ^ (αk + 1) := by ring
    have hin : sx + βm * (sx + (ℓ * (m + 1) + 1) + 2) ^ βm +
      (sx + (2 * m * (m + 1) + 1) + (NR + 1) + (((3 * n * yw + 1) + n + vs + 2) +
        (sx + (2 * m * (m + 1) + 1) + (NR + 1) + B0 +
          ((3 * n * yw + 1) * (3 * n * (3 * n) + 3) + 1) + ((3 * n * yw + 1) + n + vs) + 4)) + 1) +
      ((3 * n * yw + 1) + n + vs + 2) + (D + 1) * (m + ℓ + d + 2) ^ αk ≤
        (βm * 7 ^ βm + K0 + 200) * Y ^ E := by
      have g1 : βm * 7 ^ βm * Y ^ βm ≤ βm * 7 ^ βm * Y ^ E := Nat.mul_le_mul_left _ hEd
      have g2 : (K0 + 100) * Y ^ (2 * ε + 4) ≤ (K0 + 100) * Y ^ E := Nat.mul_le_mul_left _ hEc
      have g3 : Y * Y ≤ Y ^ E := hYYYY.trans (hE4.trans hEc)
      have e : (βm * 7 ^ βm + K0 + 200) * Y ^ E =
          βm * 7 ^ βm * Y ^ E + (K0 + 100) * Y ^ E + 100 * Y ^ E := by ring
      rw [e]
      omega
    calc S ≤ αk * ((βm * 7 ^ βm + K0 + 200) * Y ^ E) := hS.trans (Nat.mul_le_mul_left _ hin)
      _ = αk * (βm * 7 ^ βm + K0 + 200) * Y ^ E := by ring

/-! ## The core -/

set_option maxHeartbeats 800000 in
private theorem core_runs (mode : YMode) (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (countM c1 cp x0).Runs (t, List.replicate (tPadLen t) ()) T S (tspCountL (toDig t)) ∧
        T ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ ε ∧
        S ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ ε)
    (βm : ℕ) (hmM : ∀ (x : TC) (q : List ℕ), (toDig x.1).WellFormed →
      (∀ i ∈ q, i < x.1.2.2.length) →
      ∃ T S : ℕ, memHM.Runs (x, q) T S (memHB (toDig x.1) q.toFinset) ∧
        T ≤ βm * (x.1.2.2.length + 2) ^ (2 * q.length + 2) ∧
        S ≤ βm * (size x + size q + 2) ^ βm)
    (αk : ℕ) (hK : ∀ {C β γ : Type} [HasSize C] [HasSize γ]
      (O : Stepped (C × List ℕ) Bool) (B : Stepped (C × List ℕ) β) (g : γ → ℕ → β → γ)
      (c₀ : C → γ) (x : C) (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (tO SO SB Sc : ℕ)
      (tB : List ℕ → ℕ) (vB : List ℕ → β),
      (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
      (∀ K ∈ contsL u ℓ d ((dfsList u ℓ mem).map sortL), B.Runs (x, K) (tB K) SB (vB K)) →
      (∀ k ≤ (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length,
        size ((List.range k).foldl (fun a y =>
          g a y (vB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y []))) (c₀ x)) ≤ Sc) →
      ∃ T S : ℕ, (contFoldM O B g c₀).Runs (x, (u, ℓ, d)) T S
          ((List.range (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length).foldl (fun a y =>
            g a y (vB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y []))) (c₀ x)) ∧
        T ≤ αk * ((dfsList u ℓ mem).length + 1) * (u + ℓ + d + 2) ^ αk * (tO + 1) +
          ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).map fun K => tB K + 1).sum ∧
        S ≤ αk * (size x + SO + SB + Sc + ((dfsList u ℓ mem).length + 1) * (u + ℓ + d + 2) ^ αk))
    (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) :
    ∃ T S : ℕ, (yCoreM mode c1 cp x0).Runs (xC bb vt) T S (yAnswerM (toVDig vt) mode bb) ∧
      T ≤ (αk * (βm + 1) + κ * 50 ^ ε + 4) *
        (yLam c' (toVDig vt) mode * (size (bb, vt) + yPadLen (bb, vt) + 2)) ^ (αk + βm + 2 * ε + 6) ∧
      S ≤ αk * (βm * 7 ^ βm + κ * 50 ^ ε + 200) *
        (yLam c' (toVDig vt) mode * (size (bb, vt) + yPadLen (bb, vt) + 2)) ^ (αk + βm + 2 * ε + 6) := by
  set I := toVDig vt with hIdef
  set n := vt.1.1 with hn
  set m := vt.1.2.2.length with hm
  set ℓ := hEll n with hℓdef
  set d := hD n with hd
  set yw := yWT (bb, vt) with hyw
  set Pd := yPadLen (bb, vt) with hPd
  set Lm := yLam c' I mode with hLm
  set Z := size (bb, vt) + Pd + 2 with hZ
  set Y := Lm * Z with hY
  set Q := (3 * n + 1) + (yw + 1) + ((4 * n + m) * (6 * n + yw + 2) + 1) + Pd + 2 with hQ
  set SH := (3 * n * yw + 1) * (3 * n * (3 * n) + 3) + 1 with hSH
  set Nb := (3 * n * yw + 1) + n + vwSum I with hNb
  set NR := (yRoots I).1.length * m with hNR
  set B0 := κ * (Lm * Q) ^ ε with hB0
  set SK := 2 * m * (m + 1) + 1 with hSK
  set sx := size (xC bb vt) with hsx
  set SB := sx + SK + (NR + 1) + ((Nb + 2) + (sx + SK + (NR + 1) + B0 + SH + Nb + 4)) + 1 with hSB
  set tO := βm * (m + 2) ^ (2 * ℓ + 2) with htO
  set SO := βm * (sx + (ℓ * (m + 1) + 1) + 2) ^ βm with hSO
  set Lc := contsL m ℓ d ((dfsList m ℓ (memH I.G)).map sortL) with hLc
  set vB : List ℕ → Option ℕ := fun K =>
    (List.range NR).foldl (fun acc idx =>
      yOp mode acc (yComb I mode bb (yDAt I mode K.toFinset idx).hamCounts)) none with hvB
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef]; unfold hEll; exact Nat.le_add_left 1 _
  have hdc := memH_downClosed I.G hwf.1
  have hcs := contsL_dfs m ℓ d (memH I.G) hdc hℓ1
  have hLcK : ∀ K ∈ Lc, K.length ≤ 2 * m ∧ ∀ x ∈ K, x < m := by
    intro K hKm
    refine ⟨?_, fun x hx => contsL_lt m ℓ d _ K hKm x hx⟩
    obtain ⟨X, -, rfl⟩ := List.mem_map.1 hKm
    exact contOfL_length_le m ℓ d _ X
  have hLcS : ∀ K ∈ Lc, K.toFinset ∈ contsSpec m ℓ d (memH I.G) := by
    intro K hKm
    rw [← hcs]
    exact List.mem_map_of_mem hKm
  -- the oracle
  have hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < m) →
      yMemM.Runs (xC bb vt, q) tO SO (memH I.G q.toFinset) := by
    intro q hql hqy
    obtain ⟨T', S', hr, hT', hS'⟩ := hmM ((vt.1, List.replicate Pd ()) : TC) q hwf.1 hqy
    rw [memHB_eq] at hr
    have hq := size_list_le' q ℓ m hql (fun y hy => size_nat_le (hqy y hy))
    have hsz : size ((vt.1, List.replicate Pd ()) : TC) ≤ sx := by
      have e1 : size ((vt.1, List.replicate Pd ()) : TC) = size vt.1 + size (List.replicate Pd ()) := rfl
      have e2 : sx = size bb + (size vt.1 + (size vt.2.1 + size vt.2.2)) + size (List.replicate Pd ()) := rfl
      omega
    apply Stepped.mapIn_runs
    refine hr.mono ?_ ?_
    · exact le_trans hT' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact le_trans hS' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  -- the body
  have hbody : ∀ K ∈ Lc, (yBodyM mode c1 cp x0).Runs (xC bb vt, K) (NR * (B0 + 3)) SB (vB K) := by
    intro K hKm
    obtain ⟨hKl, hKv⟩ := hLcK K hKm
    have hr := body_runs mode c1 cp x0 c' κ ε hcnt bb vt hwf K Lm Q SH Nb
      (fun y hy => le_yLam c' I mode K.toFinset (hLcS K hKm) y hy)
      (fun y hy => (yDAt_sizes bb vt hwf mode K hKv y hy).1)
      (fun y hy => (yDAt_sizes bb vt hwf mode K hKv y hy).2.1)
      (fun y => by
        have hlen : (yDAt I mode K.toFinset y).hamCounts.length = 3 * n * yw + 1 := by
          simp only [Digraph.hamCounts, List.length_map, List.length_range]; rfl
        exact optBound_mono (yComb_bound I mode bb _) (le_of_eq (by rw [hlen]; rfl)))
    have hKs : size K ≤ SK := size_list_le' K (2 * m) m hKl (fun x hx => size_nat_le (hKv x hx))
    have e1 : (yRoots (toVDig vt)).1.length * vt.1.2.2.length = NR := rfl
    have e2 : size (xC bb vt) = sx := rfl
    rw [e1, e2] at hr
    exact hr.mono le_rfl (by omega)
  have hvbound : ∀ K : List ℕ, OptBound Nb (vB K) := fun K =>
    optBound_foldl (yOp mode) (fun a b ha hb => optBound_yOp mode ha hb) _ (List.range NR) none
      (Or.inl rfl) (fun y _ => by
        have hlen : (yDAt I mode K.toFinset y).hamCounts.length = 3 * n * yw + 1 := by
          simp only [Digraph.hamCounts, List.length_map, List.length_range]; rfl
        exact optBound_mono (yComb_bound I mode bb _) (le_of_eq (by rw [hlen]; rfl)))
  have hc : ∀ k ≤ Lc.length, size ((List.range k).foldl (fun a y =>
      (fun acc (_ : ℕ) v => yOp mode acc v) a y (vB (Lc.getD y []))) ((fun _ : YC => (none : Option ℕ)) (xC bb vt)))
      ≤ Nb + 2 :=
    fun k _ => optBound_size (optBound_foldl (yOp mode) (fun a b ha hb => optBound_yOp mode ha hb)
      (fun y => vB (Lc.getD y [])) (List.range k) none (Or.inl rfl) (fun y _ => hvbound _))
  obtain ⟨T, S, hrun, hTb, hSb⟩ := hK yMemM (yBodyM mode c1 cp x0) (fun acc _ v => yOp mode acc v)
    (fun _ => none) (xC bb vt) m ℓ d (memH I.G) tO SO SB (Nb + 2) (fun _ => NR * (B0 + 3)) vB hO hbody hc
  have hout : (List.range Lc.length).foldl (fun a y =>
      (fun acc (_ : ℕ) v => yOp mode acc v) a y (vB (Lc.getD y []))) ((fun _ : YC => (none : Option ℕ)) (xC bb vt))
      = yAnswerM I mode bb := by
    rw [Y_foldl_range_getD (fun a K => yOp mode a (vB K))]
    unfold yAnswerM
    have hcs' : Lc.map List.toFinset =
        contsSpec I.G.arcs.length (hEll I.G.n) (hD I.G.n) (memH I.G) := hcs
    rw [← hcs', List.foldl_map]
    rfl
  have key : (yCoreM mode c1 cp x0).Runs (xC bb vt) T S (yAnswerM I mode bb) := by
    rw [← hout]
    exact Stepped.mapIn_runs hrun
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hTb
  obtain ⟨hL1, hDL, hmdL, hpowL⟩ := yLam_facts c' I mode
  have hLcl : Lc.length ≤ (dfsList m ℓ (memH I.G)).length := by
    have := contsL_length_le m ℓ d ((dfsList m ℓ (memH I.G)).map sortL)
    simpa using this
  have hPdv : Pd = (6 * n + 2) * (yw + 1) := rfl
  have hywv : yw = (vwSum I + 1) * (vt.1.2.1 + 1) := rfl
  have hnP : n ≤ Pd := n_le_pad bb vt
  have hywP : yw ≤ Pd := by
    rw [hPdv]; exact le_trans (Nat.le_succ yw) (Nat.le_mul_of_pos_left _ (by omega))
  have hvs : vwSum I ≤ yw := by
    rw [hywv]; exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
  have hmS : m ≤ size (bb, vt) := by
    have h1 : m ≤ size vt.1.2.2 := Y_length_le_size vt.1.2.2
    have e : size (bb, vt) = size bb + (size vt.1.1 + (size vt.1.2.1 + size vt.1.2.2) +
      (size vt.2.1 + size vt.2.2)) := rfl
    omega
  have hNRle : NR ≤ n * m := Nat.mul_le_mul_right _ (yRoots_length I hwf)
  have hsxZ : sx ≤ 2 * Z := by
    have e : sx = size (bb, vt) + size (List.replicate Pd ()) := rfl
    rw [Y_size_replicate] at e
    omega
  have hA := core_arith αk βm κ ε Lm Z n m ℓ d (dfsList m ℓ (memH I.G)).length Lc.length NR yw Pd
    (vwSum I) sx T S hL1 (by omega) hDL hmdL hpowL hLcl (by omega) (by omega) (by omega)
    (by omega) hvs hNRle hsxZ hTb hSb
  exact ⟨T, S, key, hA.1, hA.2⟩

/-! ## Decoding and input sizes -/

private theorem Y_size_nats (l : List ℕ) : size l ≤ 2 * (encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (encNat x).length = 2 * Nat.size x + 1 := by
      simp [encNat, Nat.size_eq_bits_len]; ring
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

private theorem Y_arcs_le (A : List (ℕ × ℕ × ℕ)) :
    (A.map fun a => size a + 1).sum ≤
      ((A.map fun a => [a.1, a.2.1, a.2.2]).flatten.map fun x => size x + 1).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
    have e : size a = size a.1 + (size a.2.1 + size a.2.2) := rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem Y_size_vt (vt : VDigT) : size vt ≤ size (toVDig vt).nats := by
  have h1 := Y_arcs_le vt.1.2.2
  have e : size vt = size vt.1.1 + (size vt.1.2.1 + ((vt.1.2.2.map fun a => size a + 1).sum + 1)) +
      (((vt.2.1.map fun x => size x + 1).sum + 1) + size vt.2.2) := rfl
  rw [e]
  simp only [VDigraph.nats, Digraph.nats, toVDig, toDig, size_list, List.map_append,
    List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, List.cons_append,
    List.nil_append]
  omega

private theorem yDec_input (mode : YMode) (b : ℕ) (I : VDigraph) :
    ∃ vt : VDigT, toVDig vt = I ∧ yDec mode (yInput mode b I) = (yB mode b, vt) ∧
      size (yB mode b, vt) ≤ 2 * (yInput mode b I).length + 2 := by
  by_cases h : mode = .orient
  · obtain ⟨h1, h2⟩ := decOri_enc b I
    refine ⟨(decOri (encNats (b :: I.nats))).2, h2, ?_, ?_⟩
    · have e1 : yDec mode (yInput mode b I) = decOri (encNats (b :: I.nats)) := by
        simp only [yDec, yInput, h, ite_true]
      have e2 : yB mode b = b := by simp only [yB, h, ite_true]
      rw [e1, e2]
      exact Prod.ext h1 rfl
    · simp only [yInput, yB, h, ite_true]
      have := Y_size_nats (b :: I.nats)
      have h3 := Y_size_vt (decOri (encNats (b :: I.nats))).2
      rw [h2] at h3
      have e : size (b :: I.nats) = size b + 1 + size I.nats := by
        simp only [size_list, List.map_cons, List.sum_cons]; omega
      have e2 : size ((b, (decOri (encNats (b :: I.nats))).2) : ℕ × VDigT) =
        size b + size (decOri (encNats (b :: I.nats))).2 := rfl
      omega
  · refine ⟨decVDig (encNats I.nats), decVDig_enc I, ?_, ?_⟩
    · simp only [yDec, yInput, yB, h, ite_false]
    · simp only [yInput, yB, h, ite_false]
      have := Y_size_nats I.nats
      have h3 := Y_size_vt (decVDig (encNats I.nats))
      rw [decVDig_enc] at h3
      have e2 : size ((0, decVDig (encNats I.nats)) : ℕ × VDigT) =
        size (0 : ℕ) + size (decVDig (encNats I.nats)) := rfl
      have : size (0 : ℕ) = 1 := rfl
      omega

private theorem pad_poly (n W vs P : ℕ) (hn : n + 2 ≤ P) (hW : W + 2 ≤ P) (hvs : vs ≤ n * W) :
    (6 * n + 2) * ((vs + 1) * (W + 1) + 1) ≤ 24 * P ^ 4 := by
  have h1 : 6 * n + 2 ≤ 6 * P := by omega
  have h2 : vs + 1 ≤ P * P := by
    have := Nat.mul_le_mul (show n + 1 ≤ P by omega) (show W + 1 ≤ P by omega)
    have e : (n + 1) * (W + 1) = n * W + n + W + 1 := by ring
    omega
  have h3 : (vs + 1) * (W + 1) + 1 ≤ P * P * P + 1 := by
    have := Nat.mul_le_mul h2 (show W + 1 ≤ P by omega)
    omega
  have h4 : P * P * P + 1 ≤ 4 * (P * P * P) := by
    have : 1 * 1 * 1 ≤ P * P * P :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  calc (6 * n + 2) * ((vs + 1) * (W + 1) + 1) ≤ (6 * P) * (4 * (P * P * P)) :=
        Nat.mul_le_mul h1 (h3.trans h4)
    _ = 24 * P ^ 4 := by ring

private theorem vwSum_le (I : VDigraph) (hwf : I.WellFormed) : vwSum I ≤ I.G.n * I.G.W := by
  unfold vwSum
  have := List.sum_le_length_nsmul I.vw I.G.W hwf.2.2.1
  rw [hwf.2.1, smul_eq_mul] at this
  exact this

private theorem top_arith (Lm P Pd σ Tc Sc CT CS E xl : ℕ) (hL1 : 1 ≤ Lm) (hP2 : 2 ≤ P)
    (hPd : Pd ≤ 24 * P ^ 4) (hσ : σ ≤ 2 * xl + 2) (hxl : xl + 2 ≤ P)
    (hE1 : 1 ≤ E)
    (hT : Tc ≤ CT * (Lm * (σ + Pd + 2)) ^ E) (hS : Sc ≤ CS * (Lm * (σ + Pd + 2)) ^ E) :
    2 * Pd + 1 + Tc ≤ (CT + CS + 10) * 30 ^ E * (Lm * P) ^ (4 * E) ∧
    max (σ + (2 * σ + 4 * Pd + 6)) Sc + 1 ≤ (CT + CS + 10) * 30 ^ E * (Lm * P) ^ (4 * E) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = σ + Pd + 2 := ⟨_, rfl⟩
  rw [← hZ] at hT hS
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Lm * Z := ⟨_, rfl⟩
  rw [← hY] at hT hS
  have hP4 : P ≤ P ^ 4 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hZ30 : Z ≤ 30 * P ^ 4 := by omega
  have hYb : Y ≤ 30 * (Lm * P) ^ 4 := by
    have hL4 : Lm ≤ Lm ^ 4 := by
      calc Lm = Lm ^ 1 := (pow_one Lm).symm
        _ ≤ Lm ^ 4 := Nat.pow_le_pow_right hL1 (by omega)
    rw [hY]
    calc Lm * Z ≤ Lm ^ 4 * (30 * P ^ 4) := Nat.mul_le_mul hL4 hZ30
      _ = 30 * (Lm * P) ^ 4 := by ring
  have hZY : Z ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_left _ hL1
  have hY1 : 1 ≤ Y := by omega
  have hYE : Y ≤ Y ^ E := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ E := Nat.pow_le_pow_right hY1 hE1
  have hYE1 : 1 ≤ Y ^ E := Nat.one_le_pow _ _ hY1
  have hYE' : Y ^ E ≤ 30 ^ E * (Lm * P) ^ (4 * E) := by
    calc Y ^ E ≤ (30 * (Lm * P) ^ 4) ^ E := Nat.pow_le_pow_left hYb _
      _ = 30 ^ E * (Lm * P) ^ (4 * E) := by rw [mul_pow, ← pow_mul]
  have hfin : ∀ X : ℕ, X ≤ (CT + CS + 10) * Y ^ E →
      X ≤ (CT + CS + 10) * 30 ^ E * (Lm * P) ^ (4 * E) := by
    intro X hX
    calc X ≤ (CT + CS + 10) * Y ^ E := hX
      _ ≤ (CT + CS + 10) * (30 ^ E * (Lm * P) ^ (4 * E)) := Nat.mul_le_mul_left _ hYE'
      _ = _ := by ring
  have e : (CT + CS + 10) * Y ^ E = CT * Y ^ E + CS * Y ^ E + 10 * Y ^ E := by ring
  have hZE : Z ≤ Y ^ E := hZY.trans hYE
  refine ⟨hfin _ ?_, hfin _ ?_⟩
  · rw [e]; omega
  · rw [e]
    have : max (σ + (2 * σ + 4 * Pd + 6)) Sc ≤ σ + (2 * σ + 4 * Pd + 6) + Sc := by omega
    omega

set_option maxHeartbeats 800000 in
theorem yTopM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ (mode : YMode) (b : ℕ) (I : VDigraph),
      I.WellFormed →
      ∃ T S : ℕ, (yTopM mode c1 cp x0).Runs (yInput mode b I) T S
          (optWord (yAnswerM I mode (yB mode b))) ∧
        T ≤ c * (yLam c' I mode * (I.G.n + I.G.W + (yInput mode b I).length + 2)) ^ e ∧
        S ≤ c * (yLam c' I mode * (I.G.n + I.G.W + (yInput mode b I).length + 2)) ^ e := by
  obtain ⟨x0, c', hc', κ, ε, hcnt⟩ := countM_runs c1 hc1 cp
  obtain ⟨αk, hK⟩ := RingCSP.Cont.contFoldM_runs
  obtain ⟨βm, hmM⟩ := memHM_runs
  refine ⟨x0, c', hc', ((αk * (βm + 1) + κ * 50 ^ ε + 4) + αk * (βm * 7 ^ βm + κ * 50 ^ ε + 200) + 10) *
    30 ^ (αk + βm + 2 * ε + 6), 4 * (αk + βm + 2 * ε + 6), ?_⟩
  intro mode b I hwf
  obtain ⟨vt, hvt, hdec, hsz⟩ := yDec_input mode b I
  subst hvt
  obtain ⟨Tc, Sc, hcore, hT, hS⟩ :=
    core_runs mode c1 cp x0 c' κ ε hcnt βm hmM αk hK (yB mode b) vt hwf
  have hpad := Y_pad_runs (yB mode b, vt)
  have hrun := Stepped.mapOut_runs (f := optWord)
    (Stepped.mapIn_runs (f := yDec mode) (a := yInput mode b (toVDig vt))
      (by rw [hdec]; exact Stepped.bind_runs hpad hcore))
  have hpd := pad_poly (toVDig vt).G.n (toVDig vt).G.W (vwSum (toVDig vt))
    ((toVDig vt).G.n + (toVDig vt).G.W + (yInput mode b (toVDig vt)).length + 2) (by omega)
    (by omega) (vwSum_le _ hwf)
  have hA := top_arith (yLam c' (toVDig vt) mode)
    ((toVDig vt).G.n + (toVDig vt).G.W + (yInput mode b (toVDig vt)).length + 2)
    (yPadLen (yB mode b, vt)) (size (yB mode b, vt)) Tc Sc
    (αk * (βm + 1) + κ * 50 ^ ε + 4) (αk * (βm * 7 ^ βm + κ * 50 ^ ε + 200))
    (αk + βm + 2 * ε + 6) (yInput mode b (toVDig vt)).length
    (yLam_facts c' (toVDig vt) mode).1 (by omega) hpd hsz (by omega) (by omega) hT hS
  exact ⟨_, _, hrun, hA.1, hA.2⟩

end RingCSP.Cont.Y
