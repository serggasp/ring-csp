module

public import RingCSP.WFree.WCount
public import RingCSP.WFree.WYComb
public import RingCSP.ContSp.YTopSp

@[expose] public section

namespace RingCSP.WFree

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

/-! ## Helpers -/

private theorem Y2_Y_size_replicate (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  rw [size_list]
  simp [List.map_replicate, List.sum_replicate]
  ring

private theorem Y2_Y_unary_fold (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit) = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih]; rfl

private def Y2_OptBound (N : ℕ) (o : Option ℕ) : Prop := o = none ∨ ∃ v, v ≤ N ∧ o = some v

private theorem Y2_optBound_min {N : ℕ} {a b : Option ℕ} (ha : Y2_OptBound N a) (hb : Y2_OptBound N b) :
    Y2_OptBound N (optMin a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨min v w, le_trans (min_le_left _ _) hv, rfl⟩

private theorem Y2_optBound_max {N : ℕ} {a b : Option ℕ} (ha : Y2_OptBound N a) (hb : Y2_OptBound N b) :
    Y2_OptBound N (optMax a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨max v w, max_le hv hw, rfl⟩

private theorem Y2_optBound_yOp (mode : YMode) {N : ℕ} {a b : Option ℕ} (ha : Y2_OptBound N a)
    (hb : Y2_OptBound N b) : Y2_OptBound N (yOp mode a b) := by
  unfold yOp
  split
  · exact Y2_optBound_min ha hb
  · exact Y2_optBound_max ha hb

private theorem Y2_optBound_foldl {α : Type} {N : ℕ} (op : Option ℕ → Option ℕ → Option ℕ)
    (hop : ∀ a b, Y2_OptBound N a → Y2_OptBound N b → Y2_OptBound N (op a b)) (f : α → Option ℕ) :
    ∀ (l : List α) (acc : Option ℕ), Y2_OptBound N acc → (∀ x ∈ l, Y2_OptBound N (f x)) →
      Y2_OptBound N (l.foldl (fun a x => op a (f x)) acc)
  | [], _, hacc, _ => hacc
  | x :: l, acc, hacc, hf => by
    rw [List.foldl_cons]
    exact Y2_optBound_foldl op hop f l _ (hop _ _ hacc (hf x List.mem_cons_self))
      (fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem Y2_optBound_size {N : ℕ} {o : Option ℕ} (h : Y2_OptBound N o) : size o ≤ N + 2 := by
  rcases h with rfl | ⟨v, hv, rfl⟩
  · simp
  · simp only [size_some]
    have := size_nat_le' v
    omega

private theorem Y2_optBound_mono {N N' : ℕ} {o : Option ℕ} (h : Y2_OptBound N o) (hN : N ≤ N') :
    Y2_OptBound N' o := by
  rcases h with h | ⟨v, hv, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨v, hv.trans hN, h⟩

private theorem Y2_yComb_bound (I : VDigraph) (mode : YMode) (b : ℕ) (cs : List ℕ) :
    Y2_OptBound (cs.length + I.G.n + vwSum I) (yComb I mode b cs) := by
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
    exact Y2_optBound_foldl optMax (fun a b ha hb => Y2_optBound_max ha hb)
      (fun e => some (vwSum I - e % (vwSum I + 1))) _ none (Or.inl rfl)
      (fun e _ => Or.inr ⟨_, by omega, rfl⟩)

private theorem Y2_Y_hamCount_le (G : Digraph) (a : ℕ) : G.hamCount a ≤ G.n ^ G.n := by
  classical
  unfold Digraph.hamCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp

private theorem Y2_Y_size_hamCounts (G : Digraph) :
    size G.hamCounts ≤ (G.n * G.W + 1) * (G.n * G.n + 3) + 1 := by
  have hl : G.hamCounts.length = G.n * G.W + 1 := by simp [Digraph.hamCounts]
  refine (size_list_le' G.hamCounts (G.n * G.W + 1) (G.n * G.n + 2) hl.le ?_)
  intro x hx
  simp only [Digraph.hamCounts, List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  have h1 := Y2_Y_hamCount_le G a
  have h2 : G.n ^ G.n < 2 ^ (G.n * G.n + 1) := by
    calc G.n ^ G.n ≤ (2 ^ G.n) ^ G.n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (G.n * G.n) := by rw [← pow_mul]
      _ < 2 ^ (G.n * G.n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have := Nat.size_le.2 (lt_of_le_of_lt h1 h2)
  simp only [size_nat]
  omega

private theorem Y2_Y_size_ofDig (D : Digraph) (hwf : D.WellFormed) :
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

private theorem Y2_yRoots_lt (I : VDigraph) (hwf : I.WellFormed) :
    ∀ r ∈ (yRoots I).1, r < I.G.n := by
  intro r hr
  unfold yRoots at hr
  split at hr
  · exact List.mem_range.1 hr
  · simp only [List.mem_singleton] at hr
    have := hwf.2.2.2
    omega

private theorem Y2_yRoots_length (I : VDigraph) (hwf : I.WellFormed) :
    (yRoots I).1.length ≤ I.G.n := by
  unfold yRoots
  split
  · simp
  · have := hwf.2.2.2
    simp only [List.length_singleton]
    omega
private theorem Y2_yDAt_wf (vt : VDigT) (hwf : (toVDig vt).WellFormed) (mode : YMode) (K : Finset ℕ)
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
    exact Y2_yRoots_lt _ hwf _ (List.getElem_mem _)
  obtain ⟨h1, h2, -⟩ := yD_wf (toVDig vt) hwf mode _ hr (yRoots (toVDig vt)).2
    (insert (y % (toVDig vt).G.arcs.length) K)
  refine ⟨h1, ?_, h2⟩
  have : 0 < (toVDig vt).G.n := by omega
  show 2 ≤ 3 * (toVDig vt).G.n
  omega

/-! ## Size arithmetic (binary) -/

private theorem Y2_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem Y2_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem Y2_size_add (a b : ℕ) : size (a + b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : a + b < 2 ^ (a.size + b.size + 1) := by rw [pow_succ]; omega
  have := Nat.size_le.2 this
  omega

private theorem Y2_optBound_size_log {N : ℕ} {o : Option ℕ} (h : Y2_OptBound N o) :
    size o ≤ size N + 1 := by
  rcases h with rfl | ⟨v, hv, rfl⟩
  · simp only [size_none]; have := Nat.zero_le (size N); omega
  · simp only [size_some]; have := Y2_size_mono hv; omega

/-- A W-free size bound of a well-formed digraph. -/
private theorem Y2_size_ofDigW (D : Digraph) (hwf : D.WellFormed) :
    size (ofDig D) ≤ size D.n + size D.W + (D.arcs.length * (2 * D.n + size D.W + 1) + 1) := by
  have h3 : size D.arcs ≤ D.arcs.length * (2 * D.n + size D.W + 1) + 1 := by
    refine size_list_le' D.arcs D.arcs.length (2 * D.n + size D.W) le_rfl ?_
    intro a ha
    obtain ⟨hx, hy, -, hw⟩ := hwf.1 a ha
    have e : size a = size a.1 + (size a.2.1 + size a.2.2) := rfl
    have := size_nat_le hx
    have := size_nat_le hy
    have := Y2_size_mono hw
    omega
  have e : size (ofDig D) = size D.n + (size D.W + size D.arcs) := rfl
  omega

/-! ## The pad -/

private theorem Y2_pad_runs (t : ℕ × VDigT) :
    wyPadLoop.Runs t (2 * wyPadLen t) (2 * size t + 4 * wyPadLen t + 6)
      (List.replicate (wyPadLen t) ()) := by
  have h := Stepped.foldRange_runs (N := wyPadLen)
    (M := Stepped.ofFun fun _ : (ℕ × VDigT) × ℕ => ())
    (g := fun acc _ _ => () :: acc) (c₀ := fun _ => ([] : List Unit)) (a := t)
    (fun _ => 1) (fun _ => ()) (2 * wyPadLen t + 1) (size t + size (wyPadLen t) + 2)
    (fun y hy => (Stepped.ofFun_runs _ (t, y)).mono le_rfl (by
      have := Nat.size_le_size hy.le
      simp only [size_prod, size_nat, size_unit]; omega))
    (fun k hk => by rw [Y2_Y_unary_fold, Y2_Y_size_replicate]; omega)
  rw [Y2_Y_unary_fold] at h
  refine h.mono ?_ ?_
  · simp; omega
  · have := size_nat_le' (wyPadLen t); omega

/-! ## The context -/

/-- The context of a run. -/
private abbrev Y2_xC (bb : ℕ) (vt : VDigT) : YC := ((bb, vt), List.replicate (wyPadLen (bb, vt)) ())

private theorem Y2_yOK_xC (bb : ℕ) (vt : VDigT) : yOK (Y2_xC bb vt) = true := by
  unfold yOK
  simp only [List.length_replicate, decide_eq_true_eq]
  show vt.1.1 ≤ 6 * vt.1.1 + 2
  omega

private theorem Y2_yRootsG_xC (bb : ℕ) (vt : VDigT) : yRootsG (Y2_xC bb vt) = yRoots (toVDig vt) := by
  unfold yRootsG
  rw [Y2_yOK_xC]
  rfl

private theorem Y2_yCtxAt_xC (bb : ℕ) (vt : VDigT) (mode : YMode) (K : List ℕ) (y : ℕ)
    (hm : 0 < vt.1.2.2.length) :
    yCtxAt mode ((Y2_xC bb vt, K), y) = (ofDig (yDAt (toVDig vt) mode K.toFinset y),
      List.replicate (wPadLen (ofDig (yDAt (toVDig vt) mode K.toFinset y))) ()) := by
  have hpl : wPadLen (ofDig (yDAt (toVDig vt) mode K.toFinset y)) = wyPadLen (bb, vt) := by
    show 2 * (3 * vt.1.1) + 2 = 6 * vt.1.1 + 2
    ring
  rw [hpl]
  unfold yDAt yCtxAt
  simp only
  rw [if_pos ⟨Y2_yOK_xC bb vt, hm⟩, Y2_yRootsG_xC]
  rfl

/-! ## The degree loop -/

private theorem Y2_fold_inv (mode : YMode) (P : YPar) (f : ℕ → ℕ) : ∀ k : ℕ,
    ((List.range k).foldl (fun s e => yStep mode s e (f e)) (P, none)).1 = P ∧
    Y2_OptBound (k + P.2.1) ((List.range k).foldl (fun s e => yStep mode s e (f e)) (P, none)).2
  | 0 => ⟨rfl, Or.inl rfl⟩
  | k + 1 => by
    rw [Stepped.foldl_range_succ]
    obtain ⟨h1, h2⟩ := Y2_fold_inv mode P f k
    generalize (List.range k).foldl (fun s e => yStep mode s e (f e)) (P, none) = s at h1 h2
    obtain ⟨sp, so⟩ := s
    simp only at h1 h2
    subst h1
    have h2' := Y2_optBound_mono h2 (by omega : k + sp.2.1 ≤ k + 1 + sp.2.1)
    cases mode with
    | pc =>
      simp only [yStep]
      split_ifs
      · exact ⟨rfl, h2'⟩
      · exact ⟨rfl, Or.inr ⟨k, by omega, rfl⟩⟩
      · exact ⟨rfl, h2'⟩
    | long =>
      simp only [yStep]
      split_ifs
      · exact ⟨rfl, h2'⟩
      · exact ⟨rfl, Or.inr ⟨k, by omega, rfl⟩⟩
      · exact ⟨rfl, h2'⟩
    | orient =>
      simp only [yStep]
      split_ifs
      · exact ⟨rfl, h2'⟩
      · exact ⟨rfl, Y2_optBound_max h2' (Or.inr ⟨_, by omega, rfl⟩)⟩
      · exact ⟨rfl, h2'⟩

private theorem Y2_foldl_congr {β : Type} (f g : β → ℕ → β) (b : β) (N : ℕ)
    (h : ∀ s, ∀ e < N, f s e = g s e) :
    (List.range N).foldl f b = (List.range N).foldl g b := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Stepped.foldl_range_succ, Stepped.foldl_range_succ, ih (fun s e he => h s e (by omega)),
      h _ N (by omega)]

private theorem Y2_hamCounts_getD (D : Digraph) (e : ℕ) (he : e < D.n * D.W + 1) :
    D.hamCounts.getD e 0 = D.hamCount e := by
  simp [Digraph.hamCounts, List.getD_eq_getElem?_getD, List.getElem?_range he]

/-- The parameters of the context. -/
private abbrev Y2_P (bb : ℕ) (vt : VDigT) : YPar := (vt.1.1, vwSum (toVDig vt), bb)

private theorem Y2_step_runs (mode : YMode) (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 → ∀ d ≤ t.1 * t.2.1,
      ∃ T S : ℕ, (countCoefW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), d) T S
          ((toDig t).hamCount d) ∧
        T ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + t.1 * t.2.1 + 2)) ^ ε ∧
        S ≤ κ * (size t + t.1 + 2) ^ ε)
    (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) (K : List ℕ) (M Q St : ℕ) (y : ℕ)
    (hy : y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length)
    (hM : tCountLam c' (padG (yDAt (toVDig vt) mode K.toFinset y)) ≤ M)
    (hQ : size (ofDig (yDAt (toVDig vt) mode K.toFinset y)) + 3 * vt.1.1 * yWT (bb, vt) + 2 ≤ Q)
    (hSt : size (ofDig (yDAt (toVDig vt) mode K.toFinset y)) ≤ St) :
    (yLoopW mode c1 cp x0).Runs ((Y2_xC bb vt, K), y)
      ((3 * vt.1.1 * yWT (bb, vt) + 1) * (κ * (M * Q) ^ ε + 1))
      (2 * size (Y2_P bb vt) + St + (2 * wyPadLen (bb, vt) + 1) +
        size (3 * vt.1.1 * yWT (bb, vt) + 1) +
        size (3 * vt.1.1 * yWT (bb, vt) + 1 + vwSum (toVDig vt)) +
        κ * (St + 3 * vt.1.1 + 2) ^ ε + 3)
      (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts) := by
  set D := yDAt (toVDig vt) mode K.toFinset y with hD
  obtain ⟨hDwf, hD2, hDn⟩ := Y2_yDAt_wf vt hwf mode K.toFinset y hy
  have hm : 0 < vt.1.2.2.length := by
    rcases Nat.eq_zero_or_pos vt.1.2.2.length with h | h
    · rw [h] at hy; omega
    · exact h
  set t : DigT := ofDig D with htdef
  have ht1 : t.1 = 3 * vt.1.1 := hDn
  have ht2 : t.2.1 = yWT (bb, vt) := rfl
  have htD : toDig t = D := rfl
  set Nd := 3 * vt.1.1 * yWT (bb, vt) + 1 with hNd
  set P : YPar := Y2_P bb vt with hP
  set pad := List.replicate (wPadLen t) () with hpad
  have hNa : nDeg ((t, pad) : TC) = Nd := by
    show t.1 * t.2.1 + 1 = _
    rw [ht1, ht2]
  have hstep : ∀ d < (fun z : YPar × TC => nDeg z.2) ((P, (t, pad)) : YPar × TC),
      (Stepped.mapIn (fun w : (YPar × TC) × ℕ => (w.1.2, w.2)) (countCoefW c1 cp x0)).Runs
        ((P, (t, pad)), d) (κ * (M * Q) ^ ε) (κ * (St + 3 * vt.1.1 + 2) ^ ε) (D.hamCount d) := by
    intro d hd
    have hd' : d ≤ t.1 * t.2.1 := by
      have : d < t.1 * t.2.1 + 1 := hd
      omega
    obtain ⟨T, S, hr, hT, hS⟩ := hcnt t (by rw [htD]; exact hDwf) (by rw [ht1]; omega) d hd'
    rw [htD] at hr hT
    apply Stepped.mapIn_runs
    refine hr.mono (hT.trans ?_) (hS.trans ?_)
    · apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      apply Nat.mul_le_mul hM
      rw [ht1, ht2]
      exact hQ
    · apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      rw [ht1]
      omega
  have hc : ∀ k ≤ (fun z : YPar × TC => nDeg z.2) ((P, (t, pad)) : YPar × TC),
      size ((List.range k).foldl (fun c e => yStep mode c e (D.hamCount e))
        ((fun z : YPar × TC => ((z.1, none) : YPar × Option ℕ)) (P, (t, pad)))) ≤
        size P + size (Nd + vwSum (toVDig vt)) + 1 := by
    intro k hk
    have hk' : k ≤ Nd := by rw [← hNa]; exact hk
    show size ((List.range k).foldl (fun c e => yStep mode c e (D.hamCount e)) (P, none)) ≤ _
    obtain ⟨h1, h2⟩ := Y2_fold_inv mode P D.hamCount k
    have h3 := Y2_optBound_size_log (Y2_optBound_mono h2
      (show k + P.2.1 ≤ Nd + vwSum (toVDig vt) by
        have : P.2.1 = vwSum (toVDig vt) := rfl
        omega))
    rw [size_prod, h1]
    omega
  have hrun := Stepped.foldRange_runs (N := fun z : YPar × TC => nDeg z.2)
    (M := Stepped.mapIn (fun w : (YPar × TC) × ℕ => (w.1.2, w.2)) (countCoefW c1 cp x0))
    (g := yStep mode) (c₀ := fun z => (z.1, none)) (a := (P, (t, pad)))
    (fun _ => κ * (M * Q) ^ ε) (fun d => D.hamCount d) _ _ hstep hc
  have hval : yFin mode ((List.range ((fun z : YPar × TC => nDeg z.2) ((P, (t, pad)) : YPar × TC))).foldl
      (fun c e => yStep mode c e (D.hamCount e))
        ((fun z : YPar × TC => ((z.1, none) : YPar × Option ℕ)) (P, (t, pad)))) =
      yComb (toVDig vt) mode bb D.hamCounts := by
    have hlen : D.hamCounts.length = Nd := by
      simp only [Digraph.hamCounts, List.length_map, List.length_range]
      rw [← hNa]
      rfl
    rw [← yStep_fold (toVDig vt) mode bb D.hamCounts, hlen]
    show yFin mode ((List.range (nDeg ((t, pad) : TC))).foldl _ (P, none)) = _
    rw [hNa]
    congr 1
    apply Y2_foldl_congr
    intro s e he
    rw [Y2_hamCounts_getD D e (by
      have : D.n * D.W + 1 = Nd := by rw [← hNa]; rfl
      omega)]
  have hin : ((yPar ((Y2_xC bb vt, K), y), yCtxAt mode ((Y2_xC bb vt, K), y)) : YPar × TC) =
      (P, (t, pad)) := by
    rw [Y2_yCtxAt_xC bb vt mode K y hm]
    rfl
  have hout := Stepped.mapOut_runs (f := yFin mode) hrun
  rw [hval] at hout
  unfold yLoopW
  apply Stepped.mapIn_runs
  rw [hin]
  refine hout.mono ?_ ?_
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    show nDeg ((t, pad) : TC) * _ ≤ _
    rw [hNa]
  · have e1 : size ((P, (t, pad)) : YPar × TC) = size P + (size t + size pad) := rfl
    have e2 : size pad = 2 * wyPadLen (bb, vt) + 1 := by
      rw [hpad, Y2_Y_size_replicate]
      show 2 * (2 * (3 * vt.1.1) + 2) + 1 = 2 * (6 * vt.1.1 + 2) + 1
      ring
    have e3 : size ((fun z : YPar × TC => nDeg z.2) ((P, (t, pad)) : YPar × TC)) = size Nd := by
      show size (nDeg ((t, pad) : TC)) = _
      rw [hNa]
    rw [e1, e2, e3]
    omega

private theorem Y2_body_runs (mode : YMode) (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 → ∀ d ≤ t.1 * t.2.1,
      ∃ T S : ℕ, (countCoefW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), d) T S
          ((toDig t).hamCount d) ∧
        T ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + t.1 * t.2.1 + 2)) ^ ε ∧
        S ≤ κ * (size t + t.1 + 2) ^ ε)
    (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) (K : List ℕ) (M Q St Nb Sst : ℕ)
    (hM : ∀ y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length,
      tCountLam c' (padG (yDAt (toVDig vt) mode K.toFinset y)) ≤ M)
    (hQ : ∀ y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length,
      size (ofDig (yDAt (toVDig vt) mode K.toFinset y)) + 3 * vt.1.1 * yWT (bb, vt) + 2 ≤ Q)
    (hSt : ∀ y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length,
      size (ofDig (yDAt (toVDig vt) mode K.toFinset y)) ≤ St)
    (hSst : 2 * size (Y2_P bb vt) + St + (2 * wyPadLen (bb, vt) + 1) +
        size (3 * vt.1.1 * yWT (bb, vt) + 1) +
        size (3 * vt.1.1 * yWT (bb, vt) + 1 + vwSum (toVDig vt)) +
        κ * (St + 3 * vt.1.1 + 2) ^ ε + 3 ≤ Sst)
    (hNb : ∀ y, Y2_OptBound Nb
      (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts)) :
    (yBodyW mode c1 cp x0).Runs (Y2_xC bb vt, K)
      ((yRoots (toVDig vt)).1.length * vt.1.2.2.length *
        ((3 * vt.1.1 * yWT (bb, vt) + 1) * (κ * (M * Q) ^ ε + 1) + 1))
      (size (Y2_xC bb vt) + size K + size ((yRoots (toVDig vt)).1.length * vt.1.2.2.length) +
        ((size Nb + 1) + Sst) + 1)
      ((List.range ((yRoots (toVDig vt)).1.length * vt.1.2.2.length)).foldl (fun acc idx =>
        yOp mode acc (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset idx).hamCounts))
        none) := by
  set NR := (yRoots (toVDig vt)).1.length * vt.1.2.2.length with hNR
  have hNa : (yRootsG (Y2_xC bb vt, K).1).1.length * (Y2_xC bb vt, K).1.1.2.1.2.2.length = NR := by
    rw [hNR]
    show (yRootsG (Y2_xC bb vt)).1.length * vt.1.2.2.length = _
    rw [Y2_yRootsG_xC]
  have hstep : ∀ y < (fun q : YC × List ℕ => (yRootsG q.1).1.length * q.1.1.2.1.2.2.length)
      (Y2_xC bb vt, K),
      (yLoopW mode c1 cp x0).Runs ((Y2_xC bb vt, K), y)
        ((3 * vt.1.1 * yWT (bb, vt) + 1) * (κ * (M * Q) ^ ε + 1)) Sst
        (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts) := by
    intro y hy
    have hy' : y < NR := by rw [← hNa]; exact hy
    exact (Y2_step_runs mode c1 cp x0 c' κ ε hcnt bb vt hwf K M Q St y hy' (hM y hy') (hQ y hy')
      (hSt y hy')).mono le_rfl hSst
  have hc : ∀ k ≤ (fun q : YC × List ℕ => (yRootsG q.1).1.length * q.1.1.2.1.2.2.length)
      (Y2_xC bb vt, K),
      size ((List.range k).foldl (fun acc idx => yOp mode acc
        (yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset idx).hamCounts))
        ((fun _ : YC × List ℕ => (none : Option ℕ)) (Y2_xC bb vt, K))) ≤ size Nb + 1 :=
    fun k _ => Y2_optBound_size_log (Y2_optBound_foldl (yOp mode)
      (fun a b ha hb => Y2_optBound_yOp mode ha hb) _ (List.range k) none (Or.inl rfl)
      (fun y _ => hNb y))
  have hrun := Stepped.foldRange_runs
    (N := fun q : YC × List ℕ => (yRootsG q.1).1.length * q.1.1.2.1.2.2.length)
    (M := yLoopW mode c1 cp x0)
    (g := fun acc _ v => yOp mode acc v) (c₀ := fun _ => none) (a := (Y2_xC bb vt, K))
    (fun _ => (3 * vt.1.1 * yWT (bb, vt) + 1) * (κ * (M * Q) ^ ε + 1))
    (fun y => yComb (toVDig vt) mode bb (yDAt (toVDig vt) mode K.toFinset y).hamCounts)
    (size Nb + 1) Sst hstep hc
  rw [hNa] at hrun
  unfold yBodyW
  refine hrun.mono ?_ ?_
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · have e1 : size ((Y2_xC bb vt, K) : YC × List ℕ) = size (Y2_xC bb vt) + size K := rfl
    omega
/-! ## The measure and the sizes -/

private theorem Y2_Y_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem Y2_le_yLam (c : ℝ) (I : VDigraph) (mode : YMode) (K : Finset ℕ)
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

private theorem Y2_yLam_facts (c : ℝ) (I : VDigraph) (mode : YMode) :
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

private theorem Y2_card_insert_le (m i : ℕ) (K : List ℕ) (hi : i < m) (hK : ∀ x ∈ K, x < m) :
    (insert i K.toFinset).card ≤ m := by
  have : insert i K.toFinset ⊆ Finset.range m := by
    intro x hx
    rw [Finset.mem_insert, List.mem_toFinset] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | hx
    · exact hi
    · exact hK x hx
  simpa using Finset.card_le_card this

private theorem Y2_yDAt_sizes (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) (mode : YMode)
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
  obtain ⟨hDwf, -, hDn⟩ := Y2_yDAt_wf vt hwf mode K.toFinset y hy
  have hq : y / vt.1.2.2.length < (yRoots (toVDig vt)).1.length := by
    rw [Nat.div_lt_iff_lt_mul hm]; exact hy
  have hr : ((yRoots (toVDig vt)).1.getD (y / vt.1.2.2.length) 0) < (toVDig vt).G.n := by
    rw [List.getD_eq_getElem _ _ hq]
    exact Y2_yRoots_lt _ hwf _ (List.getElem_mem _)
  obtain ⟨-, -, hlen, -⟩ := yD_wf (toVDig vt) hwf mode _ hr (yRoots (toVDig vt)).2
    (insert (y % (toVDig vt).G.arcs.length) K.toFinset)
  have hcard := Y2_card_insert_le vt.1.2.2.length (y % vt.1.2.2.length) K (Nat.mod_lt _ hm) hK
  have hlen' : (yDAt (toVDig vt) mode K.toFinset y).arcs.length ≤ 4 * vt.1.1 + vt.1.2.2.length := by
    have : (yDAt (toVDig vt) mode K.toFinset y).arcs.length ≤
        4 * (toVDig vt).G.n + (insert (y % (toVDig vt).G.arcs.length) K.toFinset).card := hlen
    exact this.trans (by
      show 4 * vt.1.1 + (insert (y % vt.1.2.2.length) K.toFinset).card ≤ _
      omega)
  have hW : (yDAt (toVDig vt) mode K.toFinset y).W = yWT (bb, vt) := rfl
  have h1 := Y2_Y_size_ofDig _ hDwf
  rw [hDn, hW] at h1
  have h1' : (yDAt (toVDig vt) mode K.toFinset y).arcs.length * (2 * (3 * vt.1.1) + yWT (bb, vt) + 2)
      ≤ (4 * vt.1.1 + vt.1.2.2.length) * (6 * vt.1.1 + yWT (bb, vt) + 2) := by
    rw [show 2 * (3 * vt.1.1) = 6 * vt.1.1 by ring]
    exact Nat.mul_le_mul_right _ hlen'
  have h2 := Y2_Y_size_hamCounts (yDAt (toVDig vt) mode K.toFinset y)
  rw [hDn, hW] at h2
  refine ⟨by omega, h2, ?_⟩
  simp only [Digraph.hamCounts, List.length_map, List.length_range]
  rw [hDn, hW]

/-! ## Arithmetic of the core -/

private theorem Y2_pow_le_E {Y : ℕ} (hY : 1 ≤ Y) {a E : ℕ} (h : a ≤ E) : Y ^ a ≤ Y ^ E :=
  Nat.pow_le_pow_right hY h

private theorem Y2_sq_arith (w : ℕ) (h : 2 * 2 ≤ w) :
    (3 * w + 1) * (9 * w + 3) + 1 ≤ 50 * (w * w) := by nlinarith

private theorem Y2_hEll_le (n : ℕ) : hEll n ≤ n + 1 := by
  unfold hEll
  have := Nat.div_le_self n (hLog n ^ 2)
  omega

private theorem Y2_hD_le (n : ℕ) : hD n ≤ 72 * ((n + 1) * (n + 1)) := by
  unfold hD
  have h := Nat.div_le_self n (hEll n)
  have : (n / hEll n + 1) ^ 2 ≤ (n + 1) * (n + 1) := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The time of the core. -/
private theorem Y2_core_T (c6 βm κ ε Lm Z D cs NR m ℓ d Q T : ℕ)
    (hL1 : 1 ≤ Lm) (hZ1 : 1 ≤ Z) (hD : D + 1 ≤ Lm) (hmd : m + ℓ + d + 2 ≤ Lm)
    (hpow : (m + 2) ^ (2 * ℓ + 2) ≤ Lm) (hcs : cs ≤ D) (hNR : NR ≤ Z * Z) (hQ : Q ≤ 50 * (Z * Z))
    (hT : T ≤ c6 * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ c6 * (βm * (m + 2) ^ (2 * ℓ + 2) + 1) +
      c6 * (cs * (NR * (κ * (Lm * Q) ^ ε + 3) + 1))) :
    T ≤ c6 * (βm + κ * 50 ^ ε + 5) * (Lm * Z) ^ (2 * c6 + 2 * βm + 2 * ε + 6) := by
  set E := 2 * c6 + 2 * βm + 2 * ε + 6 with hE
  set Y := Lm * Z with hYdef
  have hZY : Z ≤ Y := Nat.le_mul_of_pos_left _ hL1
  have hLY : Lm ≤ Y := Nat.le_mul_of_pos_right _ hZ1
  have hY1 : 1 ≤ Y := by omega
  have hZZ : Z * Z ≤ Y * Y := Nat.mul_le_mul hZY hZY
  have hLQ : Lm * Q ≤ 50 * (Y * Y) := by
    calc Lm * Q ≤ Lm * (50 * (Z * Z)) := Nat.mul_le_mul_left _ hQ
      _ = 50 * (Lm * Z * Z) := by ring
      _ ≤ 50 * (Lm * Z * (Lm * Z)) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_left _ hZY
  set K0 := κ * 50 ^ ε with hK0
  have hB0Y : κ * (Lm * Q) ^ ε ≤ K0 * Y ^ (2 * ε) := by
    calc κ * (Lm * Q) ^ ε ≤ κ * (50 * (Y * Y)) ^ ε := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLQ _)
      _ = K0 * Y ^ (2 * ε) := by rw [hK0, mul_pow]; ring
  have h1 : c6 * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ c6 * (βm * (m + 2) ^ (2 * ℓ + 2) + 1) ≤
      c6 * (βm + 1) * Y ^ (c6 + 3) := by
    calc c6 * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ c6 * (βm * (m + 2) ^ (2 * ℓ + 2) + 1)
        ≤ c6 * Y ^ 2 * Y ^ c6 * (βm * Y + 1) := by
          gcongr
          · omega
          · omega
          · omega
      _ ≤ c6 * Y ^ 2 * Y ^ c6 * ((βm + 1) * Y) := by
          gcongr
          rw [add_mul, one_mul]; omega
      _ = c6 * (βm + 1) * Y ^ (c6 + 3) := by ring
  have h2 : c6 * (cs * (NR * (κ * (Lm * Q) ^ ε + 3) + 1)) ≤ c6 * (K0 + 4) * Y ^ (2 * ε + 3) := by
    have hb : κ * (Lm * Q) ^ ε + 3 ≤ (K0 + 3) * Y ^ (2 * ε) := by
      have : 1 ≤ Y ^ (2 * ε) := Nat.one_le_pow _ _ hY1
      rw [add_mul]
      have := Nat.mul_le_mul_left 3 this
      omega
    calc c6 * (cs * (NR * (κ * (Lm * Q) ^ ε + 3) + 1))
        ≤ c6 * (Y * (Y * Y * ((K0 + 3) * Y ^ (2 * ε)) + 1)) := by
          gcongr
          · omega
          · omega
      _ ≤ c6 * (Y * ((K0 + 4) * Y ^ (2 * ε + 2))) := by
          gcongr
          have : 1 ≤ Y ^ (2 * ε + 2) := Nat.one_le_pow _ _ hY1
          have e : Y * Y * ((K0 + 3) * Y ^ (2 * ε)) = (K0 + 3) * Y ^ (2 * ε + 2) := by ring
          rw [e]
          have e2 : (K0 + 4) * Y ^ (2 * ε + 2) = (K0 + 3) * Y ^ (2 * ε + 2) + Y ^ (2 * ε + 2) := by
            ring
          omega
      _ = c6 * (K0 + 4) * Y ^ (2 * ε + 3) := by ring
  have h3 : c6 * (βm + 1) * Y ^ (c6 + 3) ≤ c6 * (βm + 1) * Y ^ E :=
    Nat.mul_le_mul_left _ (Y2_pow_le_E hY1 (by omega))
  have h4 : c6 * (K0 + 4) * Y ^ (2 * ε + 3) ≤ c6 * (K0 + 4) * Y ^ E :=
    Nat.mul_le_mul_left _ (Y2_pow_le_E hY1 (by omega))
  have e : c6 * (βm + K0 + 5) * Y ^ E = c6 * (βm + 1) * Y ^ E + c6 * (K0 + 4) * Y ^ E := by ring
  rw [e]
  omega

/-- The body's space. -/
private theorem Y2_core_S (c6 βm A ε Z n m ℓ d sx SO SB Sc S : ℕ) (hZ2 : 2 ≤ Z) (hn : n ≤ Z)
    (hm : m ≤ Z) (hsx : sx ≤ 2 * Z) (hℓ : ℓ ≤ n + 1) (hd : d ≤ 72 * ((n + 1) * (n + 1)))
    (hSO : SO ≤ βm * (sx + (ℓ * (m + 1) + 1) + 2) ^ βm)
    (hSB : SB ≤ A * Z ^ (2 * ε + 4)) (hSc : Sc ≤ 8 * (Z * Z))
    (hS : S ≤ c6 * (sx + SO + SB + Sc + (m + ℓ + d + 2) ^ c6)) :
    S ≤ c6 * (βm * 8 ^ βm + 300 ^ c6 + A + 100) * Z ^ (2 * c6 + 2 * βm + 2 * ε + 6) := by
  set E := 2 * c6 + 2 * βm + 2 * ε + 6 with hE
  have hZ1 : 1 ≤ Z := by omega
  have h2Z : 2 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ2
  have hZZ : (Z + 1) * (Z + 1) ≤ 4 * (Z * Z) := by nlinarith
  have hsq : Z * Z = Z ^ 2 := by ring
  have hO : SO ≤ βm * 8 ^ βm * Z ^ E := by
    have hlm : sx + (ℓ * (m + 1) + 1) + 2 ≤ 8 * Z ^ 2 := by
      have : ℓ * (m + 1) ≤ (Z + 1) * (Z + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    calc SO ≤ βm * (8 * Z ^ 2) ^ βm := hSO.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlm _))
      _ = βm * 8 ^ βm * Z ^ (2 * βm) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ βm * 8 ^ βm * Z ^ E := Nat.mul_le_mul_left _ (Y2_pow_le_E hZ1 (by omega))
  have hP : (m + ℓ + d + 2) ^ c6 ≤ 300 ^ c6 * Z ^ E := by
    have hb : m + ℓ + d + 2 ≤ 300 * Z ^ 2 := by
      have : (n + 1) * (n + 1) ≤ (Z + 1) * (Z + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    calc (m + ℓ + d + 2) ^ c6 ≤ (300 * Z ^ 2) ^ c6 := Nat.pow_le_pow_left hb _
      _ = 300 ^ c6 * Z ^ (2 * c6) := by rw [mul_pow, ← pow_mul]
      _ ≤ 300 ^ c6 * Z ^ E := Nat.mul_le_mul_left _ (Y2_pow_le_E hZ1 (by omega))
  have hB : SB ≤ A * Z ^ E :=
    hSB.trans (Nat.mul_le_mul_left _ (Y2_pow_le_E hZ1 (by omega)))
  have hZE : Z ^ 2 ≤ Z ^ E := Y2_pow_le_E hZ1 (by omega)
  have hZE1 : Z ≤ Z ^ 2 := by rw [← hsq]; exact Nat.le_mul_of_pos_left _ hZ1
  have hin : sx + SO + SB + Sc + (m + ℓ + d + 2) ^ c6 ≤
      (βm * 8 ^ βm + 300 ^ c6 + A + 100) * Z ^ E := by
    have e : (βm * 8 ^ βm + 300 ^ c6 + A + 100) * Z ^ E =
        βm * 8 ^ βm * Z ^ E + 300 ^ c6 * Z ^ E + A * Z ^ E + 100 * Z ^ E := by ring
    rw [e]
    omega
  calc S ≤ c6 * ((βm * 8 ^ βm + 300 ^ c6 + A + 100) * Z ^ E) :=
        hS.trans (Nat.mul_le_mul_left _ hin)
    _ = _ := by ring

/-! ## The core -/

private theorem Y2_K6 : ∃ c : ℕ, ∀ {C β γ : Type} [HasSize C] [HasSize β] [HasSize γ]
    (O : Stepped (C × List ℕ) Bool) (B : Stepped (C × List ℕ) β) (g : γ → β → γ)
    (c₀ : C → γ) (x : C) (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (tO SO SB Sc : ℕ)
    (tB : Finset ℕ → ℕ) (vB : Finset ℕ → β), 1 ≤ ℓ → DownClosed u mem →
    (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
    (∀ K ∈ contsSpec u ℓ d mem, ∀ L : List ℕ, L.Nodup → L.toFinset = K →
      B.Runs (x, L) (tB K) SB (vB K)) →
    (∀ K ∈ contsSpec u ℓ d mem, size (vB K) ≤ SB) →
    (∀ l, l <+: contsSpec u ℓ d mem → size (l.foldl (fun a K => g a (vB K)) (c₀ x)) ≤ Sc) →
    ∃ T S : ℕ, (contFoldSM O B g c₀).Runs (x, (u, ℓ, d)) T S
        (contFoldSpec u ℓ d mem vB g (c₀ x)) ∧
      T ≤ c * ((dfsList u ℓ mem).length + 1) ^ 2 * (u + ℓ + d + 2) ^ c * (tO + 1) +
        c * ((contsSpec u ℓ d mem).map fun K => tB K + 1).sum ∧
      S ≤ c * (size x + SO + SB + Sc + (u + ℓ + d + 2) ^ c) := contFoldSM_runs

/-! ## Decoding and input sizes -/

private theorem Y2_Y_size_nats (l : List ℕ) : size l ≤ 2 * (encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (encNat x).length = 2 * Nat.size x + 1 := by
      simp [encNat, Nat.size_eq_bits_len]; ring
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

private theorem Y2_Y_arcs_le (A : List (ℕ × ℕ × ℕ)) :
    (A.map fun a => size a + 1).sum ≤
      ((A.map fun a => [a.1, a.2.1, a.2.2]).flatten.map fun x => size x + 1).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
    have e : size a = size a.1 + (size a.2.1 + size a.2.2) := rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem Y2_Y_size_vt (vt : VDigT) : size vt ≤ size (toVDig vt).nats := by
  have h1 := Y2_Y_arcs_le vt.1.2.2
  have e : size vt = size vt.1.1 + (size vt.1.2.1 + ((vt.1.2.2.map fun a => size a + 1).sum + 1)) +
      (((vt.2.1.map fun x => size x + 1).sum + 1) + size vt.2.2) := rfl
  rw [e]
  simp only [VDigraph.nats, Digraph.nats, toVDig, toDig, size_list, List.map_append,
    List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, List.cons_append,
    List.nil_append]
  omega

private theorem Y2_yDec_input (mode : YMode) (b : ℕ) (I : VDigraph) :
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
      have := Y2_Y_size_nats (b :: I.nats)
      have h3 := Y2_Y_size_vt (decOri (encNats (b :: I.nats))).2
      rw [h2] at h3
      have e : size (b :: I.nats) = size b + 1 + size I.nats := by
        simp only [size_list, List.map_cons, List.sum_cons]; omega
      have e2 : size ((b, (decOri (encNats (b :: I.nats))).2) : ℕ × VDigT) =
        size b + size (decOri (encNats (b :: I.nats))).2 := rfl
      omega
  · refine ⟨decVDig (encNats I.nats), decVDig_enc I, ?_, ?_⟩
    · simp only [yDec, yInput, yB, h, ite_false]
    · simp only [yInput, yB, h, ite_false]
      have := Y2_Y_size_nats I.nats
      have h3 := Y2_Y_size_vt (decVDig (encNats I.nats))
      rw [decVDig_enc] at h3
      have e2 : size ((0, decVDig (encNats I.nats)) : ℕ × VDigT) =
        size (0 : ℕ) + size (decVDig (encNats I.nats)) := rfl
      have : size (0 : ℕ) = 1 := rfl
      omega

private theorem Y2_pad_poly (n W vs P : ℕ) (hn : n + 2 ≤ P) (hW : W + 2 ≤ P) (hvs : vs ≤ n * W) :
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

private theorem Y2_vwSum_le (I : VDigraph) (hwf : I.WellFormed) : vwSum I ≤ I.G.n * I.G.W := by
  unfold vwSum
  have := List.sum_le_length_nsmul I.vw I.G.W hwf.2.2.1
  rw [hwf.2.1, smul_eq_mul] at this
  exact this

private theorem Y2_top_arith (Lm P Pd σ Tc Sc CT CS E xl : ℕ) (hL1 : 1 ≤ Lm) (hP2 : 2 ≤ P)
    (hPd : Pd ≤ 24 * P ^ 4) (hσ : σ ≤ 2 * xl + 2) (hxl : xl + 2 ≤ P) (hE1 : 1 ≤ E)
    (hT : Tc ≤ CT * (Lm * (σ + Pd + 2)) ^ E) (hS : Sc ≤ CS * (σ + Pd + 2) ^ E) :
    2 * Pd + 1 + Tc ≤ (CT + CS + 10) * 30 ^ E * (Lm ^ 2 * P) ^ (4 * E) ∧
    max (σ + (2 * σ + 4 * Pd + 6)) Sc + 1 ≤ (CT + CS + 10) * 30 ^ E * P ^ (4 * E) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = σ + Pd + 2 := ⟨_, rfl⟩
  rw [← hZ] at hT hS
  have hP1 : 1 ≤ P := by omega
  have hP4 : P ≤ P ^ 4 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by omega)
  have hZ30 : Z ≤ 30 * P ^ 4 := by omega
  have hLP1 : 1 ≤ Lm ^ 2 * P := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL8 : Lm ≤ (Lm ^ 2) ^ 4 := by
    calc Lm = Lm ^ 1 := (pow_one Lm).symm
      _ ≤ Lm ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
      _ = (Lm ^ 2) ^ 4 := by ring
  have hYb : Lm * Z ≤ 30 * (Lm ^ 2 * P) ^ 4 := by
    calc Lm * Z ≤ (Lm ^ 2) ^ 4 * (30 * P ^ 4) := Nat.mul_le_mul hL8 hZ30
      _ = 30 * (Lm ^ 2 * P) ^ 4 := by ring
  have hTE : (Lm * Z) ^ E ≤ 30 ^ E * (Lm ^ 2 * P) ^ (4 * E) := by
    calc (Lm * Z) ^ E ≤ (30 * (Lm ^ 2 * P) ^ 4) ^ E := Nat.pow_le_pow_left hYb _
      _ = 30 ^ E * (Lm ^ 2 * P) ^ (4 * E) := by rw [mul_pow, ← pow_mul]
  have hSE : Z ^ E ≤ 30 ^ E * P ^ (4 * E) := by
    calc Z ^ E ≤ (30 * P ^ 4) ^ E := Nat.pow_le_pow_left hZ30 _
      _ = 30 ^ E * P ^ (4 * E) := by rw [mul_pow, ← pow_mul]
  have h30 : 30 ≤ 30 ^ E := by
    calc 30 = 30 ^ 1 := rfl
      _ ≤ 30 ^ E := Nat.pow_le_pow_right (by norm_num) hE1
  have hP4E : P ^ 4 ≤ P ^ (4 * E) := Nat.pow_le_pow_right hP1 (by omega)
  have hPL : P ≤ Lm ^ 2 * P := Nat.le_mul_of_pos_left _ (by positivity)
  have hPL4 : P ^ 4 ≤ (Lm ^ 2 * P) ^ (4 * E) :=
    (Nat.pow_le_pow_left hPL 4).trans (Nat.pow_le_pow_right hLP1 (by omega))
  have hA : 300 * P ^ 4 ≤ 10 * 30 ^ E * (Lm ^ 2 * P) ^ (4 * E) := by
    calc 300 * P ^ 4 = 10 * 30 * P ^ 4 := by ring
      _ ≤ 10 * 30 ^ E * (Lm ^ 2 * P) ^ (4 * E) := by gcongr
  have hB : 300 * P ^ 4 ≤ 10 * 30 ^ E * P ^ (4 * E) := by
    calc 300 * P ^ 4 = 10 * 30 * P ^ 4 := by ring
      _ ≤ 10 * 30 ^ E * P ^ (4 * E) := by gcongr
  constructor
  · have h1 : Tc ≤ CT * (30 ^ E * (Lm ^ 2 * P) ^ (4 * E)) := hT.trans (Nat.mul_le_mul_left _ hTE)
    have e : (CT + CS + 10) * 30 ^ E * (Lm ^ 2 * P) ^ (4 * E) =
        CT * (30 ^ E * (Lm ^ 2 * P) ^ (4 * E)) + CS * (30 ^ E * (Lm ^ 2 * P) ^ (4 * E)) +
          10 * 30 ^ E * (Lm ^ 2 * P) ^ (4 * E) := by ring
    rw [e]
    omega
  · have h1 : Sc ≤ CS * (30 ^ E * P ^ (4 * E)) := hS.trans (Nat.mul_le_mul_left _ hSE)
    have e : (CT + CS + 10) * 30 ^ E * P ^ (4 * E) =
        CT * (30 ^ E * P ^ (4 * E)) + CS * (30 ^ E * P ^ (4 * E)) + 10 * 30 ^ E * P ^ (4 * E) := by
      ring
    rw [e]
    have : max (σ + (2 * σ + 4 * Pd + 6)) Sc ≤ σ + (2 * σ + 4 * Pd + 6) + Sc := by omega
    omega

/-! ## W-free sizes and the arithmetic of the W-free core -/

private theorem Y2_yDAt_sizeW (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) (mode : YMode)
    (K : List ℕ) (hK : ∀ x ∈ K, x < vt.1.2.2.length) (y : ℕ)
    (hy : y < (yRoots (toVDig vt)).1.length * vt.1.2.2.length) :
    size (ofDig (yDAt (toVDig vt) mode K.toFinset y)) ≤
      (3 * vt.1.1 + 1) + size (yWT (bb, vt)) +
        ((4 * vt.1.1 + vt.1.2.2.length) * (6 * vt.1.1 + size (yWT (bb, vt)) + 1) + 1) := by
  have hm : 0 < vt.1.2.2.length := by
    rcases Nat.eq_zero_or_pos vt.1.2.2.length with h | h
    · rw [h] at hy; omega
    · exact h
  obtain ⟨hDwf, -, hDn⟩ := Y2_yDAt_wf vt hwf mode K.toFinset y hy
  have hq : y / vt.1.2.2.length < (yRoots (toVDig vt)).1.length := by
    rw [Nat.div_lt_iff_lt_mul hm]; exact hy
  have hr : ((yRoots (toVDig vt)).1.getD (y / vt.1.2.2.length) 0) < (toVDig vt).G.n := by
    rw [List.getD_eq_getElem _ _ hq]
    exact Y2_yRoots_lt _ hwf _ (List.getElem_mem _)
  obtain ⟨-, -, hlen, -⟩ := yD_wf (toVDig vt) hwf mode _ hr (yRoots (toVDig vt)).2
    (insert (y % (toVDig vt).G.arcs.length) K.toFinset)
  have hcard := Y2_card_insert_le vt.1.2.2.length (y % vt.1.2.2.length) K (Nat.mod_lt _ hm) hK
  have hlen' : (yDAt (toVDig vt) mode K.toFinset y).arcs.length ≤ 4 * vt.1.1 + vt.1.2.2.length := by
    have : (yDAt (toVDig vt) mode K.toFinset y).arcs.length ≤
        4 * (toVDig vt).G.n + (insert (y % (toVDig vt).G.arcs.length) K.toFinset).card := hlen
    exact this.trans (by
      show 4 * vt.1.1 + (insert (y % vt.1.2.2.length) K.toFinset).card ≤ _
      omega)
  have hW : (yDAt (toVDig vt) mode K.toFinset y).W = yWT (bb, vt) := rfl
  have h1 := Y2_size_ofDigW _ hDwf
  rw [hDn, hW] at h1
  have h1' : (yDAt (toVDig vt) mode K.toFinset y).arcs.length *
      (2 * (3 * vt.1.1) + size (yWT (bb, vt)) + 1)
      ≤ (4 * vt.1.1 + vt.1.2.2.length) * (6 * vt.1.1 + size (yWT (bb, vt)) + 1) := by
    rw [show 2 * (3 * vt.1.1) = 6 * vt.1.1 by ring]
    exact Nat.mul_le_mul_right _ hlen'
  have := size_nat_le' (3 * vt.1.1)
  omega

/-- The body's space, W-free. -/
private theorem Y2_SB_bound (κ ε Z n sx SK sNR sNb SP St Pd sNd sNdv : ℕ) (hZ : 4 ≤ Z)
    (hsx : sx ≤ 2 * Z) (hSK : SK ≤ 5 * (Z * Z)) (hNR : sNR ≤ Z * Z + 1) (hNb : sNb ≤ 20 * Z)
    (hSP : SP ≤ 20 * Z) (hSt : St ≤ 90 * (Z * Z)) (hStn : St + 3 * n + 2 ≤ 100 * (Z * Z))
    (hPd : Pd ≤ Z) (hNd : sNd ≤ 20 * Z) (hNdv : sNdv ≤ 20 * Z) :
    sx + SK + sNR + ((sNb + 1) + (2 * SP + St + (2 * Pd + 1) + sNd + sNdv +
        κ * (St + 3 * n + 2) ^ ε + 3)) + 1 ≤ (κ * 100 ^ ε + 200) * Z ^ (2 * (ε + 1) + 4) ∧
    sNb + 1 ≤ 8 * (Z * Z) := by
  have hZ1 : 1 ≤ Z := by omega
  have h4Z : 4 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ
  have hB : κ * (St + 3 * n + 2) ^ ε ≤ κ * 100 ^ ε * Z ^ (2 * (ε + 1) + 4) := by
    calc κ * (St + 3 * n + 2) ^ ε ≤ κ * (100 * (Z * Z)) ^ ε :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hStn _)
      _ = κ * 100 ^ ε * Z ^ (2 * ε) := by rw [mul_pow]; ring
      _ ≤ κ * 100 ^ ε * Z ^ (2 * (ε + 1) + 4) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ1 (by omega))
  have hZ2 : Z * Z ≤ Z ^ (2 * (ε + 1) + 4) := by
    calc Z * Z = Z ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hZ1 (by omega)
  have e : (κ * 100 ^ ε + 200) * Z ^ (2 * (ε + 1) + 4) =
      κ * 100 ^ ε * Z ^ (2 * (ε + 1) + 4) + 200 * Z ^ (2 * (ε + 1) + 4) := by ring
  refine ⟨?_, by omega⟩
  rw [e]
  omega

/-- One body step's time, as an old-style bound. -/
private theorem Y2_tstep (κ ε Nd Lm Q : ℕ) (hL : 1 ≤ Lm) (hNd : Nd ≤ Q) :
    Nd * (κ * (Lm * Q) ^ ε + 1) + 1 ≤ (κ + 1) * (Lm * Q) ^ (ε + 1) + 3 := by
  set X := Lm * Q with hX
  have hQX : Q ≤ X := Nat.le_mul_of_pos_left _ hL
  rcases Nat.eq_zero_or_pos X with h0 | hpos
  · have : Nd = 0 := by omega
    subst this; omega
  · have h1 : 1 ≤ X ^ ε := Nat.one_le_pow _ _ hpos
    calc Nd * (κ * X ^ ε + 1) + 1 ≤ X * (κ * X ^ ε + X ^ ε) + 1 :=
          by gcongr; omega
      _ = (κ + 1) * X ^ (ε + 1) + 1 := by ring
      _ ≤ _ := by omega

private theorem Y2_vwSum_le' (I : VDigraph) (hwf : I.WellFormed) : vwSum I ≤ I.G.n * I.G.W := by
  unfold vwSum
  have := List.sum_le_length_nsmul I.vw I.G.W hwf.2.2.1
  rw [hwf.2.1, smul_eq_mul] at this
  exact this

/-! ## The W-free core -/

set_option maxHeartbeats 800000 in
private theorem Y2_core_runs (mode : YMode) (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 → ∀ d ≤ t.1 * t.2.1,
      ∃ T S : ℕ, (countCoefW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), d) T S
          ((toDig t).hamCount d) ∧
        T ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + t.1 * t.2.1 + 2)) ^ ε ∧
        S ≤ κ * (size t + t.1 + 2) ^ ε)
    (βm : ℕ) (hmM : ∀ (x : TC) (q : List ℕ), (toDig x.1).WellFormed →
      (∀ i ∈ q, i < x.1.2.2.length) →
      ∃ T S : ℕ, memHM.Runs (x, q) T S (memHB (toDig x.1) q.toFinset) ∧
        T ≤ βm * (x.1.2.2.length + 2) ^ (2 * q.length + 2) ∧
        S ≤ βm * (size x + size q + 2) ^ βm)
    (bb : ℕ) (vt : VDigT) (hwf : (toVDig vt).WellFormed) :
    ∃ T S : ℕ, (yCoreW mode c1 cp x0).Runs (Y2_xC bb vt) T S (yAnswerM (toVDig vt) mode bb) ∧
      T ≤ Y2_K6.choose * (βm + (κ + 1) * 50 ^ (ε + 1) + 5) *
        (yLam c' (toVDig vt) mode * (size (bb, vt) + yPadLen (bb, vt) + 2)) ^
          (2 * Y2_K6.choose + 2 * βm + 2 * (ε + 1) + 6) ∧
      S ≤ Y2_K6.choose * (βm * 8 ^ βm + 300 ^ Y2_K6.choose + (κ * 100 ^ ε + 200) + 100) *
        (size (bb, vt) + wyPadLen (bb, vt) + 2) ^ (2 * Y2_K6.choose + 2 * βm + 2 * (ε + 1) + 6) := by
  set c6 := Y2_K6.choose with hc6
  set I := toVDig vt with hIdef
  set n := vt.1.1 with hn
  set m := vt.1.2.2.length with hm
  set ℓ := hEll n with hℓdef
  set d := hD n with hd
  set yw := yWT (bb, vt) with hyw
  set Pd := yPadLen (bb, vt) with hPd
  set Pw := wyPadLen (bb, vt) with hPw
  set σ := size (bb, vt) with hσ
  set Lm := yLam c' I mode with hLm
  set Zt := σ + Pd + 2 with hZt
  set Z := σ + Pw + 2 with hZ
  set Q := (3 * n + 1) + (yw + 1) + ((4 * n + m) * (6 * n + yw + 2) + 1) + Pd + 2 with hQ
  set St := (3 * n + 1) + size yw + ((4 * n + m) * (6 * n + size yw + 1) + 1) with hSt
  set Nd := 3 * n * yw + 1 with hNd
  set Nb := Nd + n + vwSum I with hNb
  set NR := (yRoots I).1.length * m with hNR
  set B0 := κ * (Lm * Q) ^ ε with hB0
  set Tst := Nd * (B0 + 1) with hTst
  set SK := 2 * m * (m + 1) + 1 with hSK
  set sx := size (Y2_xC bb vt) with hsx
  set SP := size (Y2_P bb vt) with hSP
  set Sst := 2 * SP + St + (2 * Pw + 1) + size Nd + size (Nd + vwSum I) +
    κ * (St + 3 * n + 2) ^ ε + 3 with hSst
  set SB := sx + SK + size NR + ((size Nb + 1) + Sst) + 1 with hSB
  set tO := βm * (m + 2) ^ (2 * ℓ + 2) with htO
  set SO := βm * (sx + (ℓ * (m + 1) + 1) + 2) ^ βm with hSO
  set Cs := contsSpec m ℓ d (memH I.G) with hCs
  set vB : Finset ℕ → Option ℕ := fun K =>
    (List.range NR).foldl (fun acc idx =>
      yOp mode acc (yComb I mode bb (yDAt I mode K idx).hamCounts)) none with hvB
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef]; unfold hEll; exact Nat.le_add_left 1 _
  have hdc := memH_downClosed I.G hwf.1
  have hcs := contsL_dfs m ℓ d (memH I.G) hdc hℓ1
  have hCsK : ∀ K ∈ Cs, ∀ x ∈ K, x < m := by
    intro K hKm x hx
    rw [hCs, ← hcs] at hKm
    obtain ⟨K', hK', rfl⟩ := List.mem_map.1 hKm
    exact contsL_lt m ℓ d _ K' hK' x (List.mem_toFinset.1 hx)
  -- the oracle
  have hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < m) →
      yMemM.Runs (Y2_xC bb vt, q) tO SO (memH I.G q.toFinset) := by
    intro q hql hqy
    obtain ⟨T', S', hr, hT', hS'⟩ := hmM ((vt.1, List.replicate Pw ()) : TC) q hwf.1 hqy
    rw [memHB_eq] at hr
    have hq := size_list_le' q ℓ m hql (fun y hy => size_nat_le (hqy y hy))
    have hsz : size ((vt.1, List.replicate Pw ()) : TC) ≤ sx := by
      have e1 : size ((vt.1, List.replicate Pw ()) : TC) = size vt.1 + size (List.replicate Pw ()) := rfl
      have e2 : sx = size bb + (size vt.1 + (size vt.2.1 + size vt.2.2)) +
        size (List.replicate Pw ()) := rfl
      omega
    apply Stepped.mapIn_runs
    refine hr.mono ?_ ?_
    · exact le_trans hT' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact le_trans hS' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  -- sizes
  have hPdv : Pd = (6 * n + 2) * (yw + 1) := rfl
  have hPwv : Pw = 6 * n + 2 := rfl
  have hnyw : 3 * n * yw ≤ Pd := by
    rw [hPdv]; exact Nat.mul_le_mul (by omega) (by omega)
  have hywv : yw = (vwSum I + 1) * (vt.1.2.1 + 1) := rfl
  have hvsle : vwSum I ≤ n * vt.1.2.1 := Y2_vwSum_le' I hwf
  have hσv : σ = size bb + (size n + (size vt.1.2.1 + size vt.1.2.2) + (size vt.2.1 + size vt.2.2)) :=
    rfl
  have hmS : m ≤ σ := by
    have h1 : m ≤ size vt.1.2.2 := Y2_Y_length_le_size vt.1.2.2
    omega
  have hsn := size_nat_le' n
  have hsvs : size (vwSum I) ≤ size n + size vt.1.2.1 :=
    (Y2_size_mono hvsle).trans (Y2_size_mul _ _)
  have hs1 : size (1 : ℕ) = 2 := rfl
  have hs3 : size (3 : ℕ) = 3 := rfl
  have hsyw : size yw ≤ size (vwSum I) + size vt.1.2.1 + 4 := by
    have := (show size yw ≤ size (vwSum I + 1) + size (vt.1.2.1 + 1) from
      Y2_size_mul (vwSum I + 1) (vt.1.2.1 + 1))
    have := Y2_size_add (vwSum I) 1
    have := Y2_size_add vt.1.2.1 1
    omega
  have hsNd : size Nd ≤ 3 + size n + size yw + 2 := by
    have h1 : size Nd ≤ size (3 * n * yw) + size (1 : ℕ) := Y2_size_add (3 * n * yw) 1
    have h2 := Y2_size_mul (3 * n) yw
    have h3 := Y2_size_mul 3 n
    omega
  have hsNdv := Y2_size_add Nd (vwSum I)
  have hsNb : size Nb ≤ size Nd + size n + size (vwSum I) := by
    have h1 : size Nb ≤ size (Nd + n) + size (vwSum I) := Y2_size_add (Nd + n) (vwSum I)
    have h2 : size (Nd + n) ≤ size Nd + size n := Y2_size_add Nd n
    omega
  have hSPv : SP = size n + (size (vwSum I) + size bb) := rfl
  have hsxv : sx = σ + (2 * Pw + 1) := by
    show σ + size (List.replicate Pw ()) = _
    rw [Y2_Y_size_replicate]
  have hZ4 : 4 ≤ Z := by
    have h1 : 1 ≤ size bb := by simp [size_nat]
    have : 1 ≤ σ := by rw [hσv]; omega
    omega
  have hnZ : n ≤ Z := by omega
  have hmZ : m ≤ Z := by omega
  have hStZ : St ≤ 90 * (Z * Z) := by
    have hA : 4 * n + m ≤ 5 * Z := by omega
    have hB : 6 * n + size yw + 1 ≤ 8 * Z := by omega
    have hAB := Nat.mul_le_mul hA hB
    have : 5 * Z * (8 * Z) = 40 * (Z * Z) := by ring
    have h4Z : 4 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ4
    omega
  have hNRle : NR ≤ n * m := Nat.mul_le_mul_right _ (Y2_yRoots_length I hwf)
  have hNRZ : NR ≤ Z * Z := hNRle.trans (Nat.mul_le_mul hnZ hmZ)
  have hsNR := size_nat_le' NR
  have hSKZ : SK ≤ 5 * (Z * Z) := by
    have : m * (m + 1) ≤ Z * (Z + 1) := Nat.mul_le_mul hmZ (by omega)
    have e : 2 * m * (m + 1) = 2 * (m * (m + 1)) := by ring
    have e2 : Z * (Z + 1) = Z * Z + Z := by ring
    have h4Z : 4 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ4
    omega
  obtain ⟨hSBb, hScb⟩ := Y2_SB_bound κ ε Z n sx SK (size NR) (size Nb) SP St Pw (size Nd)
    (size (Nd + vwSum I)) hZ4 (by omega) hSKZ (by omega) (by omega) (by omega) hStZ
    (by have h4Z : 4 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ4
        omega)
    (by omega) (by omega) (by omega)
  -- the body
  have hlenD : ∀ K y, (yDAt I mode K y).hamCounts.length = Nd := by
    intro K y
    simp only [Digraph.hamCounts, List.length_map, List.length_range]; rfl
  have hNbK : ∀ K y, Y2_OptBound Nb (yComb I mode bb (yDAt I mode K y).hamCounts) := by
    intro K y
    exact Y2_optBound_mono (Y2_yComb_bound I mode bb _) (le_of_eq (by rw [hlenD]; rfl))
  have hbody : ∀ K ∈ Cs, ∀ L : List ℕ, L.Nodup → L.toFinset = K →
      (yBodyW mode c1 cp x0).Runs (Y2_xC bb vt, L) (NR * (Tst + 1)) SB (vB K) := by
    intro K hKm L hLn hLK
    have hKv : ∀ x ∈ L, x < m := fun x hx =>
      hCsK K hKm x (by rw [← hLK]; exact List.mem_toFinset.2 hx)
    have hKl : L.length ≤ 2 * m := by
      have h1 : L.toFinset ⊆ Finset.range m := by
        intro x hx
        exact Finset.mem_range.2 (hKv x (List.mem_toFinset.1 hx))
      have h2 := Finset.card_le_card h1
      rw [List.toFinset_card_of_nodup hLn, Finset.card_range] at h2
      omega
    have hr := Y2_body_runs mode c1 cp x0 c' κ ε hcnt bb vt hwf L Lm Q St Nb Sst
      (fun y hy => Y2_le_yLam c' I mode L.toFinset (by rw [hLK]; exact hKm) y hy)
      (fun y hy => by
        have h1 : size (ofDig (yDAt I mode L.toFinset y)) + Pd + 2 ≤ Q :=
          (Y2_yDAt_sizes bb vt hwf mode L hKv y hy).1
        show size (ofDig (yDAt I mode L.toFinset y)) + 3 * n * yw + 2 ≤ Q
        omega)
      (fun y hy => Y2_yDAt_sizeW bb vt hwf mode L hKv y hy)
      le_rfl (fun y => hNbK _ y)
    have hKs : size L ≤ SK := size_list_le' L (2 * m) m hKl (fun x hx => size_nat_le (hKv x hx))
    have e1 : (yRoots (toVDig vt)).1.length * vt.1.2.2.length = NR := rfl
    rw [hLK, e1] at hr
    exact hr.mono le_rfl (by omega)
  have hvbound : ∀ K : Finset ℕ, Y2_OptBound Nb (vB K) := fun K =>
    Y2_optBound_foldl (yOp mode) (fun a b ha hb => Y2_optBound_yOp mode ha hb) _ (List.range NR) none
      (Or.inl rfl) (fun y _ => hNbK K y)
  have hc : ∀ l, l <+: Cs → size (l.foldl (fun a K => yOp mode a (vB K))
      ((fun _ : YC => (none : Option ℕ)) (Y2_xC bb vt))) ≤ size Nb + 1 :=
    fun l _ => Y2_optBound_size_log (Y2_optBound_foldl (yOp mode)
      (fun a b ha hb => Y2_optBound_yOp mode ha hb) vB l none (Or.inl rfl) (fun y _ => hvbound _))
  obtain ⟨T, S, hrun, hTb, hSb⟩ := Y2_K6.choose_spec yMemM (yBodyW mode c1 cp x0) (yOp mode)
    (fun _ => none) (Y2_xC bb vt) m ℓ d (memH I.G) tO SO SB (size Nb + 1) (fun _ => NR * (Tst + 1))
    vB hℓ1 hdc hO hbody (fun K _ => by
      have := Y2_optBound_size_log (hvbound K)
      omega) hc
  have hout : contFoldSpec m ℓ d (memH I.G) vB (yOp mode)
      ((fun _ : YC => (none : Option ℕ)) (Y2_xC bb vt)) = yAnswerM I mode bb := rfl
  have key : (yCoreW mode c1 cp x0).Runs (Y2_xC bb vt) T S (yAnswerM I mode bb) := by
    rw [← hout]
    exact Stepped.mapIn_runs hrun
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hTb
  obtain ⟨hL1, hDL, hmdL, hpowL⟩ := Y2_yLam_facts c' I mode
  have hCsl : Cs.length ≤ (dfsList m ℓ (memH I.G)).length := by
    rw [hCs]; unfold contsSpec
    rw [List.length_map]
    exact List.length_filter_le _ _
  -- time, in the old form with `κ + 1`, `ε + 1`
  have hNdQ : Nd ≤ Q := by omega
  have hts := Y2_tstep κ ε Nd Lm Q hL1 hNdQ
  have hTb' : T ≤ c6 * ((dfsList m ℓ (memH I.G)).length + 1) ^ 2 * (m + ℓ + d + 2) ^ c6 *
      (βm * (m + 2) ^ (2 * ℓ + 2) + 1) +
      c6 * (Cs.length * (NR * ((κ + 1) * (Lm * Q) ^ (ε + 1) + 3) + 1)) := by
    refine hTb.trans ?_
    gcongr
  have hywP : yw ≤ Pd := by
    rw [hPdv]; exact le_trans (Nat.le_succ yw) (Nat.le_mul_of_pos_left _ (by omega))
  have hnP : n ≤ Pd := by
    rw [hPdv]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hmS' : m ≤ Zt := by omega
  have hNRZt : NR ≤ Zt * Zt := hNRle.trans (Nat.mul_le_mul (by omega) (by omega))
  have hQZ : Q ≤ 50 * (Zt * Zt) := by
    have hZ2 : 2 ≤ Zt := by omega
    have hQ1 : (4 * n + m) * (6 * n + yw + 2) ≤ (5 * Zt) * (8 * Zt) :=
      Nat.mul_le_mul (by omega) (by omega)
    have : 2 * Zt ≤ Zt * Zt := Nat.mul_le_mul_right _ hZ2
    have e : 5 * Zt * (8 * Zt) = 40 * (Zt * Zt) := by ring
    omega
  have hTf := Y2_core_T c6 βm (κ + 1) (ε + 1) Lm Zt (dfsList m ℓ (memH I.G)).length Cs.length NR m ℓ
    d Q T hL1 (by omega) hDL hmdL hpowL hCsl hNRZt hQZ hTb'
  have hSf := Y2_core_S c6 βm (κ * 100 ^ ε + 200) (ε + 1) Z n m ℓ d sx SO SB (size Nb + 1) S
    (by omega) hnZ hmZ (by omega) (Y2_hEll_le n) (Y2_hD_le n) le_rfl hSBb hScb hSb
  exact ⟨T, S, key, hTf, hSf⟩

/-- **Y2.** The W-free machine of `thm:subset-cycles`: value `yAnswerM`, time as `yTopSM`,
space polynomial in `n + |input|`. -/
theorem yTopW_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ (mode : YMode) (b : ℕ) (I : VDigraph),
      I.WellFormed →
      ∃ T S : ℕ, (yTopW mode c1 cp x0).Runs (yInput mode b I) T S
          (optWord (yAnswerM I mode (yB mode b))) ∧
        T ≤ c * (yLam c' I mode ^ 2 * (I.G.n + I.G.W + (yInput mode b I).length + 2)) ^ e ∧
        S ≤ c * (I.G.n + (yInput mode b I).length + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', κ, ε, hcnt⟩ := countCoefW_runs c1 hc1 cp
  obtain ⟨βm, hmM⟩ := memHM_runs
  set c6 := Y2_K6.choose with hc6
  set E := 2 * c6 + 2 * βm + 2 * (ε + 1) + 6 with hE
  set CT := c6 * (βm + (κ + 1) * 50 ^ (ε + 1) + 5) with hCT
  set CS := c6 * (βm * 8 ^ βm + 300 ^ c6 + (κ * 100 ^ ε + 200) + 100) with hCS
  refine ⟨x0, hx0, c', hc', (CT + CS + 10) * 30 ^ E, 4 * E, ?_⟩
  intro mode b I hwf
  obtain ⟨vt, hvt, hdec, hsz⟩ := Y2_yDec_input mode b I
  subst hvt
  obtain ⟨Tc, Sc, hcore, hT, hS⟩ :=
    Y2_core_runs mode c1 cp x0 c' κ ε hcnt βm hmM (yB mode b) vt hwf
  have hpad := Y2_pad_runs (yB mode b, vt)
  have hrun := Stepped.mapOut_runs (f := optWord)
    (Stepped.mapIn_runs (f := yDec mode) (a := yInput mode b (toVDig vt))
      (by rw [hdec]; exact Stepped.bind_runs hpad hcore))
  have hpd := Y2_pad_poly (toVDig vt).G.n (toVDig vt).G.W (vwSum (toVDig vt))
    ((toVDig vt).G.n + (toVDig vt).G.W + (yInput mode b (toVDig vt)).length + 2) (by omega)
    (by omega) (Y2_vwSum_le _ hwf)
  have hPwv : wyPadLen (yB mode b, vt) = 6 * (toVDig vt).G.n + 2 := rfl
  have hPwle : wyPadLen (yB mode b, vt) ≤ yPadLen (yB mode b, vt) := by
    have : yPadLen (yB mode b, vt) = (6 * (toVDig vt).G.n + 2) * (yWT (yB mode b, vt) + 1) := rfl
    rw [this, hPwv]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hA := Y2_top_arith (yLam c' (toVDig vt) mode)
    ((toVDig vt).G.n + (toVDig vt).G.W + (yInput mode b (toVDig vt)).length + 2)
    (yPadLen (yB mode b, vt)) (size (yB mode b, vt)) Tc 0 CT CS E
    (yInput mode b (toVDig vt)).length
    (Y2_yLam_facts c' (toVDig vt) mode).1 (by omega) hpd hsz (by omega) (by omega) hT
    (Nat.zero_le _)
  have hpd' : wyPadLen (yB mode b, vt) ≤
      24 * ((toVDig vt).G.n + (yInput mode b (toVDig vt)).length + 2) ^ 4 := by
    rw [hPwv]
    set P := (toVDig vt).G.n + (yInput mode b (toVDig vt)).length + 2
    have h1 : P ≤ P ^ 4 := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hB := Y2_top_arith (yLam c' (toVDig vt) mode)
    ((toVDig vt).G.n + (yInput mode b (toVDig vt)).length + 2)
    (wyPadLen (yB mode b, vt)) (size (yB mode b, vt)) 0 Sc CT CS E
    (yInput mode b (toVDig vt)).length
    (Y2_yLam_facts c' (toVDig vt) mode).1 (by omega) hpd' hsz (by omega) (by omega)
    (Nat.zero_le _) hS
  refine ⟨_, _, hrun, ?_, hB.2⟩
  have := hA.1
  omega

end RingCSP.WFree
