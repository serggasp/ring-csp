module

public import RingCSP.WFree.WCount
public import RingCSP.ContSp.TMinSp

@[expose] public section

namespace RingCSP.WFree

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

private theorem T2_foldl_congr {α β : Type} (f g : α → β → α) (l : List β)
    (h : ∀ a, ∀ b ∈ l, f a b = g a b) (a : α) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [h a b List.mem_cons_self]
    exact ih (fun a b hb => h a b (List.mem_cons_of_mem _ hb)) _

private theorem T2_fold_value (G : Digraph) :
    (List.range (G.n * G.W + 1)).foldl (fun c y => firstStep c y (G.hamCount y)) none =
      firstNZ G.hamCounts := by
  rw [← firstStep_fold]
  have hl : G.hamCounts.length = G.n * G.W + 1 := by simp [Digraph.hamCounts]
  rw [hl]
  apply T2_foldl_congr
  intro a y hy
  have hy' := List.mem_range.1 hy
  simp [Digraph.hamCounts, List.getD_eq_getElem?_getD, hy']

private theorem T2_fold_bound (v : ℕ → ℕ) (k : ℕ) :
    ∀ w, (List.range k).foldl (fun c y => firstStep c y (v y)) none = some w → w < k := by
  induction k with
  | zero => intro w h; simp at h
  | succ k ih =>
    intro w h
    rw [List.range_succ, List.foldl_append] at h
    simp only [List.foldl_cons, List.foldl_nil, firstStep] at h
    split at h
    · cases h; omega
    · have := ih w h; omega

private theorem T2_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem T2_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem T2_size_succ (a : ℕ) : size (a + 1) ≤ size a + 1 := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have : a + 1 < 2 ^ (a.size + 1) := by rw [pow_succ]; omega
  have := Nat.size_le.2 this
  omega

private theorem T2_size_t (t : DigT) : size t = size t.1 + (size t.2.1 + size t.2.2) := by
  rw [show t = (t.1, t.2.1, t.2.2) from rfl]; rfl

private theorem T2_size_nW (t : DigT) : size (t.1 * t.2.1) ≤ size t := by
  have := T2_size_mul t.1 t.2.1
  have := T2_size_t t
  omega

private theorem T2_choiceLists_ne : ∀ (l : List (List ℕ)), (∀ o ∈ l, o ≠ []) → choiceLists l ≠ []
  | [], _ => by simp [choiceLists]
  | o :: os, h => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h o (List.mem_cons_self))
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _
      (T2_choiceLists_ne os (fun p hp => h p (List.mem_cons_of_mem _ hp)))
    intro hne
    have hmem : x :: c ∈ choiceLists (o :: os) := by
      simp only [choiceLists]
      exact List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨c, hc, rfl⟩⟩
    rw [hne] at hmem
    simp at hmem

private theorem T2_allLists_ne : ∀ (k B : ℕ), allLists k B ≠ []
  | 0, _ => by simp [allLists]
  | k + 1, B => by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (T2_allLists_ne k B)
    intro hne
    have hmem : 0 :: c ∈ allLists (k + 1) B := by
      simp only [allLists]
      exact List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega), List.mem_map.2 ⟨c, hc, rfl⟩⟩
    rw [hne] at hmem
    simp at hmem

private theorem T2_tBranches_ne (P : Digraph) : tBranches P ≠ [] := by
  have hl : ∀ o ∈ (highV P).map (outIdx P), o ≠ [] := by
    intro o ho
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ho
    unfold highV at hv
    have hv2 := (List.mem_filter.1 hv).2
    simp only [decide_eq_true_eq] at hv2
    intro hnil
    rw [hnil] at hv2
    simp at hv2
  intro h
  apply T2_choiceLists_ne _ hl
  unfold tBranches at h
  exact List.map_eq_nil_iff.1 h

private theorem T2_engLam_ge_one (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.ceil_pos.2 (by unfold TsqU; positivity)

private theorem T2_tCountLam_pos (c : ℝ) (P : Digraph) : 1 ≤ tCountLam c P := by
  obtain ⟨A0, hA0⟩ := List.exists_mem_of_ne_nil _ (T2_tBranches_ne P)
  obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ (T2_allLists_ne (tDelta P.n * tZ P.n * tZ P.n) P.n)
  have hterm : 1 ≤ (if P.n ≤ (restrictG P A0).arcs.length ∧
      GuessOK P.n (tDelta P.n) (tZ P.n) r0 then engLam c tEvE (tBCsp (restrictG P A0) r0) else 1) := by
    split_ifs
    · exact T2_engLam_ge_one _ _ _
    · exact le_refl _
  unfold tCountLam
  refine le_trans hterm (le_trans (List.le_sum_of_mem (List.mem_map.2 ⟨r0, hr0, rfl⟩))
    (List.le_sum_of_mem (List.mem_map.2 ⟨A0, hA0, rfl⟩)))

private theorem T2_rep_size (k : ℕ) : size (List.replicate k ()) ≤ 2 * k + 1 := by
  have := size_list_le' (List.replicate k ()) k 1 (by simp)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
  omega

/-- **T2.** The first degree with a nonzero count. -/
theorem firstNZW_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (firstNZW c1 cp x0).Runs (t, List.replicate (wPadLen t) ()) T S
          (firstNZ (toDig t).hamCounts) ∧
        T ≤ c * (tCountLam c' (padG (toDig t)) * (size t + t.1 * t.2.1 + 2)) ^ e ∧
        S ≤ c * (size t + t.1 + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', κ, ε, hcoef⟩ := countCoefW_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', (κ + 1) + (κ + 12), ε + 1, ?_⟩
  intro t hwf h2
  set σ := size t with hσ
  set N := t.1 * t.2.1 with hN
  set Λ := tCountLam c' (padG (toDig t)) with hΛ
  set X := σ + N + 2 with hX
  set Z := σ + t.1 + 2 with hZ
  set B0 := κ * (Λ * X) ^ ε with hB0
  set Sm := κ * Z ^ ε with hSm
  set a : TC := (t, List.replicate (wPadLen t) ()) with ha
  have hM : ∀ y < nDeg a, (countCoefW c1 cp x0).Runs (a, y) B0 Sm ((toDig t).hamCount y) := by
    intro y hy
    have hy' : y ≤ t.1 * t.2.1 := by
      have : nDeg a = t.1 * t.2.1 + 1 := rfl
      omega
    obtain ⟨T, S, hr, hT, hS⟩ := hcoef t hwf h2 y hy'
    exact Stepped.Runs.mono hr hT hS
  have hsN : size N ≤ σ := T2_size_nW t
  have hnD : nDeg a = N + 1 := rfl
  have hc : ∀ k ≤ nDeg a,
      size ((List.range k).foldl (fun c y => firstStep c y ((toDig t).hamCount y)) none) ≤ σ + 1 := by
    intro k hk
    have hk' : nDeg a = t.1 * t.2.1 + 1 := rfl
    cases h : (List.range k).foldl (fun c y => firstStep c y ((toDig t).hamCount y)) none with
    | none => simp
    | some w =>
      have hw := T2_fold_bound (fun y => (toDig t).hamCount y) k w h
      have : size w ≤ size N := T2_size_mono (by rw [hnD] at hk; omega)
      simp only [size_some]
      omega
  have hr := Stepped.foldRange_runs (N := nDeg) (M := countCoefW c1 cp x0) (g := firstStep)
    (c₀ := fun _ => none) (a := a) (fun _ => B0) (fun y => (toDig t).hamCount y) (σ + 1) Sm hM hc
  have hval : (List.range (nDeg a)).foldl (fun c y => firstStep c y ((toDig t).hamCount y)) none =
      firstNZ (toDig t).hamCounts := T2_fold_value (toDig t)
  rw [hval] at hr
  have hΛ1 : 1 ≤ Λ := T2_tCountLam_pos _ _
  have hX1 : 1 ≤ X := by omega
  have hY1 : 1 ≤ Λ * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNX : nDeg a ≤ Λ * X := by
    have : nDeg a = N + 1 := rfl
    have : X ≤ Λ * X := Nat.le_mul_of_pos_left X hΛ1
    omega
  have hZ1 : 1 ≤ Z := by omega
  refine ⟨_, _, hr, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hp : 1 ≤ (Λ * X) ^ ε := Nat.one_le_pow _ _ hY1
    have h1 : B0 + 1 ≤ (κ + 1) * (Λ * X) ^ ε := by rw [hB0]; nlinarith
    calc nDeg a * (B0 + 1) ≤ (Λ * X) * ((κ + 1) * (Λ * X) ^ ε) := Nat.mul_le_mul hNX h1
      _ = (κ + 1) * (Λ * X) ^ (ε + 1) := by ring
      _ ≤ ((κ + 1) + (κ + 12)) * (Λ * X) ^ (ε + 1) := Nat.mul_le_mul_right _ (by omega)
  · have hsa : size a = σ + size (List.replicate (wPadLen t) ()) := size_prod _
    have hrep := T2_rep_size (wPadLen t)
    have hwp : wPadLen t = 2 * t.1 + 2 := rfl
    have hsNd : size (nDeg a) ≤ σ + 1 := by
      have : nDeg a = N + 1 := rfl
      rw [this]; have := T2_size_succ N; omega
    have hZp : Z ≤ Z ^ (ε + 1) := by
      calc Z = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ (ε + 1) := Nat.pow_le_pow_right hZ1 (by omega)
    have hZe : Z ^ ε ≤ Z ^ (ε + 1) := Nat.pow_le_pow_right hZ1 (by omega)
    have h3 : κ * Z ^ ε ≤ κ * Z ^ (ε + 1) := Nat.mul_le_mul_left _ hZe
    have : size a + size (nDeg a) + (σ + 1 + Sm) + 1 ≤ 12 * Z + κ * Z ^ (ε + 1) := by
      rw [hSm]; omega
    calc size a + size (nDeg a) + (σ + 1 + Sm) + 1 ≤ 12 * Z + κ * Z ^ (ε + 1) := this
      _ ≤ (κ + 12) * Z ^ (ε + 1) := by nlinarith
      _ ≤ ((κ + 1) + (κ + 12)) * Z ^ (ε + 1) := Nat.mul_le_mul_right _ (by omega)

private theorem T2_optMin_none_left (b : Option ℕ) : optMin none b = b := rfl

private theorem T2_optMin_none_right (a : Option ℕ) : optMin a none = a := by
  cases a <;> rfl

private theorem T2_optMin_assoc (a b c : Option ℕ) :
    optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, min_assoc]

private theorem T2_foldl_optMin (l : List ℕ) (v : ℕ → Option ℕ) (b : Option ℕ) :
    l.foldl (fun acc i => optMin acc (v i)) b =
      optMin b (l.foldl (fun acc i => optMin acc (v i)) none) := by
  induction l generalizing b with
  | nil => simp [T2_optMin_none_right]
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (optMin b (v i)), ih (optMin none (v i)),
      T2_optMin_none_left, ← T2_optMin_assoc]

/-- An option value bounded by `N` (or none). -/
private def T2_OptBound (N : ℕ) (o : Option ℕ) : Prop := o = none ∨ ∃ v, v ≤ N ∧ o = some v

private theorem T2_optBound_min {N : ℕ} {a b : Option ℕ} (ha : T2_OptBound N a)
    (hb : T2_OptBound N b) : T2_OptBound N (optMin a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨min v w, le_trans (min_le_left _ _) hv, rfl⟩

private theorem T2_foldl_optBound {α : Type} (N : ℕ) (l : List α) (v : α → Option ℕ)
    (hv : ∀ i, T2_OptBound N (v i)) (b : Option ℕ) (hb : T2_OptBound N b) :
    T2_OptBound N (l.foldl (fun acc i => optMin acc (v i)) b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons i l ih => exact ih _ (T2_optBound_min hb (hv i))

private theorem T2_optBound_size {N : ℕ} {o : Option ℕ} (h : T2_OptBound N o) :
    size o ≤ size N + 1 := by
  rcases h with rfl | ⟨v, hv, rfl⟩
  · simp
  · simp only [size_some]
    have := T2_size_mono hv
    omega

private theorem T2_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem T2_size_le_size_of_mem {α : Type} [HasSize α] (l : List α) (a : α) (h : a ∈ l) :
    size a ≤ size l := by
  rw [size_list]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) h)
  omega

private theorem T2_firstNZ_bound (H : Digraph) :
    T2_OptBound (H.n * H.W) (firstNZ (tspCountL H)) := by
  unfold firstNZ
  have hl : (tspCountL H).length ≤ H.n * H.W + 1 := by
    unfold tspCountL; rw [List.length_take]; exact min_le_left _ _
  cases hh : (tspCountL H).findIdx? (· ≠ 0) with
  | none => exact Or.inl rfl
  | some i =>
    right
    refine ⟨i, ?_, rfl⟩
    obtain ⟨hi, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hh
    omega

private theorem T2_restr_size (t : DigT) (A : Finset ℕ) :
    size (ofDig (restrictG (toDig t) A)) ≤ (size t + 2) ^ 2 := by
  have hσ := T2_size_t t
  have hsa : size t.2.2 ≤ size t := by omega
  have hk : (restrictG (toDig t) A).arcs.length ≤ t.2.2.length := by
    unfold restrictG
    simp only [toDig, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have helem : ∀ a ∈ (restrictG (toDig t) A).arcs, size a ≤ size t.2.2 := by
    intro a ha
    unfold restrictG at ha
    simp only [toDig, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := ha
    rw [List.getD_eq_getElem _ _ hi]
    exact T2_size_le_size_of_mem _ _ (List.getElem_mem _)
  have harcs : size (restrictG (toDig t) A).arcs ≤
      t.2.2.length * (size t.2.2 + 1) + 1 :=
    size_list_le' _ _ _ hk helem
  have hlen : t.2.2.length ≤ size t.2.2 := T2_length_le_size _
  have hsz : size (ofDig (restrictG (toDig t) A)) =
      size t.1 + (size t.2.1 + size (restrictG (toDig t) A).arcs) := rfl
  rw [hsz]
  nlinarith

/-- The body on one container (any listing `L`). -/
private theorem T2_body_runs (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (firstNZW c1 cp x0).Runs (t, List.replicate (wPadLen t) ()) T S
          (firstNZ (toDig t).hamCounts) ∧
        T ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + t.1 * t.2.1 + 2)) ^ ε ∧
        S ≤ κ * (size t + t.1 + 2) ^ ε)
    (t : DigT) (hWF : (toDig t).WellFormed) (h2 : 2 ≤ t.1) (L : List ℕ) (M Q Qs : ℕ)
    (hM : ∀ i < t.2.2.length,
      tCountLam c' (padG (restrictG (toDig t) (insert i L.toFinset))) ≤ M)
    (hQ : (size t + 2) ^ 2 + t.1 * t.2.1 + 2 ≤ Q) (hQs : (size t + 2) ^ 2 + t.1 + 2 ≤ Qs) :
    (tBodyW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), L)
        (t.2.2.length * (κ * (M * Q) ^ ε + 1))
        (size (((t, List.replicate (wPadLen t) ()), L) : MQ) + (t.2.2.length + 1) +
          ((size t + 1) + κ * Qs ^ ε) + 1)
        ((List.range t.2.2.length).foldl
          (fun acc i => optMin acc
            (firstNZ (tspCountL (restrictG (toDig t) (insert i L.toFinset))))) none) := by
  set B0 := κ * (M * Q) ^ ε with hB0
  set Bs := κ * Qs ^ ε with hBs
  have hstep : ∀ y < t.2.2.length,
      (Stepped.mapIn restrictCtx (firstNZW c1 cp x0)).Runs
        (((t, List.replicate (wPadLen t) ()), L), y) B0 Bs
        (firstNZ (tspCountL (restrictG (toDig t) (insert y L.toFinset)))) := by
    intro y hy
    have hWFy : (toDig (ofDig (restrictG (toDig t) (insert y L.toFinset)))).WellFormed :=
      (restrictG_wellFormed (toDig t) hWF _).1
    have h2y : 2 ≤ (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 := h2
    obtain ⟨T, S, hr, hT, hS⟩ := hcnt _ hWFy h2y
    have hsz := T2_restr_size t (insert y L.toFinset)
    have hQy : size (ofDig (restrictG (toDig t) (insert y L.toFinset))) +
        (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 *
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).2.1 + 2 ≤ Q := by
      have : (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 *
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).2.1 = t.1 * t.2.1 := rfl
      rw [this]
      omega
    have hQsy : size (ofDig (restrictG (toDig t) (insert y L.toFinset))) +
        (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 + 2 ≤ Qs := by
      have : (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 = t.1 := rfl
      rw [this]
      omega
    have hboundT : κ * (tCountLam c' (padG (toDig (ofDig (restrictG (toDig t)
        (insert y L.toFinset))))) *
        (size (ofDig (restrictG (toDig t) (insert y L.toFinset))) +
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 *
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).2.1 + 2)) ^ ε ≤ B0 := by
      rw [hB0]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      exact Nat.mul_le_mul (hM y hy) hQy
    have hboundS : κ * (size (ofDig (restrictG (toDig t) (insert y L.toFinset))) +
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 + 2) ^ ε ≤ Bs := by
      rw [hBs]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQsy _)
    have hval : firstNZ (toDig (ofDig (restrictG (toDig t) (insert y L.toFinset)))).hamCounts =
        firstNZ (tspCountL (restrictG (toDig t) (insert y L.toFinset))) := by
      rw [tspCountL_eq _ ((restrictG_wellFormed (toDig t) hWF _).1) h2]
      rfl
    rw [hval] at hr
    have hrun := Stepped.mapIn_runs (f := restrictCtx)
      (a := (((t, List.replicate (wPadLen t) ()), L), y)) hr
    exact Stepped.Runs.mono hrun (le_trans hT hboundT) (le_trans hS hboundS)
  have hv : ∀ i, T2_OptBound (t.1 * t.2.1)
      (firstNZ (tspCountL (restrictG (toDig t) (insert i L.toFinset)))) :=
    fun i => T2_firstNZ_bound (restrictG (toDig t) (insert i L.toFinset))
  have hsN := T2_size_nW t
  have hc : ∀ k ≤ t.2.2.length,
      size ((List.range k).foldl (fun acc i => optMin acc
        (firstNZ (tspCountL (restrictG (toDig t) (insert i L.toFinset))))) none) ≤
        size t + 1 := by
    intro k _
    have := T2_optBound_size (T2_foldl_optBound (t.1 * t.2.1) (List.range k) _ hv none
      (Or.inl rfl))
    omega
  have hrun := Stepped.foldRange_runs (N := fun q : MQ => (mG q).arcs.length)
    (M := Stepped.mapIn restrictCtx (firstNZW c1 cp x0))
    (g := fun acc _ v => optMin acc v) (c₀ := fun _ => none)
    (a := ((t, List.replicate (wPadLen t) ()), L)) (fun _ => B0)
    (fun y => firstNZ (tspCountL (restrictG (toDig t) (insert y L.toFinset))))
    (size t + 1) Bs (fun y hy => hstep y hy) hc
  unfold tBodyW
  refine Stepped.Runs.mono hrun ?_ ?_
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_refl _)
  · have hNs : size ((mG (((t, List.replicate (wPadLen t) ()), L) : MQ)).arcs.length) ≤
        t.2.2.length + 1 := size_nat_le' _
    omega

private theorem T2_le_tMinLam (c : ℝ) (G : Digraph) (K : Finset ℕ)
    (hK : K ∈ contsSpec G.arcs.length (hEll G.n) (hD G.n) (memH G)) (i : ℕ)
    (hi : i < G.arcs.length) :
    tCountLam c (padG (restrictG G (insert i K))) ≤ tMinLam c G := by
  unfold tMinLam
  have h1 : tCountLam c (padG (restrictG G (insert i K))) ≤
      ((List.range G.arcs.length).map fun i => tCountLam c (padG (restrictG G (insert i K)))).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have h2 : ((List.range G.arcs.length).map fun i =>
      tCountLam c (padG (restrictG G (insert i K)))).sum ≤
      (List.map (fun K => ((List.range G.arcs.length).map fun i =>
        tCountLam c (padG (restrictG G (insert i K)))).sum)
        (contsSpec G.arcs.length (hEll G.n) (hD G.n) (memH G))).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨K, hK, rfl⟩)
  omega

private theorem T2_tMinLam_facts (c : ℝ) (G : Digraph) :
    1 ≤ tMinLam c G ∧ (dfsList G.arcs.length (hEll G.n) (memH G)).length + 1 ≤ tMinLam c G ∧
    G.arcs.length + hEll G.n + hD G.n + 2 ≤ tMinLam c G ∧
    (G.arcs.length + 2) ^ (2 * hEll G.n + 2) ≤ tMinLam c G := by
  have hP : ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) ≤
      tMinLam c G := by
    unfold tMinLam
    exact Nat.le_add_right _ _
  have hq : 1 ≤ ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hr : 1 ≤ G.arcs.length + hEll G.n + hD G.n + 2 := by omega
  have hs : 1 ≤ (dfsList G.arcs.length (hEll G.n) (memH G)).length + 1 := by omega
  have hpw : 1 ≤ (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := Nat.one_le_pow _ _ (by omega)
  have hA : G.arcs.length + hEll G.n + hD G.n + 2 ≤
      ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    nlinarith
  have hB : (dfsList G.arcs.length (hEll G.n) (memH G)).length + 1 ≤
      ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    nlinarith
  have hC : (G.arcs.length + 2) ^ (2 * hEll G.n + 2) ≤
      ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    nlinarith
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem T2_contsSpec_sub (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem)
    (hℓ : 1 ≤ ℓ) (K : Finset ℕ) (hK : K ∈ contsSpec u ℓ d mem) : ∀ x ∈ K, x < u := by
  rw [← contsL_dfs u ℓ d mem hdc hℓ] at hK
  obtain ⟨K', hK', rfl⟩ := List.mem_map.1 hK
  intro x hx
  exact contsL_lt u ℓ d _ K' hK' x (List.mem_toFinset.1 hx)

private theorem T2_value (G : Digraph) :
    contFoldSpec G.arcs.length (hEll G.n) (hD G.n) (memH G)
      (fun K => (List.range G.arcs.length).foldl
        (fun acc i => optMin acc (firstNZ (tspCountL (restrictG G (insert i K))))) none)
      optMin none = tspMinL G := by
  have hfun : memHOracle G = memH G := funext (memHOracle_eq G)
  unfold contFoldSpec tspMinL
  rw [hfun, List.foldl_flatMap]
  congr 1
  funext a K
  rw [List.foldl_map]
  exact (T2_foldl_optMin _ (fun i => firstNZ (tspCountL (restrictG G (insert i K)))) a).symm

private theorem T2_pow_le {W : ℕ} (hW : 1 ≤ W) {a b : ℕ} (h : a ≤ b) : W ^ a ≤ W ^ b :=
  Nat.pow_le_pow_right hW h

private theorem T2_Q_le (σ P : ℕ) : (σ + 2) ^ 2 + P + 2 ≤ 2 * (σ + P + 2) ^ 2 := by
  have h1 : (σ + 2) ^ 2 ≤ (σ + P + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : σ + P + 2 ≤ (σ + P + 2) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The space arithmetic. -/
private theorem T2_space_arith (αk βm κ ε Z SX m ℓ d nW Q : ℕ) (hZ : 1 ≤ Z)
    (hSX : SX ≤ 2 * Z) (hm : m ≤ Z) (hℓ : ℓ ≤ Z) (hd : d ≤ 72 * Z ^ 2) (hnW : nW ≤ Z ^ 2)
    (hQ : Q ≤ 2 * Z ^ 2) :
    αk * (SX + βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm +
        (SX + (m * (m + 1) + 1) + (m + 1) + ((nW + 2) + κ * Q ^ ε) + 1) + (nW + 2) +
        (m + ℓ + d + 2) ^ αk) ≤
      αk * (10 + βm + κ) * 100 ^ (βm + ε + αk + 1) * Z ^ (2 * (βm + ε + αk + 1)) := by
  set W := 100 * Z ^ 2 with hWdef
  set E := βm + ε + αk + 1 with hE
  have hZ2 : Z ≤ Z ^ 2 := by nlinarith
  have hW1 : 1 ≤ W := by nlinarith
  have hWE : W ^ E = 100 ^ E * Z ^ (2 * E) := by rw [hWdef, mul_pow, ← pow_mul]
  have hb1 : SX + (ℓ * (m + 1) + 1) + 2 ≤ W := by nlinarith
  have hb2 : m + ℓ + d + 2 ≤ W := by nlinarith
  have hb3 : Q ≤ W := by nlinarith
  have hb4 : SX + (m * (m + 1) + 1) + (m + 1) + (nW + 2) + 1 + (nW + 2) + SX ≤ 9 * W := by
    nlinarith
  have hWW : W ≤ W ^ E := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ E := T2_pow_le hW1 (by omega)
  have t1 : βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm ≤ βm * W ^ E :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hb1 _).trans (T2_pow_le hW1 (by omega)))
  have t2 : κ * Q ^ ε ≤ κ * W ^ E :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hb3 _).trans (T2_pow_le hW1 (by omega)))
  have t3 : (m + ℓ + d + 2) ^ αk ≤ W ^ E :=
    (Nat.pow_le_pow_left hb2 _).trans (T2_pow_le hW1 (by omega))
  have hin : SX + βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm +
        (SX + (m * (m + 1) + 1) + (m + 1) + ((nW + 2) + κ * Q ^ ε) + 1) + (nW + 2) +
        (m + ℓ + d + 2) ^ αk ≤ (10 + βm + κ) * W ^ E := by
    have e : (10 + βm + κ) * W ^ E = 10 * W ^ E + βm * W ^ E + κ * W ^ E := by ring
    rw [e]
    have : 9 * W ≤ 9 * W ^ E := Nat.mul_le_mul_left _ hWW
    linarith
  calc _ ≤ αk * ((10 + βm + κ) * W ^ E) := Nat.mul_le_mul_left _ hin
    _ = αk * (10 + βm + κ) * 100 ^ E * Z ^ (2 * E) := by rw [hWE]; ring

/-- The time arithmetic. -/
private theorem T2_time_arith (αk βm κ ε V D m ℓ d tO Ln B0 : ℕ) (hV : 1 ≤ V)
    (hD : D + 1 ≤ V) (hmd : m + ℓ + d + 2 ≤ V) (htO : tO ≤ βm * V) (hL : Ln ≤ V) (hm : m ≤ V)
    (hB0 : B0 ≤ κ * 2 ^ ε * V ^ (2 * ε)) :
    αk * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1) + αk * (Ln * (m * (B0 + 1) + 1)) ≤
      (αk * (βm + 1) + αk * (κ * 2 ^ ε + 2)) * V ^ (αk + 2 * ε + 3) := by
  set E := αk + 2 * ε + 3
  have h1 : αk * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1) ≤
      αk * (βm + 1) * V ^ E := by
    have hp : (D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1) ≤ V ^ 2 * V ^ αk * ((βm + 1) * V) := by
      gcongr; nlinarith
    have e : V ^ 2 * V ^ αk * ((βm + 1) * V) = (βm + 1) * V ^ (αk + 3) := by ring
    have hle : V ^ (αk + 3) ≤ V ^ E := T2_pow_le hV (by omega)
    calc αk * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1)
        = αk * ((D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1)) := by ring
      _ ≤ αk * ((βm + 1) * V ^ (αk + 3)) := by rw [← e]; exact Nat.mul_le_mul_left _ hp
      _ ≤ αk * ((βm + 1) * V ^ E) := by gcongr
      _ = αk * (βm + 1) * V ^ E := by ring
  have h2 : Ln * (m * (B0 + 1) + 1) ≤ (κ * 2 ^ ε + 2) * V ^ E := by
    have hp1 : 1 ≤ V ^ (2 * ε) := Nat.one_le_pow _ _ hV
    have hB : B0 + 1 ≤ (κ * 2 ^ ε + 1) * V ^ (2 * ε) := by nlinarith
    have hmB : m * (B0 + 1) + 1 ≤ (κ * 2 ^ ε + 2) * V ^ (2 * ε + 1) := by
      have h := Nat.mul_le_mul hm hB
      have e : V * ((κ * 2 ^ ε + 1) * V ^ (2 * ε)) = (κ * 2 ^ ε + 1) * V ^ (2 * ε + 1) := by ring
      have hp2 : 1 ≤ V ^ (2 * ε + 1) := Nat.one_le_pow _ _ hV
      nlinarith
    have h := Nat.mul_le_mul hL hmB
    have e : V * ((κ * 2 ^ ε + 2) * V ^ (2 * ε + 1)) = (κ * 2 ^ ε + 2) * V ^ (2 * ε + 2) := by ring
    have hle : V ^ (2 * ε + 2) ≤ V ^ E := T2_pow_le hV (by omega)
    calc Ln * (m * (B0 + 1) + 1) ≤ (κ * 2 ^ ε + 2) * V ^ (2 * ε + 2) := by omega
      _ ≤ (κ * 2 ^ ε + 2) * V ^ E := Nat.mul_le_mul_left _ hle
  have h2' := Nat.mul_le_mul_left αk h2
  calc _ ≤ αk * (βm + 1) * V ^ E + αk * ((κ * 2 ^ ε + 2) * V ^ E) := by omega
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **T2.** The W-free minimisation core computes `tspMinL`. -/
theorem minCoreW_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (minCoreW c1 cp x0).Runs (t, List.replicate (wPadLen t) ()) T S
          (tspMinL (toDig t)) ∧
        T ≤ c * (tMinLam c' (toDig t) ^ 2 * (size t + t.1 * t.2.1 + 2)) ^ e ∧
        S ≤ c * (size t + t.1 + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', κ, ε, hcnt⟩ := firstNZW_runs c1 hc1 cp
  obtain ⟨αk, hK⟩ := contFoldSM_runs
  obtain ⟨βm, hmM⟩ := memHM_runs
  refine ⟨x0, hx0, c', hc', (αk * (βm + 1) + αk * (κ * 2 ^ ε + 2)) +
    αk * (10 + βm + κ) * 100 ^ (βm + ε + αk + 1) * 2 ^ (2 * (βm + ε + αk + 1)),
    (αk + 2 * ε + 3) + 2 * (βm + ε + αk + 1), ?_⟩
  intro t hWF h2
  have hℓ : 1 ≤ hEll t.1 := by unfold hEll; exact Nat.le_add_left 1 _
  have hF := T2_tMinLam_facts c' (toDig t)
  rw [show (toDig t).arcs.length = t.2.2.length from rfl, show (toDig t).n = t.1 from rfl] at hF
  obtain ⟨hM1, hDM, hmdM, hpowM⟩ := hF
  have hdc : DownClosed t.2.2.length (memH (toDig t)) := memH_downClosed (toDig t) hWF
  have hPdef : wPadLen t = 2 * t.1 + 2 := rfl
  have hσdef : size (t, List.replicate (wPadLen t) ()) =
      size t + size (List.replicate (wPadLen t) ()) := size_prod _
  have hrep : size (List.replicate (wPadLen t) ()) ≤ 2 * wPadLen t + 1 := T2_rep_size _
  have hmσ : t.2.2.length ≤ size t := by
    have h1 := T2_length_le_size t.2.2
    have h2 := T2_size_t t
    omega
  have hℓn : hEll t.1 ≤ t.1 + 1 := by unfold hEll; have := Nat.div_le_self t.1 (hLog t.1 ^ 2); omega
  have hdn : hD t.1 ≤ 72 * (t.1 + 1) ^ 2 := by
    unfold hD
    have := Nat.div_le_self t.1 (hEll t.1)
    have : (t.1 / hEll t.1 + 1) ^ 2 ≤ (t.1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hsN := T2_size_nW t
  -- the abbreviations
  set M := tMinLam c' (toDig t) with hMdef
  set D := (dfsList t.2.2.length (hEll t.1) (memH (toDig t))).length with hDdef
  set m := t.2.2.length with hmdef
  set ℓ := hEll t.1 with hℓdef
  set d := hD t.1 with hddef
  set σ := size t with hσdef'
  set nW := t.1 * t.2.1 with hnWdef
  set P := wPadLen t with hPdef'
  set Z := σ + P + 2 with hZdef
  set Zs := σ + t.1 + 2 with hZsdef
  set Zt := σ + nW + 2 with hZtdef
  set V := M ^ 2 * Zt with hVdef
  set Q := (σ + 2) ^ 2 + nW + 2 with hQdef
  set Qs := (σ + 2) ^ 2 + P + 2 with hQsdef
  set B0 := κ * (M * Q) ^ ε with hB0def
  set SX := size (t, List.replicate P ()) with hSXdef
  have hZ1 : 1 ≤ Z := by omega
  have hZt1 : 1 ≤ Zt := by omega
  have hMM : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left M hM1
  have hV1 : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMZ : M * Zt ≤ V := by rw [hVdef]; exact Nat.mul_le_mul_right _ hMM
  have hMV : M ≤ V := le_trans (Nat.le_mul_of_pos_right M hZt1) hMZ
  have hZV : Zt ≤ V := le_trans (Nat.le_mul_of_pos_left Zt hM1) hMZ
  have hSX : SX ≤ 2 * Z := by omega
  have hmZ : m ≤ Z := by omega
  have hnZ : t.1 + 1 ≤ Z := by omega
  have hℓZ : ℓ ≤ Z := by omega
  have hdZ : d ≤ 72 * Z ^ 2 := le_trans hdn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnZ 2))
  have hσZ : σ ≤ Z ^ 2 := by
    have : Z ≤ Z ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hZ1
    omega
  have hQ2 : Q ≤ 2 * Zt ^ 2 := T2_Q_le σ nW
  have hQs2 : Qs ≤ 2 * Z ^ 2 := T2_Q_le σ P
  have hMQ : M * Q ≤ 2 * V ^ 2 := by
    calc M * Q ≤ M * (2 * Zt ^ 2) := Nat.mul_le_mul_left _ hQ2
      _ = 2 * ((M * Zt) * Zt) := by ring
      _ ≤ 2 * (V * V) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hMZ hZV)
      _ = 2 * V ^ 2 := by ring
  have hB0 : B0 ≤ κ * 2 ^ ε * V ^ (2 * ε) := by
    have h1 : (M * Q) ^ ε ≤ (2 * V ^ 2) ^ ε := Nat.pow_le_pow_left hMQ ε
    have h2' : (2 * V ^ 2) ^ ε = 2 ^ ε * V ^ (2 * ε) := by rw [mul_pow, ← pow_mul]
    rw [hB0def]
    calc κ * (M * Q) ^ ε ≤ κ * (2 ^ ε * V ^ (2 * ε)) := by
          rw [← h2']; exact Nat.mul_le_mul_left _ h1
      _ = κ * 2 ^ ε * V ^ (2 * ε) := by ring
  -- the per-container body
  set vB : Finset ℕ → Option ℕ := fun K => (List.range m).foldl
    (fun acc i => optMin acc (firstNZ (tspCountL (restrictG (toDig t) (insert i K))))) none
    with hvBdef
  have hB : ∀ K ∈ contsSpec m ℓ d (memH (toDig t)), ∀ L : List ℕ, L.Nodup → L.toFinset = K →
      (tBodyW c1 cp x0).Runs ((t, List.replicate P ()), L) (m * (B0 + 1))
        (SX + (m * (m + 1) + 1) + (m + 1) + ((σ + 2) + κ * Qs ^ ε) + 1) (vB K) := by
    intro K hK L hnd hLK
    have hsub := T2_contsSpec_sub m ℓ d _ hdc hℓ K hK
    have hLlen : L.length ≤ m := by
      rw [← List.toFinset_card_of_nodup hnd, hLK]
      calc K.card ≤ (Finset.range m).card :=
            Finset.card_le_card (fun x hx => Finset.mem_range.2 (hsub x hx))
        _ = m := Finset.card_range m
    have hLs : size L ≤ m * (m + 1) + 1 :=
      size_list_le' L m m hLlen (fun x hx => size_nat_le (hsub x (hLK ▸ List.mem_toFinset.2 hx)))
    have hM' : ∀ i < m, tCountLam c' (padG (restrictG (toDig t) (insert i L.toFinset))) ≤ M := by
      intro i hi
      rw [hLK]
      exact T2_le_tMinLam c' (toDig t) K hK i hi
    have hr : (tBodyW c1 cp x0).Runs ((t, List.replicate P ()), L) (m * (B0 + 1))
        (SX + size L + (m + 1) + ((σ + 1) + κ * Qs ^ ε) + 1) (vB L.toFinset) :=
      T2_body_runs c1 cp x0 c' κ ε hcnt t hWF h2 L M Q Qs hM' le_rfl
        (by show (σ + 2) ^ 2 + t.1 + 2 ≤ (σ + 2) ^ 2 + P + 2; omega)
    rw [hLK] at hr
    refine Stepped.Runs.mono hr le_rfl ?_
    omega
  have hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < m) →
      memHM.Runs ((t, List.replicate P ()), q) (βm * (m + 2) ^ (2 * ℓ + 2))
        (βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm) (memH (toDig t) q.toFinset) := by
    intro q hql hqy
    obtain ⟨T', S', hr, hT', hS'⟩ := hmM (t, List.replicate P ()) q hWF (fun i hi => hqy i hi)
    rw [memHB_eq] at hr
    have hq := size_list_le' q ℓ m hql (fun y hy => size_nat_le (hqy y hy))
    refine Stepped.Runs.mono hr ?_ ?_
    · exact le_trans hT' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact le_trans hS' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hvb : ∀ K, T2_OptBound nW (vB K) := fun K =>
    T2_foldl_optBound _ (List.range m) _
      (fun i => T2_firstNZ_bound (restrictG (toDig t) (insert i K))) none (Or.inl rfl)
  have hc : ∀ l, l <+: contsSpec m ℓ d (memH (toDig t)) →
      size (l.foldl (fun a K => optMin a (vB K)) none) ≤ σ + 2 := by
    intro l _
    have := T2_optBound_size (T2_foldl_optBound _ l vB hvb none (Or.inl rfl))
    omega
  have hvS : ∀ K ∈ contsSpec m ℓ d (memH (toDig t)),
      size (vB K) ≤ SX + (m * (m + 1) + 1) + (m + 1) + ((σ + 2) + κ * Qs ^ ε) + 1 := by
    intro K _
    have := T2_optBound_size (hvb K)
    omega
  obtain ⟨T, S, hrun, hTb, hSb⟩ := hK memHM (tBodyW c1 cp x0) optMin (fun _ => none)
    (t, List.replicate P ()) m ℓ d (memH (toDig t)) (βm * (m + 2) ^ (2 * ℓ + 2))
    (βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm)
    (SX + (m * (m + 1) + 1) + (m + 1) + ((σ + 2) + κ * Qs ^ ε) + 1) (σ + 2)
    (fun _ => m * (B0 + 1)) vB hℓ hdc hO hB hvS hc
  have key : (minCoreW c1 cp x0).Runs (t, List.replicate P ()) T S (tspMinL (toDig t)) := by
    rw [← T2_value (toDig t)]
    exact Stepped.mapIn_runs hrun
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hTb
  have hLn : (contsSpec m ℓ d (memH (toDig t))).length ≤ D := by
    unfold contsSpec
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hmV : m ≤ V := by omega
  have hA := T2_time_arith αk βm κ ε V D m ℓ d (βm * (m + 2) ^ (2 * ℓ + 2))
    (contsSpec m ℓ d (memH (toDig t))).length B0 hV1 (hDM.trans hMV) (hmdM.trans hMV)
    (Nat.mul_le_mul_left _ (hpowM.trans hMV)) (by omega) hmV hB0
  have hS := T2_space_arith αk βm κ ε Z SX m ℓ d σ Qs hZ1 hSX hmZ hℓZ hdZ hσZ hQs2
  have hZZs : Z ≤ 2 * Zs := by omega
  have hZs1 : 1 ≤ Zs := by omega
  refine ⟨T, S, key, ?_, ?_⟩
  · calc T ≤ _ := hTb
      _ ≤ _ := hA
      _ ≤ ((αk * (βm + 1) + αk * (κ * 2 ^ ε + 2)) +
            αk * (10 + βm + κ) * 100 ^ (βm + ε + αk + 1) * 2 ^ (2 * (βm + ε + αk + 1))) *
            V ^ ((αk + 2 * ε + 3) + 2 * (βm + ε + αk + 1)) :=
          Nat.mul_le_mul (Nat.le_add_right _ _) (T2_pow_le hV1 (by omega))
  · set E := 2 * (βm + ε + αk + 1) with hE
    set Cs := αk * (10 + βm + κ) * 100 ^ (βm + ε + αk + 1) with hCs
    have hZE : Z ^ E ≤ 2 ^ E * Zs ^ E := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hZZs E
    calc S ≤ _ := hSb
      _ ≤ _ := hS
      _ ≤ Cs * (2 ^ E * Zs ^ E) := Nat.mul_le_mul_left _ hZE
      _ = Cs * 2 ^ E * Zs ^ E := by ring
      _ ≤ ((αk * (βm + 1) + αk * (κ * 2 ^ ε + 2)) + Cs * 2 ^ E) *
            Zs ^ ((αk + 2 * ε + 3) + E) :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (T2_pow_le hZs1 (by omega))

end RingCSP.WFree
