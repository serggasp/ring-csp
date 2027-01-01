module

public import RingCSP.Cont.SCMDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork

private theorem scdp_optMin_le {B : ℕ} {a b : Option ℕ} (ha : ∀ v, a = some v → v ≤ B)
    (hb : ∀ v, b = some v → v ≤ B) : ∀ v, optMin a b = some v → v ≤ B := by
  intro v h
  cases a with
  | none => exact hb v (by simpa [optMin] using h)
  | some a =>
    cases b with
    | none => exact ha v (by simpa [optMin] using h)
    | some b =>
      simp only [optMin, Option.some.injEq] at h
      subst h
      exact le_trans (min_le_left _ _) (ha a rfl)

private theorem scdp_foldl_le {B : ℕ} {α : Type} (f : α → Option ℕ) : ∀ (L : List α) (acc : Option ℕ),
    (∀ x ∈ L, ∀ v, f x = some v → v ≤ B) → (∀ v, acc = some v → v ≤ B) →
    ∀ v, (L.foldl (fun acc x => optMin acc (f x)) acc) = some v → v ≤ B
  | [], _, _, hacc => hacc
  | x :: L, _, hf, hacc => fun v h =>
    scdp_foldl_le f L _ (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (scdp_optMin_le hacc (hf x (List.mem_cons_self))) v h

private theorem scdp_wt_le (I : SCInst) (hw : ∀ w ∈ I.wt, w ≤ I.W) (i : ℕ) : I.wtOf i ≤ I.W := by
  unfold SCInst.wtOf
  rw [List.getD_eq_getElem?_getD]
  cases h : I.wt[i]? with
  | none => simp
  | some w =>
    simp only [Option.getD_some]
    exact hw w (List.mem_of_getElem? h)

/-- A DP entry at `X` is at most `X * W`. -/
private theorem scdp_step_le (I : SCInst) (hw : ∀ w ∈ I.wt, w ≤ I.W) (tab : List (Option ℕ))
    (htab : ∀ X v, tab.getD X none = some v → v ≤ X * I.W) (X : ℕ) :
    ∀ v, dpStep I tab X = some v → v ≤ X * I.W := by
  intro v h
  unfold dpStep at h
  split_ifs at h with hX
  · obtain rfl := Option.some.inj h
    simp [hX]
  · apply scdp_foldl_le _ _ none _ (by simp) v h
    intro i hi w hw'
    simp only [List.mem_filter, decide_eq_true_eq, ne_eq] at hi
    obtain ⟨-, hy⟩ := hi
    have hy1 : 1 ≤ X &&& setMask (I.setOf i) := Nat.one_le_iff_ne_zero.mpr hy
    have hyX : X &&& setMask (I.setOf i) ≤ X := Nat.and_le_left
    generalize hq : tab.getD (X - (X &&& setMask (I.setOf i))) none = o at hw'
    cases o with
    | none => simp at hw'
    | some u =>
      simp only [Option.map_some, Option.some.injEq] at hw'
      subst hw'
      have hu := htab _ u hq
      have hwt := scdp_wt_le I hw i
      obtain ⟨k, rfl⟩ : ∃ k, X = k + 1 := ⟨X - 1, by omega⟩
      have h2 : k + 1 - (k + 1 &&& setMask (I.setOf i)) ≤ k := by omega
      have h3 : (k + 1 - (k + 1 &&& setMask (I.setOf i))) * I.W ≤ k * I.W :=
        Nat.mul_le_mul_right _ h2
      have h4 : (k + 1) * I.W = k * I.W + I.W := by ring
      linarith

private theorem scdp_table (I : SCInst) (hw : ∀ w ∈ I.wt, w ≤ I.W) : ∀ k : ℕ,
    ((List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) []).length = k ∧
    ∀ X v, ((List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) []).getD X none = some v →
      v ≤ X * I.W
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hl, hI⟩ := scdp_table I hw k
    rw [List.range_succ, List.foldl_concat]
    refine ⟨by rw [List.length_append, hl]; simp, ?_⟩
    intro X v h
    rcases lt_trichotomy X k with hXk | rfl | hXk
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact hXk)] at h
      exact hI X v h
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self, List.getD_cons_zero] at h
      exact scdp_step_le I hw _ hI X v h
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl] at h
      obtain ⟨j, hj⟩ : ∃ j, X - k = j + 1 := ⟨X - k - 1, by omega⟩
      rw [hj] at h
      simp at h

private theorem scdp_size (I : SCInst) (hw : ∀ w ∈ I.wt, w ≤ I.W) (k : ℕ) (hk : k ≤ 2 ^ I.n) :
    size ((List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) []) ≤
      2 ^ I.n * (I.n + I.W.size + 3) + 1 := by
  obtain ⟨hl, hI⟩ := scdp_table I hw k
  set L := (List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) [] with hLdef
  change (L.map fun x => size x + 1).sum + 1 ≤ _
  have hB : ∀ x ∈ L, size x + 1 ≤ I.n + I.W.size + 3 := by
    intro x hx
    obtain ⟨X, hX, rfl⟩ := List.mem_iff_getElem.1 hx
    have hgetD : L.getD X none = L[X] := by
      rw [List.getD_eq_getElem]
    cases hxv : L[X] with
    | none => change 1 + 1 ≤ _; omega
    | some v =>
      have hv := hI X v (by rw [hgetD, hxv])
      have hXk : X < 2 ^ I.n := by omega
      have hmul : X * I.W ≤ 2 ^ I.n * I.W := Nat.mul_le_mul_right _ hXk.le
      have hsz1 : v.size ≤ (2 ^ I.n * I.W).size := Nat.size_le_size (le_trans hv hmul)
      have hsz2 : (2 ^ I.n * I.W).size ≤ I.n + I.W.size := by
        apply Nat.size_le.2
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)
      change size v + 1 + 1 ≤ _
      change v.size + 1 + 1 + 1 ≤ _
      omega
  calc (L.map fun x => size x + 1).sum + 1 ≤ L.length • (I.n + I.W.size + 3) + 1 := by
        apply Nat.add_le_add_right
        have hsum := List.sum_le_length_nsmul (L.map fun x => size x + 1) (I.n + I.W.size + 3)
          (by
            intro b hb
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
            exact hB x hx)
        rw [List.length_map] at hsum
        exact hsum
    _ = L.length * (I.n + I.W.size + 3) + 1 := by rw [smul_eq_mul]
    _ ≤ 2 ^ I.n * (I.n + I.W.size + 3) + 1 := by
        rw [hl]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1

private theorem scdp_getLastD (L : List (Option ℕ)) (k : ℕ) (hk : L.length = k + 1) :
    L.getLastD none = L.getD k none := by
  have hne : L ≠ [] := by intro h; simp [h] at hk
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hk]
  simp [List.getD_eq_getElem?_getD]

theorem scDPM_runs : ∃ c : ℕ, ∀ t : SCT, (toSC t).WellFormed →
    ∃ T S : ℕ, scDPM.Runs (t, List.replicate (scPadLen t) ()) T S (scDP (toSC t)) ∧
      T ≤ c * 2 ^ t.1 + c ∧ S ≤ c * 2 ^ t.1 * (size t + scPadLen t + 2) ^ c := by
  refine ⟨30, fun t hwf => ?_⟩
  have hsets := hwf.2.1
  have hw : ∀ w ∈ (toSC t).wt, w ≤ (toSC t).W := hwf.2.2
  have hpos : 0 < (t.2.2.1.length + 1) * (t.2.1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hpad : t.1 ≤ scPadLen t := by
    unfold scPadLen
    rw [mul_assoc]
    exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hpos)
  have hsz1 : size t = size t.1 + size t.2 := size_prod t
  have hsz2 : size t.2 = size t.2.1 + size t.2.2 := size_prod t.2
  have hszW : size t.2.1 = t.2.1.size + 1 := size_nat t.2.1
  have hszW' : t.2.1.size ≤ size t := by omega
  have hsz0 : size t.1 = t.1.size + 1 := size_nat t.1
  have hlen0 : t.1 ≤ scPadLen t := hpad
  have hszA : size (t, List.replicate (scPadLen t) ()) ≤ 2 * (size t + scPadLen t + 2) := by
    have hpadsz : size (List.replicate (scPadLen t) ()) = 2 * scPadLen t + 1 := by
      change (List.map (fun x => size x + 1) (List.replicate (scPadLen t) ())).sum + 1 = _
      simp [List.map_replicate, List.sum_replicate]
      ring
    have e : size (t, List.replicate (scPadLen t) ()) = size t + size (List.replicate (scPadLen t) ()) :=
      size_prod _
    rw [e, hpadsz]
    omega
  have hN : scDPN (t, List.replicate (scPadLen t) ()) = 2 ^ t.1 := by
    unfold scDPN
    rw [if_pos (by simp only [List.length_replicate]; exact hpad)]
  have hguard : ∀ F ∈ t.2.2.1, ∀ u ∈ F, u ≤ (List.replicate (scPadLen t) ()).length := by
    intro F hF u hu
    rw [List.length_replicate]
    have := hsets F hF u hu
    have hu' : u < t.1 := this
    omega
  have hdp : ∀ tab X, dpStepP (t, List.replicate (scPadLen t) ()) tab X = dpStep (toSC t) tab X := by
    intro tab X
    unfold dpStepP
    rw [if_pos hguard]
  have hfoldEq : ∀ k, (List.range k).foldl
      (fun c y => c ++ [dpStepP (t, List.replicate (scPadLen t) ()) c y]) [] =
      (List.range k).foldl (fun tab X => tab ++ [dpStep (toSC t) tab X]) [] := by
    intro k
    simp only [hdp]
  have hSc : ∀ k ≤ scDPN (t, List.replicate (scPadLen t) ()),
      size ((List.range k).foldl
        (fun c y => c ++ [dpStepP (t, List.replicate (scPadLen t) ()) c y]) [])
        ≤ 2 ^ t.1 * (t.1 + t.2.1.size + 3) + 1 := by
    intro k hk
    rw [hN] at hk
    rw [hfoldEq k]
    exact scdp_size (toSC t) hw k hk
  have hM : ∀ y < scDPN (t, List.replicate (scPadLen t) ()),
      (Stepped.ofFun fun p : SCC × ℕ => p.1).Runs
        ((t, List.replicate (scPadLen t) ()), y) 1
        (size (t, List.replicate (scPadLen t) ()) + 2 ^ t.1 + 5)
        (t, List.replicate (scPadLen t) ()) := by
    intro y hy
    rw [hN] at hy
    have hy1 : y.size ≤ y := Nat.size_le.2 Nat.lt_two_pow_self
    have hy2 : size y = y.size + 1 := size_nat y
    refine Stepped.Runs.mono (Stepped.ofFun_runs (fun p : SCC × ℕ => p.1)
      ((t, List.replicate (scPadLen t) ()), y)) le_rfl ?_
    change max (size (t, List.replicate (scPadLen t) ()) + size y)
        (size (t, List.replicate (scPadLen t) ())) + 1 ≤ _
    omega
  have hR := Stepped.foldRange_runs (N := scDPN)
    (M := Stepped.ofFun fun p : SCC × ℕ => p.1)
    (g := fun tab X c => tab ++ [dpStepP c tab X])
    (c₀ := fun _ => ([] : List (Option ℕ)))
    (a := (t, List.replicate (scPadLen t) ())) (t := fun _ => 1)
    (v := fun _ => (t, List.replicate (scPadLen t) ()))
    (2 ^ t.1 * (t.1 + t.2.1.size + 3) + 1)
    (size (t, List.replicate (scPadLen t) ()) + 2 ^ t.1 + 5) hM hSc
  have key : scDP (toSC t) = ((List.range (scDPN (t, List.replicate (scPadLen t) ()))).foldl
      (fun c y => c ++ [dpStepP (t, List.replicate (scPadLen t) ()) c y]) []).getLastD none := by
    rw [hN, hfoldEq, scdp_getLastD _ (2 ^ t.1 - 1)]
    · rfl
    · rw [(scdp_table (toSC t) hw (2 ^ t.1)).1]
      have : 0 < 2 ^ t.1 := by positivity
      omega
  refine ⟨∑ _y ∈ range (scDPN (t, List.replicate (scPadLen t) ())), (1 + 1),
    size (t, List.replicate (scPadLen t) ()) + size (scDPN (t, List.replicate (scPadLen t) ()))
      + ((2 ^ t.1 * (t.1 + t.2.1.size + 3) + 1) + (size (t, List.replicate (scPadLen t) ()) + 2 ^ t.1 + 5))
      + 1, ?_, ?_, ?_⟩
  · unfold scDPM
    rw [key]
    exact Stepped.mapOut_runs hR
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, hN]
    omega
  · rw [hN]
    have hq : 1 ≤ 2 ^ t.1 := Nat.one_le_two_pow
    have h2n : (2 ^ t.1).size ≤ 2 ^ t.1 := Nat.size_le.2 Nat.lt_two_pow_self
    have hsN : size (2 ^ t.1) = (2 ^ t.1).size + 1 := size_nat _
    have hPq : size t + scPadLen t + 2 ≤ 2 ^ t.1 * (size t + scPadLen t + 2) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have hS1 : 2 ^ t.1 * (t.1 + t.2.1.size + 3) ≤
        2 ^ t.1 * (2 * (size t + scPadLen t + 2) + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    have hqP : 2 ^ t.1 ≤ 2 ^ t.1 * (size t + scPadLen t + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hPP : size t + scPadLen t + 2 ≤ (size t + scPadLen t + 2) ^ 30 :=
      Nat.le_self_pow (by norm_num) _
    have hqPP : 2 ^ t.1 * (size t + scPadLen t + 2) ≤
        2 ^ t.1 * (size t + scPadLen t + 2) ^ 30 := Nat.mul_le_mul_left _ hPP
    linarith [hszA, h2n, hsN, hS1, hqP, hqPP, hq, hPq]

end RingCSP.Cont.SC
