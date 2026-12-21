module

public import RingCSP.Cont.SCMDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork

private theorem pyCoeff_swap (w : ℕ → ℕ) (a b : ℕ) (l : List ℕ) :
    pyCoeff w (a :: b :: l) = pyCoeff w (b :: a :: l) := by
  funext r x
  simp only [pyCoeff]
  have e : x - w a - w b = x - w b - w a := by omega
  split_ifs <;> (try rw [e]) <;> omega

private theorem pyCoeff_perm (w : ℕ → ℕ) {l l' : List ℕ} (h : l.Perm l') :
    pyCoeff w l = pyCoeff w l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => funext r a; simp only [pyCoeff, ih]
  | swap x y l => exact pyCoeff_swap w y x l
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem pyCoeff_le (w : ℕ → ℕ) (l : List ℕ) (r a : ℕ) : pyCoeff w l r a ≤ 2 ^ l.length := by
  induction l generalizing r a with
  | nil => simp only [pyCoeff]; split_ifs <;> simp
  | cons j l ih =>
    simp only [pyCoeff, List.length_cons, pow_succ]
    have := ih r a; have := ih (r - 1) (a - w j)
    split_ifs <;> omega

/-- The table of a coefficient function. -/
private def tabOf (R A : ℕ) (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range (R + 1)).map fun r => (List.range (A + 1)).map fun a => f r a

private theorem tabOf_getD (R A : ℕ) (f : ℕ → ℕ → ℕ) {r a : ℕ} (hr : r ≤ R) (ha : a ≤ A) :
    ((tabOf R A f).getD r []).getD a 0 = f r a := by
  simp [tabOf, List.getD_eq_getElem?_getD, hr, ha]

private theorem pyTab_eq (w : ℕ → ℕ) (R A : ℕ) (js : List ℕ) :
    pyTab w R A js = tabOf R A (pyCoeff w js.reverse) := by
  induction js using List.reverseRecOn with
  | nil =>
    simp only [pyTab, List.foldl_nil, tabOf, List.reverse_nil, pyCoeff]
  | append_singleton js j ih =>
    rw [pyTab, List.foldl_append] at *
    rw [ih]
    simp only [List.foldl_cons, List.foldl_nil, List.reverse_append, List.reverse_singleton,
      List.singleton_append, tabOf]
    refine List.map_congr_left fun r hr => List.map_congr_left fun a ha => ?_
    rw [List.mem_range] at hr ha
    have h1 := tabOf_getD R A (pyCoeff w js.reverse) (r := r) (a := a) (by omega) (by omega)
    have h2 := tabOf_getD R A (pyCoeff w js.reverse) (r := r - 1) (a := a - w j) (by omega) (by omega)
    simp only [tabOf] at h1 h2
    rw [h1, pyCoeff]
    split_ifs with h
    · rw [h2]
    · rfl

private theorem mem_subsetOfBits {xs : List ℕ} {z x : ℕ} :
    x ∈ subsetOfBits xs z ↔ ∃ i < xs.length, z.testBit i = true ∧ xs.getD i 0 = x := by
  simp [subsetOfBits, and_assoc]

private theorem testBit_iff_mem {xs : List ℕ} (hnd : xs.Nodup) {z i : ℕ} (hi : i < xs.length) :
    z.testBit i = true ↔ xs.getD i 0 ∈ subsetOfBits xs z := by
  rw [mem_subsetOfBits]
  constructor
  · intro h; exact ⟨i, hi, h, rfl⟩
  · rintro ⟨i', hi', hb, he⟩
    have : i' = i := by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at he
      exact (hnd.getElem_inj_iff).1 he
    subst this; exact hb

private theorem subsetOfBits_injOn {xs : List ℕ} (hnd : xs.Nodup) :
    Set.InjOn (subsetOfBits xs) (range (2 ^ xs.length) : Set ℕ) := by
  intro z hz z' hz' he
  simp only [coe_range, Set.mem_Iio] at hz hz'
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < xs.length
  · rw [Bool.eq_iff_iff, testBit_iff_mem hnd hi, testBit_iff_mem hnd hi, he]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private theorem sum_subsetOfBits {xs : List ℕ} (hnd : xs.Nodup) (g : Finset ℕ → ℤ) :
    ∑ z ∈ range (2 ^ xs.length), g (subsetOfBits xs z) = ∑ Z ∈ xs.toFinset.powerset, g Z := by
  have hsub : (range (2 ^ xs.length)).image (subsetOfBits xs) ⊆ xs.toFinset.powerset := by
    intro Z hZ
    obtain ⟨z, -, rfl⟩ := mem_image.1 hZ
    rw [mem_powerset]
    intro x hx
    obtain ⟨i, hi, -, rfl⟩ := mem_subsetOfBits.1 hx
    rw [List.mem_toFinset, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have heq : (range (2 ^ xs.length)).image (subsetOfBits xs) = xs.toFinset.powerset := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn (subsetOfBits_injOn hnd), card_powerset, card_range,
      List.toFinset_card_of_nodup hnd]
  rw [← heq, sum_image (subsetOfBits_injOn hnd)]

private theorem addL_nil (l : List ℤ) : addL l [] = l := by cases l <;> rfl

private theorem addT_nil (T : List (List ℤ)) : addT T [] = T := by cases T <;> rfl

private theorem addL_map {β : Type} (l : List β) (f g : β → ℤ) :
    addL (l.map f) (l.map g) = l.map fun x => f x + g x := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, addL, ih]

private theorem addT_map {β : Type} (l : List β) (f g : β → List ℤ) :
    addT (l.map f) (l.map g) = l.map fun x => addL (f x) (g x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, addT, ih]

/-- The subset `Z_z`. -/
private abbrev zOf (q0 : SCC × List ℕ) (z : ℕ) : Finset ℕ := subsetOfBits (memData q0).X z

/-- The avoiding list. -/
private abbrev avOf (q0 : SCC × List ℕ) (J : Finset ℕ) (z : ℕ) : List ℕ :=
  sortL (J.filter fun j => Disjoint ((memData q0).I.setOf j) (zOf q0 z))

/-- The table entry of the term `z`. -/
private def vZ (q0 : SCC × List ℕ) (z r a : ℕ) : ℤ :=
  (-1) ^ (zOf q0 z).card * (pyCoeff (memData q0).I.wtOf (avOf q0 (memData q0).J z) r a : ℤ)

/-- The case-(c) entry of the term `z`. -/
private def cZ (q0 : SCC × List ℕ) (z : ℕ) (c : ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ) : ℤ :=
  if zOf q0 z ⊆ c.2.2.1 ∧ c.2.2.2.2 ≤ (memData q0).A then
    (-1) ^ (zOf q0 z).card * (pyCoeff (memData q0).I.wtOf (avOf q0 c.2.1 z) c.2.2.2.1 c.2.2.2.2 : ℤ)
  else 0

private theorem flatMap_single {β γ : Type} (g : β → γ) (l : List β) :
    l.flatMap (fun a => [g a]) = l.map g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

private theorem memTerm_eq (q0 : SCC × List ℕ) (z : ℕ) :
    memTerm (q0, z) = ((List.range ((memData q0).I.m + 1)).map fun r =>
        (List.range ((memData q0).A + 1)).map fun a => vZ q0 z r a,
      (memData q0).cs.map (cZ q0 z)) := by
  unfold memTerm
  simp only [pyTab_eq, tabOf]
  refine Prod.ext ?_ ?_
  · rw [List.map_map]
    refine List.map_congr_left fun r _ => ?_
    rw [Function.comp_apply]
    simp [vZ, flatMap_single, List.map_map, pyCoeff_perm _ (List.reverse_perm _)]
  · refine List.map_congr_left fun c _ => ?_
    simp only [cZ]
    split_ifs with h
    · have := tabOf_getD c.2.2.2.1 c.2.2.2.2
        (pyCoeff (memData q0).I.wtOf (avOf q0 c.2.1 z).reverse) (le_refl _) (le_refl _)
      simp only [tabOf] at this
      rw [this, pyCoeff_perm _ (List.reverse_perm _)]
    · rfl

/-- The accumulator after the terms `z ≤ k`. -/
private def accK (q0 : SCC × List ℕ) (k : ℕ) : MemAcc :=
  (q0, (List.range ((memData q0).I.m + 1)).map fun r =>
        (List.range ((memData q0).A + 1)).map fun a => ∑ z ∈ range (k + 1), vZ q0 z r a,
      (memData q0).cs.map fun c => ∑ z ∈ range (k + 1), cZ q0 z c)

private theorem fold_eq (q0 : SCC × List ℕ) (k : ℕ) :
    (List.range (k + 1)).foldl (fun acc y => ((acc.1, addT acc.2.1 (memTerm (q0, y)).1,
      addL acc.2.2 (memTerm (q0, y)).2) : MemAcc)) (q0, [], []) = accK q0 k := by
  induction k with
  | zero =>
    simp only [zero_add, List.range_one, List.foldl_cons, List.foldl_nil, addT, addL, memTerm_eq,
      accK, sum_range_one]
  | succ k ih =>
    rw [Stepped.foldl_range_succ, ih, memTerm_eq]
    simp only [accK, addT_map, addL_map, sum_range_succ _ (k + 1)]

private theorem accK_tab (q0 : SCC × List ℕ) (k : ℕ) {r a : ℕ} (hr : r ≤ (memData q0).I.m)
    (ha : a ≤ (memData q0).A) :
    (((accK q0 k).2.1.getD r []).getD a 0) = ∑ z ∈ range (k + 1), vZ q0 z r a := by
  simp [accK, List.getD_eq_getElem?_getD, Nat.lt_succ_iff.2 hr, Nat.lt_succ_iff.2 ha]

private theorem wtOf_le {I : SCInst} (hwf : I.WellFormed) (i : ℕ) : I.wtOf i ≤ I.W := by
  unfold SCInst.wtOf
  rw [List.getD_eq_getElem?_getD]
  cases h : I.wt[i]? with
  | none => simp
  | some v => exact hwf.2.2 v (List.mem_of_getElem? h)

private theorem setWt_le {I : SCInst} (hwf : I.WellFormed) {S : Finset ℕ} (hS : S ⊆ range I.m) :
    setWt I.wtOf S ≤ I.m * I.W := by
  unfold setWt
  calc ∑ i ∈ S, I.wtOf i ≤ ∑ _i ∈ S, I.W := sum_le_sum fun i _ => wtOf_le hwf i
    _ = S.card * I.W := by rw [sum_const, smul_eq_mul]
    _ ≤ I.m * I.W := Nat.mul_le_mul_right _ (by simpa using card_le_card hS)

private theorem sum_vZ (q0 : SCC × List ℕ) (r a : ℕ) :
    ∑ z ∈ range (2 ^ (memData q0).X.length), vZ q0 z r a =
      ieCountZ (memData q0).I (memData q0).J (unionOf (memData q0).I (memData q0).S) r a := by
  have hX : (memData q0).X = sortL (unionOf (memData q0).I (memData q0).S) := rfl
  unfold vZ ieCountZ
  rw [sum_subsetOfBits (g := fun Z => (-1) ^ Z.card * (pyCoeff (memData q0).I.wtOf
    (sortL ((memData q0).J.filter fun j => Disjoint ((memData q0).I.setOf j) Z)) r a : ℤ))]
  · rw [hX, sortL, sort_toFinset]; rfl
  · rw [hX]; exact sort_nodup _ _

private theorem sum_cZ (q0 : SCC × List ℕ) (c : ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ)
    (hY : c.2.2.1 ⊆ unionOf (memData q0).I (memData q0).S) (ha : c.2.2.2.2 ≤ (memData q0).A) :
    ∑ z ∈ range (2 ^ (memData q0).X.length), cZ q0 z c =
      ieCountZ (memData q0).I c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 := by
  have hX : (memData q0).X = sortL (unionOf (memData q0).I (memData q0).S) := rfl
  unfold cZ ieCountZ
  simp only [ha, and_true]
  rw [sum_subsetOfBits (g := fun Z => if Z ⊆ c.2.2.1 then (-1) ^ Z.card * (pyCoeff (memData q0).I.wtOf
    (sortL (c.2.1.filter fun j => Disjoint ((memData q0).I.setOf j) Z)) c.2.2.2.1 c.2.2.2.2 : ℤ)
    else 0)]
  · rw [hX, sortL, sort_toFinset, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext Z
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hY, h⟩⟩
  · rw [hX]; exact sort_nodup _ _

private theorem memFinal_eq (t : SCT) (q : List ℕ) (hwf : (toSC t).WellFormed)
    (hq : ∀ i ∈ q, i < (toSC t).m) :
    memFinal (accK ((t, List.replicate (scPadLen t) ()), q)
      (2 ^ (memData ((t, List.replicate (scPadLen t) ()), q)).X.length - 1)) =
      memOracle (toSC t) q.toFinset := by
  set q0 : SCC × List ℕ := ((t, List.replicate (scPadLen t) ()), q) with hq0
  have hI : (memData q0).I = toSC t := rfl
  have hSq : (memData q0).S = q.toFinset := rfl
  have hS : q.toFinset ⊆ range (toSC t).m := fun i hi => mem_range.2 (hq i (List.mem_toFinset.1 hi))
  have hA : (memData q0).A = (toSC t).m * (toSC t).W := by
    show min _ _ = _
    rw [List.length_replicate, scPadLen]
    apply min_eq_left
    show t.2.2.1.length * t.2.1 ≤ _
    have h1 : t.2.2.1.length * t.2.1 ≤ (t.2.2.1.length + 1) * (t.2.1 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc t.2.2.1.length * t.2.1 ≤ (t.2.2.1.length + 1) * (t.2.1 + 1) := h1
      _ ≤ (t.1 + 1) * ((t.2.2.1.length + 1) * (t.2.1 + 1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := by ring
  have hw : (memData q0).w ≤ (memData q0).A := by
    rw [hA]; exact setWt_le hwf hS
  have hN : 2 ^ (memData q0).X.length - 1 + 1 = 2 ^ (memData q0).X.length :=
    Nat.sub_add_cancel (Nat.one_le_two_pow)
  unfold memFinal memOracle
  rw [decide_eq_decide]
  refine and_congr Iff.rfl (and_congr (not_congr ?_) (and_congr (not_congr ?_) (not_congr ?_)))
  · constructor <;> rintro ⟨a, ha, r, hr, h⟩ <;> refine ⟨a, ha, r, hr, ?_⟩
    · have e := accK_tab q0 (2 ^ (memData q0).X.length - 1) (r := r) (a := a) hr
        ((le_of_lt (show a < (memData q0).w from ha)).trans hw)
      rw [hN, sum_vZ] at e
      exact e ▸ h
    · have e := accK_tab q0 (2 ^ (memData q0).X.length - 1) (r := r) (a := a) hr
        ((le_of_lt (show a < (memData q0).w from ha)).trans hw)
      rw [hN, sum_vZ] at e
      exact e ▸ h
  · constructor <;> rintro ⟨r, hr, h⟩ <;> refine ⟨r, hr, ?_⟩
    · have e := accK_tab q0 (2 ^ (memData q0).X.length - 1) (r := r) (a := (memData q0).w)
        ((le_of_lt (show r < q.toFinset.card from hr)).trans
          (show q.toFinset.card ≤ (toSC t).m by simpa using card_le_card hS)) hw
      rw [hN, sum_vZ] at e
      exact e ▸ h
    · have e := accK_tab q0 (2 ^ (memData q0).X.length - 1) (r := r) (a := (memData q0).w)
        ((le_of_lt (show r < q.toFinset.card from hr)).trans
          (show q.toFinset.card ≤ (toSC t).m by simpa using card_le_card hS)) hw
      rw [hN, sum_vZ] at e
      exact e ▸ h
  · have key : ∀ j (hj : j < (memData q0).cs.length), ((accK q0 (2 ^ (memData q0).X.length - 1)).2.2.getD j 0)
        = ∑ z ∈ range (2 ^ (memData q0).X.length), cZ q0 z (memData q0).cs[j] := by
      intro j hj
      simp [accK, List.getD_eq_getElem?_getD, hj, hN]
    have hcs : ∀ c ∈ (memData q0).cs, ∃ i ∈ (memData q0).J, i ∉ (memData q0).S ∧
        ((memData q0).S.filter (· < i)).card + 1 ≤ (memData q0).S.card ∧
        setWt (memData q0).I.wtOf ((memData q0).S.filter (· < i)) + (memData q0).I.wtOf i ≤ (memData q0).w ∧
        c = (i, (memData q0).J.filter (i < ·),
          unionOf (memData q0).I (memData q0).S \ unionOf (memData q0).I (insert i ((memData q0).S.filter (· < i))),
          (memData q0).S.card - ((memData q0).S.filter (· < i)).card - 1,
          (memData q0).w - setWt (memData q0).I.wtOf ((memData q0).S.filter (· < i)) - (memData q0).I.wtOf i) := by
      intro c hc
      simp only [memData, List.mem_map, List.mem_filter, sortL, mem_sort, decide_eq_true_eq] at hc
      obtain ⟨i, ⟨hiJ, hi1, hi2, hi3⟩, rfl⟩ := hc
      exact ⟨i, hiJ, hi1, hi2, hi3, rfl⟩
    have hcs' : ∀ i ∈ (memData q0).J, i ∉ (memData q0).S →
        ((memData q0).S.filter (· < i)).card + 1 ≤ (memData q0).S.card →
        setWt (memData q0).I.wtOf ((memData q0).S.filter (· < i)) + (memData q0).I.wtOf i ≤ (memData q0).w →
        (i, (memData q0).J.filter (i < ·),
          unionOf (memData q0).I (memData q0).S \ unionOf (memData q0).I (insert i ((memData q0).S.filter (· < i))),
          (memData q0).S.card - ((memData q0).S.filter (· < i)).card - 1,
          (memData q0).w - setWt (memData q0).I.wtOf ((memData q0).S.filter (· < i)) - (memData q0).I.wtOf i)
          ∈ (memData q0).cs := by
      intro i hiJ hi1 hi2 hi3
      simp only [memData, List.mem_map, List.mem_filter, sortL, mem_sort, decide_eq_true_eq]
      exact ⟨i, ⟨hiJ, hi1, hi2, hi3⟩, rfl⟩
    have hsum : ∀ i, ∑ z ∈ range (2 ^ (memData q0).X.length), cZ q0 z (i, (memData q0).J.filter (i < ·),
          unionOf (memData q0).I (memData q0).S \ unionOf (memData q0).I (insert i ((memData q0).S.filter (· < i))),
          (memData q0).S.card - ((memData q0).S.filter (· < i)).card - 1,
          (memData q0).w - setWt (memData q0).I.wtOf ((memData q0).S.filter (· < i)) - (memData q0).I.wtOf i) =
        ieCountZ (memData q0).I ((memData q0).J.filter (i < ·))
          (unionOf (memData q0).I (memData q0).S \ unionOf (memData q0).I (insert i ((memData q0).S.filter (· < i))))
          ((memData q0).S.card - ((memData q0).S.filter (· < i)).card - 1)
          ((memData q0).w - setWt (memData q0).I.wtOf ((memData q0).S.filter (· < i)) - (memData q0).I.wtOf i) :=
      fun i => sum_cZ q0 _ sdiff_subset (by simp only; omega)
    constructor
    · rintro ⟨j, hj0, h⟩
      have hj : j < (memData q0).cs.length := hj0
      obtain ⟨i, hiJ, hi1, hi2, hi3, hc⟩ := hcs _ (List.getElem_mem hj)
      refine ⟨i, hiJ, hi1, hi2, hi3, ?_⟩
      rw [key j hj, hc, hsum] at h
      exact h
    · rintro ⟨i, hiJ, hi1, hi2, hi3, h⟩
      obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.1 (hcs' i hiJ hi1 hi2 hi3)
      refine ⟨j, hj, ?_⟩
      rw [key j hj, hcj, hsum]
      exact h

private theorem foldl_max_ge (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl (fun acc i => max acc (f i)) a ∧ ∀ x ∈ l, f x ≤ l.foldl (fun acc i => max acc (f i)) a := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    have := ih (max a (f y))
    refine ⟨(le_max_left _ _).trans this.1, (le_max_right _ _).trans this.1, this.2⟩

private theorem card_setOf_le_scK (I : SCInst) {i : ℕ} (hi : i < I.m) : (I.setOf i).card ≤ scK I := by
  unfold scK
  exact ((foldl_max_ge (fun i => (I.setOf i).card) (List.range I.m) 0).2 i
    (List.mem_range.2 hi)).trans (le_max_right _ _)

private theorem card_X_le (t : SCT) (q : List ℕ) (hq : ∀ i ∈ q, i < (toSC t).m) :
    (memData ((t, List.replicate (scPadLen t) ()), q)).X.length ≤ scK (toSC t) * q.length := by
  show (sortL (unionOf (toSC t) q.toFinset)).length ≤ _
  rw [sortL, length_sort, unionOf]
  calc _ ≤ ∑ i ∈ q.toFinset, ((toSC t).setOf i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ q.toFinset, scK (toSC t) :=
        sum_le_sum fun i hi => card_setOf_le_scK _ (hq i (List.mem_toFinset.1 hi))
    _ = q.toFinset.card * scK (toSC t) := by rw [sum_const, smul_eq_mul]
    _ ≤ q.length * scK (toSC t) := Nat.mul_le_mul_right _ (List.toFinset_card_le q)
    _ = _ := Nat.mul_comm _ _

private theorem length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem size_list_le {α : Type} [HasSize α] {l : List α} {s : ℕ} (h : ∀ x ∈ l, size x ≤ s) :
    size l ≤ l.length * (s + 1) + 1 := by
  rw [size_list]
  have : (l.map fun x => size x + 1).sum ≤ l.length * (s + 1) := by
    have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (s + 1) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact Nat.add_le_add_right (h x hx) 1)
    simpa using this
  omega

private theorem size_int_le {z : ℤ} {n : ℕ} (h : z.natAbs < 2 ^ n) : size z ≤ n + 1 := by
  rw [size_int]; have := Nat.size_le.2 h; omega

private theorem size_nat_le {y n : ℕ} (h : y < 2 ^ n) : size y ≤ n + 1 := by
  rw [size_nat]; have := Nat.size_le.2 h; omega

private theorem avOf_length (q0 : SCC × List ℕ) {J : Finset ℕ} (hJ : J ⊆ (memData q0).J) (z : ℕ) :
    (avOf q0 J z).length ≤ (memData q0).I.m := by
  rw [avOf, sortL, length_sort]
  calc _ ≤ J.card := card_filter_le _ _
    _ ≤ (memData q0).J.card := card_le_card hJ
    _ ≤ (range (memData q0).I.m).card := card_le_card (filter_subset _ _)
    _ = _ := card_range _

private theorem vZ_le (q0 : SCC × List ℕ) (z r a : ℕ) : (vZ q0 z r a).natAbs ≤ 2 ^ (memData q0).I.m := by
  unfold vZ
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast]
  exact (pyCoeff_le _ _ _ _).trans (Nat.pow_le_pow_right (by norm_num) (avOf_length q0 le_rfl z))

private theorem cs_sub (q0 : SCC × List ℕ) {c : ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ} (hc : c ∈ (memData q0).cs) :
    c.2.1 ⊆ (memData q0).J := by
  simp only [memData, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  exact filter_subset _ _

private theorem cs_length (q0 : SCC × List ℕ) : (memData q0).cs.length ≤ (memData q0).I.m := by
  show (List.map _ (List.filter _ (sortL (memData q0).J))).length ≤ _
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [sortL, length_sort]
  exact (card_le_card (filter_subset _ _)).trans (card_range _).le

private theorem cZ_le (q0 : SCC × List ℕ) (z : ℕ) {c : ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ}
    (hc : c ∈ (memData q0).cs) : (cZ q0 z c).natAbs ≤ 2 ^ (memData q0).I.m := by
  unfold cZ
  split_ifs
  · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast]
    exact (pyCoeff_le _ _ _ _).trans (Nat.pow_le_pow_right (by norm_num) (avOf_length q0 (cs_sub q0 hc) z))
  · simp

private theorem natAbs_sum_le' (f : ℕ → ℤ) (V k : ℕ) (h : ∀ z, (f z).natAbs ≤ V) :
    (∑ z ∈ range k, f z).natAbs ≤ k * V := by
  calc _ ≤ ∑ z ∈ range k, (f z).natAbs := by
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ, sum_range_succ]; exact (Int.natAbs_add_le _ _).trans (by omega)
    _ ≤ ∑ _z ∈ range k, V := sum_le_sum fun z _ => h z
    _ = k * V := by simp

private theorem size_tab_le (R A E : ℕ) (f : ℕ → ℕ → ℤ) (h : ∀ r a, size (f r a) ≤ E) :
    size ((List.range (R + 1)).map fun r => (List.range (A + 1)).map fun a => f r a) ≤
      (R + 1) * ((A + 1) * (E + 1) + 2) + 1 := by
  have := size_list_le (l := (List.range (R + 1)).map fun r => (List.range (A + 1)).map fun a => f r a)
    (s := (A + 1) * (E + 1) + 1) (by
      intro x hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      have := size_list_le (l := (List.range (A + 1)).map fun a => f r a) (s := E) (by
        intro y hy
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
        exact h r a)
      simpa using this)
  simpa using this

private theorem arith (P B m A L : ℕ) (hP : 2 ≤ P) (hB : 1 ≤ B) (hm : m ≤ P) (hA : A ≤ P)
    (hL : L ≤ B) :
    (m + 1) * ((A + 1) * (L + m + 3) + 2) + 1 + (m * (L + m + 3) + 1) ≤ 20 * B * P ^ 3 := by
  have h1 : L + m + 3 ≤ 3 * B * P := by nlinarith
  have h2 : (m + 1) * ((A + 1) * (L + m + 3) + 2) + 1 + (m * (L + m + 3) + 1) ≤
      (2 * P) * ((2 * P) * (3 * B * P) + 2) + 1 + (P * (3 * B * P) + 1) := by
    gcongr <;> omega
  have h3 : 1 ≤ B * P := by nlinarith
  have h4 : B * P ^ 2 ≤ B * P ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 : P ≤ B * P ^ 2 := by nlinarith
  have h6 : 2 * P * (2 * P * (3 * B * P) + 2) + 1 + (P * (3 * B * P) + 1) =
      12 * (B * P ^ 3) + 4 * P + 2 + 3 * (B * P ^ 2) := by ring
  have h7 : 20 * B * P ^ 3 = 20 * (B * P ^ 3) := by ring
  rw [h7]; omega

private theorem mW_le (t : SCT) : (toSC t).m * (toSC t).W ≤ scPadLen t := by
  rw [scPadLen]
  show t.2.2.1.length * t.2.1 ≤ _
  calc t.2.2.1.length * t.2.1 ≤ (t.2.2.1.length + 1) * (t.2.1 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (t.1 + 1) * ((t.2.2.1.length + 1) * (t.2.1 + 1)) := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by ring

private theorem memData_A (t : SCT) (q : List ℕ) :
    (memData ((t, List.replicate (scPadLen t) ()), q)).A = (toSC t).m * (toSC t).W := by
  show min _ _ = _
  rw [List.length_replicate]
  exact min_eq_left (mW_le t)

theorem scMemM_runs : ∃ c : ℕ, ∀ (t : SCT) (q : List ℕ), (toSC t).WellFormed →
    (∀ i ∈ q, i < (toSC t).m) →
    ∃ T S : ℕ, scMemM.Runs ((t, List.replicate (scPadLen t) ()), q) T S
        (memOracle (toSC t) q.toFinset) ∧
      T ≤ c * 2 ^ (scK (toSC t) * q.length) + c ∧
      S ≤ c * 2 ^ (scK (toSC t) * q.length) * (size t + scPadLen t + size q + 2) ^ c := by
  refine ⟨100, fun t q hwf hq => ?_⟩
  set q0 : SCC × List ℕ := ((t, List.replicate (scPadLen t) ()), q) with hq0
  set L := (memData q0).X.length with hL
  set K := scK (toSC t) * q.length with hK
  set P := size t + scPadLen t + size q + 2 with hP
  set m := (memData q0).I.m with hm
  set A := (memData q0).A with hA
  have hLK : L ≤ K := card_X_le t q hq
  have hN : 2 ^ L - 1 + 1 = 2 ^ L := Nat.sub_add_cancel Nat.one_le_two_pow
  -- entry sizes
  have hent : ∀ k, k + 1 ≤ 2 ^ L → ∀ (f : ℕ → ℤ), (∀ z, (f z).natAbs ≤ 2 ^ m) →
      size (∑ z ∈ range (k + 1), f z) ≤ L + m + 2 := by
    intro k hk f hf
    apply size_int_le
    calc _ ≤ (k + 1) * 2 ^ m := natAbs_sum_le' f _ _ hf
      _ ≤ 2 ^ L * 2 ^ m := Nat.mul_le_mul_right _ hk
      _ < 2 ^ (L + m + 1) := by
        rw [pow_succ, pow_add]
        have : 0 < 2 ^ L * 2 ^ m := by positivity
        omega
  set Q := (m + 1) * ((A + 1) * (L + m + 3) + 2) + 1 + (m * (L + m + 3) + 1) with hQ
  have hlist : ∀ (g : ℕ × Finset ℕ × Finset ℕ × ℕ × ℕ → ℤ), (∀ c ∈ (memData q0).cs, size (g c) ≤ L + m + 2) →
      size ((memData q0).cs.map g) ≤ m * (L + m + 3) + 1 := by
    intro g hg
    refine (size_list_le (s := L + m + 2) ?_).trans ?_
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact hg c hc
    · rw [List.length_map]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (cs_length q0)) 1
  have hacc : ∀ k, k + 1 ≤ 2 ^ L → size (accK q0 k) ≤ size q0 + Q := by
    intro k hk
    show size q0 + (size (accK q0 k).2.1 + size (accK q0 k).2.2) ≤ _
    have h1 := size_tab_le m A (L + m + 2) _ (fun r a => hent k hk _ (fun z => vZ_le q0 z r a))
    have h2 := hlist _ (fun c hc => hent k hk _ (fun z => cZ_le q0 z hc))
    simp only [accK] at h1 h2 ⊢
    simp only [← hm, ← hA] at h1 h2 ⊢
    have e : L + m + 2 + 1 = L + m + 3 := rfl
    rw [e] at h1
    omega
  have hterm : ∀ y, size (memTerm (q0, y)) ≤ Q := by
    intro y
    rw [memTerm_eq]
    show size (List.map _ _) + size (List.map _ _) ≤ _
    have h1 := size_tab_le m A (L + m + 2) (fun r a => vZ q0 y r a) (fun r a => by
      have := size_int_le (n := m + 1) (z := vZ q0 y r a) (lt_of_le_of_lt (vZ_le q0 y r a)
        (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      omega)
    have h2 := hlist (cZ q0 y) (fun c hc => by
      have := size_int_le (n := m + 1) (z := cZ q0 y c) (lt_of_le_of_lt (cZ_le q0 y hc)
        (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      omega)
    simp only [← hm, ← hA] at h1 h2 ⊢
    have e : L + m + 2 + 1 = L + m + 3 := rfl
    rw [e] at h1
    omega
  have hQ2 : 2 ≤ Q := by omega
  have hM : ∀ y < 2 ^ (memData q0).X.length, (Stepped.ofFun memTerm).Runs (q0, y) 1
      (size q0 + (L + 1) + Q + 1) (memTerm (q0, y)) := by
    intro y hy
    refine (Stepped.ofFun_runs memTerm (q0, y)).mono le_rfl ?_
    have h1 := size_nat_le hy
    have h2 := hterm y
    simp only [size_prod] at h1 h2 ⊢
    rw [← hL] at h1
    omega
  have hc : ∀ k ≤ 2 ^ (memData q0).X.length, size ((List.range k).foldl (fun acc y =>
      ((acc.1, addT acc.2.1 (memTerm (q0, y)).1, addL acc.2.2 (memTerm (q0, y)).2) : MemAcc))
        (q0, [], [])) ≤ size q0 + Q := by
    intro k hk
    rcases k with _ | k
    · show size q0 + (1 + 1) ≤ _
      omega
    · rw [fold_eq]; exact hacc k hk
  have hR := Stepped.foldRange_runs (N := fun q : SCC × List ℕ => 2 ^ (memData q).X.length)
    (M := Stepped.ofFun memTerm)
    (g := fun (acc : MemAcc) (_ : ℕ) (t : List (List ℤ) × List ℤ) =>
      ((acc.1, addT acc.2.1 t.1, addL acc.2.2 t.2) : MemAcc))
    (c₀ := fun q => ((q, [], []) : MemAcc)) (a := q0) (fun _ => 1) (fun y => memTerm (q0, y))
    (size q0 + Q) (size q0 + (L + 1) + Q + 1) hM hc
  have hO := Stepped.mapOut_runs (f := memFinal) hR
  have hval : (List.range (2 ^ (memData q0).X.length)).foldl (fun acc y =>
      ((acc.1, addT acc.2.1 (memTerm (q0, y)).1, addL acc.2.2 (memTerm (q0, y)).2) : MemAcc))
        (q0, [], []) = accK q0 (2 ^ L - 1) := by
    rw [← fold_eq, hN]
  rw [hval, memFinal_eq t q hwf hq] at hO
  refine ⟨_, _, hO, ?_, ?_⟩
  · rw [sum_const, card_range, smul_eq_mul]
    have : 2 ^ L ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hLK
    rw [← hL]; omega
  · have hB : L < 2 ^ K := lt_of_le_of_lt hLK (Nat.lt_two_pow_self)
    have hB1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have hmP : m ≤ P := by
      have := length_le_size t.2.2.1
      have : size t = size t.1 + size t.2.1 + size t.2.2.1 + size t.2.2.2 := by
        simp only [size_prod]; ring
      show t.2.2.1.length ≤ _
      omega
    have hAP : A ≤ P := by
      have := memData_A t q
      show (memData q0).A ≤ _
      rw [this]
      have := mW_le t
      omega
    have hQle := arith P (2 ^ K) m A L (by omega) hB1 hmP hAP hB.le
    have hq0s : size q0 = size t + (2 * scPadLen t + 1) + size q := by
      show size t + size (List.replicate (scPadLen t) ()) + size q = _
      rw [size_list]; simp; omega
    have hNs : size (2 ^ (memData q0).X.length) ≤ L + 2 := by
      have := size_nat_le (y := 2 ^ L) (n := L + 1) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      rw [← hL]; omega
    have hP3 : 2 ^ K * P ^ 3 ≤ 2 ^ K * P ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hBP : 2 ^ K ≤ 2 ^ K * P ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
    have hPP : P ≤ 2 ^ K * P ^ 3 := by
      calc P ≤ P ^ 3 := Nat.le_self_pow (by norm_num) _
        _ ≤ 2 ^ K * P ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
    have e1 : 20 * 2 ^ K * P ^ 3 = 20 * (2 ^ K * P ^ 3) := Nat.mul_assoc _ _ _
    have e2 : 100 * 2 ^ K * P ^ 100 = 100 * (2 ^ K * P ^ 100) := Nat.mul_assoc _ _ _
    rw [e1] at hQle; rw [e2]
    omega

end RingCSP.Cont.SC
