module

public import RingCSP.Cont.SCDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

/-- The bit positions below `n` of `X`. -/
private def scdBits (n X : ℕ) : Finset ℕ := (range n).filter (fun u => X.testBit u)

/-- The optimum, in the form used by the induction (attained values and lower bounds). -/
private def scdOpt (o : Option ℕ) (P : Finset ℕ → Prop) (f : Finset ℕ → ℕ) : Prop :=
  (∀ S, P S → ∃ w, o = some w ∧ w ≤ f S) ∧ (∀ w, o = some w → ∃ S, P S ∧ f S = w)

private theorem scd_sum_testBit (A : Finset ℕ) : ∀ u, (setMask A).testBit u = decide (u ∈ A) := by
  unfold setMask
  refine Finset.induction_on_max (motive := fun A => ∀ u, (∑ v ∈ A, 2 ^ v).testBit u = decide (u ∈ A)) A ?_ ?_
  · intro u; simp
  · intro a s hlt ih u
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hS : ∑ v ∈ s, 2 ^ v < 2 ^ a := Nat.geomSum_lt (by norm_num) (fun v hv => hlt v hv)
    rw [Finset.sum_insert ha]
    rcases lt_trichotomy u a with hu | rfl | hu
    · rw [Nat.testBit_two_pow_add_gt hu, ih u]
      have hne : u ≠ a := ne_of_lt hu
      simp [Finset.mem_insert, hne]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hS]
      simp
    · have hlt2 : 2 ^ a + ∑ v ∈ s, 2 ^ v < 2 ^ u := by
        calc 2 ^ a + ∑ v ∈ s, 2 ^ v < 2 ^ a + 2 ^ a := by omega
          _ = 2 ^ (a + 1) := by ring
          _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
      rw [Nat.testBit_lt_two_pow hlt2]
      have hne : u ≠ a := ne_of_gt hu
      have hnot : u ∉ s := fun h => absurd (hlt u h) (by omega)
      simp [Finset.mem_insert, hne, hnot]

private theorem scd_testBit_eq {n X : ℕ} (hX : X < 2 ^ n) (u : ℕ) :
    X.testBit u = decide (u ∈ scdBits n X) := by
  unfold scdBits
  cases hb : X.testBit u with
  | false => simp [hb]
  | true =>
    have hu : u < n := by
      by_contra hn
      have h1 : X < 2 ^ u := lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hn))
      rw [Nat.testBit_lt_two_pow h1] at hb
      exact absurd hb (by simp)
    simp [hb, hu]

private theorem scd_setMask_bits {n X : ℕ} (hX : X < 2 ^ n) : setMask (scdBits n X) = X := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [scd_sum_testBit, scd_testBit_eq hX i]

private theorem scd_and {n X : ℕ} (hX : X < 2 ^ n) (F : Finset ℕ) :
    X &&& setMask F = setMask (scdBits n X ∩ F) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, scd_sum_testBit, scd_sum_testBit, scd_testBit_eq hX i]
  simp [Finset.mem_inter]

private theorem scd_sub {n X : ℕ} (hX : X < 2 ^ n) (F : Finset ℕ) :
    X - setMask (scdBits n X ∩ F) = setMask (scdBits n X \ F) := by
  have h1 := scd_setMask_bits hX
  have h2 : ∑ v ∈ scdBits n X \ (scdBits n X ∩ F), 2 ^ v + ∑ v ∈ scdBits n X ∩ F, 2 ^ v
      = ∑ v ∈ scdBits n X, 2 ^ v :=
    Finset.sum_sdiff Finset.inter_subset_left
  have h3 : scdBits n X \ (scdBits n X ∩ F) = scdBits n X \ F := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  unfold setMask at h1 ⊢
  rw [h3] at h2
  omega

private theorem scd_bits_setMask {n : ℕ} {D : Finset ℕ} (hD : D ⊆ range n) :
    scdBits n (setMask D) = D := by
  ext u
  simp only [scdBits, Finset.mem_filter, scd_sum_testBit, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by simpa using hD h, h⟩

private theorem scd_setMask_ne_zero {u : ℕ} {G : Finset ℕ} (hu : u ∈ G) : setMask G ≠ 0 := by
  unfold setMask
  have h1 := Finset.single_le_sum (f := fun v => 2 ^ v) (fun _ _ => Nat.zero_le _) hu
  have h2 : 0 < 2 ^ u := by positivity
  omega

private theorem scd_nonempty {n X : ℕ} (hX : X < 2 ^ n) (hX0 : X ≠ 0) :
    ∃ u, u ∈ scdBits n X := by
  by_contra h
  have h' : ∀ u, u ∉ scdBits n X := fun u hu => h ⟨u, hu⟩
  apply hX0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [scd_testBit_eq hX i, Nat.zero_testBit]
  exact decide_eq_false (h' i)

private theorem scd_optMin_some_le (acc : Option ℕ) (v : ℕ) :
    ∃ w, w ≤ v ∧ optMin acc (some v) = some w := by
  cases acc with
  | none => exact ⟨v, le_rfl, rfl⟩
  | some a => exact ⟨min a v, min_le_right _ _, rfl⟩

private theorem scd_optMin_eq_some (a b : Option ℕ) {w : ℕ} (h : optMin a b = some w) :
    a = some w ∨ b = some w := by
  cases a with
  | none => exact Or.inr h
  | some a =>
    cases b with
    | none => exact Or.inl h
    | some b =>
      have hw : min a b = w := Option.some.inj h
      rcases min_choice a b with hm | hm
      · exact Or.inl (by rw [← hw, hm])
      · exact Or.inr (by rw [← hw, hm])

private theorem scd_fold_some (V : ℕ → Option ℕ) : ∀ (L : List ℕ) (acc : Option ℕ) (a : ℕ),
    acc = some a → ∃ w ≤ a, L.foldl (fun acc i => optMin acc (V i)) acc = some w
  | [], _, a, h => ⟨a, le_rfl, h⟩
  | x :: xs, acc, a, h => by
    obtain ⟨w0, hw0, hopt⟩ : ∃ w0 ≤ a, optMin acc (V x) = some w0 := by
      rw [h]
      generalize V x = o
      cases o with
      | none => exact ⟨a, le_rfl, rfl⟩
      | some v => exact ⟨min a v, min_le_left _ _, rfl⟩
    obtain ⟨w, hw, hf⟩ := scd_fold_some V xs (optMin acc (V x)) w0 hopt
    exact ⟨w, le_trans hw hw0, hf⟩

private theorem scd_fold_le (V : ℕ → Option ℕ) : ∀ (L : List ℕ) (acc : Option ℕ) (i v : ℕ),
    i ∈ L → V i = some v → ∃ w ≤ v, L.foldl (fun acc i => optMin acc (V i)) acc = some w
  | [], _, _, _, hi, _ => by simp at hi
  | x :: xs, acc, i, v, hi, hV => by
    rcases List.mem_cons.mp hi with h | hi'
    · have hopt : ∃ w0 ≤ v, optMin acc (V x) = some w0 := by
        rw [h] at hV
        rw [hV]
        exact scd_optMin_some_le acc v
      obtain ⟨w0, hw0, hopt⟩ := hopt
      obtain ⟨w, hw, hf⟩ := scd_fold_some V xs (optMin acc (V x)) w0 hopt
      exact ⟨w, le_trans hw hw0, hf⟩
    · exact scd_fold_le V xs (optMin acc (V x)) i v hi' hV

private theorem scd_fold_some_of (V : ℕ → Option ℕ) : ∀ (L : List ℕ) (acc : Option ℕ) (w : ℕ),
    L.foldl (fun acc i => optMin acc (V i)) acc = some w →
      acc = some w ∨ ∃ i ∈ L, V i = some w
  | [], _, _, h => Or.inl h
  | x :: xs, acc, w, h => by
    rcases scd_fold_some_of V xs (optMin acc (V x)) w h with h1 | ⟨i, hi, hV⟩
    · rcases scd_optMin_eq_some _ _ h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨x, by simp, h2⟩
    · exact Or.inr ⟨i, by simp [hi], hV⟩

private theorem scd_fold (L : List ℕ) (V : ℕ → Option ℕ) (P : Finset ℕ → Prop) (f : Finset ℕ → ℕ)
    (hA : ∀ S, P S → ∃ i ∈ L, ∃ v, V i = some v ∧ v ≤ f S)
    (hB : ∀ i ∈ L, ∀ v, V i = some v → ∃ S, P S ∧ f S ≤ v) :
    scdOpt (L.foldl (fun acc i => optMin acc (V i)) none) P f := by
  have h1 : ∀ S, P S → ∃ w, L.foldl (fun acc i => optMin acc (V i)) none = some w ∧ w ≤ f S := by
    intro S hS
    obtain ⟨i, hi, v, hv, hvS⟩ := hA S hS
    obtain ⟨w, hw, hf⟩ := scd_fold_le V L none i v hi hv
    exact ⟨w, hf, le_trans hw hvS⟩
  refine ⟨h1, fun w hw => ?_⟩
  rcases scd_fold_some_of V L none w hw with h | ⟨i, hi, hV⟩
  · exact absurd h (by simp)
  · obtain ⟨S, hS, hfS⟩ := hB i hi w hV
    obtain ⟨w', hw'eq, hle⟩ := h1 S hS
    have hww : w' = w := Option.some.inj (hw'eq.symm.trans hw)
    exact ⟨S, hS, by omega⟩

private theorem scd_congr {o : Option ℕ} {P Q : Finset ℕ → Prop} {f : Finset ℕ → ℕ}
    (h : ∀ S, P S ↔ Q S) (hO : scdOpt o P f) : scdOpt o Q f := by
  obtain ⟨h1, h2⟩ := hO
  refine ⟨fun S hS => h1 S ((h S).mpr hS), fun w hw => ?_⟩
  obtain ⟨S, hS, hf⟩ := h2 w hw
  exact ⟨S, (h S).mp hS, hf⟩

private theorem scd_isOptMin {o : Option ℕ} {P : Finset ℕ → Prop} {f : Finset ℕ → ℕ}
    (h : scdOpt o P f) : IsOptMin o P f := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨fun ho S hS => ?_, fun hall => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨w', hw', _⟩ := h1 S hS
    rw [ho] at hw'
    cases hw'
  · cases o with
    | none => rfl
    | some w =>
      obtain ⟨S, hS, _⟩ := h2 w rfl
      exact absurd hS (hall S)
  · obtain ⟨S, hS, hfS⟩ := h2 w hw
    refine ⟨⟨S, hS, hfS⟩, fun S' hS' => ?_⟩
    obtain ⟨w', hw'eq, hle⟩ := h1 S' hS'
    have hww : w' = w := Option.some.inj (hw'eq.symm.trans hw)
    rw [← hww]
    exact hle

private theorem scd_zero (I : SCInst) (tab : List (Option ℕ)) :
    scdOpt (dpStep I tab 0) (fun S => S ⊆ range I.m ∧ scdBits I.n 0 ⊆ unionOf I S) I.weight := by
  have h0 : dpStep I tab 0 = some 0 := by simp [dpStep]
  have hb : scdBits I.n 0 = ∅ := by
    ext u
    simp [scdBits]
  rw [h0, hb]
  refine ⟨fun S _ => ⟨0, rfl, Nat.zero_le _⟩, fun w hw => ?_⟩
  have hw0 : w = 0 := (Option.some.inj hw).symm
  exact ⟨∅, ⟨Finset.empty_subset _, Finset.empty_subset _⟩, by simp [SCInst.weight, hw0]⟩

private theorem scd_step (I : SCInst) {X : ℕ} (hX : X < 2 ^ I.n) (hX0 : X ≠ 0)
    (tab : List (Option ℕ))
    (ih : ∀ Y < X, scdOpt (tab.getD Y none)
      (fun S => S ⊆ range I.m ∧ scdBits I.n Y ⊆ unionOf I S) I.weight) :
    scdOpt (dpStep I tab X) (fun S => S ⊆ range I.m ∧ scdBits I.n X ⊆ unionOf I S) I.weight := by
  have hYlt : ∀ i, X &&& setMask (I.setOf i) ≠ 0 → X - (X &&& setMask (I.setOf i)) < X :=
    fun i hi => Nat.sub_lt (Nat.pos_of_ne_zero hX0) (Nat.pos_of_ne_zero hi)
  have hDsub : ∀ i, scdBits I.n X \ I.setOf i ⊆ range I.n :=
    fun i => (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
  have ihD : ∀ i, X &&& setMask (I.setOf i) ≠ 0 →
      scdOpt (tab.getD (X - (X &&& setMask (I.setOf i))) none)
        (fun S => S ⊆ range I.m ∧ scdBits I.n X \ I.setOf i ⊆ unionOf I S) I.weight := by
    intro i hi
    have hEq : X - (X &&& setMask (I.setOf i)) = setMask (scdBits I.n X \ I.setOf i) := by
      rw [scd_and hX, scd_sub hX]
    have h := ih _ (hYlt i hi)
    rw [hEq] at h ⊢
    rw [scd_bits_setMask (hDsub i)] at h
    exact h
  unfold dpStep
  rw [if_neg hX0]
  refine scd_fold _ (fun i => (tab.getD (X - (X &&& setMask (I.setOf i))) none).map
    (· + I.wtOf i)) _ _ ?_ ?_
  · intro S hS
    obtain ⟨hSm, hSU⟩ := hS
    obtain ⟨u0, hu0⟩ := scd_nonempty hX hX0
    obtain ⟨i, hiS, hu0i⟩ : ∃ i ∈ S, u0 ∈ I.setOf i := by
      have h := hSU hu0
      simpa [unionOf] using h
    have hi0 : X &&& setMask (I.setOf i) ≠ 0 := by
      rw [scd_and hX]
      exact scd_setMask_ne_zero (Finset.mem_inter.mpr ⟨hu0, hu0i⟩)
    have hmemL : i ∈ (List.range I.m).filter (fun i => X &&& setMask (I.setOf i) ≠ 0) := by
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr (Finset.mem_range.mp (hSm hiS)), by simpa using hi0⟩
    have hcov : scdBits I.n X \ I.setOf i ⊆ unionOf I (S.erase i) := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      obtain ⟨j, hjS, huj⟩ : ∃ j ∈ S, u ∈ I.setOf j := by
        have h := hSU hu.1
        simpa [unionOf] using h
      have hji : j ≠ i := fun h => hu.2 (h ▸ huj)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hjS⟩, huj⟩
    obtain ⟨w, hw, hwle⟩ := (ihD i hi0).1 (S.erase i)
      ⟨fun j hj => hSm (Finset.mem_of_mem_erase hj), hcov⟩
    refine ⟨i, hmemL, w + I.wtOf i, ?_, ?_⟩
    · rw [hw]
      rfl
    · have hsum := Finset.add_sum_erase S I.wtOf hiS
      unfold SCInst.weight at hwle ⊢
      omega
  · intro i hi v hv
    have hi0 : X &&& setMask (I.setOf i) ≠ 0 := by
      simpa using (List.mem_filter.mp hi).2
    have him : i < I.m := List.mem_range.mp (List.mem_filter.mp hi).1
    have hv2 : Option.map (· + I.wtOf i) (tab.getD (X - (X &&& setMask (I.setOf i))) none) = some v := hv
    cases hg : tab.getD (X - (X &&& setMask (I.setOf i))) none with
    | none => rw [hg] at hv2; simp at hv2
    | some u =>
      rw [hg] at hv2
      have hv' : u + I.wtOf i = v := Option.some.inj hv2
      obtain ⟨S', ⟨hS'm, hS'U⟩, hwS'⟩ := (ihD i hi0).2 u hg
      refine ⟨insert i S', ⟨?_, ?_⟩, ?_⟩
      · exact Finset.insert_subset (Finset.mem_range.mpr him) hS'm
      · intro u' hu'
        by_cases hf : u' ∈ I.setOf i
        · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_self _ _, hf⟩
        · have hd : u' ∈ scdBits I.n X \ I.setOf i := Finset.mem_sdiff.mpr ⟨hu', hf⟩
          obtain ⟨j, hjS', hj⟩ : ∃ j ∈ S', u' ∈ I.setOf j := by
            have h := hS'U hd
            simpa [unionOf] using h
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hjS', hj⟩
      · unfold SCInst.weight at hwS' ⊢
        by_cases hmem : i ∈ S'
        · rw [Finset.insert_eq_of_mem hmem]
          omega
        · rw [Finset.sum_insert hmem]
          omega

private theorem scd_table_len (I : SCInst) : ∀ k : ℕ,
    ((List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) []).length = k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_concat, List.length_append, scd_table_len I k]
    simp

private theorem scd_table (I : SCInst) : ∀ k, k ≤ 2 ^ I.n → ∀ Y < k,
    scdOpt (((List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) []).getD Y none)
      (fun S => S ⊆ range I.m ∧ scdBits I.n Y ⊆ unionOf I S) I.weight
  | 0, _, Y, hY => absurd hY (Nat.not_lt_zero _)
  | k + 1, hk, Y, hY => by
    have ih := scd_table I k (by omega)
    have hlen := scd_table_len I k
    rw [List.range_succ, List.foldl_concat]
    rcases Nat.lt_or_ge Y k with hYk | hYk
    · rw [List.getD_append _ _ _ Y (by rw [hlen]; exact hYk)]
      exact ih Y hYk
    · have hYeq : Y = k := by omega
      rw [hYeq]
      rw [List.getD_append_right _ _ _ _ (le_of_eq hlen), hlen, Nat.sub_self, List.getD_cons_zero]
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0]
        exact scd_zero I _
      · exact scd_step I (by omega) (by omega) _ (fun Z hZ => ih Z hZ)

theorem scDP_correct (I : SCInst) (hwf : I.WellFormed) :
    IsOptMin (scDP I) I.IsCover I.weight := by
  have hpos : 0 < 2 ^ I.n := by positivity
  have hT := scd_table I (2 ^ I.n) le_rfl (2 ^ I.n - 1) (by omega)
  have hfull : scdBits I.n (2 ^ I.n - 1) = range I.n := by
    ext u
    simp [scdBits, Nat.testBit_two_pow_sub_one]
  rw [hfull] at hT
  have hscDP : scDP I = ((List.range (2 ^ I.n)).foldl (fun tab X => tab ++ [dpStep I tab X]) []).getD
      (2 ^ I.n - 1) none := rfl
  rw [hscDP]
  apply scd_isOptMin
  refine scd_congr (Q := I.IsCover) ?_ hT
  intro S
  constructor
  · rintro ⟨hSm, hsub⟩
    refine ⟨fun i hi => Finset.mem_range.mp (hSm hi), Finset.Subset.antisymm ?_ hsub⟩
    intro u hu
    obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hu
    have hjm : j < I.m := Finset.mem_range.mp (hSm hj)
    have hmem : u ∈ I.sets.getD j [] := by
      unfold SCInst.setOf at huj
      exact List.mem_toFinset.mp huj
    have hF : I.sets.getD j [] ∈ I.sets := by
      have hj' : j < I.sets.length := hjm
      rw [List.getD_eq_getElem _ _ hj']
      exact List.getElem_mem hj'
    exact Finset.mem_range.mpr (hwf.2.1 _ hF u hmem)
  · rintro ⟨hi, heq⟩
    refine ⟨fun i hi' => Finset.mem_range.mpr (hi i hi'), ?_⟩
    unfold unionOf
    rw [heq]

end RingCSP.Cont.SC
