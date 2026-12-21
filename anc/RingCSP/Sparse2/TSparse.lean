module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Sparse2.PSCover
public import RingCSP.Sparse2.TFamVal

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

private theorem TSparse_opt_none (a b : Option ℕ) : optMax a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [optMax]

private theorem TSparse_opt_iff (acc b : Option ℕ) (W : ℕ) (ha : ∀ x, acc = some x → x ≤ W)
    (hb : ∀ x, b = some x → x ≤ W) : optMax acc b = some W ↔ acc = some W ∨ b = some W := by
  rcases acc with _ | x <;> rcases b with _ | y
  · simp [optMax]
  · simp [optMax]
  · simp [optMax]
  · have h1 := ha x rfl
    have h2 := hb y rfl
    simp only [optMax, Option.some.injEq, Option.some.inj]
    constructor <;> intro h <;> omega

private theorem TSparse_opt_le (acc b : Option ℕ) (W a : ℕ) (ha : ∀ x, acc = some x → x ≤ W)
    (hb : ∀ x, b = some x → x ≤ W) (h : optMax acc b = some a) : a ≤ W := by
  rcases acc with _ | x <;> rcases b with _ | y
  · simp [optMax] at h
  · have := hb y rfl
    simp [optMax] at h
    omega
  · have := ha x rfl
    simp [optMax] at h
    omega
  · have := ha x rfl
    have := hb y rfl
    simp [optMax] at h
    omega

/-- Folding `optMax` from `acc`: the value is `none` iff all values are `none`. -/
private theorem TSparse_foldNone (f : List ℕ → Option ℕ) (L : List (List ℕ)) :
    ∀ acc : Option ℕ, (L.foldl (fun acc F => optMax acc (f F)) acc = none ↔
      acc = none ∧ ∀ s ∈ L, f s = none) := by
  induction L with
  | nil => intro acc; simp
  | cons s L ih =>
    intro acc
    rw [List.foldl_cons, ih, TSparse_opt_none]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact h2
        · exact h3 t ht⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 s (by simp)⟩, fun t ht => h2 t (List.mem_cons_of_mem _ ht)⟩

/-- Folding `optMax` from `acc` with all values at most `W`: the value is `some W` iff `acc` or
some listed value is `some W`. -/
private theorem TSparse_foldSome (f : List ℕ → Option ℕ) (W : ℕ) (L : List (List ℕ)) :
    ∀ acc : Option ℕ, (∀ s ∈ L, ∀ a, f s = some a → a ≤ W) → (∀ a, acc = some a → a ≤ W) →
    (L.foldl (fun acc F => optMax acc (f F)) acc = some W ↔
      acc = some W ∨ ∃ s ∈ L, f s = some W) := by
  induction L with
  | nil => intro acc _ _; simp
  | cons s L ih =>
    intro acc hL hacc
    have hb : ∀ a, f s = some a → a ≤ W := hL s (by simp)
    have hopt : ∀ a, optMax acc (f s) = some a → a ≤ W :=
      fun a ha => TSparse_opt_le acc (f s) W a hacc hb ha
    rw [List.foldl_cons, ih (optMax acc (f s)) (fun t ht a ha => hL t (List.mem_cons_of_mem _ ht) a ha) hopt,
      TSparse_opt_iff acc (f s) W hacc hb]
    constructor
    · rintro ((h | h) | ⟨t, ht, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, by simp, h⟩
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, h⟩
    · rintro (h | ⟨t, ht, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨t, ht, h⟩

/-- A packing of the instance inside `[1, n]` once its sets are indexed below `m`. -/
private theorem TSparse_inPack (I : PI) (d : ℕ) (hI : PIOK I d) (Q : Finset ℕ)
    (hQ : ∀ i ∈ Q, i < (piSets I).length)
    (hPD : (Q : Set ℕ).PairwiseDisjoint (toSP I).setOf) :
    (toSP I).IsPackIn (Finset.Icc 1 (piN I)) Q := by
  refine ⟨fun i hi => ⟨hQ i hi, ?_⟩, hPD⟩
  intro x hx
  have hmem : (piSets I).getD i [] ∈ piSets I := by
    rw [List.getD_eq_getElem _ _ (hQ i hi)]
    exact List.getElem_mem _
  obtain ⟨-, -, hv⟩ := hI.2 _ hmem
  have hx' : x ∈ (piSets I).getD i [] := List.mem_toFinset.mp hx
  exact Finset.mem_Icc.mpr (hv x hx')

/-- The value of `famVal` on a listed set: it is the weight of a packing of the instance, and
every packing inside the set has at most that weight. -/
private theorem TSparse_fam (I : PI) (d j : ℕ) (hI : PIOK I d) (s : List ℕ) (hs : s.Nodup)
    (hlt : ∀ i ∈ s, i < (piSets I).length) (a : ℕ) (h : famVal I j s = some a) :
    (∃ Q, (toSP I).IsPackIn (Finset.Icc 1 (piN I)) Q ∧ Q.card = j ∧ (toSP I).weight Q = a) ∧
      ∀ Q, (toSP I).IsPackIn (Finset.Icc 1 (piN I)) Q → Q.card = j → Q ⊆ s.toFinset →
        (toSP I).weight Q ≤ a := by
  obtain ⟨⟨Q, ⟨hQs, hQc, hQPD⟩, hQw⟩, hmax⟩ := (TFamVal_spec I j s hs hlt hI.1).2 a h
  have hQlt : ∀ i ∈ Q, i < (piSets I).length :=
    fun i hi => hlt i (List.mem_toFinset.mp (hQs hi))
  refine ⟨⟨Q, TSparse_inPack I d hI Q hQlt hQPD, hQc, hQw⟩, fun R hR hRc hRs => ?_⟩
  exact hmax R ⟨hRs, hRc, hR.2⟩

theorem TSparse_spec (z : TC) (hz : TCOK z) (j : ℕ) (hj : 1 ≤ j)
    (hjm : j ≤ (piSets (tcI z)).length) (hbig : tpSmall (tcD z) (tcB z) j = false) :
    PSDOK (tpPSDv z j) ∧
    (tpSparseVal z j = none ↔
        ∀ F, (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F → F.card ≠ j) ∧
      ∀ w, tpSparseVal z j = some w →
        IsMax w (fun F => (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F ∧ F.card = j)
          (toSP (tcI z)).weight := by
  obtain ⟨hI, hd2, hB, hpad, hPn⟩ := hz
  have hd1 : 1 ≤ tcD z := by omega
  have hdj : 2 ≤ tcD z * j := by nlinarith
  set ρ := tpRho (tcD z) (tcB z) j with hρdef
  have hclρ : Nat.clog 2 (tcD z * j) ≤ ρ := by
    rw [hρdef]; exact le_max_right _ _
  have hdjρ : tcD z * j ≤ 2 ^ ρ :=
    (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hclρ)
  have hρ1 : 1 ≤ ρ := by
    by_contra h0
    have h0' : ρ = 0 := by omega
    rw [h0'] at hdjρ
    simp at hdjρ
    omega
  have hsmall : 2 * ρ ≤ j := by
    have hbig' : ¬ (j < 2 * tpRho (tcD z) (tcB z) j) := by
      intro h
      unfold tpSmall at hbig
      rw [decide_eq_true h] at hbig
      cases hbig
    rw [← hρdef] at hbig'
    omega
  have hρm : ρ ≤ (piSets (tcI z)).length := by omega
  have hlog : Real.logb 2 ((tcD z : ℝ) * (j : ℝ)) ≤ (ρ : ℝ) := by
    have hpos : (0 : ℝ) < (tcD z : ℝ) * (j : ℝ) := by
      have h1 : (0 : ℝ) < (tcD z : ℝ) := by exact_mod_cast (by omega : 0 < tcD z)
      have h2 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      exact mul_pos h1 h2
    rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
    exact_mod_cast hdjρ
  have hpadle : psPadLen (psN (tcD z) j) (tcD z) ρ ≤ (tcPad z).length := by
    refine le_trans ?_ hpad
    unfold tpPadLen
    unfold psPadLen psN
    have h1 : (tcD z * j) ^ 2 ≤ (tcD z * (piSets (tcI z)).length) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hjm) 2
    have h2 := Nat.clog_mono_right 2 h1
    have h3 : tcD z * ρ ≤ tcD z * (piSets (tcI z)).length :=
      Nat.mul_le_mul_left _ hρm
    linarith
  -- the projections of the data of `j` (`tjJ (z, j - 1) = j - 1 + 1`)
  have hJ : psJ (tpPSDv z j) = j := by
    show j - 1 + 1 = j
    omega
  have hR : psRho (tpPSDv z j) = ρ := by
    show tpRho (tcD z) (tcB z) (j - 1 + 1) = ρ
    rw [show j - 1 + 1 = j by omega]
  have hDI : psI (tpPSDv z j) = tcI z := rfl
  have hDd : psDd (tpPSDv z j) = tcD z := rfl
  have hPad : psPad (tpPSDv z j) = tcPad z := rfl
  have hDPn : psPn (tpPSDv z j) = tcPn z := rfl
  have hok : PSDOK (tpPSDv z j) := by
    unfold PSDOK
    rw [hJ, hR, hDI, hDd, hPad, hDPn]
    exact ⟨hI, hd1, hρ1, hsmall, hjm, hpadle, hPn, rfl, rfl⟩
  have hlog' : Real.logb 2 (((psDd (tpPSDv z j)) : ℝ) * ((psJ (tpPSDv z j)) : ℝ)) ≤
      ((psRho (tpPSDv z j)) : ℝ) := by
    rw [hDd, hJ, hR]
    exact hlog
  have hS := PSCover_spec (tpPSDv z j) hok hlog'
  rw [hDI, hJ, hDd, hR] at hS
  -- the packing of the instance with the largest weight is the target of `TSparse_fam`
  by_cases hP : ∃ F, (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F ∧ F.card = j
  · obtain ⟨s0, hs0, F0, hF0s, hF0pack, hF0c, hF0max⟩ := hS.2.1 hP
    have hbound : ∀ s ∈ psList (tpPSDv z j), ∀ a, famVal (tcI z) j s = some a →
        a ≤ (toSP (tcI z)).weight F0 := by
      intro s hs a ha
      obtain ⟨⟨Q, hQp, hQc, hQw⟩, -⟩ := TSparse_fam (tcI z) (tcD z) j hI s (hS.1 s hs).1
        (hS.1 s hs).2.1 a ha
      rw [← hQw]
      exact hF0max Q hQp hQc
    have hex : famVal (tcI z) j s0 = some ((toSP (tcI z)).weight F0) := by
      rcases hfa : famVal (tcI z) j s0 with _ | a
      · exfalso
        exact ((TFamVal_spec (tcI z) j s0 (hS.1 s0 hs0).1 (hS.1 s0 hs0).2.1 hI.1).1.mp hfa
          F0 hF0s hF0c) hF0pack.2
      · obtain ⟨⟨Q, hQp, hQc, hQw⟩, -⟩ := TSparse_fam (tcI z) (tcD z) j hI s0 (hS.1 s0 hs0).1
          (hS.1 s0 hs0).2.1 a hfa
        have h1 : (toSP (tcI z)).weight Q ≤ (toSP (tcI z)).weight F0 := hF0max Q hQp hQc
        have h3 : (toSP (tcI z)).weight F0 ≤ a :=
          ((TFamVal_spec (tcI z) j s0 (hS.1 s0 hs0).1 (hS.1 s0 hs0).2.1 hI.1).2 a hfa).2
            F0 ⟨hF0s, hF0c, hF0pack.2⟩
        have h4 : a = (toSP (tcI z)).weight F0 := by omega
        rw [h4]
    have hfold : (psList (tpPSDv z j)).foldl (fun acc F => optMax acc (famVal (tcI z) j F)) none
        = some ((toSP (tcI z)).weight F0) :=
      (TSparse_foldSome (famVal (tcI z) j) _ (psList (tpPSDv z j)) none hbound
        (fun a h => by cases h)).2 (Or.inr ⟨s0, hs0, hex⟩)
    have hfoldS : tpSparseVal z j = some ((toSP (tcI z)).weight F0) := hfold
    refine ⟨hok, ⟨fun h => ?_, fun H => absurd hF0c (H F0 hF0pack)⟩, fun w hw => ?_⟩
    · rw [hfoldS] at h
      cases h
    · rw [hfoldS] at hw
      have hw' := Option.some.inj hw
      subst hw'
      exact ⟨⟨F0, ⟨hF0pack, hF0c⟩, rfl⟩, fun R hR => hF0max R hR.1 hR.2⟩
  · have hnone : ∀ s ∈ psList (tpPSDv z j), famVal (tcI z) j s = none := by
      intro s hs
      rcases hfa : famVal (tcI z) j s with _ | a
      · rfl
      · exfalso
        obtain ⟨⟨Q, hQp, hQc, -⟩, -⟩ := TSparse_fam (tcI z) (tcD z) j hI s (hS.1 s hs).1
          (hS.1 s hs).2.1 a hfa
        exact hP ⟨Q, hQp, hQc⟩
    have hfold : tpSparseVal z j = none := (TSparse_foldNone (famVal (tcI z) j) _ none).2
      ⟨rfl, hnone⟩
    refine ⟨hok, ⟨fun _ F hF hc => absurd ⟨F, hF, hc⟩ hP, fun _ => hfold⟩, fun w hw => ?_⟩
    rw [hfold] at hw
    cases hw

end RingCSP.Sparse2
