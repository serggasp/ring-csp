module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Sparse2.PSImage
public import RingCSP.Sparse2.PPRec
public import RingCSP.Sparse2.PPOmega

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack
/-! ## Helpers (prefix `TSmall_`) -/

private theorem TSmall_fold : ∀ (L : List (Option ℕ)) (acc : Option ℕ) (w : ℕ),
    L.foldl optMax acc = some w →
      (∀ a, acc = some a → a ≤ w) ∧ (acc = some w ∨ ∃ x ∈ L, x = some w) ∧
        ∀ x ∈ L, ∀ y, x = some y → y ≤ w := by
  intro L
  induction L with
  | nil =>
    intro acc w h
    simp only [List.foldl_nil] at h
    subst h
    refine ⟨fun a ha => ?_, Or.inl rfl, fun x hx => by simp at hx⟩
    injection ha with ha
    omega
  | cons x L ih =>
    intro acc w h
    simp only [List.foldl_cons] at h
    obtain ⟨A1, A2, A3⟩ := ih _ w h
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      subst ha
      cases x with
      | none => exact A1 a (by simp [optMax])
      | some b =>
        have := A1 (max a b) (by simp [optMax])
        omega
    · rcases A2 with h2 | ⟨x', hx', hx''⟩
      · cases acc with
        | none =>
          cases x with
          | none => simp [optMax] at h2
          | some b =>
            right
            exact ⟨some b, List.mem_cons_self, by simpa [optMax] using h2⟩
        | some a =>
          cases x with
          | none =>
            left
            simpa [optMax] using h2
          | some b =>
            simp only [optMax, Option.some.injEq] at h2
            rcases (show max a b = a ∨ max a b = b by omega) with hm | hm
            · left; rw [hm] at h2; rw [h2]
            · right; exact ⟨some b, List.mem_cons_self, by rw [hm] at h2; rw [h2]⟩
      · exact Or.inr ⟨x', List.mem_cons_of_mem _ hx', hx''⟩
    · intro x' hx' y hy
      rcases List.mem_cons.mp hx' with rfl | hx''
      · subst hy
        cases acc with
        | none => exact A1 y (by simp [optMax])
        | some a =>
          have := A1 (max a y) (by simp [optMax])
          omega
      · exact A3 x' hx'' y hy

private theorem TSmall_isSome : ∀ (L : List (Option ℕ)) (acc : Option ℕ),
    (acc.isSome = true ∨ ∃ x ∈ L, x.isSome = true) → (L.foldl optMax acc).isSome = true := by
  intro L
  induction L with
  | nil =>
    intro acc h
    rcases h with h | ⟨x, hx, -⟩
    · exact h
    · simp at hx
  | cons x L ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hys⟩
    · left
      cases acc with
      | none => simp at h
      | some a => cases x <;> simp [optMax]
    · rcases List.mem_cons.mp hy with rfl | hy'
      · left
        cases acc with
        | none => simp [optMax, hys]
        | some a => cases y <;> simp_all [optMax]
      · right; exact ⟨y, hy', hys⟩

private theorem TSmall_none : ∀ (L : List (Option ℕ)), (∀ x ∈ L, x = none) →
    L.foldl optMax none = none := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons x L ih =>
    intro h
    have hx : x = none := h x List.mem_cons_self
    subst hx
    simp only [List.foldl_cons]
    apply ih
    intro y hy
    exact h y (List.mem_cons_of_mem _ hy)

private theorem TSmall_tjJ (z : TC) (j : ℕ) (hj : 1 ≤ j) : tjJ (z, j - 1) = j := by
  unfold tjJ
  simp only
  omega

private theorem TSmall_m (I : PI) (N P hi : ℕ) :
    (toSP (imgInst I N P hi)).m = (toSP I).m := by
  simp [SPInst.m, toSP, imgInst, piSets]

private theorem TSmall_wtL (I : PI) (l : List ℕ) (hl : l.Nodup) :
    wtL (piWt I) l = (toSP I).weight l.toFinset := by
  show (l.map fun i => (piWt I).getD i 0).sum = l.toFinset.sum fun i => (piWt I).getD i 0
  rw [List.sum_toFinset _ hl]

private theorem TSmall_rangeP (pad : List Unit) (N : ℕ) (h : N ≤ pad.length) :
    (rangeP pad N).toFinset = Finset.Icc 1 N := by
  have e : rangeP pad N = (List.range' 0 N).map (· + 1) := by
    unfold rangeP
    have h1 : ((pad.take N).zipIdx.map fun p => p.2 + 1) =
        ((pad.take N).zipIdx.map fun p => p.2).map (· + 1) := by
      rw [List.map_map]; rfl
    rw [h1, List.zipIdx_map_snd, List.length_take, min_eq_left h]
  ext v
  rw [e, List.mem_toFinset, Finset.mem_Icc, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [List.mem_range'_1] at ha
    omega
  · intro hv
    exact ⟨v - 1, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩

private abbrev TSmall_C (z : TC) (j hi : ℕ) : PCtx :=
  (tcPad z, imgInst (tcI z) (psN (tcD z) j) (tcPn z) hi, tcD z, leastPrimeAbove (psN (tcD z) j))

private theorem TSmall_ctx_eq (z : TC) (j : ℕ) (hj : 1 ≤ j) (hi : ℕ) :
    tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi = TSmall_C z j hi := by
  unfold tpPpCtx TSmall_C
  rw [TSmall_tjJ z j hj]

private theorem TSmall_padle (z : TC) (hz : TCOK z) (j : ℕ)
    (hjm : j ≤ (piSets (tcI z)).length) :
    ppPadLen (psN (tcD z) j) (tcD z) j ≤ (tcPad z).length := by
  obtain ⟨-, -, -, hpad, -⟩ := hz
  refine le_trans ?_ hpad
  unfold ppPadLen tpPadLen psPadLen psN
  have h1 : (tcD z * j) ^ 2 ≤ (tcD z * (piSets (tcI z)).length) ^ 2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hjm) 2
  have h2 : Nat.clog 2 ((tcD z * j) ^ 2) ≤ Nat.clog 2 ((tcD z * (piSets (tcI z)).length) ^ 2) :=
    Nat.clog_mono_right 2 h1
  have h3 : tcD z * j ≤ tcD z * (piSets (tcI z)).length := Nat.mul_le_mul_left _ hjm
  omega

private theorem TSmall_ctx (z : TC) (hz : TCOK z) (j : ℕ) (hj : 1 ≤ j)
    (hjm : j ≤ (piSets (tcI z)).length) (hi : ℕ) :
    PCtxOK (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j := by
  have hpl := TSmall_padle z hz j hjm
  obtain ⟨hI, hd, -, -, -⟩ := hz
  have hdj : 1 ≤ tcD z * j := Nat.mul_pos (by omega) hj
  have hN1 : 1 ≤ psN (tcD z) j := by unfold psN; nlinarith
  rw [TSmall_ctx_eq z j hj hi]
  unfold PCtxOK
  refine ⟨PSImage_ok (tcI z) (tcD z) _ _ hi hI hN1, (by show 1 ≤ tcD z; omega), hj, ?_, ?_, rfl⟩
  · show j ≤ psN (tcD z) j
    unfold psN
    nlinarith
  · exact hpl

private theorem TSmall_back (z : TC) (hz : TCOK z) (j : ℕ) (hj : 1 ≤ j)
    (hjm : j ≤ (piSets (tcI z)).length) (hi : ℕ) (l : List ℕ)
    (hl : ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
      (rangeP (tcPad z) (psN (tcD z) j)) = some l) :
    (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) l.toFinset ∧ l.toFinset.card = j ∧
      l.Nodup := by
  have hctx := TSmall_ctx z hz j hj hjm hi
  rw [TSmall_ctx_eq z j hj hi] at hctx hl
  have hz2 := hz
  obtain ⟨hI, -, -, -, -⟩ := hz2
  have hNpad : psN (tcD z) j ≤ (tcPad z).length := by
    have h0 : psN (tcD z) j ≤ ppPadLen (psN (tcD z) j) (tcD z) j := by
      unfold ppPadLen; omega
    exact le_trans h0 (TSmall_padle z hz j hjm)
  have hrange := TSmall_rangeP (tcPad z) (psN (tcD z) j) hNpad
  obtain ⟨hpair, hpf⟩ := (PPRec_spec _ j hctx (rangeP (tcPad z) (psN (tcD z) j))).2 l hl
  rw [hrange] at hpf
  have hb := PSImage_back (tcI z) (tcD z) (psN (tcD z) j) (tcPn z) hi hI
    (Finset.Icc 1 (psN (tcD z) j)) l.toFinset hpf.1
  exact ⟨hb.1, hpf.2.1, List.Pairwise.imp (fun h => ne_of_lt h) hpair⟩

private theorem TSmall_compl (z : TC) (hz : TCOK z) (j : ℕ) (hj : 1 ≤ j)
    (hjm : j ≤ (piSets (tcI z)).length) (F : Finset ℕ)
    (hF : (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F) (hcard : F.card = j) :
    ∃ hi < (tcPn z - 1) * tcPn z, ∃ l,
      ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
        (rangeP (tcPad z) (psN (tcD z) j)) = some l ∧
      (toSP (tcI z)).weight F ≤ wtL (piWt (tcI z)) l := by
  have hz2 := hz
  obtain ⟨hI, hd, -, hpad, hPn⟩ := hz2
  have hdj : 1 ≤ tcD z := by omega
  have hN : 1 ≤ psN (tcD z) j := by
    unfold psN
    have : 1 ≤ tcD z * j := Nat.mul_pos (by omega) hj
    nlinarith
  have hsub : ∀ i ∈ F, (toSP (tcI z)).setOf i ⊆ Finset.Icc 1 (piN (tcI z)) :=
    fun i hi => (hF.1 i hi).2
  have hmemA : ∀ i ∈ F, (piSets (tcI z)).getD i [] ∈ piSets (tcI z) := by
    intro i hi
    have hlt : i < (piSets (tcI z)).length := (hF.1 i hi).1
    simp [List.getD_eq_getElem?_getD, hlt]
  have hcardS : ∀ i ∈ F, ((toSP (tcI z)).setOf i).card ≤ tcD z := by
    intro i hi
    exact (hI.2 _ (hmemA i hi)).2.1
  have hU : F.biUnion (toSP (tcI z)).setOf ⊆ Finset.Icc 1 (piN (tcI z)) :=
    Finset.biUnion_subset.2 hsub
  have hUc : (F.biUnion (toSP (tcI z)).setOf).card ≤ j * tcD z := by
    calc (F.biUnion (toSP (tcI z)).setOf).card
        ≤ ∑ i ∈ F, ((toSP (tcI z)).setOf i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ F, tcD z := Finset.sum_le_sum hcardS
      _ = j * tcD z := by rw [Finset.sum_const, hcard, smul_eq_mul]
  have hUN : (F.biUnion (toSP (tcI z)).setOf).card ^ 2 ≤ psN (tcD z) j := by
    unfold psN
    calc (F.biUnion (toSP (tcI z)).setOf).card ^ 2 ≤ (j * tcD z) ^ 2 :=
          Nat.pow_le_pow_left hUc 2
      _ = (tcD z * j) ^ 2 := by ring
  have hn : 1 ≤ piN (tcI z) := by
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hiF⟩ := hne
    have hA := (hI.2 _ (hmemA i hiF)).1
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hA
    have haS : a ∈ (toSP (tcI z)).setOf i := List.mem_toFinset.mpr ha
    have := Finset.mem_Icc.mp (hsub i hiF haS)
    omega
  obtain ⟨hi, hhi, hinj⟩ := PSImage_inj (piN (tcI z)) (psN (tcD z) j) hn hN _ hU hUN
  rw [← hPn] at hhi
  have hinj' : Set.InjOn (hashP (tcPn z) (psN (tcD z) j) hi)
      ((F.biUnion (toSP (tcI z)).setOf : Finset ℕ) : Set ℕ) := by
    rw [hPn]; exact hinj
  have himg : (toSP (imgInst (tcI z) (psN (tcD z) j) (tcPn z) hi)).IsPackIn
      (Finset.Icc 1 (psN (tcD z) j)) F :=
    PSImage_fwd (tcI z) (tcD z) (psN (tcD z) j) (tcPn z) hi hI hN F hF hinj'
  have hC := TSmall_ctx z hz j hj hjm hi
  rw [TSmall_ctx_eq z j hj hi] at hC
  have hNpad : psN (tcD z) j ≤ (tcPad z).length := by
    have h0 : psN (tcD z) j ≤ ppPadLen (psN (tcD z) j) (tcD z) j := by
      unfold ppPadLen; omega
    exact le_trans h0 (TSmall_padle z hz j hjm)
  have hrange := TSmall_rangeP (tcPad z) (psN (tcD z) j) hNpad
  have hspec := PPRec_spec _ j hC (rangeP (tcPad z) (psN (tcD z) j))
  rw [hrange] at hspec
  obtain ⟨l, hl⟩ : ∃ l, ppVal (TSmall_C z j hi) j (rangeP (tcPad z) (psN (tcD z) j)) = some l := by
    cases h : ppVal (TSmall_C z j hi) j (rangeP (tcPad z) (psN (tcD z) j)) with
    | none => exact absurd hcard (hspec.1.mp h F himg)
    | some l => exact ⟨l, rfl⟩
  refine ⟨hi, hhi, ?_⟩
  rw [TSmall_ctx_eq z j hj hi]
  refine ⟨l, hl, ?_⟩
  obtain ⟨hpair, hpf⟩ := (PPRec_spec _ j hC (rangeP (tcPad z) (psN (tcD z) j))).2 l hl
  rw [hrange] at hpf
  have hom := hpf.2.2 F himg hcard
  have hnd : l.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hpair
  have hFlt : ∀ i ∈ F, i < (toSP (imgInst (tcI z) (psN (tcD z) j) (tcPn z) hi)).m := by
    intro i hi'
    rw [TSmall_m]
    exact (hF.1 i hi').1
  have hLlt : ∀ i ∈ l.toFinset, i < (toSP (imgInst (tcI z) (psN (tcD z) j) (tcPn z) hi)).m :=
    fun i hi' => (hpf.1.1 i hi').1
  have hw := PPOmega_weight (toSP (imgInst (tcI z) (psN (tcD z) j) (tcPn z) hi)) F l.toFinset
    hFlt hLlt hom
  rw [TSmall_wtL (tcI z) l hnd]
  exact hw

/-- The list of the values of the hash entries. -/
private def TSmall_L (z : TC) (j : ℕ) : List (Option ℕ) :=
  (List.range ((tcPn z - 1) * tcPn z)).map fun hi =>
    (ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
      (rangeP (tcPad z) (psN (tcD z) j))).map (wtL (piWt (tcI z)))

private theorem TSmall_eq (z : TC) (j : ℕ) : tpSmallVal z j = (TSmall_L z j).foldl optMax none :=
  rfl

private theorem TSmall_elem (z : TC) (j : ℕ) (x : Option ℕ) (hx : x ∈ TSmall_L z j) :
    ∃ hi < (tcPn z - 1) * tcPn z,
      x = (ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
        (rangeP (tcPad z) (psN (tcD z) j))).map (wtL (piWt (tcI z))) := by
  unfold TSmall_L at hx
  obtain ⟨hi, hhi, rfl⟩ := List.mem_map.mp hx
  exact ⟨hi, List.mem_range.mp hhi, rfl⟩

private theorem TSmall_mem (z : TC) (j : ℕ) (hi : ℕ) (hhi : hi < (tcPn z - 1) * tcPn z) :
    (ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
        (rangeP (tcPad z) (psN (tcD z) j))).map (wtL (piWt (tcI z))) ∈ TSmall_L z j :=
  List.mem_map.mpr ⟨hi, List.mem_range.mpr hhi, rfl⟩

/-! ## The statement -/

theorem TSmall_spec (z : TC) (hz : TCOK z) (j : ℕ) (hj : 1 ≤ j)
    (hjm : j ≤ (piSets (tcI z)).length) :
    (tpSmallVal z j = none ↔
        ∀ F, (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F → F.card ≠ j) ∧
      ∀ w, tpSmallVal z j = some w →
        IsMax w (fun F => (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F ∧ F.card = j)
          (toSP (tcI z)).weight := by
  refine ⟨⟨fun hnone F hF hcard => ?_, fun hno => ?_⟩, fun w hw => ?_⟩
  · rw [TSmall_eq] at hnone
    obtain ⟨hi, hhi, l, hl, hw⟩ := TSmall_compl z hz j hj hjm F hF hcard
    have hfv : (ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
        (rangeP (tcPad z) (psN (tcD z) j))).map (wtL (piWt (tcI z))) = some (wtL (piWt (tcI z)) l) := by
      rw [hl]; rfl
    have key := TSmall_isSome (TSmall_L z j) none
      (Or.inr ⟨_, TSmall_mem z j hi hhi, by rw [hfv]; rfl⟩)
    rw [hnone] at key
    simp at key
  · apply TSmall_none
    intro x hx
    obtain ⟨hi, -, rfl⟩ := TSmall_elem z j x hx
    cases h : ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
        (rangeP (tcPad z) (psN (tcD z) j)) with
    | none => rfl
    | some l =>
      exfalso
      obtain ⟨hpk, hcd, -⟩ := TSmall_back z hz j hj hjm hi l h
      exact hno _ hpk hcd
  · rw [TSmall_eq] at hw
    obtain ⟨-, hA2, hA3⟩ := TSmall_fold _ _ _ hw
    rcases hA2 with h2 | ⟨x, hx, hxw⟩
    · simp at h2
    obtain ⟨hi, hhi, hxe⟩ := TSmall_elem z j x hx
    rw [hxe] at hxw
    obtain ⟨l, hl, hlw⟩ : ∃ l, ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
        (rangeP (tcPad z) (psN (tcD z) j)) = some l ∧ wtL (piWt (tcI z)) l = w := by
      cases h : ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi) j
          (rangeP (tcPad z) (psN (tcD z) j)) with
      | none => simp [h] at hxw
      | some l => exact ⟨l, rfl, by simpa [h] using hxw⟩
    obtain ⟨hpk, hcd, hnd⟩ := TSmall_back z hz j hj hjm hi l hl
    unfold RingCSPSpecCont.IsMax
    refine ⟨⟨l.toFinset, ⟨hpk, hcd⟩, ?_⟩, ?_⟩
    · rw [← TSmall_wtL (tcI z) l hnd]
      exact hlw
    · rintro F ⟨hFp, hFc⟩
      obtain ⟨hi', hhi', l', hl', hw'⟩ := TSmall_compl z hz j hj hjm F hFp hFc
      have hfv : (ppVal (tpPpCtx (z, j - 1) (leastPrimeAbove (psN (tcD z) j)) hi') j
          (rangeP (tcPad z) (psN (tcD z) j))).map (wtL (piWt (tcI z)))
          = some (wtL (piWt (tcI z)) l') := by
        rw [hl']; rfl
      have hle := hA3 _ (TSmall_mem z j hi' hhi') _ hfv
      exact le_trans hw' hle

end RingCSP.Sparse2
