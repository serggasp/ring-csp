module

public import RingCSP.Unif.UPTabDefs
public import RingCSP.Unif.UPTabParts
public import RingCSP.Unif.UPTabEqVec
public import RingCSP.Unif.UPTabEqGram
public import RingCSP.Unif.UPTabEqSym
public import RingCSP.Unif.PcCHch

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem UPTabEqTab_findNat_min (p : ℕ → Bool) (N : ℕ) :
    ∀ n < findNat p N, p n = false := by
  intro n hn
  unfold findNat at hn
  cases hf : (List.range N).find? p with
  | none =>
    rw [hf] at hn
    simp only [Option.getD_none] at hn
    rw [List.find?_eq_none] at hf
    simpa using hf n (List.mem_range.2 hn)
  | some m =>
    rw [hf] at hn
    simp only [Option.getD_some] at hn
    rw [List.find?_range_eq_some] at hf
    exact by simpa using hf.2.2 n hn

private theorem UPTabEqTab_find_none (P : ℕ → Bool) (m : ℕ) (hmin : ∀ n < m, P n = false) :
    (List.range m).find? P = none := by
  rw [List.find?_eq_none]
  intro x hx
  rw [List.mem_range] at hx
  simp [hmin x hx]

private theorem UPTabEqTab_find_some (P : ℕ → Bool) (m : ℕ) (hPm : P m = true)
    (hmin : ∀ n < m, P n = false) (k : ℕ) :
    (List.range (m + 1 + k)).find? P = some m := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [List.range_succ, List.find?_append, UPTabEqTab_find_none P m hmin]
    simp [hPm]
  | succ k ih =>
    rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, List.range_succ, List.find?_append, ih]
    simp

private theorem UPTabEqTab_findNat (P : ℕ → Bool) (N m : ℕ) (hm : m < N) (hPm : P m = true)
    (hmin : ∀ n < m, P n = false) : findNat P N = m := by
  unfold findNat
  have hN : N = m + 1 + (N - (m + 1)) := by omega
  rw [hN, UPTabEqTab_find_some P m hPm hmin]
  simp

private theorem UPTabEqTab_muIdx {Q h : ℕ} (x : ℕ) (hh : h ≤ Q) : muIdxQ (ptab Q) h x = muIdx h x := by
  unfold muIdxQ muIdx; rw [ptab_getD hh]

private theorem UPTabEqTab_ppart_sum (h i : ℕ) : (ppart h i).sum ≤ h := by
  unfold ppart
  rw [List.getD_eq_getElem?_getD]
  cases hg : (partsL h)[i]? with
  | none => simp
  | some l =>
    simp only [Option.getD_some]
    have := ((mem_partsL h l).1 (List.mem_of_getElem? hg)).2.1
    omega

private theorem UPTabEqTab_bvC {α : Type} (A : ROps α) {Q h : ℕ} (et : List (List α)) (v : ℕ)
    (hh : h ≤ Q) : bvCQ A (ptab Q) h et v = bvC A h et v := by
  unfold bvCQ bvC
  rw [UPTabEqTab_muIdx _ hh, ppartQ_ptab _ hh,
    productVQ_ptab _ _ _ (le_trans (UPTabEqTab_ppart_sum _ _) hh)]

private theorem UPTabEqTab_axC {α : Type} (A : ROps α) {Q h : ℕ} (ht et : List (List α)) (x : ℕ)
    (hh : h ≤ Q) : axCQ A (ptab Q) h ht et x = axC A h ht et x := by
  unfold axCQ axC
  rw [UPTabEqTab_muIdx _ hh, fVQ_ptab _ _ _ _ hh, phiVQ_ptab _ _ hh hh]

private theorem UPTabEqTab_rowL {Q h : ℕ} (s : ℤ) (hs : s ≤ 2 * h) (hQ : 4 * h + 1 ≤ Q) :
    rowLQ (ptab Q) h s = rowL h s := by
  unfold rowLQ rowL
  rw [rangeQ_ptab (by omega)]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  split_ifs with h0
  · rw [ptab_getD (by omega)]
  · rfl

private theorem UPTabEqTab_colL {Q h : ℕ} (s : ℤ) (hs : -(2 * (h : ℤ)) ≤ s) (hQ : 4 * h + 1 ≤ Q) :
    colLQ (ptab Q) h s = colL h s := by
  unfold colLQ colL
  rw [rangeQ_ptab (by omega)]
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  split_ifs with h0
  · rw [ptab_getD (by omega)]
  · rfl

private theorem UPTabEqTab_facTab (N B : ℕ) (c c' : ℕ → ℕ) (F F' : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hc : ∀ θ < N, c θ = c' θ) (hF : ∀ θ < N, ∀ a b ℓ, F θ a b ℓ = F' θ a b ℓ) :
    facTab N B c F = facTab N B c' F' := by
  unfold facTab
  apply List.map_congr_left
  intro θ hθ
  rw [List.mem_range] at hθ
  simp only [hc θ hθ, hF θ hθ]

private theorem UPTabEqTab_getD_mem {β : Type} (l : List β) (d : β) {ℓ : ℕ} (hℓ : ℓ < l.length) :
    l.getD ℓ d ∈ l := by
  rw [List.getD_eq_getElem _ _ hℓ]; exact List.getElem_mem hℓ

private theorem UPTabEqTab_gOf_len {α : Type} (A : ROps α) (E : ℕ) (v : List α) :
    (gOf A E v).length = E + 1 := by simp [gOf]

private theorem UPTabEqTab_abrC_len {α : Type} (A : ROps α) (h : ℕ) (a : List (List α)) (i : ℕ) :
    (abrC A h a i).length = h + 1 := by simp [abrC]

private theorem UPTabEqTab_AC {α : Type} (A : ROps α) {Q h : ℕ} (ht et : List (List α))
    (θ x y u v : ℕ) (hθ : θ < 4 * h + 1) (hQ : 16 * h + 16 ≤ Q) :
    ACQ A (ptab Q) h ht et θ x y u v = AC A h ht et θ x y u v := by
  unfold ACQ AC
  rw [UPTabEqTab_muIdx _ (by omega), UPTabEqTab_axC _ _ _ _ (by omega),
    UPTabEqTab_bvC _ _ _ (by omega), UPTabEqTab_bvC _ _ _ (by omega), gOfQ_ptab _ _ (by omega),
    QsCQ_ptab _ _ _ _ _ _ _ (by rw [UPTabEqTab_gOf_len]; omega), coordCQ_ptab _ _ _ _ _ (by omega)]

private theorem UPTabEqTab_frC {α : Type} (A : ROps α) {Q h : ℕ} (ht et : List (List α))
    (θ x y ℓ : ℕ) (hθ : θ < 4 * h + 1) (hQ : 16 * h + 16 ≤ Q)
    (hℓ : ℓ < (rowL h ((θ : ℤ) - 2 * h)).length) :
    frCQ A (ptab Q) h ht et θ x y ℓ = frC A h ht et θ x y ℓ := by
  unfold frCQ frC
  simp only []
  rw [UPTabEqTab_rowL _ (by omega) (by omega)]
  have hm := (mem_rowL _ _ _).1 (UPTabEqTab_getD_mem _ (0, []) hℓ)
  generalize (rowL h ((θ : ℤ) - 2 * h)).getD ℓ (0, []) = p at hm ⊢
  obtain ⟨h1, h2, h3⟩ := hm
  rw [UPTabEqTab_axC _ _ _ _ (by omega), UPTabEqTab_bvC _ _ _ (by omega),
    abrCQ_ptab _ _ _ (by omega),
    vopCQ_ptab _ _ _ _ (by rw [UPTabEqTab_abrC_len]; omega),
    pidxQ_ptab _ (by omega), coordCQ_ptab _ _ _ _ _ (by omega)]

private theorem UPTabEqTab_hrC {α : Type} (A : ROps α) {Q h : ℕ} (ht et : List (List α))
    (θ u v ℓ : ℕ) (_hθ : θ < 4 * h + 1) (hQ : 16 * h + 16 ≤ Q)
    (hℓ : ℓ < (rowL h ((θ : ℤ) - 2 * h)).length) :
    hrCQ A (ptab Q) h ht et θ u v ℓ = hrC A h ht et θ u v ℓ := by
  unfold hrCQ hrC
  simp only []
  rw [UPTabEqTab_rowL _ (by omega) (by omega)]
  have hm := (mem_rowL _ _ _).1 (UPTabEqTab_getD_mem _ (0, []) hℓ)
  generalize (rowL h ((θ : ℤ) - 2 * h)).getD ℓ (0, []) = p at hm ⊢
  obtain ⟨h1, h2, h3⟩ := hm
  have hsum := ((mem_partsL _ _).1 h3).2.1
  rw [UPTabEqTab_bvC _ _ _ (by omega), gOfQ_ptab _ _ (by omega),
    productVQ_ptab _ _ _ (by omega),
    vopCQ_ptab _ _ _ _ (by rw [UPTabEqTab_gOf_len]; omega),
    UPTabEqTab_muIdx _ (by omega), coordCQ_ptab _ _ _ _ _ (by omega)]

private theorem UPTabEqTab_fcC {α : Type} (A : ROps α) {Q h : ℕ} (ht et : List (List α))
    (θ x u ℓ : ℕ) (_hθ : θ < 4 * h + 1) (hQ : 16 * h + 16 ≤ Q)
    (hℓ : ℓ < (colL h ((θ : ℤ) - 2 * h)).length) :
    fcCQ A (ptab Q) h ht et θ x u ℓ = fcC A h ht et θ x u ℓ := by
  unfold fcCQ fcC
  simp only []
  rw [UPTabEqTab_colL _ (by omega) (by omega)]
  have hm := (mem_colL _ _ _).1 (UPTabEqTab_getD_mem _ (0, []) hℓ)
  generalize (colL h ((θ : ℤ) - 2 * h)).getD ℓ (0, []) = p at hm ⊢
  obtain ⟨h1, h2, h3⟩ := hm
  have hsum := ((mem_partsL _ _).1 h3).2.1
  rw [UPTabEqTab_axC _ _ _ _ (by omega), abrCQ_ptab _ _ _ (by omega),
    productVQ_ptab _ _ _ (by omega),
    vopCQ_ptab _ _ _ _ (by rw [UPTabEqTab_abrC_len]; omega),
    UPTabEqTab_muIdx _ (by omega), coordCQ_ptab _ _ _ _ _ (by omega)]

private theorem UPTabEqTab_hcC {α : Type} (A : ROps α) {Q h : ℕ} (ht et : List (List α))
    (θ y v ℓ : ℕ) (hθ : θ < 4 * h + 1) (hQ : 16 * h + 16 ≤ Q)
    (hℓ : ℓ < (colL h ((θ : ℤ) - 2 * h)).length) :
    hcCQ A (ptab Q) h ht et θ y v ℓ = hcC A h ht et θ y v ℓ := by
  unfold hcCQ hcC
  simp only []
  rw [UPTabEqTab_colL _ (by omega) (by omega)]
  have hm := (mem_colL _ _ _).1 (UPTabEqTab_getD_mem _ (0, []) hℓ)
  generalize (colL h ((θ : ℤ) - 2 * h)).getD ℓ (0, []) = p at hm ⊢
  obtain ⟨h1, h2, h3⟩ := hm
  rw [UPTabEqTab_bvC _ _ _ (by omega), UPTabEqTab_bvC _ _ _ (by omega), gOfQ_ptab _ _ (by omega),
    vopCQ_ptab _ _ _ _ (by rw [UPTabEqTab_gOf_len]; omega),
    pidxQ_ptab _ (by omega), coordCQ_ptab _ _ _ _ _ (by omega)]

/-- **P10e.** -/
theorem hchQ_ptab {Q : ℕ} (lam : ℕ) (h : hchC lam ≤ Q) : hchQ (ptab Q) lam = hchC lam := by
  have hspec := hch_spec lam
  rw [← hchC_eq] at hspec
  unfold hchQ
  apply UPTabEqTab_findNat _ _ _ (by rw [ptab_length]; omega)
  · simp only [decide_eq_true_eq]
    rw [ptab_getD h, length_partsL]
    exact ⟨hspec.1, hspec.2.1⟩
  · intro n hn
    have := UPTabEqTab_findNat_min _ _ n hn
    rw [ptab_getD (by omega)]
    exact this

/-- **P10e.** -/
theorem tabOfOpsQ_ptab {α : Type} (A : ROps α) (dec : α → ℤ) {Q : ℕ} (lam : ℕ)
    (h : 16 * hchC lam + 16 ≤ Q) : tabOfOpsQ A (ptab Q) dec lam = tabOfOps A dec lam := by
  have hspec := hch_spec lam
  rw [← hchC_eq, ← length_partsL] at hspec
  have hB : min (2 ^ lam) ((ptab Q).getD (hchC lam) []).length = 2 ^ lam := by
    rw [ptab_getD (by omega)]; exact min_eq_left hspec.2.1
  unfold tabOfOpsQ tabOfOps
  dsimp only
  rw [hchQ_ptab lam (by omega), hB, hTabQ_ptab _ (by omega), eTabQ_ptab _ (by omega)]
  generalize hchC lam = k at h
  have hrow : ∀ θ < 4 * k + 1, rowLQ (ptab Q) k ((θ : ℤ) - 2 * k) = rowL k ((θ : ℤ) - 2 * k) :=
    fun θ hθ => UPTabEqTab_rowL _ (by omega) (by omega)
  have hcol : ∀ θ < 4 * k + 1, colLQ (ptab Q) k ((θ : ℤ) - 2 * k) = colL k ((θ : ℤ) - 2 * k) :=
    fun θ hθ => UPTabEqTab_colL _ (by omega) (by omega)
  rw [PTab.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply List.map_congr_left
    intro θ hθ; rw [List.mem_range] at hθ; rw [hrow θ hθ]
  · apply List.map_congr_left
    intro θ hθ; rw [List.mem_range] at hθ; rw [hcol θ hθ]
  · apply List.map_congr_left
    intro θ hθ; rw [List.mem_range] at hθ
    simp only [UPTabEqTab_AC A _ _ θ _ _ _ _ hθ h]
  · apply UPTabEqTab_facTab
    · intro θ hθ; rw [hrow θ hθ]
    · intro θ hθ a b ℓ
      rw [hrow θ hθ]
      split_ifs with hℓ
      · rw [UPTabEqTab_frC A _ _ θ a b ℓ hθ h hℓ]
      · rfl
  · apply UPTabEqTab_facTab
    · intro θ hθ; rw [hrow θ hθ]
    · intro θ hθ a b ℓ
      rw [hrow θ hθ]
      split_ifs with hℓ
      · rw [UPTabEqTab_hrC A _ _ θ a b ℓ hθ h hℓ]
      · rfl
  · apply UPTabEqTab_facTab
    · intro θ hθ; rw [hcol θ hθ]
    · intro θ hθ a b ℓ
      rw [hcol θ hθ]
      split_ifs with hℓ
      · rw [UPTabEqTab_fcC A _ _ θ a b ℓ hθ h hℓ]
      · rfl
  · apply UPTabEqTab_facTab
    · intro θ hθ; rw [hcol θ hθ]
    · intro θ hθ a b ℓ
      rw [hcol θ hθ]
      split_ifs with hℓ
      · rw [UPTabEqTab_hcC A _ _ θ a b ℓ hθ h hℓ]
      · rfl

end RingCSP.Unif
