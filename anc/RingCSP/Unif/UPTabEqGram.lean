module

public import RingCSP.Unif.UPTabDefs
public import RingCSP.Unif.UPTabParts
public import RingCSP.Unif.UPTabEqVec
public import RingCSP.Unif.PcUParts

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

variable {α : Type} (A : ROps α)

private theorem UPTabEqGram_ppart_mem_or (E i : ℕ) : ppart E i ∈ partsL E ∨ ppart E i = [] := by
  unfold ppart
  rw [List.getD_eq_getElem?_getD]
  cases hx : (partsL E)[i]? with
  | none => right; rfl
  | some l => left; exact List.mem_of_getElem? hx

private theorem UPTabEqGram_ppart_sum (E i : ℕ) : (ppart E i).sum ≤ E := by
  rcases UPTabEqGram_ppart_mem_or E i with hm | hm
  · exact le_of_eq ((mem_partsL _ _).1 hm).2.1
  · rw [hm]; simp

private theorem UPTabEqGram_ppart_le (E i n : ℕ) (hn : n ∈ ppart E i) : n ≤ E :=
  le_trans (List.le_sum_of_mem hn) (UPTabEqGram_ppart_sum E i)

private theorem UPTabEqGram_ppart_head (E i : ℕ) : (ppart E i).headD 0 ≤ E := by
  cases hp : ppart E i with
  | nil => simp
  | cons a t =>
    simp only [List.headD_cons]
    exact UPTabEqGram_ppart_le E i a (by rw [hp]; simp)

private theorem UPTabEqGram_conj {Q E : ℕ} (h : E ≤ Q) (j : ℕ) :
    conjLQ (ptab Q) (ppart E j) = conjL (ppart E j) :=
  conjLQ_ptab _ (by have := UPTabEqGram_ppart_head E j; omega)

/-- **P10c.** -/
theorem gramCQ_ptab {Q E : ℕ} (ht et : List (List α)) (h : E ≤ Q) :
    gramCQ A (ptab Q) ht et E = gramC A ht et E := by
  unfold gramCQ gramC
  rw [ptab_getD h]
  apply List.map_congr_left
  intro μ hμ
  apply List.map_congr_left
  intro ν hν
  rw [hallVQ_ptab A _ _ h, productVQ_ptab A _ _ (by rw [((mem_partsL _ _).1 hμ).2.1]; exact h),
    productVQ_ptab A _ _ (by rw [((mem_partsL _ _).1 hν).2.1]; exact h)]

/-- **P10c.** -/
theorem ginvCQ_ptab {Q E : ℕ} (ht et : List (List α)) (h : E ≤ Q) :
    ginvCQ A (ptab Q) ht et E = ginvC A ht et E := by
  unfold ginvCQ ginvC
  simp only [ptab_getD h, gramCQ_ptab A _ _ h, ppartQ_ptab _ h, UPTabEqGram_conj h, pidxQ_ptab _ h]

/-- **P10c.** -/
theorem fVQ_ptab {Q E : ℕ} (ht et : List (List α)) (νi : ℕ) (h : E ≤ Q) :
    fVQ A (ptab Q) ht et E νi = fV A ht et E νi := by
  unfold fVQ fV
  simp only [ptab_getD h, ginvCQ_ptab A _ _ h, ppartQ_ptab _ h]
  congr 1
  apply List.map_congr_left
  intro ρ _
  rw [productVQ_ptab A _ _ (le_trans (UPTabEqGram_ppart_sum E ρ) h)]

/-- **P10c.** -/
theorem coordCQ_ptab {Q E : ℕ} (ht et : List (List α)) (νi : ℕ) (w : List α) (h : E ≤ Q) :
    coordCQ A (ptab Q) ht et E νi w = coordC A ht et E νi w := by
  unfold coordCQ coordC
  rw [fVQ_ptab A _ _ _ h, hallVQ_ptab A _ _ h]

/-- **P10c.** -/
theorem gmulQ_ptab {Q W : ℕ} (a b : List (List α)) (h : W ≤ Q) :
    gmulQ A (ptab Q) W a b = gmul A W a b := by
  unfold gmulQ gmul
  rw [rangeQ_ptab (by omega)]
  apply List.map_congr_left
  intro w hw
  rw [List.mem_range] at hw
  rw [ptab_getD (by omega), rangeQ_ptab (by omega)]
  congr 1
  apply List.map_congr_left
  intro w1 hw1
  rw [List.mem_range] at hw1
  rw [vmulQ_ptab A _ _ (by omega)]

/-- **P10c.** -/
theorem goneQ_ptab {Q W : ℕ} (h : W ≤ Q) : goneQ A (ptab Q) W = gone A W := by
  unfold goneQ gone
  rw [rangeQ_ptab (by omega)]
  apply List.map_congr_left
  intro w hw
  rw [List.mem_range] at hw
  rw [zeroVQ_ptab A (by omega)]

/-- **P10c.** -/
theorem phiPQ_ptab {Q W : ℕ} (n : ℕ) (h : W ≤ Q) (hn : n ≤ Q + 1) :
    phiPQ A (ptab Q) W n = phiP A W n := by
  unfold phiPQ phiP
  rw [rangeQ_ptab (by omega)]
  apply List.map_congr_left
  intro w hw
  rw [List.mem_range] at hw
  rw [zeroVQ_ptab A (by omega), basisVQ_ptab A _ (by omega), chooseQ_ptab _ hn]

/-- **P10c.** -/
theorem phiMonoQ_ptab {Q W : ℕ} (μ : List ℕ) (h : W ≤ Q) (hμ : ∀ n ∈ μ, n ≤ Q + 1) :
    phiMonoQ A (ptab Q) W μ = phiMono A W μ := by
  unfold phiMonoQ phiMono
  rw [goneQ_ptab A h]
  apply List.foldl_ext
  intro acc n hn'
  rw [phiPQ_ptab A n h (hμ n hn'), gmulQ_ptab A _ _ h]

/-- **P10c.** -/
theorem phiVQ_ptab {Q W E : ℕ} (v : List α) (hW : W ≤ Q) (hE : E ≤ Q) :
    phiVQ A (ptab Q) W E v = phiV A W E v := by
  unfold phiVQ phiV
  rw [rangeQ_ptab (by omega)]
  apply List.map_congr_left
  intro w hw
  rw [List.mem_range] at hw
  rw [ptab_getD (by omega), ptab_getD hE]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [ppartQ_ptab _ hE,
    phiMonoQ_ptab A _ hW (fun n hn => by have := UPTabEqGram_ppart_le E i n hn; omega)]

/-- **P10c.** -/
theorem abrCQ_ptab {Q h : ℕ} (a : List (List α)) (i : ℕ) (hh : 2 * h ≤ Q) :
    abrCQ A (ptab Q) h a i = abrC A h a i := by
  unfold abrCQ abrC
  rw [rangeQ_ptab (by omega)]
  apply List.map_congr_left
  intro h' hh'
  rw [List.mem_range] at hh'
  rw [chooseQ_ptab _ (by omega)]

/-- **P10c.** -/
theorem gOfQ_ptab {Q E : ℕ} (v : List α) (h : E ≤ Q) : gOfQ A (ptab Q) E v = gOf A E v := by
  unfold gOfQ gOf
  rw [rangeQ_ptab (by omega)]
  apply List.map_congr_left
  intro w hw
  rw [List.mem_range] at hw
  rw [zeroVQ_ptab A (by omega)]

end RingCSP.Unif
