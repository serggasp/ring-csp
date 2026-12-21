module

public import RingCSP.Unif.UPTabDefs
public import RingCSP.Unif.UPTabParts

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- **P10b.** -/
theorem rangeQ_ptab {Q n : ℕ} (h : n ≤ Q + 1) : rangeQ (ptab Q) n = List.range n := by
  unfold rangeQ; rw [ptab_length, Nat.min_eq_left h]

/-- **P10b.** -/
theorem chooseQ_ptab {Q n : ℕ} (k : ℕ) (h : n ≤ Q + 1) : chooseQ (ptab Q) n k = n.choose k := by
  unfold chooseQ; rw [ptab_length, Nat.min_eq_left h]

/-- **P10b.** -/
theorem allPartsQ_ptab {Q N : ℕ} (h : N ≤ Q) : allPartsQ (ptab Q) N = allParts N := by
  unfold allPartsQ allParts
  rw [rangeQ_ptab (by omega)]
  apply List.flatMap_congr
  intro E hE
  rw [List.mem_range] at hE
  exact ptab_getD (by omega)

/-- **P10b.** -/
theorem conjLQ_ptab {Q : ℕ} (μ : List ℕ) (h : μ.headD 0 ≤ Q + 1) : conjLQ (ptab Q) μ = conjL μ := by
  unfold conjLQ conjL
  rw [rangeQ_ptab h]

/-- **P10b.** -/
theorem pidxQ_ptab {Q E : ℕ} (μ : List ℕ) (h : E ≤ Q) : pidxQ (ptab Q) E μ = pidx E μ := by
  unfold pidxQ pidx; rw [ptab_getD h]

/-- **P10b.** -/
theorem ppartQ_ptab {Q E : ℕ} (i : ℕ) (h : E ≤ Q) : ppartQ (ptab Q) E i = ppart E i := by
  unfold ppartQ ppart; rw [ptab_getD h]

variable {α : Type} (A : ROps α)

/-- **P10b.** -/
theorem zeroVQ_ptab {Q E : ℕ} (h : E ≤ Q) : zeroVQ A (ptab Q) E = zeroV A E := by
  unfold zeroVQ zeroV; rw [ptab_getD h]

/-- **P10b.** -/
theorem basisVQ_ptab {Q E : ℕ} (μ : List ℕ) (h : E ≤ Q) : basisVQ A (ptab Q) E μ = basisV A E μ := by
  unfold basisVQ basisV; rw [ptab_getD h]

/-- **P10b.** -/
theorem vmulQ_ptab {Q E1 E2 : ℕ} (a b : List α) (h : E1 + E2 ≤ Q) :
    vmulQ A (ptab Q) E1 E2 a b = vmul A E1 E2 a b := by
  unfold vmulQ vmul
  have h1 : E1 ≤ Q := by omega
  have h2 : E2 ≤ Q := by omega
  simp only [ptab_getD h, ptab_getD h1, ptab_getD h2, ppartQ_ptab _ h1, ppartQ_ptab _ h2]

private theorem UPTabEqVec_hStep {Q n : ℕ} (tab : List (List α)) (hn : n + 1 ≤ Q) :
    hStepQ A (ptab Q) tab n = hStep A tab n := by
  unfold hStepQ hStep
  rw [ptab_getD hn, rangeQ_ptab (by omega)]
  congr 3
  refine congrArg _ ?_
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [vmulQ_ptab A _ _ (by omega), basisVQ_ptab A _ (by omega)]

private theorem UPTabEqVec_eStep {Q n : ℕ} (tab : List (List α)) (hn : n + 1 ≤ Q) :
    eStepQ A (ptab Q) tab n = eStep A tab n := by
  unfold eStepQ eStep
  rw [ptab_getD hn, rangeQ_ptab (by omega)]
  congr 3
  refine congrArg _ ?_
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [vmulQ_ptab A _ _ (by omega), basisVQ_ptab A _ (by omega)]

/-- **P10b.** -/
theorem hTabQ_ptab {Q W : ℕ} (h : W ≤ Q) : hTabQ A (ptab Q) W = hTab A W := by
  unfold hTabQ hTab
  rw [rangeQ_ptab (by omega)]
  apply List.foldl_ext
  intro tab n hn
  rw [List.mem_range] at hn
  exact UPTabEqVec_hStep A tab (by omega)

/-- **P10b.** -/
theorem eTabQ_ptab {Q W : ℕ} (h : W ≤ Q) : eTabQ A (ptab Q) W = eTab A W := by
  unfold eTabQ eTab
  rw [rangeQ_ptab (by omega)]
  apply List.foldl_ext
  intro tab n hn
  rw [List.mem_range] at hn
  exact UPTabEqVec_eStep A tab (by omega)

private theorem UPTabEqVec_prod {Q : ℕ} (tab : List (List α)) (ρ : List ℕ) :
    ∀ acc : ℕ × List α, acc.1 + ρ.sum ≤ Q →
    ρ.foldl (fun (acc : ℕ × List α) n => (acc.1 + n, vmulQ A (ptab Q) acc.1 n acc.2 (tab.getD n []))) acc =
    ρ.foldl (fun (acc : ℕ × List α) n => (acc.1 + n, vmul A acc.1 n acc.2 (tab.getD n []))) acc := by
  induction ρ with
  | nil => intro acc _; rfl
  | cons r ρ ih =>
    intro acc hacc
    simp only [List.foldl_cons, List.sum_cons] at hacc ⊢
    rw [vmulQ_ptab A _ _ (by omega)]
    exact ih _ (by simp only; omega)

/-- **P10b.** -/
theorem productVQ_ptab {Q : ℕ} (tab : List (List α)) (ρ : List ℕ) (h : ρ.sum ≤ Q) :
    productVQ A (ptab Q) tab ρ = productV A tab ρ := by
  unfold productVQ productV
  rw [UPTabEqVec_prod A tab ρ (0, [A.one]) (by simp only; omega)]

/-- **P10b.** -/
theorem hallVQ_ptab {Q E : ℕ} (a b : List α) (h : E ≤ Q) : hallVQ A (ptab Q) E a b = hallV A E a b := by
  unfold hallVQ hallV
  simp only [ptab_getD h, ppartQ_ptab _ h]

end RingCSP.Unif
