module

public import RingCSP.Unif.UPTabDefs
public import RingCSP.Unif.UPTabParts
public import RingCSP.Unif.UPTabEqVec
public import RingCSP.Unif.UPTabEqGram
public import RingCSP.Unif.PcUParts

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

variable {α : Type} (A : ROps α)

private theorem UPTabEqSym_le_of_mem_allParts {N : ℕ} {α' : List ℕ} (h : α' ∈ allParts N) {l : ℕ}
    (hl : l ∈ α') : l ≤ N := by
  simp only [allParts, List.mem_flatMap, List.mem_range, mem_partsL] at h
  obtain ⟨m, hm, -, hs, -⟩ := h
  have := List.le_sum_of_mem hl
  omega

private theorem UPTabEqSym_le_of_mem_ppart {w i n : ℕ} (h : n ∈ ppart w i) : n ≤ w := by
  unfold ppart at h
  rw [List.getD_eq_getElem?_getD] at h
  cases hg : (partsL w)[i]? with
  | none => simp [hg] at h
  | some l =>
    rw [hg, Option.getD_some] at h
    have hm : l ∈ partsL w := List.mem_of_getElem? hg
    rw [mem_partsL] at hm
    have := List.le_sum_of_mem h
    omega

private theorem UPTabEqSym_abrC_length (h : ℕ) (a : List (List α)) (i : ℕ) :
    (abrC A h a i).length = h + 1 := by
  simp [abrC]

/-- **P10d.** -/
theorem symIdxQ_ptab {Q E T : ℕ} (hE : E ≤ Q) (hT : T ≤ Q) : symIdxQ (ptab Q) E T = symIdx E T := by
  unfold symIdxQ symIdx
  rw [allPartsQ_ptab hE, allPartsQ_ptab hT]

/-- **P10d.** -/
theorem jmulQ_ptab {Q E T : ℕ} (n : ℕ) (S : List α) (hE : E ≤ Q) (hT : T ≤ Q) (hn : E + n ≤ Q + 2) :
    jmulQ A (ptab Q) E T n S = jmul A E T n S := by
  unfold jmulQ jmul
  rw [symIdxQ_ptab hE hT]
  refine List.map_congr_left fun p hp => ?_
  simp only [symIdx, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  congr 2
  · refine List.map_congr_left fun l hl => ?_
    have := UPTabEqSym_le_of_mem_allParts ha (List.mem_dedup.mp hl)
    simp only [jcQ, jc, chooseQ_ptab _ (show l - 1 ≤ Q + 1 by omega)]
  · refine List.map_congr_left fun k hk => ?_
    have := UPTabEqSym_le_of_mem_allParts hb (List.mem_dedup.mp hk)
    simp only [jdQ, jd, chooseQ_ptab _ (show k + n - 1 ≤ Q + 1 by omega)]

/-- **P10d.** -/
theorem symMonoQ_ptab {Q E T : ℕ} (μ : List ℕ) (hE : E ≤ Q) (hT : T ≤ Q)
    (hμ : ∀ n ∈ μ, E + n ≤ Q + 2) : symMonoQ A (ptab Q) E T μ = symMono A E T μ := by
  unfold symMonoQ symMono
  rw [symIdxQ_ptab hE hT]
  generalize ((symIdx E T).map fun p => if p = ([], []) then A.one else A.zero) = S
  induction μ generalizing S with
  | nil => rfl
  | cons n μ ih =>
    simp only [List.foldl_cons]
    rw [jmulQ_ptab A n S hE hT (hμ n (by simp))]
    exact ih (fun m hm => hμ m (by simp [hm])) _

/-- **P10d.** -/
theorem symAtQ_ptab {Q E T : ℕ} (pi : ℕ) (hE : E ≤ Q) (hT : T ≤ Q) :
    symAtQ (ptab Q) E T pi = symAt E T pi := by
  unfold symAtQ symAt
  rw [symIdxQ_ptab hE hT]

/-- **P10d.** -/
theorem applySymQ_ptab {Q E : ℕ} (r : ℤ) (S f : List α) (hE : E ≤ Q) (hr : (E + r).toNat ≤ Q) :
    applySymQ A (ptab Q) E r S f = applySym A E r S f := by
  simp only [applySymQ, applySym, ptab_getD hE, ptab_getD hr, symAtQ_ptab _ hE hr, ppartQ_ptab _ hE,
    symIdxQ_ptab hE hr]

/-- **P10d.** -/
theorem vopCQ_ptab {Q E : ℕ} (r : ℤ) (a : List (List α)) (f : List α)
    (h : E + r.natAbs + a.length ≤ Q) : vopCQ A (ptab Q) E r a f = vopC A E r a f := by
  have hE : E ≤ Q := by omega
  have hr : (E + r).toNat ≤ Q := by omega
  unfold vopCQ vopC
  rw [ptab_getD hr]
  refine congrArg (A.vsumN _) ?_
  refine List.flatMap_congr fun w hw => ?_
  rw [List.mem_range] at hw
  have hw' : w ≤ Q := by omega
  rw [ptab_getD hw']
  refine List.map_congr_left fun i _ => ?_
  rw [ppartQ_ptab _ hw', symMonoQ_ptab A _ hE hr, applySymQ_ptab A _ _ _ hE hr]
  intro n hn
  have := UPTabEqSym_le_of_mem_ppart hn
  omega

/-- **P10d.** -/
theorem QsCQ_ptab {Q : ℕ} (h : ℕ) (s : ℤ) (a b : List (List α)) (E : ℕ) (f : List α)
    (hq : E + 8 * h + 2 * s.natAbs + b.length + 2 ≤ Q) :
    QsCQ A (ptab Q) h s a b E f = QsC A h s a b E f := by
  have hE : E ≤ Q := by omega
  unfold QsCQ QsC
  rw [ptab_getD hE, rangeQ_ptab (by omega)]
  refine congrArg (A.vsumN _) ?_
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [zeroVQ_ptab A hE, abrCQ_ptab A a i (by omega), vopCQ_ptab A _ b f (by omega)]
  split_ifs with h0
  · rw [vopCQ_ptab A _ _ _ (by rw [UPTabEqSym_abrC_length]; omega)]
  · rfl

end RingCSP.Unif
