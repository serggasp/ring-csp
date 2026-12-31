import PaperII.Proofs.Enc8BijGMainZ02

/-! `enc:bijection` (Part G), vertex part: **the assembly bounds of the canonical vertex part.** Let a
vertex part hold, at every present vertex, the computed fields `compA` of `(𝔣, T)` (present vertices
are images `emb y` of vertices of `Γ(𝔟,𝔯)`; `AsmVP`). Then its assembly weight is
`Σ_k 2^k cnt_k ≤ 4𝔡 m(Γ) ≤ 4𝔡 m_tot` (`asmData_wt`, `enc:assembly-fixed` (b) with `ℓ_0 = 1`), and its
assembly length is at most `(𝔡 + 1) Σ_y (|r_y| + 3)` with `r_y` the record words (`asmData_len`,
`enc:assembly-fixed` (c): every vertex lies in at most `𝔡 + 1` sets `out_w` with a pointer), so at
most `lTm 4` under the record budget (`asmData_len_lTm`). -/

set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable (hb hr) in
/-- **A vertex part carrying the computed fields of `(𝔣, T)`**: every present vertex is the image
`emb y` of a vertex of `Γ(𝔟,𝔯)` and holds the computed fields `compA` (with record words `rw` and some
copy). -/
def AsmVP (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (vp : VP b) : Prop :=
  ∀ z (val : VValG b z), vAt vp z = some val →
    ∃ y cp, z = emb hb hr y ∧ val.1.2 = compA hb hr 𝔣 T rw cp y

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {rw : PV x C b → Batch7.PF.BW (rmaxG x C b)} {vp : VP b}

/-- The weight of the pointer of `y` in the assembly data. -/
def w0 (A : Asm.AsmData (CG b r).nV) (y : Fin (CG b r).nV) : ℕ :=
  match A.ptr y with
  | some q => 2 ^ q.2
  | none => 0

lemma not_mem_range {z : PV x C b} (hz : z ∉ univ.map (embO hb hr).toEmbedding) (y : Fin (CG b r).nV) :
    emb hb hr y ≠ z := by
  rintro rfl; exact hz (mem_map_of_mem _ (mem_univ y))

lemma vAt_none (h : AsmVP hb hr 𝔣 T rw vp) {z : PV x C b} (hz : z ∉ univ.map (embO hb hr).toEmbedding) :
    vAt vp z = none := by
  cases hv : vAt vp z with
  | none => rfl
  | some val =>
    obtain ⟨y, -, rfl, -⟩ := h _ val hv
    exact absurd rfl (not_mem_range hz y)

lemma wAt_le (hT : T ∈ CopyData.STC (CG b r)) (h : AsmVP hb hr 𝔣 T rw vp) (y : Fin (CG b r).nV) :
    wAt vp (emb hb hr y) ≤ w0 (asmA hb hr 𝔣 T) y := by
  rw [wAt_wOf]
  unfold ptrAt
  cases hv : vAt vp (emb hb hr y) with
  | none => simp [wOf]
  | some val =>
    obtain ⟨y', cp, hy, hc⟩ := h _ val hv
    obtain rfl := emb_inj hb hr hy
    simp only [Option.bind_some, hc]
    unfold w0
    rcases hq : (asmA hb hr 𝔣 T).ptr y with _ | ⟨q, k⟩
    · rw [(asmData_ptr_none hT rw cp y).2 hq]; simp [wOf]
    · have hk := asmA_k_le hT hq
      have hp : (compA hb hr 𝔣 T rw cp y).ptr =
          some (emb hb hr q, ⟨k, Nat.lt_succ_of_le hk⟩) :=
        (asmData_ptr hT rw cp y).2 ⟨q, hq, rfl⟩
      rw [hp]
      simp [wOf]

lemma sum_w0_le (hT : T ∈ CopyData.STC (CG b r)) :
    ∑ y, w0 (asmA hb hr 𝔣 T) y ≤ 4 * ddG x * mTot (keyData x C) (params x) := by
  have hF := (asmData_facts hb hr 𝔣 hT).2.2.1
  have hpt : ∀ y, w0 (asmA hb hr 𝔣 T) y = ∑ k ∈ range ((params x).Be + 1),
      if ∃ p, (asmA hb hr 𝔣 T).ptr y = some (p, k) then 2 ^ k else 0 := by
    intro y
    unfold w0
    rcases hq : (asmA hb hr 𝔣 T).ptr y with _ | ⟨q, k⟩
    · simp
    · have hk := ((asmA_wf hT y).2.2 q k hq).2.2
      have hkB : k < (params x).Be + 1 := by
        have := Nat.lt_two_pow_self (n := k); omega
      rw [sum_eq_single k]
      · simp
      · intro k' _ hk'
        rw [if_neg]
        rintro ⟨p, hp⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        exact hk' hp.2.symm
      · intro h; exact absurd (mem_range.2 hkB) h
  calc ∑ y, w0 (asmA hb hr 𝔣 T) y
      = ∑ k ∈ range ((params x).Be + 1),
          2 ^ k * (univ.filter fun v => ∃ p, (asmA hb hr 𝔣 T).ptr v = some (p, k)).card := by
        simp only [hpt]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ 4 ^ 1 * Asm.dd 1 (params x).Be * (frD hb hr 𝔣).massOf univ := hF
    _ ≤ 4 * ddG x * mTot (keyData x C) (params x) := by
        have hm : (frD hb hr 𝔣).massOf univ ≤ mTot (keyData x C) (params x) := by
          have := massOf_frame_le hr 𝔣
          unfold Frame.massOf at this ⊢
          rw [frD_mass]; exact this
        unfold ddG
        simpa using Nat.mul_le_mul_left (4 * Asm.dd 1 (params x).Be) hm

/-- **The assembly weight of the canonical vertex part is at most `4𝔡 m_tot`.** -/
theorem asmData_wt (hT : T ∈ CopyData.STC (CG b r)) (h : AsmVP hb hr 𝔣 T rw vp) :
    asmWt b vp ≤ 4 * ddG x * mTot (keyData x C) (params x) := by
  unfold asmWt
  have hsub : ∑ z, wAt vp z = ∑ z ∈ univ.map (embO hb hr).toEmbedding, wAt vp z := by
    refine (sum_subset (subset_univ _) fun z _ hz => ?_).symm
    unfold wAt; rw [vAt_none h hz]
  rw [hsub, sum_map]
  refine (sum_le_sum fun y _ => ?_).trans (sum_w0_le (hb := hb) (hr := hr) (𝔣 := 𝔣) hT)
  exact wAt_le hT h y

/-- **The assembly length of the canonical vertex part** is at most `(𝔡 + 1) Σ_y (|r_y| + 3)`. -/
theorem asmData_len (hT : T ∈ CopyData.STC (CG b r)) (h : AsmVP hb hr 𝔣 T rw vp) :
    asmLen b vp ≤ (ddG x + 1) * ∑ y : Fin (CG b r).nV, ((rw (emb hb hr y)).toL.length + 3) := by
  have hout : ∀ z w, w ∈ outAt vp z → ∃ y cp, z = emb hb hr y ∧
      (compA hb hr 𝔣 T rw cp y).ptr ≠ none ∧
      w ∈ (compA hb hr 𝔣 T rw cp y).out (emb hb hr y) ∧
      recsAt vp z w = (compA hb hr 𝔣 T rw cp y).recs w := by
    intro z w hw
    unfold outAt at hw
    unfold recsAt
    cases hv : vAt vp z with
    | none => rw [hv] at hw; simp at hw
    | some val =>
      rw [hv] at hw
      simp only at hw ⊢
      obtain ⟨y, cp, rfl, hc⟩ := h _ val hv
      split_ifs at hw with hp
      · rw [hc] at hp hw ⊢
        exact ⟨y, cp, rfl, by simpa [Option.isSome_iff_ne_none] using hp, hw, rfl⟩
      · simp at hw
  have := asmLen_le_of vp (fun w => (rw w).toL) (univ.map (embO hb hr).toEmbedding) ?_ ?_ ?_
  · rw [sum_map] at this; exact this
  · intro z w hw
    obtain ⟨y, cp, rfl, -, hw', hr'⟩ := hout z w hw
    rw [hr']; exact asmData_recs hT rw cp y hw'
  · intro z w hw
    obtain ⟨y, cp, rfl, -, hw', -⟩ := hout z w hw
    rw [asmData_out hT] at hw'
    obtain ⟨a, -, rfl⟩ := Tr.mem_sm'.1 hw'
    exact mem_map_of_mem _ (mem_univ a)
  · intro w
    by_cases hw : w ∈ univ.map (embO hb hr).toEmbedding
    · obtain ⟨w0, -, rfl⟩ := mem_map.1 hw
      have hc := (asmData_facts hb hr 𝔣 hT).2.2.2.1 w0
      refine le_trans ?_ (le_of_le_of_eq hc (by unfold ddG; rfl))
      rw [← card_map (embO hb hr).toEmbedding]
      refine card_le_card fun z hz => ?_
      rw [mem_filter] at hz
      obtain ⟨y, cp, rfl, hp, hw', -⟩ := hout z _ hz.2
      rw [asmData_out hT] at hw'
      refine mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
      · rw [Ne, ← asmData_ptr_none hT rw cp y]; exact hp
      · exact Tr.mem_sm.1 hw'
    · have : (univ.filter fun z => w ∈ outAt vp z) = ∅ := by
        refine filter_false_of_mem fun z _ hz => hw ?_
        obtain ⟨y, cp, rfl, -, hw', -⟩ := hout z w hz
        rw [asmData_out hT] at hw'
        obtain ⟨a, -, rfl⟩ := Tr.mem_sm'.1 hw'
        exact mem_map_of_mem _ (mem_univ a)
      rw [this]; simp

/-- **The assembly length of the canonical vertex part is at most `lTm 4`** under the record budget
`Σ_y (|r_y| + 3) ≤ V_max(r_0^G + 3) + 3c_id λ m_tot + 2b_tr`. -/
theorem asmData_len_lTm (hT : T ∈ CopyData.STC (CG b r)) (h : AsmVP hb hr 𝔣 T rw vp)
    (hB : ∑ y : Fin (CG b r).nV, ((rw (emb hb hr y)).toL.length + 3) ≤
      Vmax (keyData x C) (params x) * (r0G x C + 3) +
      3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) + 2 * btrG x C (numsG x C b x.μ')) :
    asmLen b vp ≤ lTm x C b (numsG x C b x.μ') 4 :=
  (asmData_len hT h).trans (Nat.mul_le_mul_left _ hB)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.asmData_wt
#print axioms PaperII.Batch8.G.BijG.asmData_len
#print axioms PaperII.Batch8.G.BijG.asmData_len_lTm
