import PaperII.Proofs.Enc8BijGMainK1
import PaperII.Proofs.Enc8BijGMainY16
import PaperII.Proofs.Enc8BijGMainZ05
import PaperII.Proofs.Enc8BijGMainLenEdge

/-! `enc:bijection` (Part G), vertex part: **the record budget from the grade bound.** The record
word of `emb y` has at most `r_0^G` bits besides the relative names and codes at its slots
(`rwD_len_le`). Counting over the edges of `Γ(𝔟,𝔯)` (each listed at its two ends, `CG.sum_cedge`),
the relative names total at most `3 c_id λ m_tot` (each vertex is listed at most `3` times) and the
codes at most `2 (2 R + M_1 (3λ_ν^G + 1))` for tree codes of total grade at most `R`. So with
`tgrade ≤ R_tr` the record budget of `asmData_len_lTm` holds (`recBudget_vpD`) and the encoded
vertex part has assembly length at most `lTm 4` (`asmLen_vpD_K`). -/

namespace PaperII.Batch8.G.Enc8CopyGraph.CG

open Finset PaperII.Batch6

open Classical

variable (G : CopyData)

/-- **Double counting over the slots**: a sum over the vertices and slots of a quantity attached to
the edge at the slot is the sum over the edges of its values at the two ends. -/
theorem sum_cedge (f : Fin G.nV → ESlot → Fin G.M1 → ℕ) :
    ∑ y, ∑ s, (cedge G y s).elim 0 (f y s) =
      ∑ e, (f (G.ends e).1 (eslot G e) e + f (G.ends e).2 (eslot G e).dual e) := by
  have h1 : ∀ y s, (cedge G y s).elim 0 (f y s) =
      ∑ e, if cedge G y s = some e then f y s e else 0 := by
    intro y s
    cases h : cedge G y s with
    | none => simp
    | some e0 =>
      rw [sum_eq_single e0]
      · simp
      · intro e _ he; exact ite_eq_right_iff.2 fun h' => absurd (Option.some.inj h').symm he
      · intro h'; exact absurd (mem_univ _) h'
  simp only [h1]
  rw [← sum_product', sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter]
  have hset : ((univ ×ˢ univ).filter fun p : Fin G.nV × ESlot => cedge G p.1 p.2 = some e) =
      {((G.ends e).1, eslot G e), ((G.ends e).2, (eslot G e).dual)} := by
    ext ⟨y, s⟩
    simp only [mem_filter, mem_product, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · intro h; exact cedge_eq_some G h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (cedge_ends G e).2.2.1
      · exact (cedge_ends G e).2.2.2
  rw [hset, sum_pair]
  intro h
  simp only [Prod.mk.injEq] at h
  exact ends_ne G e h.1

end PaperII.Batch8.G.Enc8CopyGraph.CG

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

variable (hb hr) in
/-- The bits of the relative name at slot `s` of `emb y`. -/
def relP (y : Fin (CG b r).nV) (s : ESlot) : ℕ :=
  (CG.cnb (CG b r) y s).elim 0 fun c => (relName (emb hb hr y) (emb hb hr c)).length

variable (𝔣 T tc) in
/-- The bits of the code of the edge at slot `s` of `y`. -/
def codeP (y : Fin (CG b r).nV) (s : ESlot) : ℕ :=
  (CG.cedge (CG b r) y s).elim 0 fun e => (codePartG (eiOf 𝔣 T tc e)).length

lemma bwOf_len_le (m : ℕ) (l : List Bool) : (bwOf m l).toL.length ≤ l.length := by
  unfold bwOf
  split_ifs with h
  · rw [Batch7.Proofs.TreePart.BW.toL_ofList l h]
  · simp [Batch7.Proofs.TreePart.BW.toL_nil]

lemma slotsOf_nodup (z : PV x C b) : (slotsOf b z).Nodup := by
  unfold slotsOf; split_ifs <;> simp

lemma list_sum_le_univ (l : List ESlot) (hl : l.Nodup) (g : ESlot → ℕ) :
    (l.map g).sum ≤ ∑ s, g s := by
  rw [← List.sum_toFinset g hl]
  exact sum_le_sum_of_subset (subset_univ _)

lemma slotExtra_le_K (y : Fin (CG b r).nV) (s : ESlot) :
    slotExtra (recD hb hr 𝔣 T tc y) s ≤ relP hb hr y s + codeP 𝔣 T tc y s := by
  have hnb : (recD hb hr 𝔣 T tc y).nb = nbE hb hr y := rfl
  unfold slotExtra
  rw [hnb]
  refine Nat.add_le_add (le_of_eq ?_) ?_
  · unfold nbE relP
    rcases CG.cnb (CG b r) y s with _ | c
    · simp only [Option.map_none, Option.elim]
    · simp only [Option.map_some, Option.elim]
  · unfold RecDG.fieldsAt codeP
    split_ifs with h1 h2
    · simp only [recD, h1]
      simp only [eiAt, Option.elim]
      cases CG.cedge (CG b r) y s <;> simp [codePartG, EI.dflt]
    · simp only [recD, h2]
      simp only [eiAt]
      cases CG.cedge (CG b r) y s <;> simp
    · simp

/-- **The length of the record word of `emb y`.** -/
lemma rwD_len_le (y : Fin (CG b r).nV) :
    (rwD hb hr 𝔣 T tc (emb hb hr y)).toL.length ≤
      r0G x C + ∑ s, (relP hb hr y s + codeP 𝔣 T tc y s) := by
  unfold rwD
  refine (bwOf_len_le _ _).trans ?_
  have hw : recW hb hr 𝔣 T tc (emb hb hr y) = recWordG (emb hb hr y) (recD hb hr 𝔣 T tc y) := by
    unfold recW; rw [preE_emb]; rfl
  rw [hw]
  refine (asmData_recWord_len _ _).trans (Nat.add_le_add_left ?_ _)
  refine (list_sum_le_univ _ (slotsOf_nodup _) _).trans (sum_le_sum fun s _ => slotExtra_le_K y s)

lemma le_ceil_mul (n d : ℕ) (hd1 : 1 ≤ d) : n ≤ ((n + d - 1) / d) * d := by
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) (show d > 0 by omega)
  generalize (n + d - 1) / d = q at h1 ⊢
  generalize (n + d - 1) % d = m at h1 h2
  rw [mul_comm]
  omega

set_option maxHeartbeats 400000 in
lemma cid_ge (z w : PV x C b) :
    ((relName z w).length + max 1 ((params x).lam * pMass w) - 1) /
      max 1 ((params x).lam * pMass w) ≤ cidG x C b := by
  have := Finset.le_sup (s := (univ : Finset (PV x C b × PV x C b))) (f := fun zw =>
      ((relName zw.1 zw.2).length + max 1 ((params x).lam * pMass zw.2) - 1) /
        max 1 ((params x).lam * pMass zw.2)) (mem_univ (z, w))
  exact this

lemma le_cid_mul (z w : PV x C b) :
    (relName z w).length ≤ cidG x C b * max 1 ((params x).lam * pMass w) :=
  (le_ceil_mul _ _ (le_max_left _ _)).trans (Nat.mul_le_mul_right _ (cid_ge z w))

lemma lam_one : 1 ≤ (params x).lam := by
  rw [Enc8PayloadG.params_lam]; exact Enc8PayloadG.lam_pos

variable (𝔣) in
/-- The mass of the neighbour at a slot (`0` if none). -/
def nbM (y : Fin (CG b r).nV) (s : ESlot) : ℕ :=
  (CG.cnb (CG b r) y s).elim 0 fun c => (CopyData.frame 𝔣).mass c

lemma relP_le (y : Fin (CG b r).nV) (s : ESlot) :
    relP hb hr y s ≤ cidG x C b * (params x).lam * nbM 𝔣 y s := by
  unfold relP nbM
  rcases CG.cnb (CG b r) y s with _ | c
  · simp
  · simp only [Option.elim]
    refine (le_cid_mul _ _).trans (le_of_eq ?_)
    rw [pMass_emb hb hr 𝔣 c]
    have hm : 1 ≤ (CopyData.frame 𝔣).mass c := by
      rw [← pMass_emb hb hr 𝔣 c]; exact pMass_posV _
    have hl := lam_one (x := x)
    rw [max_eq_right (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))), mul_assoc]

lemma nbM_eq (y : Fin (CG b r).nV) (s : ESlot) :
    nbM 𝔣 y s = (CG.cedge (CG b r) y s).elim 0 fun e =>
      if y = ((CG b r).ends e).1 then (CopyData.frame 𝔣).mass ((CG b r).ends e).2
      else (CopyData.frame 𝔣).mass ((CG b r).ends e).1 := by
  unfold nbM
  rcases he : CG.cedge (CG b r) y s with _ | e
  · have h := CG.cnb_isSome (CG b r) y s
    rw [he, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    rw [h]; rfl
  · simp only [Option.elim]
    rcases CG.cnb_of_cedge (CG b r) he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; simp only; rw [if_pos h1]
    · have hne : y ≠ ((CG b r).ends e).1 := by
        rw [h1]; exact fun h => CG.ends_ne (CG b r) e h.symm
      simp [h2, hne]

variable (hb hr) in
include hb hr in
lemma card_slots_le (y : Fin (CG b r).nV) :
    ∑ s, (CG.cedge (CG b r) y s).elim 0 (fun _ => (CopyData.frame 𝔣).mass y) ≤
      3 * (CopyData.frame 𝔣).mass y := by
  have hsub : ∀ s, s ∉ (slotsOf b (emb hb hr y)).toFinset →
      (CG.cedge (CG b r) y s).elim 0 (fun _ => (CopyData.frame 𝔣).mass y) = 0 := by
    intro s hs
    rw [List.mem_toFinset] at hs
    have h1 := nbE_none (hb := hb) (hr := hr) hs
    unfold nbE at h1
    have h2 := CG.cnb_isSome (CG b r) y s
    rw [Option.map_eq_none_iff.1 h1, Option.isSome_none, eq_comm, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at h2
    rw [h2]; rfl
  rw [← sum_subset (subset_univ _) fun s _ hs => hsub s hs]
  calc ∑ s ∈ (slotsOf b (emb hb hr y)).toFinset,
        (CG.cedge (CG b r) y s).elim 0 (fun _ => (CopyData.frame 𝔣).mass y)
      ≤ ∑ s ∈ (slotsOf b (emb hb hr y)).toFinset, (CopyData.frame 𝔣).mass y :=
        sum_le_sum fun s _ => by cases CG.cedge (CG b r) y s <;> simp
    _ = (slotsOf b (emb hb hr y)).toFinset.card * (CopyData.frame 𝔣).mass y := by
        rw [sum_const, smul_eq_mul]
    _ ≤ 3 * (CopyData.frame 𝔣).mass y :=
        Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (slotsOf_length_le _))

variable (𝔣) in
include 𝔣 in
/-- **The relative names total at most `3 c_id λ m_tot`.** -/
theorem sum_relP_le :
    ∑ y, ∑ s, relP hb hr y s ≤ 3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) := by
  have hM : ∑ y, ∑ s, nbM 𝔣 y s ≤ 3 * mTot (keyData x C) (params x) := by
    have hA : ∑ y, ∑ s, nbM 𝔣 y s = ∑ e : Fin (CG b r).M1,
        ((CopyData.frame 𝔣).mass ((CG b r).ends e).2 + (CopyData.frame 𝔣).mass ((CG b r).ends e).1) := by
      simp only [nbM_eq]
      rw [CG.sum_cedge]
      refine sum_congr rfl fun e _ => ?_
      have hne : ((CG b r).ends e).2 ≠ ((CG b r).ends e).1 := fun h => CG.ends_ne (CG b r) e h.symm
      simp only [if_true, if_neg hne]
    have hB := CG.sum_cedge (CG b r) (fun y _ _ => (CopyData.frame 𝔣).mass y)
    rw [hA]
    simp only [add_comm ((CopyData.frame 𝔣).mass ((CG b r).ends _).2)]
    rw [← hB]
    refine (sum_le_sum fun y _ => card_slots_le hb hr y).trans ?_
    rw [← mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    have := massOf_frame_le hr 𝔣
    unfold Expo.Frame.massOf at this
    exact this
  calc ∑ y, ∑ s, relP hb hr y s ≤ ∑ y, ∑ s, cidG x C b * (params x).lam * nbM 𝔣 y s :=
        sum_le_sum fun y _ => sum_le_sum fun s _ => relP_le y s
    _ = cidG x C b * (params x).lam * ∑ y, ∑ s, nbM 𝔣 y s := by simp only [mul_sum]
    _ ≤ cidG x C b * (params x).lam * (3 * mTot (keyData x C) (params x)) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring

lemma codePart_eiOf_le (e : Fin (CG b r).M1) :
    (codePartG (eiOf 𝔣 T tc e)).length ≤
      if h : e ∉ T then 2 * (tc e h).ρ + 3 * lamNu (keyData x C) (params x) + 1 else 0 := by
  by_cases he : e ∈ T
  · unfold codePartG eiOf; simp [he]
  · rw [dif_pos he]
    unfold codePartG eiOf
    simp only [he, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, dif_pos]
    split_ifs with hv
    · exact cw_le ⟨tc e he, hv⟩
    · simp

/-- **The codes at the slots total at most `2 (2R + M_1 (3λ_ν^G + 1))`** when the tree codes have
total grade at most `R`. -/
theorem sum_codeP_le {R : ℕ}
    (hg : ∑ e ∈ univ.filter (fun e => e ∉ T), (if h : e ∉ T then (tc e h).ρ else 0) ≤ R) :
    ∑ y, ∑ s, codeP 𝔣 T tc y s ≤
      2 * (2 * R + (CG b r).M1 * (3 * lamNu (keyData x C) (params x) + 1)) := by
  unfold codeP
  rw [CG.sum_cedge (CG b r) (fun _ _ e => (codePartG (eiOf 𝔣 T tc e)).length)]
  have hg' : ∑ e, (if h : e ∉ T then (tc e h).ρ else 0) ≤ R := by
    rw [← sum_filter_add_sum_filter_not univ (fun e => e ∉ T)] at *
    have h0 : ∑ e ∈ univ.filter (fun e => ¬ e ∉ T), (if h : e ∉ T then (tc e h).ρ else 0) = 0 :=
      sum_eq_zero fun e he => dif_neg (mem_filter.1 he).2
    omega
  calc ∑ e, ((codePartG (eiOf 𝔣 T tc e)).length + (codePartG (eiOf 𝔣 T tc e)).length)
      ≤ ∑ e : Fin (CG b r).M1, 2 * (2 * (if h : e ∉ T then (tc e h).ρ else 0) +
          (3 * lamNu (keyData x C) (params x) + 1)) := by
        refine sum_le_sum fun e _ => ?_
        have h := codePart_eiOf_le (𝔣 := 𝔣) (tc := tc) e
        split_ifs at h ⊢ <;> omega
    _ = 2 * (2 * ∑ e, (if h : e ∉ T then (tc e h).ρ else 0) +
          (CG b r).M1 * (3 * lamNu (keyData x C) (params x) + 1)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := by omega

/-- **The record budget** of `asmData_len_lTm` for the encoded vertex part, when the tree codes
have total grade at most `R_tr`. -/
theorem recBudget_vpD
    (hg : ∑ e ∈ univ.filter (fun e => e ∉ T), (if h : e ∉ T then (tc e h).ρ else 0) ≤
      (numsG x C b x.μ').Rtr) :
    ∑ y : Fin (CG b r).nV, ((rwD hb hr 𝔣 T tc (emb hb hr y)).toL.length + 3) ≤
      Vmax (keyData x C) (params x) * (r0G x C + 3) +
      3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) + 2 * btrG x C (numsG x C b x.μ') := by
  have h1 : ∑ y : Fin (CG b r).nV, ((rwD hb hr 𝔣 T tc (emb hb hr y)).toL.length + 3) ≤
      ∑ y : Fin (CG b r).nV, ((r0G x C + 3) + (∑ s, relP hb hr y s + ∑ s, codeP 𝔣 T tc y s)) := by
    refine sum_le_sum fun y _ => ?_
    have := rwD_len_le (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) (tc := tc) y
    rw [sum_add_distrib] at this
    omega
  have h2 : ∑ y : Fin (CG b r).nV, ((r0G x C + 3) + (∑ s, relP hb hr y s + ∑ s, codeP 𝔣 T tc y s)) =
      (CG b r).nV * (r0G x C + 3) + (∑ y, ∑ s, relP hb hr y s + ∑ y, ∑ s, codeP 𝔣 T tc y s) := by
    rw [sum_add_distrib, sum_add_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [sum_add_distrib]; ring
  rw [h2] at h1
  have hR := sum_relP_le (hb := hb) (hr := hr) 𝔣
  have hC := sum_codeP_le (𝔣 := 𝔣) (tc := tc) hg
  have hV : (CG b r).nV ≤ Vmax (keyData x C) (params x) := Enc8LocalityParts.nV_le x C hr
  have hM : (CG b r).M1 ≤ Mtr (keyData x C) (params x) := Enc8LocalityParts.M1_le x C hr
  have hV' := Nat.mul_le_mul_right (r0G x C + 3) hV
  have hM' := Nat.mul_le_mul_right (3 * lamNu (keyData x C) (params x) + 1) hM
  unfold btrG
  omega

/-- **The assembly length bound for the encoded vertex part** when the tree codes have total grade
at most `R_tr` (`asmLen_vpD` with the record budget `recBudget_vpD`). -/
theorem asmLen_vpD_K (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (hg : ∑ e ∈ univ.filter (fun e => e ∉ T), (if h : e ∉ T then (tc e h).ρ else 0) ≤
      (numsG x C b x.μ').Rtr) :
    asmLen b (vpD hb hr 𝔣 T tc) ≤ lTm x C b (numsG x C b x.μ') 4 :=
  asmLen_vpD hc hT (recBudget_vpD hg)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.Enc8CopyGraph.CG.sum_cedge
#print axioms PaperII.Batch8.G.BijG.sum_relP_le
#print axioms PaperII.Batch8.G.BijG.sum_codeP_le
#print axioms PaperII.Batch8.G.BijG.recBudget_vpD
#print axioms PaperII.Batch8.G.BijG.asmLen_vpD_K
