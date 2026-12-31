import PaperII.Proofs.Enc8BijGMainBase

/-! `enc:bijection` (Part G): **the edge kind of a locally valid kept term of `ℒ_{𝔟,F,𝔛}` has length
at most `(m_ret + r' + n)(⌈log₂(D+1)⌉ + 2) + b_tr`.** A paid *edge* link carries the fields of the
designated edge of its sending vertex: `⌈log₂(D+1)⌉ + 2` bits (item edge) or `1` bit (dummy edge)
besides the code, and a code of grade `ρ` of width `w_ν^G` takes at most `2ρ + 3λ_ν^G + 1` bits.
Distinct paid edge links have distinct sending vertices (an issuer's port, the vertex of an even
port cell, an anchor), so the grades total at most the subtotal of coordinate `0`, at most `R_tr`
for kept outer data (K1); the paid edge links are at most `m_ret + r' + n - 1 ≤ M_tr`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

/-! ### Payload of one edge link -/

/-- The grade of the code of the designated edge of a present vertex (`0` if in `T` or none). -/
def cRho {z : PV x C b} (val : VValG b z) : ℕ :=
  match val.1.1.own.code, val.1.1.own.mb with
  | some cd, false => cd.1.ρ
  | _, _ => 0

lemma wN_eqL : wN x C = wNu (keyData x C) (params x) := by unfold wN; rfl
lemma lamNu_eqL : lamNu (keyData x C) (params x) = Nat.clog 2 (2 * wN x C) := by rw [wN_eqL]; rfl
lemma cw_le (cd : CodeW (wN x C)) :
    (Batch7.PF.codeWord (wN x C) cd.1).length ≤ 2 * cd.1.ρ + 3 * lamNu (keyData x C) (params x) + 1 := by
  have hk := kBits_le (mem_codeSet_iff.1 cd.2)
  unfold kBits at hk
  rw [lamNu_eqL]
  exact hk

lemma vAdd0 {z : PV x C b} (val : VValG b z) : vAdd val 0 = (cRho val : ℤ) := by
  unfold vAdd cRho
  generalize val.1.1.own.code = c
  generalize val.1.1.own.mb = m
  rcases c with _ | cd <;> rcases m with _ | _ <;> rfl

lemma codePart_le {z : PV x C b} (val : VValG b z) :
    (codePartG val.1.1.own).length ≤ 2 * cRho val + 3 * lamNu (keyData x C) (params x) + 1 := by
  unfold codePartG cRho
  generalize val.1.1.own.code = c
  generalize val.1.1.own.mb = m
  rcases c with _ | cd <;> rcases m with _ | _
  · simp
  · simp
  · exact cw_le cd
  · simp

lemma payWord_le {z : PV x C b} (s : ESlot) (val : VValG b z) :
    (payWordG s val.1.1.own).length ≤
      dBG x C + 3 + 3 * lamNu (keyData x C) (params x) + 2 * cRho val := by
  have := codePart_le val
  unfold payWordG
  split_ifs
  · simp only [List.length_append, natBitsG_length, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_cons]
    omega

/-! ### Sending vertices of the edge links -/

variable (b) in
/-- The slots of the task cells and the port cells. -/
abbrev K1 := (Σ v : Fin (keyData x C).n, AtTask b v) ⊕ Fin (2 * (keyData x C).r')

/-- The slot of the sending vertex of an edge link. -/
def key1 {m : ℕ} : RL x C b m → Option (K1 b)
  | .edgeH zz _ => if h : pKind zz ≠ 1 then some (.inl ⟨pTask zz, ⟨zz, rfl, h⟩⟩) else none
  | .edgeP q => some (.inr ⟨2 * q, by omega⟩)
  | .dummy v => match anchorOf (b := b) v with
    | some a => if h : pTask a = v ∧ pKind a ≠ 1 then some (.inl ⟨v, ⟨a, h⟩⟩) else none
    | none => none
  | _ => none

/-- The vertex of a slot. -/
def proj1 : K1 b → PV x C b ⊕ ℕ
  | .inl s => .inl s.2.1
  | .inr q => .inr q

/-- The sending vertex of an edge link. -/
def sv1 {m : ℕ} : RL x C b m → PV x C b ⊕ ℕ
  | .edgeH zz _ => .inl zz
  | .edgeP q => .inr (2 * q)
  | .dummy v => match anchorOf (b := b) v with
    | some a => .inl a
    | none => .inr 0
  | _ => .inr 0

/-- The grade at a slot of a term. -/
def wK (t : (Lsys b S X).Term) : K1 b → ℕ
  | .inl ⟨v, a⟩ => match (t (.inl v)).2 a with
    | some val => cRho val
    | none => 0
  | .inr q => match portV (b := b) (q : ℕ) with
    | some zz => cRho ((t (.inr (.inl q)) : PX b q) zz)
    | none => 0

/-- The grade at an optional slot. -/
def wO (t : (Lsys b S X).Term) : Option (K1 b) → ℕ
  | some k => wK t k
  | none => 0

lemma anchor_kind {v : ℕ} {a : PV x C b} (h : anchorOf (b := b) v = some a) :
    pKind a = 0 ∧ pA a = v := by
  have h' : pidx b [0, v, 0, 0, 0, 0, 0] = some a := h
  have := (Enc8PotEmbed.pkey_of_pidx h').1
  unfold pKind pA
  rw [this]
  exact ⟨rfl, rfl⟩

lemma ite_len_le (p : Prop) [Decidable p] (w : List Bool) :
    (Option.map List.length (if p then some w else none)).getD 0 ≤ w.length := by
  by_cases h : p <;> simp [h]

lemma paid_edge_len (t : (Lsys b S X).Term) (ψ : (Lsys b S X).Link) (hk : kindT (tyR ψ.1) = 1)
    (hp : ((Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ))).isSome) :
    plen (Lsys b S X) t ψ ≤ dBG x C + 3 + 3 * lamNu (keyData x C) (params x) + 2 * wO t (key1 ψ.1) ∧
      (key1 ψ.1).map proj1 = some (sv1 ψ.1) := by
  have hp' : (payM b S.length ψ.1 (t (sndR ψ.1))).isSome := hp
  have ep : (Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ)) = payM b S.length ψ.1 (t (sndR ψ.1)) := rfl
  unfold plen
  rw [ep]
  obtain ⟨l, hl⟩ := ψ
  simp only at hk hp' ⊢
  rcases kind1_cases l hk with ⟨zz, z', rfl⟩ | ⟨q, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨h1, h2⟩ := Enc8PayloadG.payM_edgeH_some hp'
    simp only [sndR, payM, dif_pos h1, key1, wO, wK, proj1, sv1, Option.map_some]
    refine ⟨?_, trivial⟩
    rcases hs : (t (.inl (pTask zz))).2 ⟨zz, rfl, h1⟩ with _ | val
    · simp
    · have h2' : otherPort (t (Sum.inl (pTask zz))).1.sl zz = some z' := h2
      simp only [Option.bind_some]
      exact le_trans (ite_len_le _ _) (payWord_le _ val)
  · simp only [sndR, payM, key1, wO, wK, proj1, sv1, Option.map_some]
    refine ⟨?_, trivial⟩
    rcases hpv : portV (b := b) (2 * (q : ℕ)) with _ | zz
    · simp
    · simp only [Option.map_some, Option.getD_some]
      exact payWord_le _ _
  · have hp2 := hp'
    simp only [sndR, payM] at hp2 ⊢
    simp only [key1, sv1]
    rcases ha : anchorOf (b := b) (v : ℕ) with _ | a
    · simp only [ha] at hp2; simp at hp2
    · simp only [ha] at hp2 ⊢
      by_cases h : pTask a = v ∧ pKind a ≠ 1
      · simp only [dif_pos h, wO, wK, proj1, Option.map_some]
        refine ⟨?_, trivial⟩
        rcases hs : (t (.inl v)).2 ⟨a, h⟩ with _ | val
        · simp
        · simp only [Option.map_some, Option.getD_some]
          exact payWord_le _ val
      · simp only [dif_neg h] at hp2; simp at hp2

lemma card_paid_edge (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    (paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 1)).card ≤
      mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n - 1 := by
  have hsub : paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 1) ⊆
      (univ.biUnion fun i : Fin (params x).h => edgeB t i) ∪ edgePB t ∪ dumB t := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    obtain ⟨hk, hp⟩ := hψ
    rcases kind1_cases ψ.1 hk with ⟨z, z', hq⟩ | ⟨q, hq⟩ | ⟨v, hq⟩
    · refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ?_))
      have hl := ψ.2.1
      rw [hq] at hl
      refine ⟨⟨pCls z, edgeH_cls_lt (m := S.length) hl⟩, mem_univ _, ?_⟩
      simp only [edgeB, mem_filter, mem_univ, true_and]
      exact ⟨⟨z, z', hq, rfl⟩, hp⟩
    · refine mem_union_left _ (mem_union_right _ ?_)
      simp only [edgePB, mem_filter, mem_univ, true_and]
      exact ⟨q, hq⟩
    · refine mem_union_right _ ?_
      simp only [dumB, mem_filter, mem_univ, true_and]
      exact ⟨v, hq⟩
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  have hA : (univ.biUnion fun i : Fin (params x).h => edgeB t i).card ≤ mRet (keyData x C) (params x) := by
    refine card_biUnion_le.trans ?_
    unfold mRet
    rw [← Fin.sum_univ_eq_sum_range (fun i => (2 * (params x).t i + 2) * nP (keyData x C) (params x) i)]
    exact sum_le_sum fun i _ => card_edgeB t hr i
  have hB := card_edgePB t
  have hC := card_dumB t
  have hn : 1 ≤ (keyData x C).n := nT_pos x C
  omega

/-- **The edge kind of a term of `ℒ_{𝔟,F,𝔛}` whose record lies in `𝓡_𝔟`: length at most
`(m_ret + r' + n - 1)(⌈log₂(D+1)⌉ + 3 + 3λ_ν^G)` plus twice the grades at the slots.** -/
theorem main_edge_len_rho (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 1), ((Lsys b S X).outer t).len γ ≤
      (mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n - 1) *
        (dBG x C + 3 + 3 * lamNu (keyData x C) (params x)) + 2 * ∑ k : K1 b, wK t k := by
  have h1 := sum_len_le (Lsys b S X) t (fun ϑ => kindT ϑ = 1)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  set P := paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 1) with hP
  set A := dBG x C + 3 + 3 * lamNu (keyData x C) (params x)
  have hle : ∀ ψ ∈ P, plen (Lsys b S X) t ψ ≤ A + 2 * wO t (key1 ψ.1) := by
    intro ψ hψ
    simp only [hP, paidP, mem_filter, mem_univ, true_and] at hψ
    exact (paid_edge_len t ψ hψ.1 hψ.2).1
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  have hinj : Set.InjOn (fun ψ : (Lsys b S X).Link => key1 ψ.1) P := by
    intro ψ hψ ψ' hψ' he
    simp only [hP, paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    have e1 := (paid_edge_len t ψ hψ.1 hψ.2).2
    have e2 := (paid_edge_len t ψ' hψ'.1 hψ'.2).2
    simp only at he
    rw [he, e2] at e1
    have es : sv1 ψ'.1 = sv1 ψ.1 := Option.some.inj e1
    apply Subtype.ext
    rcases kind1_cases ψ.1 hψ.1 with ⟨z, z', hq⟩ | ⟨q, hq⟩ | ⟨v, hq⟩ <;>
    rcases kind1_cases ψ'.1 hψ'.1 with ⟨w, w', hq'⟩ | ⟨q', hq'⟩ | ⟨v', hq'⟩
    · simp only [hq, hq', sv1, Sum.inl.injEq] at es
      subst es
      have a1 := paid_edgeH t ψ hq hψ.2
      have a2 := paid_edgeH t ψ' hq' hψ'.2
      rw [a1] at a2; cases a2
      rw [hq, hq']
    · simp [hq, hq', sv1] at es
    · have hl : OKpot S ψ.1 := ψ.2.1
      rw [hq] at hl
      simp only [hq, hq', sv1] at es
      rcases ha : anchorOf (b := b) (v' : ℕ) with _ | a <;> rw [ha] at es
      · cases es
      · simp only [Sum.inl.injEq] at es
        subst es
        have h0 := (anchor_kind ha).1
        have h2 : pKind _ = 2 := hl.1.1
        omega
    · simp [hq, hq', sv1] at es
    · simp only [hq, hq', sv1, Sum.inr.injEq] at es
      have : q' = q := Fin.ext (by omega)
      subst this
      rw [hq, hq']
    · simp only [hq, hq', sv1] at es
      rcases ha : anchorOf (b := b) (v' : ℕ) with _ | a <;> rw [ha] at es
      · simp only [Sum.inr.injEq] at es
        exfalso
        have hp2 : (payM b S.length ψ'.1 (t (sndR ψ'.1))).isSome := hψ'.2
        obtain ⟨l, hl'⟩ := ψ'
        simp only at hq' hp2
        subst hq'
        simp only [payM, ha] at hp2
        simp at hp2
      · cases es
    · have hl : OKpot S ψ'.1 := ψ'.2.1
      rw [hq'] at hl
      simp only [hq, hq', sv1] at es
      rcases ha : anchorOf (b := b) (v : ℕ) with _ | a <;> rw [ha] at es
      · cases es
      · simp only [Sum.inl.injEq] at es
        subst es
        have h0 := (anchor_kind ha).1
        have h2 : pKind _ = 2 := hl.1.1
        omega
    · simp only [hq, hq', sv1] at es
      rcases ha : anchorOf (b := b) (v : ℕ) with _ | a <;> rw [ha] at es
      · simp only [Sum.inr.injEq] at es
        exfalso
        have hp2 : (payM b S.length ψ.1 (t (sndR ψ.1))).isSome := hψ.2
        obtain ⟨l, hl'⟩ := ψ
        simp only at hq hp2
        subst hq
        simp only [payM, ha] at hp2
        simp at hp2
      · cases es
    · simp only [hq, hq', sv1] at es
      rcases ha : anchorOf (b := b) (v : ℕ) with _ | a <;>
        rcases ha' : anchorOf (b := b) (v' : ℕ) with _ | a' <;> rw [ha, ha'] at es
      · have hp2 : (payM b S.length ψ.1 (t (sndR ψ.1))).isSome := hψ.2
        exfalso
        obtain ⟨l, hl'⟩ := ψ
        simp only at hq hp2
        subst hq
        simp only [payM, ha] at hp2
        simp at hp2
      · cases es
      · cases es
      · simp only [Sum.inl.injEq] at es
        subst es
        have e1 := (anchor_kind ha).2
        have e2 := (anchor_kind ha').2
        have : v' = v := Fin.ext (by omega)
        subst this
        rw [hq, hq']
  have hW : ∑ ψ ∈ P, wO t (key1 ψ.1) ≤ ∑ k : K1 b, wK t k := by
    rw [← sum_image (f := wO t) hinj]
    refine (sum_le_sum_of_subset (subset_univ _)).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [wO]
  have hc := card_paid_edge t hr
  have := Nat.mul_le_mul_right A hc
  nlinarith

/-! ### The grades of a term: the subtotal of coordinate `0` -/

/-- **The subtotal of coordinate `0` is the total grade at the slots.** -/
lemma subtot0M (t : (Lsys b S X).Term) :
    ∑ g, ((Lsys b S X).outer t).sub g (0 : Fin 11) = ((∑ k : K1 b, wK t k : ℕ) : ℤ) := by
  have eR : ((∑ k : K1 b, wK t k : ℕ) : ℤ) =
      ∑ v, ∑ a : AtTask b v, (wK t (.inl ⟨v, a⟩) : ℤ) + ∑ q, (wK t (.inr q) : ℤ) := by
    push_cast
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  refine (subtot_eq (Lsys b S X) t (0 : Fin 11)).trans ?_
  change ∑ δ : GCell x C b S.length, addM b S.length δ (t δ) 0 = _
  rw [eR]
  simp only [Fintype.sum_sum_type]
  have h3 : ∑ c, addM b S.length (.inr (.inr (.inl c))) (t (.inr (.inr (.inl c)))) 0 = 0 :=
    sum_eq_zero fun _ _ => rfl
  have h4 : ∑ u, addM b S.length (.inr (.inr (.inr (.inl u)))) (t (.inr (.inr (.inr (.inl u))))) 0 = 0 :=
    sum_eq_zero fun _ _ => rfl
  have h5 : ∑ ς, addM b S.length (.inr (.inr (.inr (.inr (.inl ς))))) (t (.inr (.inr (.inr (.inr (.inl ς)))))) 0 = 0 :=
    sum_eq_zero fun _ _ => rfl
  have h6 : ∑ q, addM b S.length (.inr (.inr (.inr (.inr (.inr q))))) (t (.inr (.inr (.inr (.inr (.inr q)))))) 0 = 0 :=
    sum_eq_zero fun _ _ => rfl
  rw [h3, h4, h5, h6]
  simp only [add_zero]
  congr 1
  · refine sum_congr rfl fun v _ => ?_
    simp only [addM]
    refine sum_congr rfl fun a _ => ?_
    simp only [wK]
    rcases (t (.inl v)).2 a with _ | val
    · simp
    · simp [vAdd0]
  · refine sum_congr rfl fun q _ => ?_
    simp only [addM, wK]
    rcases portV (b := b) (q : ℕ) with _ | zz
    · simp
    · simp [vAdd0]

lemma arith_edge (M r n d l R w : ℕ) (hw : w ≤ R) :
    (M + r + n - 1) * (d + 3 + 3 * l) + 2 * w ≤
      (M + r + n) * (d + 2) + (2 * R + (3 * (M + r) + n - 1) * (3 * l + 1)) := by
  rw [show d + 3 + 3 * l = (d + 2) + (3 * l + 1) by ring, Nat.mul_add]
  have e2 : (M + r + n - 1) * (d + 2) ≤ (M + r + n) * (d + 2) := Nat.mul_le_mul_right _ (by omega)
  have e3 : (M + r + n - 1) * (3 * l + 1) ≤ (3 * (M + r) + n - 1) * (3 * l + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **The edge kind of a locally valid kept term of `ℒ_{𝔟,F,𝔛}`** whose record lies in `𝓡_𝔟`:
length at most `(m_ret + r' + n)(⌈log₂(D+1)⌉ + 2) + b_tr`, the total `lTm 1`. -/
theorem main_edge_len_le {F : ℕ} {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term}
    (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = 1),
      ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') 1 := by
  refine (main_edge_len_rho t hr).trans ?_
  have h0' := hK.2.1
  have h0 : ∑ g, ((Lsys b (rowsOf (P := params x) b) X).outer t).sub g (0 : Fin 11) ≤
      ((numsG x C b x.μ').Rtr : ℤ) := h0'
  rw [subtot0M t] at h0
  have hR : ∑ k : K1 b, wK t k ≤ (numsG x C b x.μ').Rtr := by exact_mod_cast h0
  simp only [lTm, btrG, Mtr]
  exact arith_edge _ _ _ _ _ _ _ hR

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.main_edge_len_rho
#print axioms PaperII.Batch8.G.BijG.subtot0M
#print axioms PaperII.Batch8.G.BijG.main_edge_len_le
