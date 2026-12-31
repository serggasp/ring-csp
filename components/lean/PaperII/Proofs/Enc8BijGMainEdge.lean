import PaperII.Proofs.Enc8BijGMainShared
import PaperII.Proofs.Enc8ParamsG14
import PaperII.Proofs.Enc8PayloadG12

/-! `enc:bijection` (Part G): **the edge links of retained arcs in `ℒ_{𝔟,F,𝔛}`.** A paid *edge* link
`(z, z')` from a hosted port is sent by the issuer's port `z` of its arc, and `z'` is the port that
the issuer's slots name (`otherPort`); so it is determined by the identifier `(i, ρ, k)` and the
issuer `y = pTask z` of the arc. For a record of `𝓡_𝔟` the issuer lies in `V_i(𝔯)` and the arc is
the owner or threshold arc (`k = 1`) or a listed or guard arc (`k ≤ |list_i(y)| ≤ t_i`): at most
`(2t_i + 2)⌊n/P_i⌋` such links of level `i`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

lemma paid_edgeH (t : (Lsys b S X).Term) (ψ : (Lsys b S X).Link) {z z' : PV x C b}
    (hψ : ψ.1 = .edgeH z z') (hp : ((Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ))).isSome) :
    otherPort (coresM t (pTask z)).sl z = some z' := by
  have hp' : (payM b S.length ψ.1 (t (sndR ψ.1))).isSome := hp
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ hp'
  subst hψ
  exact (Enc8PayloadG.payM_edgeH_some hp').2

/-- The fibre of codes `(ρ, k, y)` of the arcs of level `i` issued at `u`. -/
def arcFib (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h) (u : Fin (keyData x C).n) :
    Finset (ℕ × ℕ × Fin (keyData x C).n) :=
  {(0, 1, u), (3, 1, u)} ∪
    ((({1, 2} : Finset ℕ) ×ˢ Icc 1 ((cr u).sl i).lst.card).image fun p => (p.1, p.2, u))

lemma card_arcFib (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h) (u : Fin (keyData x C).n)
    (ht : ((cr u).sl i).lst.card ≤ (params x).t i) :
    (arcFib cr i u).card ≤ 2 * (params x).t i + 2 := by
  unfold arcFib
  refine (card_union_le _ _).trans ?_
  have h1 : ({(0, 1, u), (3, 1, u)} : Finset (ℕ × ℕ × Fin (keyData x C).n)).card ≤ 2 :=
    card_le_two
  have h2 := card_image_le (s := ({1, 2} : Finset ℕ) ×ˢ Icc 1 ((cr u).sl i).lst.card)
    (f := fun p => (p.1, p.2, u))
  rw [card_product, Nat.card_Icc] at h2
  have h3 : ({1, 2} : Finset ℕ).card = 2 := rfl
  rw [h3] at h2
  omega

lemma entryK_some {sl : Slots x C} {i : Fin (params x).h} {k : ℕ} (h : (entryK b sl i k).isSome) :
    k - 1 < (sl i).lst.card := by
  unfold entryK at h
  rw [Option.isSome_iff_exists] at h
  obtain ⟨v, hv⟩ := h
  have hk := (List.getElem?_eq_some_iff.1 hv).1
  unfold sortedEntries at hk
  rwa [List.length_mergeSort, Finset.length_toList] at hk

/-- The paid *edge* links from hosted ports of mass class `c`. -/
def edgeB (t : (Lsys b S X).Term) (c : ℕ) : Finset (Lsys b S X).Link :=
  univ.filter fun ψ => (∃ z z', ψ.1 = .edgeH z z' ∧ pCls z = c) ∧
    ((Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ))).isSome

/-- The code of an *edge* link from a hosted port: rule, local position and task of the sender. -/
def edgeCode {m : ℕ} : RL x C b m → ℕ × ℕ × Fin (keyData x C).n
  | .edgeH z _ => (kR z, kK z, pTask z)
  | _ => (0, 0, ⟨0, nT_pos x C⟩)

set_option maxHeartbeats 2000000 in
/-- **The paid edge links of retained arcs of level `i`: at most `(2t_i + 2)⌊n/P_i⌋`.** -/
theorem card_edgeB (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (i : Fin (params x).h) :
    (edgeB t i).card ≤ (2 * (params x).t i + 2) * nP (keyData x C) (params x) i := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  set cr := coresM t
  have hfix : ∀ u, u ∉ Vr (recOf cr) i → (cr u).sl i = Slot.fixed _ i :=
    fun u hu => (hD i u).2.2.2.2.2.2.2.2.2.2.2.2.2 hu
  set V := Vr (recOf cr) i
  -- the shape of a paid edge link
  have shape : ∀ ψ ∈ edgeB t i, ∃ (z z' : PV x C b) (ρ k : ℕ) (y : Fin (keyData x C).n),
      ψ.1 = .edgeH z z' ∧ 1 ≤ k ∧ ρ < 4 ∧
      pkey z = [2, (i : ℕ), ρ, (y : ℕ), k, hostSide ρ (y : ℕ) (y : ℕ), (y : ℕ)] ∧ pTask z = y ∧
      kI z = (i : ℕ) ∧ kR z = ρ ∧ kK z = k ∧ otherPort (cr y).sl z = some z' := by
    intro ψ hψ
    simp only [edgeB, mem_filter, mem_univ, true_and] at hψ
    obtain ⟨⟨z, z', hq, hc⟩, hp⟩ := hψ
    have hiss : IsIssuerPort z := by
      have h := ψ.2.1; rw [hq] at h; exact h.1
    obtain ⟨i', ρ, k, y, w, -, hρ4, hk1, -, -, -, hkey, hcl, htask⟩ := Enc8ParamsG.hosted_shape hiss.1
    have hyw : (y : ℕ) = (w : ℕ) := by
      have := hiss.2; rw [hkey] at this; simpa using this
    have hii : i' = i := by rw [← hcl, hc]
    have hyw' : y = w := Fin.ext hyw
    subst hii hyw'
    have hz : pTask z = y := Fin.ext htask
    have hop := paid_edgeH t ψ hq hp
    rw [hz] at hop
    refine ⟨z, z', ρ, k, y, hq, hk1, hρ4, hkey, hz, ?_, ?_, ?_, hop⟩ <;> simp [kI, kR, kK, hkey]
  have hmaps : ∀ ψ ∈ edgeB t i, edgeCode ψ.1 ∈
      univ.biUnion (fun u => if u ∈ V then arcFib cr i u else ∅) := by
    intro ψ hψ
    obtain ⟨z, z', ρ, k, y, hq, hk1, hρ, hkey, hz, hkI, hkR, hkK, hop⟩ := shape ψ hψ
    have hoe : (otherEnd (cr y).sl z).isSome := by
      unfold otherPort at hop
      rw [Option.bind_eq_some_iff] at hop
      obtain ⟨w, hw, -⟩ := hop
      rw [hw]; rfl
    unfold otherEnd at hoe
    have hlt : kI z < (params x).h := by rw [hkI]; exact i.2
    rw [dif_pos hlt] at hoe
    have hfin : (⟨kI z, hlt⟩ : Fin (params x).h) = i := by ext; exact hkI
    rw [hfin, hkR] at hoe
    have inV : ((cr y).sl i).own.isSome ∨ ((cr y).sl i).thr.isSome ∨
        ((cr y).sl i).lst.Nonempty → y ∈ V := by
      intro h
      by_contra hu
      rw [hfix y hu] at h
      simp [Slot.fixed] at h
    rw [mem_biUnion]
    refine ⟨y, mem_univ _, ?_⟩
    simp only [edgeCode, hq, hkR, hkK, hz]
    interval_cases ρ
    · simp only at hoe
      split_ifs at hoe with hke
      · rw [hkK] at hke
        rw [if_pos (inV (Or.inl hoe))]
        simp [arcFib, hke]
      · simp at hoe
    · simp only at hoe
      have h2 := entryK_some hoe
      have hne : ((cr y).sl i).lst.Nonempty := card_pos.1 (by rw [hkK] at h2; omega)
      rw [if_pos (inV (Or.inr (Or.inr hne)))]
      simp only [arcFib, mem_union, mem_image, mem_product, mem_Icc]
      right
      exact ⟨(1, k), ⟨by simp, by rw [hkK] at h2; exact ⟨hk1, by omega⟩⟩, rfl⟩
    · simp only at hoe
      have hs : (entryK b (cr y).sl i (kK z)).isSome := by
        revert hoe; cases entryK b (cr y).sl i (kK z) <;> simp
      have h2 := entryK_some hs
      have hne : ((cr y).sl i).lst.Nonempty := card_pos.1 (by rw [hkK] at h2; omega)
      rw [if_pos (inV (Or.inr (Or.inr hne)))]
      simp only [arcFib, mem_union, mem_image, mem_product, mem_Icc]
      right
      exact ⟨(2, k), ⟨by simp, by rw [hkK] at h2; exact ⟨hk1, by omega⟩⟩, rfl⟩
    · simp only at hoe
      split_ifs at hoe with hke
      · rw [hkK] at hke
        rw [if_pos (inV (Or.inr (Or.inl hoe)))]
        simp [arcFib, hke]
      · simp at hoe
  have hinj : Set.InjOn (fun ψ : (Lsys b S X).Link => edgeCode ψ.1) (edgeB t i : Set _) := by
    intro ψ hψ ψ' hψ' e
    obtain ⟨z, z', ρ, k, y, hq, hk1, hρ, hkey, hz, hkI, hkR, hkK, hop⟩ := shape ψ hψ
    obtain ⟨z2, z2', ρ2, k2, y2, hq2, -, -, hkey2, hz2, hkI2, hkR2, hkK2, hop2⟩ := shape ψ' hψ'
    simp only [hq, hq2, edgeCode, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    rw [hkR, hkR2] at e1
    rw [hkK, hkK2] at e2
    rw [hz, hz2] at e3
    subst e1 e2 e3
    have hzz : z = z2 := Enc8PayloadG.pkey_inj (hkey.trans hkey2.symm)
    subst hzz
    rw [hop] at hop2
    cases hop2
    exact Subtype.ext (hq.trans hq2.symm)
  refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
  refine (Enc8Retained.card_biUnion_V V _ (2 * (params x).t i + 2)
    (fun u hu => by rw [if_neg hu]) (fun u hu => by
      rw [if_pos hu]; exact card_arcFib cr i u (hI i u).2.2.1)).trans ?_
  exact Nat.mul_le_mul_left _ (Enc8Retained.card_Vr_le hD (fun i => Enc8Retained.tStd_pos i) i)

/-- The index of a permanent edge link (`edgeP t ↦ t`, `dummy v ↦ v`). -/
def peIdx {m : ℕ} : RL x C b m → ℕ
  | .edgeP t => t
  | .dummy v => v
  | _ => 0

/-- The paid links of test pairs. -/
def edgePB (t : (Lsys b S X).Term) : Finset (Lsys b S X).Link :=
  univ.filter fun ψ => ∃ q, ψ.1 = .edgeP q

/-- The dummy links. -/
def dumB (t : (Lsys b S X).Term) : Finset (Lsys b S X).Link :=
  univ.filter fun ψ => ∃ v, ψ.1 = .dummy v

lemma card_edgePB (t : (Lsys b S X).Term) : (edgePB t).card ≤ (keyData x C).r' := by
  refine (card_le_card_of_injOn (fun ψ : (Lsys b S X).Link => peIdx ψ.1)
    (t := range (keyData x C).r') ?_ ?_).trans (by simp)
  · intro ψ hψ
    simp only [edgePB, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨q, hq⟩ := hψ
    simp [hq, peIdx]
  · intro ψ hψ ψ' hψ' e
    simp only [edgePB, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    obtain ⟨q, hq⟩ := hψ
    obtain ⟨q', hq'⟩ := hψ'
    simp only [hq, hq', peIdx] at e
    have : q = q' := Fin.ext e
    subst this
    exact Subtype.ext (hq.trans hq'.symm)

lemma card_dumB (t : (Lsys b S X).Term) : (dumB t).card ≤ (keyData x C).n - 1 := by
  refine (card_le_card_of_injOn (fun ψ : (Lsys b S X).Link => peIdx ψ.1)
    (t := range ((keyData x C).n - 1)) ?_ ?_).trans (by simp)
  · intro ψ hψ
    simp only [dumB, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨v, hv⟩ := hψ
    have hok := ψ.2.1
    rw [hv] at hok
    have : (v : ℕ) + 1 < (keyData x C).n := hok
    simp only [mem_coe, mem_range, hv, peIdx]
    omega
  · intro ψ hψ ψ' hψ' e
    simp only [dumB, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    obtain ⟨q, hq⟩ := hψ
    obtain ⟨q', hq'⟩ := hψ'
    simp only [hq, hq', peIdx] at e
    have : q = q' := Fin.ext e
    subst this
    exact Subtype.ext (hq.trans hq'.symm)

lemma edgeH_cls_lt {m : ℕ} {S : List (Row (keyData x C))} {z z' : PV x C b}
    (h : OKpot (b := b) S (RL.edgeH z z')) : pCls z < (params x).h := by
  obtain ⟨i, -, -, -, -, hi, -, -, -, -, -, -, hcl, -⟩ := Enc8ParamsG.hosted_shape h.1.1
  rw [hcl]; exact hi

lemma kind1_cases {m : ℕ} (l : RL x C b m) (h : kindT (tyR l) = 1) :
    (∃ z z', l = .edgeH z z') ∨ (∃ q, l = .edgeP q) ∨ (∃ v, l = .dummy v) := by
  cases l with
  | edgeH z z' => exact Or.inl ⟨z, z', rfl⟩
  | edgeP q => exact Or.inr (Or.inl ⟨q, rfl⟩)
  | dummy v => exact Or.inr (Or.inr ⟨v, rfl⟩)
  | _ => simp [tyR, tyMk, kindT] at h

lemma tag5_cases {m : ℕ} (l : RL x C b m) (h : Enc8ParamsG.tagOf l = 5) :
    (∃ q, l = .edgeP q) ∨ (∃ v, l = .dummy v) := by
  cases l with
  | edgeP q => exact Or.inl ⟨q, rfl⟩
  | dummy v => exact Or.inr ⟨v, rfl⟩
  | _ => simp [Enc8ParamsG.tagOf] at h

/-- **The edge kind of a term of `ℒ_{𝔟,F,𝔛}`: count at most `m_ret + r' + n - 1`.** -/
theorem main_edge_cnt (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 1), ((Lsys b S X).outer t).cnt γ ≤
      mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n - 1 := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ => kindT ϑ = 1)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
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

/-- **The edge links of one type `edge_i` (`i < h`): at most `(2t_i + 2)⌊n/P_i⌋`.** -/
theorem main_edge_ty4 (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (ϑ : TyG x) (h4 : (ϑ.1 : ℕ) = 4) (hh : (ϑ.2 : ℕ) < (params x).h) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => γ.1.2.2 = ϑ), ((Lsys b S X).outer t).cnt γ ≤
      (2 * (params x).t ϑ.2 + 2) * nP (keyData x C) (params x) ϑ.2 := by
  refine (sum_cnt_le (Lsys b S X) t (fun ϑ' => ϑ' = ϑ)).trans ?_
  refine le_trans (card_le_card ?_) (card_edgeB t hr ⟨ϑ.2, hh⟩)
  intro ψ hψ
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  simp only [edgeB, mem_filter, mem_univ, true_and]
  refine ⟨?_, hψ.2⟩
  obtain ⟨l, hl⟩ := ψ
  have hty : tyR l = ϑ := hψ.1
  have ht := Enc8ParamsG.tagOf_eq hty
  have hi := Enc8ParamsG.idxOf_eq hty
  rw [h4] at ht
  cases l with
  | edgeH z z' => exact ⟨z, z', rfl, by simpa [Enc8ParamsG.idxOf] using hi⟩
  | _ => simp [Enc8ParamsG.tagOf] at ht

/-- **The links of the type `edge_perm` (tag `5`): at most `r' + n - 1`.** -/
theorem main_edge_ty5 (t : (Lsys b S X).Term) (ϑ : TyG x) (h5 : (ϑ.1 : ℕ) = 5) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => γ.1.2.2 = ϑ), ((Lsys b S X).outer t).cnt γ ≤
      (keyData x C).r' + (keyData x C).n - 1 := by
  refine (sum_cnt_le (Lsys b S X) t (fun ϑ' => ϑ' = ϑ)).trans ?_
  have hsub : paidP (Lsys b S X) t (fun ϑ' => ϑ' = ϑ) ⊆ edgePB t ∪ dumB t := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    have hty : tyR ψ.1 = ϑ := hψ.1
    have ht := Enc8ParamsG.tagOf_eq hty
    rw [h5] at ht
    rcases tag5_cases ψ.1 ht with ⟨q, hq⟩ | ⟨v, hq⟩
    · refine mem_union_left _ ?_
      simp only [edgePB, mem_filter, mem_univ, true_and]
      exact ⟨q, hq⟩
    · refine mem_union_right _ ?_
      simp only [dumB, mem_filter, mem_univ, true_and]
      exact ⟨v, hq⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hB := card_edgePB t
  have hC := card_dumB t
  have hn : 1 ≤ (keyData x C).n := nT_pos x C
  omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.card_edgeB
#print axioms PaperII.Batch8.G.BijG.main_edge_cnt
#print axioms PaperII.Batch8.G.BijG.main_edge_ty4
#print axioms PaperII.Batch8.G.BijG.main_edge_ty5
