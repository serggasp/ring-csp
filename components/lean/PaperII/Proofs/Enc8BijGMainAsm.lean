import PaperII.Proofs.Enc8BijGMainAdm

/-! `enc:bijection` (Part G): **the assembly links of `ℒ_{𝔟,F,𝔛}` number at most `V_max`.** The
issuers' ports whose arc exists (`otherEnd` defined) number at most `m_ret` for a record of `𝓡_𝔟`;
in a locally valid term, by (G0), a present hosted port is such an issuer's port or receives the
*edge* payload of its arc from one (and is named by it), and the anchors number `n`. A paid
*assembly* link is determined by its sending vertex (its pointer gives the target and `k`), which is
a present vertex of a task cell or the vertex of a port cell: at most `n + 2m_ret + 2r' = V_max`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

/-- The issuers' ports of mass class `c` whose arc exists in the slots of the cores. -/
def issB (cr : Fin (keyData x C).n → TaskCore x C) (c : ℕ) : Finset (PV x C b) :=
  univ.filter fun z => (IsIssuerPort z ∧ (otherEnd (cr (pTask z)).sl z).isSome) ∧ pCls z = c

set_option maxHeartbeats 2000000 in
/-- **The issuers' ports of level `i` whose arc exists: at most `(2t_i + 2)⌊n/P_i⌋`.** -/
theorem card_issB (cr : Fin (keyData x C).n → TaskCore x C) (hr : recOf cr ∈ recs (P := params x) b)
    (i : Fin (params x).h) :
    (issB (b := b) cr i).card ≤ (2 * (params x).t i + 2) * nP (keyData x C) (params x) i := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hfix : ∀ u, u ∉ Vr (recOf cr) i → (cr u).sl i = Slot.fixed _ i :=
    fun u hu => (hD i u).2.2.2.2.2.2.2.2.2.2.2.2.2 hu
  set V := Vr (recOf cr) i
  -- the shape of a paid edge link
  have shape : ∀ z ∈ issB (b := b) cr i, ∃ (ρ k : ℕ) (y : Fin (keyData x C).n),
      1 ≤ k ∧ ρ < 4 ∧
      pkey z = [2, (i : ℕ), ρ, (y : ℕ), k, hostSide ρ (y : ℕ) (y : ℕ), (y : ℕ)] ∧ pTask z = y ∧
      kI z = (i : ℕ) ∧ kR z = ρ ∧ kK z = k ∧ (otherEnd (cr y).sl z).isSome := by
    intro z hz
    simp only [issB, mem_filter, mem_univ, true_and] at hz
    obtain ⟨⟨hiss, hoe⟩, hc⟩ := hz
    obtain ⟨i', ρ, k, y, w, -, hρ4, hk1, -, -, -, hkey, hcl, htask⟩ := Enc8ParamsG.hosted_shape hiss.1
    have hyw : (y : ℕ) = (w : ℕ) := by
      have := hiss.2; rw [hkey] at this; simpa using this
    have hii : i' = i := by rw [← hcl, hc]
    have hyw' : y = w := Fin.ext hyw
    subst hii hyw'
    have hz : pTask z = y := Fin.ext htask
    rw [hz] at hoe
    refine ⟨ρ, k, y, hk1, hρ4, hkey, hz, ?_, ?_, ?_, hoe⟩ <;> simp [kI, kR, kK, hkey]
  have hmaps : ∀ z ∈ issB (b := b) cr i, (kR z, kK z, pTask z) ∈
      univ.biUnion (fun u => if u ∈ V then arcFib cr i u else ∅) := by
    intro z hzB
    obtain ⟨ρ, k, y, hk1, hρ, hkey, hz, hkI, hkR, hkK, hoe⟩ := shape z hzB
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
    simp only [hkR, hkK, hz]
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
  have hinj : Set.InjOn (fun z : PV x C b => (kR z, kK z, pTask z)) (issB (b := b) cr i : Set _) := by
    intro z hz z2 hz2 e
    obtain ⟨ρ, k, y, -, -, hkey, hzt, -, hkR, hkK, -⟩ := shape z hz
    obtain ⟨ρ2, k2, y2, -, -, hkey2, hzt2, -, hkR2, hkK2, -⟩ := shape z2 hz2
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    rw [hkR, hkR2] at e1
    rw [hkK, hkK2] at e2
    rw [hzt, hzt2] at e3
    subst e1 e2 e3
    exact Enc8PayloadG.pkey_inj (hkey.trans hkey2.symm)
  refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
  refine (Enc8Retained.card_biUnion_V V _ (2 * (params x).t i + 2)
    (fun u hu => by rw [if_neg hu]) (fun u hu => by
      rw [if_pos hu]; exact card_arcFib cr i u (hI i u).2.2.1)).trans ?_
  exact Nat.mul_le_mul_left _ (Enc8Retained.card_Vr_le hD (fun i => Enc8Retained.tStd_pos i) i)

/-- The issuers' ports whose arc exists. -/
def issAll (cr : Fin (keyData x C).n → TaskCore x C) : Finset (PV x C b) :=
  univ.filter fun z => IsIssuerPort z ∧ (otherEnd (cr (pTask z)).sl z).isSome

/-- **The issuers' ports whose arc exists: at most `m_ret`.** -/
theorem card_issAll (cr : Fin (keyData x C).n → TaskCore x C) (hr : recOf cr ∈ recs (P := params x) b) :
    (issAll (b := b) cr).card ≤ mRet (keyData x C) (params x) := by
  have hsub : issAll (b := b) cr ⊆ univ.biUnion fun i : Fin (params x).h => issB (b := b) cr i := by
    intro z hz
    simp only [issAll, mem_filter, mem_univ, true_and] at hz
    obtain ⟨i, -, -, -, -, hi, -, -, -, -, -, -, hcl, -⟩ := Enc8ParamsG.hosted_shape hz.1.1
    rw [mem_biUnion]
    exact ⟨⟨i, hi⟩, mem_univ _, by simp [issB, hz.1, hz.2, hcl]⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  unfold mRet
  rw [← Fin.sum_univ_eq_sum_range (fun i => (2 * (params x).t i + 2) * nP (keyData x C) (params x) i)]
  exact sum_le_sum fun i _ => card_issB cr hr i

/-- **The anchors number at most `n`.** -/
lemma card_anchors : ((univ : Finset (PV x C b)).filter fun z => pKind z = 0).card ≤ (keyData x C).n := by
  refine (card_le_card_of_injOn (fun z : PV x C b => pA z) (t := range (keyData x C).n) ?_ ?_).trans
    (by simp)
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz
    have hk := Enc8PayloadG.pKind_eq z
    have ha := Enc8PayloadG.pA_eq z
    rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z).1 with
      ⟨v, hv, he⟩ | ⟨q, -, he⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, he⟩
    · simp [ha, he, hv]
    · rw [he] at hk; rw [hz] at hk; simp at hk
    · rw [he] at hk; rw [hz] at hk; simp at hk
  · intro z hz z' hz' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
    have hk := Enc8PayloadG.pKind_eq z
    have hk' := Enc8PayloadG.pKind_eq z'
    have ha := Enc8PayloadG.pA_eq z
    have ha' := Enc8PayloadG.pA_eq z'
    apply Enc8PayloadG.pkey_inj
    rw [← (Enc8PayloadG.pcode_spec z).2, ← (Enc8PayloadG.pcode_spec z').2]
    rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z).1 with
      ⟨v, -, he⟩ | ⟨q, -, he⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, he⟩ <;>
    rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z').1 with
      ⟨v', -, he'⟩ | ⟨q', -, he'⟩ | ⟨i', -, ρ', -, y', w', k', -, -, -, he'⟩ <;>
    rw [he] at hk ha ⊢ <;> rw [he'] at hk' ha' ⊢ <;> simp_all

/-- The present vertices of the task cells of a term. -/
def presT (t : (Lsys b S X).Term) : Finset (PV x C b) :=
  univ.filter fun z => ∃ h : pKind z ≠ 1, ((t (.inl (pTask z))).2 ⟨z, rfl, h⟩).isSome

lemma issuerOf_iss {z z0 : PV x C b} (h : issuerOf z = some z0) : IsIssuerPort z0 := by
  have hk := (Enc8PotEmbed.pkey_of_pidx h).1
  unfold IsIssuerPort pKind
  rw [hk]
  simp [potKey]

/-- **A present hosted port that is not an issuer's port is named by the issuer's port of its arc.** -/
lemma recv_of_present {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t) {z : PV x C b}
    (hk : pKind z = 2) (hni : ¬ IsIssuerPort z) (hp : ((t (.inl (pTask z))).2 ⟨z, rfl, by omega⟩).isSome) :
    ∃ z0, issuerOf z = some z0 ∧ otherPort (coresM t (pTask z0)).sl z0 = some z := by
  have hV := ((validM_iff t).1 hv (.inl (pTask z))).2
  have h2 := (hV.2.1 ⟨z, rfl, by omega⟩ hk).1 hp
  rcases h2 with ⟨hiss, -⟩ | ⟨-, hrc⟩
  · exact absurd hiss hni
  have hinc : incSlot z = some .item := by
    unfold incSlot; rw [if_pos (Or.inr ⟨hk, hni⟩)]
  simp only [hinc] at hrc
  obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.1 hrc
  rw [Option.bind_eq_some_iff] at hpl
  obtain ⟨z0, hz0, hb⟩ := hpl
  refine ⟨z0, hz0, ?_⟩
  by_cases h0 : pTask z0 = pTask z ∧ pKind z0 ≠ 1
  · rw [dif_pos h0, Option.bind_eq_some_iff] at hb
    obtain ⟨val, -, hb⟩ := hb
    by_cases h1 : otherPort (t (.inl (pTask z))).1.sl z0 = some z
    · rw [h0.1]; exact h1
    · rw [if_neg h1] at hb; cases hb
  · rw [dif_neg h0] at hb
    unfold rcvM at hb
    split_ifs at hb with hok
    have hp' : (payM b S.length (RL.edgeH z0 z) (t (sndR (RL.edgeH z0 z)))).isSome := by
      rw [hb]; rfl
    exact (Enc8PayloadG.payM_edgeH_some hp').2

/-- **The present vertices of the task cells: at most `n + 2m_ret`.** -/
theorem card_presT {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    (presT t).card ≤ (keyData x C).n + 2 * mRet (keyData x C) (params x) := by
  set A := (univ : Finset (PV x C b)).filter fun z => pKind z = 0
  set I := issAll (b := b) (coresM t)
  set R := (presT t).filter fun z => pKind z = 2 ∧ ¬ IsIssuerPort z
  have hsub : presT t ⊆ A ∪ I ∪ R := by
    intro z hz
    have hz' := hz
    simp only [presT, mem_filter, mem_univ, true_and] at hz'
    obtain ⟨h1, hp⟩ := hz'
    have hk := Enc8PayloadG.pKind_eq z
    rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z).1 with
      ⟨v, -, he⟩ | ⟨q, -, he⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, he⟩
    · refine mem_union_left _ (mem_union_left _ ?_)
      simp only [A, mem_filter, mem_univ, true_and, hk, he]
    · rw [he] at hk; exact absurd hk h1
    · have hk2 : pKind z = 2 := by rw [hk, he]
      by_cases hi : IsIssuerPort z
      · refine mem_union_left _ (mem_union_right _ ?_)
        simp only [I, issAll, mem_filter, mem_univ, true_and]
        refine ⟨hi, ?_⟩
        have hV := ((validM_iff t).1 hv (.inl (pTask z))).2
        rcases (hV.2.1 ⟨z, rfl, h1⟩ hk2).1 hp with ⟨-, ho⟩ | ⟨hn, -⟩
        · exact ho
        · exact absurd hi hn
      · exact mem_union_right _ (mem_filter.2 ⟨hz, hk2, hi⟩)
  have hR : R.card ≤ I.card := by
    refine card_le_card_of_injOn (fun z => (issuerOf z).getD z) ?_ ?_
    · intro z hz
      simp only [R, presT, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz
      obtain ⟨⟨h1, hp⟩, hk2, hni⟩ := hz
      obtain ⟨z0, hz0, hop⟩ := recv_of_present hv hk2 hni hp
      simp only [hz0, Option.getD_some, I, issAll, coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      refine ⟨issuerOf_iss hz0, ?_⟩
      unfold otherPort at hop
      rw [Option.bind_eq_some_iff] at hop
      obtain ⟨w, hw, -⟩ := hop
      rw [hw]; rfl
    · intro z hz z' hz' e
      simp only [R, presT, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
      obtain ⟨⟨h1, hp⟩, hk2, hni⟩ := hz
      obtain ⟨⟨h1', hp'⟩, hk2', hni'⟩ := hz'
      obtain ⟨z0, hz0, hop⟩ := recv_of_present hv hk2 hni hp
      obtain ⟨z0', hz0', hop'⟩ := recv_of_present hv hk2' hni' hp'
      simp only [hz0, hz0', Option.getD_some] at e
      subst e
      rw [hop] at hop'
      exact Option.some.inj hop'
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  have hA : A.card ≤ (keyData x C).n := card_anchors
  have hI : I.card ≤ mRet (keyData x C) (params x) := card_issAll (coresM t) hr
  omega

lemma kind4_cases {m : ℕ} (l : RL x C b m) (h : kindT (tyR l) = 4) :
    (∃ kk z p, l = .asmT kk z p) ∨ (∃ kk q p, l = .asmP kk q p) := by
  cases l with
  | asmT kk z p => exact Or.inl ⟨kk, z, p, rfl⟩
  | asmP kk q p => exact Or.inr ⟨kk, q, p, rfl⟩
  | _ => simp [tyR, tyMk, kindT] at h

/-- The sender of an assembly link: `(0, z)` for a vertex `z` of a task cell, `(1, q)` for a port
cell. -/
def asmSnd {m : ℕ} : RL x C b m → ℕ × ℕ
  | .asmT _ z _ => (0, z)
  | .asmP _ q _ => (1, q)
  | _ => (2, 0)

/-- **The assembly kind of a locally valid term: at most `V_max` links.** -/
theorem main_asm_cnt {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 4), ((Lsys b S X).outer t).cnt γ ≤
      Vmax (keyData x C) (params x) := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ => kindT ϑ = 4)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  set T : Finset (ℕ × ℕ) := ({0} ×ˢ (presT t).image (fun z : PV x C b => (z : ℕ))) ∪
    ({1} ×ˢ range (2 * (keyData x C).r'))
  have hT : T.card ≤ (presT t).card + 2 * (keyData x C).r' := by
    refine (card_union_le _ _).trans ?_
    simp only [card_product, card_singleton, one_mul, card_range]
    exact Nat.add_le_add_right card_image_le _
  have hpay : ∀ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4),
      (payM b S.length ψ.1 (t (sndR ψ.1))).isSome := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    exact hψ.2
  refine (card_le_card_of_injOn (fun ψ : (Lsys b S X).Link => asmSnd ψ.1) (t := T) ?_ ?_).trans
    (hT.trans ?_)
  · intro ψ hψ
    have hp := hpay ψ hψ
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    rcases kind4_cases ψ.1 hψ.1 with ⟨kk, z, p, hq⟩ | ⟨kk, q, p, hq⟩
    · rw [hq] at hp
      obtain ⟨h1, val, hval, -⟩ := Enc8PayloadG.payM_asmT_some hp
      show asmSnd ψ.1 ∈ T
      rw [hq]
      refine mem_union_left _ (mem_product.2 ⟨mem_singleton_self _, mem_image.2 ⟨z, ?_, rfl⟩⟩)
      simp only [presT, mem_filter, mem_univ, true_and]
      exact ⟨h1, by rw [show (t (.inl (pTask z))).2 ⟨z, rfl, h1⟩ = some val from hval]; rfl⟩
    · show asmSnd ψ.1 ∈ T
      rw [hq]
      exact mem_union_right _ (mem_product.2 ⟨mem_singleton_self _, mem_range.2 q.2⟩)
  · intro ψ hψ ψ' hψ' e
    have hp := hpay ψ hψ
    have hp' := hpay ψ' hψ'
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    apply Subtype.ext
    rcases kind4_cases ψ.1 hψ.1 with ⟨kk, z, p, hq⟩ | ⟨kk, q, p, hq⟩ <;>
    rcases kind4_cases ψ'.1 hψ'.1 with ⟨kk', z', p', hq'⟩ | ⟨kk', q', p', hq'⟩ <;>
    simp only [hq, hq', asmSnd, Prod.mk.injEq] at e <;> (try omega)
    · have hz : z = z' := Fin.ext e.2
      subst hz
      rw [hq] at hp; rw [hq'] at hp'
      obtain ⟨h1, val, hval, hptr⟩ := Enc8PayloadG.payM_asmT_some hp
      obtain ⟨h1', val', hval', hptr'⟩ := Enc8PayloadG.payM_asmT_some hp'
      have e1 : (t (.inl (pTask z))).2 ⟨z, rfl, h1⟩ = some val := hval
      have e2 : (t (.inl (pTask z))).2 ⟨z, rfl, h1⟩ = some val' := hval'
      have e3 : val = val' := Option.some.inj (e1.symm.trans e2)
      subst e3
      rw [hptr] at hptr'
      simp only [Option.some.injEq, Prod.mk.injEq] at hptr'
      obtain ⟨rfl, rfl⟩ := hptr'
      rw [hq, hq']
    · have hz : q = q' := Fin.ext e.2
      subst hz
      rw [hq] at hp; rw [hq'] at hp'
      obtain ⟨zz, hzz, hptr⟩ := Enc8PayloadG.payM_asmP_some hp
      obtain ⟨zz', hzz', hptr'⟩ := Enc8PayloadG.payM_asmP_some hp'
      rw [hzz] at hzz'
      cases hzz'
      have e1 : ((t (.inr (.inl q)) : PX b q) zz).1.2.ptr = some (p, kk) := hptr
      have e2 : ((t (.inr (.inl q)) : PX b q) zz).1.2.ptr = some (p', kk') := hptr'
      rw [e1] at e2
      simp only [Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      rw [hq, hq']
  · have := card_presT hv hr
    unfold Vmax
    omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.card_issB
#print axioms PaperII.Batch8.G.BijG.card_issAll
#print axioms PaperII.Batch8.G.BijG.card_presT
#print axioms PaperII.Batch8.G.BijG.main_asm_cnt
