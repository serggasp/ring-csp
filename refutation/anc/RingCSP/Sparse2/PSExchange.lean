module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.PSImage
public import RingCSP.Sparse2.PPRec
public import RingCSP.Sparse2.LLop
public import RingCSP.Sparse2.PPOmega

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

private theorem PSExchange_setOf (I : PI) (N P hi i : ℕ) :
    (toSP (imgInst I N P hi)).setOf i = ((toSP I).setOf i).image (hashP P N hi) := by
  simp only [SPInst.setOf, toSP, imgInst, piSets, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (I.2.2.1)[i]? <;> simp
  ext x; simp

private theorem PSExchange_m (I : PI) (N P hi : ℕ) :
    (toSP (imgInst I N P hi)).m = (toSP I).m := by
  simp [SPInst.m, toSP, imgInst, piSets]

private theorem PSExchange_omega (I : PI) (N P hi : ℕ) (G : Finset ℕ) :
    (toSP (imgInst I N P hi)).omega G = (toSP I).omega G := by
  simp [SPInst.omega, SPInst.m, SPInst.wtOf, toSP, imgInst, piSets, piWt]

private theorem PSExchange_hash (P N hi v : ℕ) (hN : 1 ≤ N) :
    hashP P N hi v ∈ Finset.Icc 1 N := by
  simp only [hashP, Finset.mem_Icc]
  have := Nat.mod_lt (((1 + hi / P) * v + hi % P) % P) (by omega : 0 < N)
  omega

private theorem PSExchange_card (I : PI) (d : ℕ) (hI : PIOK I d) (i : ℕ) :
    ((toSP I).setOf i).card ≤ d := by
  simp only [SPInst.setOf, toSP, List.getD_eq_getElem?_getD]
  cases h : (piSets I)[i]? with
  | none => simp
  | some A => exact (hI.2 A (List.mem_of_getElem? h)).2.1

private theorem PSExchange_ne (I : PI) (d : ℕ) (hI : PIOK I d) (i : ℕ) (hi : i < (toSP I).m) :
    ((toSP I).setOf i).Nonempty := by
  simp only [SPInst.setOf, toSP, List.getD_eq_getElem?_getD]
  have hi' : i < (piSets I).length := hi
  rw [List.getElem?_eq_getElem hi']
  simp only [Option.getD_some, List.toFinset_nonempty_iff]
  exact (hI.2 _ (List.getElem_mem hi')).1

private theorem PSExchange_cardU (I : PI) (d : ℕ) (hI : PIOK I d) (S : Finset ℕ) :
    (S.biUnion (toSP I).setOf).card ≤ d * S.card := by
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ i ∈ S, ((toSP I).setOf i).card ≤ ∑ _i ∈ S, d :=
        Finset.sum_le_sum fun i _ => PSExchange_card I d hI i
    _ = d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem PSExchange_ok (D : PSD) (hok : PSDOK D) (hi : ℕ) :
    LCtxOK (psLc D) ∧ PCtxOK (psPpCtx D hi) (psRho D) := by
  obtain ⟨hI, hd, hρ, hj, hjm, hpad, hPn, hPN, hfl⟩ := hok
  have hdj : 1 ≤ psDd D * psJ D := Nat.one_le_iff_ne_zero.mpr (by
    apply Nat.mul_ne_zero <;> omega)
  have hN : 1 ≤ psN (psDd D) (psJ D) := by
    unfold psN; exact Nat.one_le_pow _ _ hdj
  have hjN : psJ D ≤ psN (psDd D) (psJ D) := by
    unfold psN
    calc psJ D ≤ psDd D * psJ D := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (psDd D * psJ D) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hN
  · show 1 ≤ psDd D * psRho D; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · show psDd D * psRho D ≤ psDd D * (psJ D - psRho D)
    exact Nat.mul_le_mul_left _ (by omega)
  · show lPadLen (psN (psDd D) (psJ D)) (psDd D * psRho D) ≤ (psPad D).length
    refine le_trans ?_ hpad
    simp only [lPadLen, lMu, psPadLen]; omega
  · exact hPN
  · exact hfl
  · exact PSImage_ok _ _ _ _ _ hI hN
  · exact hd
  · exact hρ
  · show psRho D ≤ psN (psDd D) (psJ D); omega
  · show ppPadLen (psN (psDd D) (psJ D)) (psDd D) (psRho D) ≤ (psPad D).length
    refine le_trans ?_ hpad
    simp only [ppPadLen, psPadLen]; omega
  · exact hPN

theorem PSExchange_mem (D : PSD) (hok : PSDOK D) (hi : ℕ) (F : Finset ℕ)
    (hF : (toSP (psI D)).IsPreferred (psJ D) (Finset.Icc 1 (piN (psI D))) F)
    (hinj : Set.InjOn (hashP (psPn D) (psN (psDd D) (psJ D)) hi)
      ((F.biUnion (toSP (psI D)).setOf : Finset ℕ) : Set ℕ)) :
    psMem D hi F = true := by
  have hok' := PSExchange_ok D hok hi
  obtain ⟨hI, hd, hρ, hj, hjm, hpad, hPn, hPN, hfl⟩ := hok
  set N := psN (psDd D) (psJ D) with hNdef
  set h := hashP (psPn D) N hi with hhdef
  set I := toSP (psI D) with hIdef
  set J := toSP (imgInst (psI D) N (psPn D) hi) with hJdef
  have hN : 1 ≤ N := hok'.1.1
  have hJset : ∀ i, J.setOf i = (I.setOf i).image h := fun i => PSExchange_setOf _ _ _ _ i
  have hJm : J.m = I.m := PSExchange_m _ _ _ _
  have hJom : ∀ G, J.omega G = I.omega G := PSExchange_omega _ _ _ _
  have hJN : ∀ i, J.setOf i ⊆ Finset.Icc 1 N := by
    intro i x hx
    rw [hJset, Finset.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact PSExchange_hash _ _ _ _ hN
  obtain ⟨hFpk, hFcard, hFmax⟩ := hF
  have hFimg : J.IsPackIn (Finset.Icc 1 N) F := PSImage_fwd _ _ _ _ _ hI hN F hFpk hinj
  unfold psMem
  rw [decide_eq_true_eq]
  intro T hT hTc
  rw [Finset.mem_powerset] at hT
  obtain ⟨T', hTT', hT'F, hT'c⟩ :=
    Finset.exists_subsuperset_card_eq hT hTc (by rw [hFcard]; omega)
  -- the two image sets
  set X := (T'.biUnion I.setOf).image h with hXdef
  set Y := ((F \ T').biUnion I.setOf).image h with hYdef
  have hXN : X ⊆ Finset.Icc 1 N := by
    intro x hx; rw [hXdef, Finset.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx; exact PSExchange_hash _ _ _ _ hN
  have hYN : Y ⊆ Finset.Icc 1 N := by
    intro x hx; rw [hYdef, Finset.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx; exact PSExchange_hash _ _ _ _ hN
  have hXc : X.card ≤ psDd D * psRho D := by
    refine Finset.card_image_le.trans ?_
    rw [← hT'c]; exact PSExchange_cardU _ _ hI T'
  have hYc : Y.card ≤ psDd D * (psJ D - psRho D) := by
    refine Finset.card_image_le.trans ?_
    have : (F \ T').card = psJ D - psRho D := by
      rw [Finset.card_sdiff_of_subset hT'F, hFcard, hT'c]
    rw [← this]; exact PSExchange_cardU _ _ hI _
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hxX hxY
    rw [hXdef, Finset.mem_image] at hxX
    rw [hYdef, Finset.mem_image] at hxY
    obtain ⟨a, ha, rfl⟩ := hxX
    obtain ⟨b, hb, hab⟩ := hxY
    rw [Finset.mem_biUnion] at ha hb
    obtain ⟨i, hi, hai⟩ := ha
    obtain ⟨k, hk, hbk⟩ := hb
    have haF : a ∈ F.biUnion I.setOf := Finset.mem_biUnion.2 ⟨i, hT'F hi, hai⟩
    have hbF : b ∈ F.biUnion I.setOf := Finset.mem_biUnion.2 ⟨k, (Finset.mem_sdiff.1 hk).1, hbk⟩
    have hba : b = a := hinj (Finset.mem_coe.2 hbF) (Finset.mem_coe.2 haF) hab
    subst hba
    have hik : i ≠ k := by
      rintro rfl; exact (Finset.mem_sdiff.1 hk).2 hi
    have hdisj := hFpk.2 (Finset.mem_coe.2 (hT'F hi)) (Finset.mem_coe.2 (Finset.mem_sdiff.1 hk).1) hik
    exact Finset.disjoint_left.1 hdisj hai hbk
  -- the lopsided entry
  obtain ⟨gF, hgF, hXg, hgY⟩ := LLop_lopsided (psLc D) hok'.1 X Y hXN hYN hXY hXc hYc
  rw [List.mem_map] at hgF
  obtain ⟨g', hg'L, rfl⟩ := hgF
  -- `T'` is a `ρ`-packing of the image list in `g'`
  have hT'pk : J.IsPackIn g'.toFinset T' := by
    refine ⟨fun i hi => ⟨(hFimg.1 i (hT'F hi)).1, ?_⟩, hFimg.2.subset (Finset.coe_subset.2 hT'F)⟩
    refine subset_trans ?_ hXg
    rw [hJset, hXdef]
    exact Finset.image_subset_image (Finset.subset_biUnion_of_mem _ hi)
  have hspec := PPRec_spec (psPpCtx D hi) (psRho D) hok'.2 g'
  have hctx : (psPpCtx D hi).2.1 = imgInst (psI D) N (psPn D) hi := rfl
  rw [hctx] at hspec
  obtain ⟨l, hl⟩ : ∃ l, ppVal (psPpCtx D hi) (psRho D) g' = some l := by
    cases hv : ppVal (psPpCtx D hi) (psRho D) g' with
    | none => exact absurd hT'c ((hspec.1.1 hv) T' hT'pk)
    | some l => exact ⟨l, rfl⟩
  obtain ⟨-, ⟨hQpk, hQc, hQmax⟩⟩ := hspec.2 l hl
  set Q := l.toFinset with hQdef
  refine ⟨l, ?_, ?_⟩
  · unfold psQs
    exact List.mem_filterMap.2 ⟨g', hg'L, hl⟩
  -- the exchange
  have hQY : ∀ k ∈ Q, Disjoint (J.setOf k) Y := fun k hk =>
    Finset.disjoint_of_subset_left (hQpk.1 k hk).2 hgY
  have hFTY : ∀ i ∈ F \ T', J.setOf i ⊆ Y := by
    intro i hi
    rw [hJset, hYdef]
    exact Finset.image_subset_image (Finset.subset_biUnion_of_mem _ hi)
  have hdisjQ : Disjoint (F \ T') Q := by
    rw [Finset.disjoint_left]
    intro i hiF hiQ
    have hlt : i < I.m := by rw [← hJm]; exact (hQpk.1 i hiQ).1
    obtain ⟨x, hx⟩ := PSExchange_ne _ _ hI i hlt
    have hxJ : h x ∈ J.setOf i := by rw [hJset]; exact Finset.mem_image_of_mem _ hx
    exact Finset.disjoint_left.1 (hQY i hiQ) hxJ (hFTY i hiF hxJ)
  set F' := (F \ T') ∪ Q with hF'def
  have hF'pk : J.IsPackIn (Finset.Icc 1 N) F' := by
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.1 hi with hi | hi
      · exact hFimg.1 i (Finset.mem_sdiff.1 hi).1
      · exact ⟨(hQpk.1 i hi).1, hJN i⟩
    · intro i hi k hk hik
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hi) with hi | hi <;>
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hk) with hk | hk
      · exact hFimg.2 (Finset.mem_coe.2 (Finset.mem_sdiff.1 hi).1)
          (Finset.mem_coe.2 (Finset.mem_sdiff.1 hk).1) hik
      · exact Finset.disjoint_of_subset_left (hFTY i hi) (hQY k hk).symm
      · exact (Finset.disjoint_of_subset_left (hFTY k hk) (hQY i hi).symm).symm
      · exact hQpk.2 (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hk) hik
  have hF'c : F'.card = psJ D := by
    rw [hF'def, Finset.card_union_of_disjoint hdisjQ, Finset.card_sdiff_of_subset hT'F, hFcard,
      hQc, hT'c]
    omega
  have hF'I := (PSImage_back _ _ _ _ _ hI _ F' hF'pk).1
  have h1 : I.omega F' ≤ I.omega F := hFmax F' hF'I hF'c
  have h2 : I.omega T' ≤ I.omega Q := by
    rw [← hJom, ← hJom]; exact hQmax T' hT'pk hT'c
  have hsplitF : I.omega F = I.omega (F \ T') + I.omega T' := by
    unfold SPInst.omega; rw [Finset.sum_sdiff hT'F]
  have hsplitF' : I.omega F' = I.omega (F \ T') + I.omega Q := by
    unfold SPInst.omega; rw [hF'def, Finset.sum_union hdisjQ]
  have heq : I.omega Q = I.omega T' := by omega
  have hQT : Q = T' := PPOmega_inj I Q T'
    (fun i hi => by rw [← hJm]; exact (hQpk.1 i hi).1)
    (fun i hi => (hFpk.1 i (hT'F hi)).1) heq
  rw [← hQdef, hQT]; exact hTT'

end RingCSP.Sparse2
