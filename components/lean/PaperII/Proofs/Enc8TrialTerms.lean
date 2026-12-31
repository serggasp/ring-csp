/-
Paper II, Appendix A, Part G, `enc:trial-sum` (support): the trial terms as flat data. A trial
term satisfying the conditions is the same as an index `(𝔯, 𝓜, (Y_k), (transcripts))` of the
expanded sum together with a tuple of codes, one per prefix test, indexed by the pairs
(requested position, test).
-/
import PaperII.Proofs.Enc8TrialKraft
import PaperII.Proofs.Enc8TrialBinom
import PaperII.Proofs.Enc7Rounding

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Trial

open PaperII.Batch8.G Finset PaperII.Batch6

open Classical

/-- Positions. -/
abbrev Ps (K : KeyData) := Fin K.n × Fin K.n

variable {K : KeyData} {P : GParams}

/-- The obligations of a transcript of `P_𝔭` (`[]` if replay is undefined). -/
noncomputable def obsOf (P : GParams) (K : KeyData) (t : List TItem) : List Oblig :=
  ((replay P K (checkProg P) t).map Prod.fst).getD []

lemma obsOf_eq {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (h : replay P K (checkProg P) t = some (obs, bits)) : obsOf P K t = obs := by
  simp [obsOf, h]

/-- The transcripts of `P_𝔭` with replay defined and at most `B` bits. -/
noncomputable def VT (P : GParams) (K : KeyData) (B : ℕ) : Finset (List TItem) :=
  (finite_bits (P := P) (K := K) (checkProg P) B).1.toFinset

lemma mem_VT {B : ℕ} {t : List TItem} :
    t ∈ VT P K B ↔ ∃ obs bits, replay P K (checkProg P) t = some (obs, bits) ∧ bits ≤ B := by
  unfold VT; rw [Set.Finite.mem_toFinset]; rfl

lemma card_VT_le (B : ℕ) : (VT P K B).card ≤ 2 ^ B :=
  card_le_of_bits _ fun _ ht => mem_VT.1 ht

/-- The requested positions `𝓜 ∪ ⋃ Y_k`. -/
def reqOf {n : ℕ} (M : Finset (Ps K)) (Y : Fin n → Finset (Ps K)) : Finset (Ps K) :=
  M ∪ univ.biUnion Y

/-- The codes of width `w`, of every grade. -/
abbrev codesAll (w : ℕ) : Finset Codes.Code := PaperII.Batch7.PF.codeSet w

lemma valid_iff_mem {w : ℕ} {κ : Codes.Code} : κ.Valid w ↔ κ ∈ codesAll w := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine PaperII.Batch7.Proofs.codesOf_sub h1 h2 ?_
    rw [PaperII.Batch6.CodesProof.mem_codesOf]
    refine ⟨κ.plus, ?_, κ.summand, ?_, rfl⟩
    · cases hp : κ.plus
      · exact Or.inr (h3 hp)
      · exact Or.inl rfl
    · rw [PaperII.Batch6.CodesProof.mem_words_iff, h4]; rfl
  · intro h
    obtain ⟨h1, h2, h3⟩ := PaperII.Batch7.Proofs.mem_codeSet h
    exact (PaperII.Batch6.CodesProof.code_facts w κ.ρ (by omega) h1 h2 κ h3).1

section Data

variable (ctr : ℕ) (b : ExtBranch K) (S : List (Row K))

/-- The locally consistent transcripts at `(𝔯, 𝔭)`. -/
noncomputable def Vr (r : ORec K P) (p : Ps K) : Finset (List TItem) :=
  (VT P K (ctr * P.lam)).filter fun t => LocCons b r p (obsOf P K t)

/-- The tuples of transcripts for `(𝔯, 𝓜, Y)`: one locally consistent transcript per requested
position, `[]` elsewhere. -/
noncomputable def TR (r : ORec K P) (M : Finset (Ps K)) (Y : Fin S.length → Finset (Ps K)) :
    Finset (Ps K → List TItem) :=
  Fintype.piFinset fun p => if p ∈ reqOf M Y then Vr ctr b r p else {[]}

variable (P) in
/-- The choices `Y_k ⊆ ς_k` with the trial cap (K2). -/
noncomputable def Ysel : Finset (Fin S.length → Finset (Ps K)) :=
  (Fintype.piFinset fun k => (S.get k).powerset).filter fun Y =>
    ∑ k, (Y k).card ≤ Hb (P := P) b + S.length

/-- The data of a term of the expanded sum, before codes. -/
abbrev Idx (K : KeyData) (P : GParams) (n : ℕ) :=
  Σ _ : ORec K P × Finset (Ps K) × (Fin n → Finset (Ps K)), (Ps K → List TItem)

variable (P) in
/-- The indices of the expanded sum. -/
noncomputable def idxs : Finset (Idx K P S.length) :=
  ((recs (P := P) b) ×ˢ ((G0 P b).powersetCard P.kstar) ×ˢ Ysel P b S).sigma fun x =>
    TR ctr b S x.1 x.2.1 x.2.2

end Data

section Codes

variable {n : ℕ}

/-- The requested positions of an index. -/
def Idx.req (i : Idx K P n) : Finset (Ps K) := reqOf i.1.2.1 i.1.2.2

/-- The number of prefix tests at a position. -/
noncomputable def Idx.ell (i : Idx K P n) (p : Ps K) : ℕ := (prefTests (obsOf P K (i.2 p))).length

/-- The prefix tests of an index, as pairs (requested position, test number). -/
abbrev Idx.ι (i : Idx K P n) := Σ p : {p // p ∈ i.req}, Fin (i.ell p.1)

/-- The test at a pair. -/
noncomputable def Idx.test (i : Idx K P n) (y : i.ι) : Opnd × Opnd × ℕ :=
  (prefTests (obsOf P K (i.2 y.1.1))).get y.2

/-- The code tuples of an index with the trial cap (K3). -/
noncomputable def KS (R : ℕ) (i : Idx K P n) : Finset (i.ι → Codes.Code) :=
  (Fintype.piFinset fun y => codesAll (i.test y).2.2).filter fun κ => ∑ y, (κ y).ρ ≤ R

/-- The trial term of an index and a code tuple. -/
noncomputable def mk {S : List (Row K)} (i : Idx K P S.length) (κ : i.ι → Codes.Code) :
    TrialTerm K P S :=
  ⟨i.1.1, i.1.2.1, i.1.2.2, fun p h => ⟨i.2 p, List.ofFn fun j => κ ⟨⟨p, h⟩, j⟩⟩⟩

end Codes

/-- The trial terms of the expanded sum. -/
noncomputable def terms (ctr : ℕ) (b : ExtBranch K) (S : List (Row K)) (R : ℕ) :
    Finset (TrialTerm K P S) :=
  (idxs P ctr b S).biUnion fun i => (KS R i).image (mk i)

/-! ### Lists and functions on `Fin` -/

lemma list_sum_ofFn_zip {α β : Type} {M : Type} [AddCommMonoid M] (l : List α) (g : Fin l.length → β)
    (F : α × β → M) : ((l.zip (List.ofFn g)).map F).sum = ∑ j, F (l.get j, g j) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show _ = ∑ j : Fin (l.length + 1), F ((a :: l).get j, g j)
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]
    congr 1
    exact ih (fun j => g j.succ)

lemma list_prod_ofFn_zip {α β : Type} {M : Type} [CommMonoid M] (l : List α) (g : Fin l.length → β)
    (F : α × β → M) : ((l.zip (List.ofFn g)).map F).prod = ∏ j, F (l.get j, g j) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show _ = ∏ j : Fin (l.length + 1), F ((a :: l).get j, g j)
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.zip_cons_cons, List.map_cons, List.prod_cons]
    congr 1
    exact ih (fun j => g j.succ)

lemma ofFn_get_cast {β : Type} {n : ℕ} (l : List β) (h : l.length = n) :
    List.ofFn (fun j : Fin n => l.get ⟨j, by omega⟩) = l := by
  subst h; exact List.ofFn_get l

lemma sum_get_cast {β : Type} {n : ℕ} (l : List β) (h : l.length = n) (f : β → ℕ) :
    ∑ j : Fin n, f (l.get ⟨j, by omega⟩) = (l.map f).sum := by
  subst h
  conv_rhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn, List.sum_ofFn]; rfl

lemma get_eq_of_eq {β : Type} {l l' : List β} (h : l = l') {i : Fin l.length} {j : Fin l'.length}
    (hij : (i : ℕ) = j) : l.get i = l'.get j := by
  subst h; exact congrArg _ (Fin.ext hij)

lemma ReqData.ext' {q q' : ReqData} (h1 : q.tr = q'.tr) (h2 : q.codes = q'.codes) : q = q' := by
  cases q; cases q'; simp_all

/-! ### The conditions of a trial term -/

section Cond

variable {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)} {R : ℕ}

lemma mem_Vr {r : ORec K P} {p : Ps K} {t : List TItem} (hTr : TrBound K P ctr) :
    t ∈ Vr ctr b r p ↔ ∃ obs bits, replay P K (checkProg P) t = some (obs, bits) ∧
      LocCons b r p obs := by
  unfold Vr
  rw [mem_filter, mem_VT]
  constructor
  · rintro ⟨⟨obs, bits, h, -⟩, hl⟩
    exact ⟨obs, bits, h, by rwa [obsOf_eq h] at hl⟩
  · rintro ⟨obs, bits, h, hl⟩
    exact ⟨⟨obs, bits, h, (hTr t obs bits h).1⟩, by rwa [obsOf_eq h]⟩

lemma mem_idxs {i : Idx K P S.length} (hTr : TrBound K P ctr) :
    i ∈ idxs P ctr b S ↔ i.1.1 ∈ recs (P := P) b ∧ i.1.2.1 ⊆ G0 P b ∧
      i.1.2.1.card = P.kstar ∧ (∀ k, i.1.2.2 k ⊆ S.get k) ∧
      ∑ k, (i.1.2.2 k).card ≤ Hb (P := P) b + S.length ∧
      (∀ p ∈ i.req, ∃ obs bits, replay P K (checkProg P) (i.2 p) = some (obs, bits) ∧
        LocCons b i.1.1 p obs) ∧ ∀ p ∉ i.req, i.2 p = [] := by
  obtain ⟨⟨r, M, Y⟩, T⟩ := i
  simp only [idxs, mem_sigma, mem_product, mem_powersetCard, Ysel, mem_filter,
    Fintype.mem_piFinset, mem_powerset, TR, Idx.req]
  constructor
  · rintro ⟨⟨hr, ⟨hM1, hM2⟩, hY1, hY2⟩, hT⟩
    refine ⟨hr, hM1, hM2, hY1, hY2, fun p hp => ?_, fun p hp => ?_⟩
    · have := hT p; rw [if_pos hp] at this; exact (mem_Vr hTr).1 this
    · have := hT p; rw [if_neg hp] at this; exact mem_singleton.1 this
  · rintro ⟨hr, hM1, hM2, hY1, hY2, hT1, hT2⟩
    refine ⟨⟨hr, ⟨hM1, hM2⟩, hY1, hY2⟩, fun p => ?_⟩
    split_ifs with hp
    · exact (mem_Vr hTr).2 (hT1 p hp)
    · exact mem_singleton.2 (hT2 p hp)

/-- The index of a trial term. -/
noncomputable def idxOf (τ : TrialTerm K P S) : Idx K P S.length :=
  ⟨(τ.r, τ.M, τ.Y), fun p => if h : p ∈ τ.Req then (τ.req p h).tr else []⟩

lemma idxOf_req (τ : TrialTerm K P S) : (idxOf τ).req = τ.Req := rfl

lemma idxOf_T (τ : TrialTerm K P S) {p : Ps K} (h : p ∈ τ.Req) : (idxOf τ).2 p = (τ.req p h).tr := by
  simp [idxOf, h]

lemma idx_mk {i : Idx K P S.length} (hi : ∀ p ∉ i.req, i.2 p = []) (κ : i.ι → Codes.Code) :
    idxOf (mk i κ) = i := by
  obtain ⟨⟨r, M, Y⟩, T⟩ := i
  simp only [idxOf, mk]
  congr 1
  funext p
  by_cases h : p ∈ reqOf M Y
  · have h' : p ∈ M ∪ univ.biUnion Y := h
    exact dif_pos h'
  · have h' : p ∉ M ∪ univ.biUnion Y := h
    exact (dif_neg h').trans (hi p h).symm

lemma mk_inj {i : Idx K P S.length} {κ κ' : i.ι → Codes.Code} (h : mk i κ = mk i κ') : κ = κ' := by
  funext y
  obtain ⟨⟨p, hp⟩, j⟩ := y
  simp only [mk, TrialTerm.mk.injEq, heq_eq_eq, true_and] at h
  have h2 := congrFun (congrFun h p) hp
  simp only [ReqData.mk.injEq, true_and] at h2
  have := congrArg (fun l => l[(j : ℕ)]?) h2
  simpa using this

lemma terms_disj (ctr : ℕ) (b : ExtBranch K) (S : List (Row K)) (R : ℕ) (hTr : TrBound K P ctr) :
    Set.PairwiseDisjoint (↑(idxs P ctr b S) : Set (Idx K P S.length)) fun i => (KS R i).image (mk i) := by
  intro i hi i' hi' hne
  refine disjoint_left.2 fun τ h1 h2 => hne ?_
  obtain ⟨κ, -, rfl⟩ := mem_image.1 h1
  obtain ⟨κ', -, he⟩ := mem_image.1 h2
  have e1 := idx_mk ((mem_idxs hTr).1 hi).2.2.2.2.2.2 κ
  have e2 := idx_mk ((mem_idxs hTr).1 hi').2.2.2.2.2.2 κ'
  rw [← e1, ← e2, he]

/-- The code tuple of a trial term satisfying the conditions. -/
noncomputable def codesOfTerm (τ : TrialTerm K P S) (hc : ∀ p (h : p ∈ τ.Req),
    (τ.req p h).codes.length = (idxOf τ).ell p) : (idxOf τ).ι → Codes.Code :=
  fun y => (τ.req y.1.1 y.1.2).codes.get ⟨y.2, lt_of_lt_of_eq y.2.2 (hc _ _).symm⟩

lemma ell_eq {τ : TrialTerm K P S} {p : Ps K} (h : p ∈ τ.Req) {obs : List Oblig} {bits : ℕ}
    (hr : replay P K (checkProg P) (τ.req p h).tr = some (obs, bits)) :
    (idxOf τ).ell p = (prefTests obs).length := by
  simp only [Idx.ell, idxOf_T τ h, obsOf_eq hr]

/-- **The conditions of a trial term** are membership in `terms`. -/
theorem cond_iff (hTr : TrBound K P ctr) (τ : TrialTerm K P S) :
    τ.Cond b S R ↔ τ ∈ terms ctr b S R := by
  constructor
  · rintro ⟨hr, hM, hMG, hY, hreq, hK2, hK3⟩
    choose obs bits hrep hloc hlen hval using hreq
    have hc : ∀ p (h : p ∈ τ.Req), (τ.req p h).codes.length = (idxOf τ).ell p := fun p h => by
      rw [hlen p h, ell_eq h (hrep p h)]
    unfold terms
    rw [mem_biUnion]
    refine ⟨idxOf τ, ?_, ?_⟩
    · rw [mem_idxs hTr]
      refine ⟨hr, hMG, hM, hY, hK2, fun p hp => ?_, fun p hp => by simp only [idxOf]; exact dif_neg hp⟩
      rw [idxOf_T τ hp]
      exact ⟨obs p hp, bits p hp, hrep p hp, hloc p hp⟩
    · rw [mem_image]
      refine ⟨codesOfTerm τ hc, ?_, ?_⟩
      · simp only [KS, mem_filter, Fintype.mem_piFinset]
        constructor
        · intro y
          obtain ⟨⟨p, hp⟩, j⟩ := y
          rw [← valid_iff_mem]
          have hj : (j : ℕ) < (prefTests (obs p hp)).length := by
            rw [← ell_eq hp (hrep p hp)]; exact j.2
          have := hval p hp ⟨j, hj⟩ ((τ.req p hp).codes.get ⟨j, lt_of_lt_of_eq j.2 (hc _ _).symm⟩)
            (by simp)
          have hO : obsOf P K ((idxOf τ).2 p) = obs p hp := by
            rw [idxOf_T τ hp, obsOf_eq (hrep p hp)]
          have e : ((idxOf τ).test ⟨⟨p, hp⟩, j⟩).2.2 = ((prefTests (obs p hp)).get ⟨j, hj⟩).2.2 := by
            simp only [Idx.test]
            rw [List.get_of_eq (congrArg prefTests hO) j]
          rw [e]
          exact this
        · refine le_trans (le_of_eq ?_) hK3
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun p _ => ?_
          exact sum_get_cast _ (hc p.1 p.2) _
      · obtain ⟨r, M, Y, req⟩ := τ
        simp only [mk, idxOf, codesOfTerm]
        congr
        funext p h
        refine ReqData.ext' (dif_pos h) ?_
        apply List.ext_get
        · simp only [List.length_ofFn]; exact (hc p h).symm
        · intro n h1 h2; simp
  · intro hτ
    unfold terms at hτ
    obtain ⟨i, hi, hτ⟩ := mem_biUnion.1 hτ
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hτ
    obtain ⟨hr, hMG, hM, hY, hK2, hT, -⟩ := (mem_idxs hTr).1 hi
    simp only [KS, mem_filter, Fintype.mem_piFinset] at hκ
    refine ⟨hr, hM, hMG, hY, fun p h => ?_, hK2, ?_⟩
    · obtain ⟨obs, bits, hrep, hloc⟩ := hT p h
      have hO : obsOf P K (i.2 p) = obs := obsOf_eq hrep
      refine ⟨obs, bits, hrep, hloc, ?_, fun j κ' hj => ?_⟩
      · simp only [mk, List.length_ofFn, Idx.ell, hO]
      · simp only [mk, List.getElem?_ofFn] at hj
        have hj' : (j : ℕ) < i.ell p := by simp only [Idx.ell, hO]; exact j.2
        rw [dif_pos hj'] at hj
        cases hj
        rw [valid_iff_mem]
        have := hκ.1 ⟨⟨p, h⟩, ⟨j, hj'⟩⟩
        have e : (i.test ⟨⟨p, h⟩, ⟨j, hj'⟩⟩).2.2 = ((prefTests obs).get j).2.2 :=
          congrArg (fun e => e.2.2) (get_eq_of_eq (congrArg prefTests hO) rfl)
        rwa [e] at this
    · refine le_trans (le_of_eq ?_) hκ.2
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [mk]
      rw [List.map_ofFn, List.sum_ofFn]; rfl

end Cond

end PaperII.Batch8.G.Enc8Trial

#print axioms PaperII.Batch8.G.Enc8Trial.cond_iff
