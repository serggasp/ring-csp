module

public import RingCSP.Cont.EDefs

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Rcsp RingCSP.Value

private theorem ERed_optSum_eq (l : List (Option ℕ)) :
    optSum l = if none ∈ l then none else some (l.map (·.getD 0)).sum := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | none => simp [optSum]
    | some a =>
      simp only [optSum, ih]
      by_cases h : none ∈ l <;> simp [h]

private theorem ERed_optSum_perm {l l' : List (Option ℕ)} (h : l.Perm l') : optSum l = optSum l' := by
  rw [ERed_optSum_eq, ERed_optSum_eq, (h.map _).sum_eq]
  simp only [h.mem_iff]

private theorem ERed_optSum_append_some (l1 l2 : List (Option ℕ)) (a e : ℕ)
    (h1 : optSum l1 = some a) :
    optSum (l1 ++ l2) = some e ↔ a ≤ e ∧ optSum l2 = some (e - a) := by
  rw [ERed_optSum_eq] at h1 ⊢
  rw [ERed_optSum_eq]
  split_ifs at h1 with hn1
  cases h1
  by_cases hn2 : none ∈ l2
  · simp [hn1, hn2]
  · simp only [List.mem_append, hn1, hn2, or_self, ite_false, List.map_append, List.sum_append,
      Option.some.injEq]
    omega

private theorem ERed_optSum_append_none (l1 l2 : List (Option ℕ)) (h1 : optSum l1 = none) :
    optSum (l1 ++ l2) = none := by
  rw [ERed_optSum_eq] at h1 ⊢
  split_ifs at h1 with hn1
  simp [hn1]

private theorem ERed_mem_keptV (b : BCsp) (x : ℕ) :
    x ∈ keptV b ↔ x < b.n ∧ 2 ≤ b.domAt x ∧ ∃ s ∈ b.sc, x ∈ s := by
  simp [keptV, List.any_eq_true]

private theorem ERed_mem_keptC (b : BCsp) (k : ℕ) :
    k ∈ keptC b ↔ k < b.m ∧ ∃ x ∈ b.scope k, 2 ≤ b.domAt x := by
  simp [keptC, effSc, List.filter_eq_nil_iff, BCsp.domAt]
  exact fun _ => Iff.rfl

private theorem ERed_mem_constC (b : BCsp) (k : ℕ) :
    k ∈ constC b ↔ k < b.m ∧ ∀ x ∈ b.scope k, b.domAt x < 2 := by
  simp [constC, effSc, List.filter_eq_nil_iff, BCsp.domAt]

private theorem ERed_scope_mem (b : BCsp) (k : ℕ) (hk : k < b.m) : b.scope k ∈ b.sc := by
  unfold BCsp.scope; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

private theorem ERed_scope_lt (b : BCsp) (hb : b.WF) (k x : ℕ) (hx : x ∈ b.scope k) : x < b.n := by
  unfold BCsp.scope at hx
  by_cases hk : k < b.sc.length
  · rw [List.getD_eq_getElem _ _ hk] at hx
    exact (hb.2 _ (List.getElem_mem hk)).2 x hx
  · rw [List.getD_eq_default _ _ (by omega)] at hx; simp at hx

/-- The value of a variable under an assignment (`0` out of range). -/
private def ERed_val (b : BCsp) (φ : b.Asg) (x : ℕ) : ℕ :=
  if h : x < b.n then (φ ⟨x, h⟩).val else 0

private theorem ERed_vals (b : BCsp) (φ : b.Asg) (s : List ℕ) :
    b.vals φ s = s.map (ERed_val b φ) := rfl

private theorem ERed_val_small (b : BCsp) (φ : b.Asg) (x : ℕ) (hx : b.domAt x < 2) :
    ERed_val b φ x = 0 := by
  unfold ERed_val; split_ifs with h
  · have := (φ ⟨x, h⟩).isLt
    have : b.domAt (⟨x, h⟩ : Fin b.n) = b.domAt x := rfl
    omega
  · rfl

/-- The constraint values of an assignment. -/
private def ERed_T (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (φ : b.Asg) (k : ℕ) :
    Option ℕ := ev b.dat k (b.vals φ (b.scope k))

private theorem ERed_const (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (φ : b.Asg) :
    (constC b).map (ERed_T ev b φ) = (constC b).map fun k => ev b.dat k ((b.scope k).map fun _ => 0) := by
  apply List.map_congr_left
  intro k hk
  have hk' := (ERed_mem_constC b k).1 hk
  simp only [ERed_T, ERed_vals]
  congr 1
  exact List.map_congr_left fun x hx => ERed_val_small b φ x (hk'.2 x hx)

private theorem ERed_bWt (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (φ : b.Asg) :
    bWt ev b φ = optSum ((constC b).map (ERed_T ev b φ) ++ (keptC b).map (ERed_T ev b φ)) := by
  unfold bWt
  apply ERed_optSum_perm
  rw [← List.map_append]
  exact ((List.filter_append_perm _ _).map _).symm

private theorem ERed_bWt_some (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (φ : b.Asg)
    (a : ℕ) (ha : a0 ev b = some a) (e : ℕ) :
    bWt ev b φ = some e ↔ a ≤ e ∧ optSum ((keptC b).map (ERed_T ev b φ)) = some (e - a) := by
  rw [ERed_bWt]
  apply ERed_optSum_append_some
  rw [ERed_const]; exact ha

private theorem ERed_bWt_none (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (φ : b.Asg)
    (ha : a0 ev b = none) : bWt ev b φ = none := by
  rw [ERed_bWt]
  apply ERed_optSum_append_none
  rw [ERed_const]; exact ha

private theorem ERed_keptV_lt (b : BCsp) (i : ℕ) (hi : i < (keptV b).length) : (keptV b)[i] < b.n :=
  ((ERed_mem_keptV b _).1 (List.getElem_mem hi)).1

private theorem ERed_keptV_nodup (b : BCsp) : (keptV b).Nodup := List.Nodup.filter _ List.nodup_range

/-- Kept variables, as indices. -/
private noncomputable def ERed_iota (b : BCsp) : Fin (shapeOfSD (redSD b)).n ≃ {x : Fin b.n // x.val ∈ keptV b} :=
  Equiv.ofBijective (fun i => ⟨⟨(keptV b)[i.val], ERed_keptV_lt b i i.2⟩, List.getElem_mem _⟩) (by
    constructor
    · intro i j hij
      simp only [Subtype.mk.injEq, Fin.mk.injEq] at hij
      exact Fin.ext ((ERed_keptV_nodup b).getElem_inj_iff.1 hij)
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
      exact ⟨⟨i, hi⟩, by simp [hix]⟩)

private theorem ERed_dom (b : BCsp) (i : Fin (shapeOfSD (redSD b)).n) :
    (shapeOfSD (redSD b)).dom i = b.domAt ((ERed_iota b i).val) := by
  have hi : i.val < (keptV b).length := i.2
  have h2 := ((ERed_mem_keptV b _).1 (List.getElem_mem hi)).2.1
  simp only [shapeOfSD, SData.d, redSD, ERed_iota]
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map]
  exact max_eq_right (by omega)

/-- The other variables' values. -/
private abbrev ERed_B (b : BCsp) : Type := (x : {x : Fin b.n // x.val ∉ keptV b}) → Fin (b.domAt x)

/-- The splitting of an assignment. -/
private noncomputable def ERed_E (b : BCsp) : b.Asg ≃ (shapeOfSD (redSD b)).FullAssign × ERed_B b :=
  (Equiv.piEquivPiSubtypeProd (fun x : Fin b.n => x.val ∈ keptV b) (fun x => Fin (b.domAt x))).trans
    (Equiv.prodCongr
      ((Equiv.piCongrLeft (fun x : {x : Fin b.n // x.val ∈ keptV b} => Fin (b.domAt x))
          (ERed_iota b)).symm.trans
        (Equiv.piCongrRight (fun i => finCongr (ERed_dom b i).symm))) (Equiv.refl _))

private theorem ERed_E_val (b : BCsp) (φ : b.Asg) (i : Fin (shapeOfSD (redSD b)).n) :
    ((ERed_E b φ).1 i).val = ERed_val b φ ((keptV b).getD i.val 0) := by
  have hi : i.val < (keptV b).length := i.2
  simp only [ERed_E, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst]
  rw [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.piCongrLeft_symm_apply]
  have key : ∀ x y : Fin b.n, x.val = y.val → (φ x).val = (φ y).val := fun x y h => by
    rw [Fin.ext h]
  have hlt : (keptV b).getD i.val 0 < b.n := by
    rw [List.getD_eq_getElem _ _ hi]; exact ERed_keptV_lt b i hi
  unfold ERed_val; rw [dite_eq_left_of_eq_true (eq_true hlt)]
  simp only [finCongr_apply, Fin.val_cast]
  apply key
  show (keptV b)[i.val] = (keptV b).getD i.val 0
  rw [List.getD_eq_getElem _ _ hi]

private theorem ERed_card_B (b : BCsp) : Fintype.card (ERed_B b) = freeF b := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← Finset.prod_subtype (Finset.univ.filter fun x : Fin b.n => x.val ∉ keptV b) (by simp)
    (fun x => b.domAt x)]
  rw [Finset.prod_filter, Fin.prod_univ_eq_prod_range (fun i => if i ∉ keptV b then b.domAt i else 1)]
  unfold freeF
  rw [← List.prod_toFinset _ ((List.nodup_range).filter _), List.toFinset_filter, List.toFinset_range,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro x _
  simp

private theorem ERed_count (b : BCsp) (Q : (shapeOfSD (redSD b)).FullAssign → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun φ : b.Asg => Q (ERed_E b φ).1).card =
      (Finset.univ.filter Q).card * freeF b := by
  rw [← Finset.card_map (ERed_E b).toEmbedding]
  have : (Finset.univ.filter fun φ : b.Asg => Q (ERed_E b φ).1).map (ERed_E b).toEmbedding =
      (Finset.univ.filter Q) ×ˢ (Finset.univ : Finset (ERed_B b)) := by
    ext ⟨a, β⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply,
      Finset.mem_product, and_true]
    constructor
    · rintro ⟨φ, hφ, h⟩; rw [h] at hφ; exact hφ
    · intro h; exact ⟨(ERed_E b).symm (a, β), by simpa using h, by simp⟩
  rw [this, Finset.card_product, Finset.card_univ, ERed_card_B]

private theorem ERed_rank (l : List ℕ) (hl : l.Pairwise (· < ·)) (x : ℕ) (hx : x ∈ l) :
    l[l.countP (· < x)]? = some x := by
  induction l with
  | nil => simp at hx
  | cons y t ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 hx with rfl | hxt
    · have : t.countP (· < x) = 0 := List.countP_eq_zero.2 fun z hz => by
        have := hl.1 z hz; simp; omega
      simp [this]
    · have hyx := hl.1 x hxt
      rw [List.countP_cons_of_pos (by simpa using hyx)]
      simpa using ih hl.2 hxt

private theorem ERed_finRange_getD (l : List ℕ) :
    (List.finRange l.length).map (fun i => l.getD i.val 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

private theorem ERed_scopeList (b : BCsp) (c : Fin (shapeOfSD (redSD b)).m) :
    scopeList (shapeOfSD (redSD b)) c = (List.finRange (shapeOfSD (redSD b)).n).filter
      fun i => (b.scope ((keptC b).getD c.val 0)).contains ((keptV b).getD i.val 0) := by
  have hc : c.val < (keptC b).length := c.2
  have hfp : ((List.finRange (shapeOfSD (redSD b)).n).filter
      fun x => ((redSD b).scope c).contains x.val).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have h1 : scopeList (shapeOfSD (redSD b)) c = (List.finRange (shapeOfSD (redSD b)).n).filter
      fun x => ((redSD b).scope c).contains x.val :=
    (List.toFinset_sort _ (hfp.imp (fun h => ne_of_lt h))).2 (hfp.imp (fun h => le_of_lt h))
  rw [h1]
  apply List.filter_congr
  intro x _
  have hx : x.val < (keptV b).length := x.2
  simp [redSD, SData.scope, List.getElem?_eq_getElem hc, hx]

private theorem ERed_ysOf (b : BCsp) (φ : b.Asg) (c : Fin (shapeOfSD (redSD b)).m) :
    ysOf (shapeOfSD (redSD b)) c (fun x => (ERed_E b φ).1 x) =
      ((keptV b).filter fun y => (b.scope ((keptC b).getD c.val 0)).contains y).map (ERed_val b φ) := by
  unfold ysOf
  rw [List.attach_map_val (l := scopeList (shapeOfSD (redSD b)) c) (f := fun x => ((ERed_E b φ).1 x).val)]
  simp only [ERed_E_val]
  rw [ERed_scopeList]
  conv_rhs => rw [← ERed_finRange_getD (keptV b), List.filter_map, List.map_map]
  rfl

private theorem ERed_redF (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (K N : ℕ) (deg : List Unit) (a F : ℕ) (φ : b.Asg) (c : Fin (shapeOfSD (redSD b)).m) :
    redF ev ((redSD b, b.dat, b.dom, b.sc, keptC b, K, N, deg, a, F) : EPrep) c
        (fun x => (ERed_E b φ).1 x.1) = ERed_T ev b φ ((keptC b)[c.val]'c.2) := by
  have hc : c.val < (keptC b).length := c.2
  set k := (keptC b)[c.val] with hkdef
  have hkm : k < b.m := ((ERed_mem_keptC b k).1 (List.getElem_mem hc)).1
  have hsc : b.scope k ∈ b.sc := ERed_scope_mem b k hkm
  have hnd : (b.scope k).Nodup := (hb.2 _ hsc).1
  have hys := ERed_ysOf b φ c
  rw [List.getD_eq_getElem _ _ hc] at hys
  unfold redF redEv
  erw [hys]
  simp only [EPrep.dat, EPrep.kc, ERed_T]
  rw [List.getD_eq_getElem _ _ hc]
  congr 1
  set Lx := (keptV b).filter fun y => (b.scope k).contains y with hLx
  unfold qVals
  simp only [EPrep.sc, EPrep.kc, EPrep.dom]
  rw [List.getD_eq_getElem _ _ hc]
  change List.map (fun x => if 2 ≤ b.dom.getD x 1 then
      (Lx.map (ERed_val b φ)).getD ((effSc b.dom (b.scope k)).countP (· < x)) 0 else 0)
    (b.scope k) = b.vals φ (b.scope k)
  rw [ERed_vals]
  apply List.map_congr_left
  intro x hx
  split_ifs with h2
  · have hLxp : Lx.Pairwise (· < ·) := (List.pairwise_lt_range.filter _).filter _
    have hxn : x < b.n := ERed_scope_lt b hb k x hx
    have hxL : x ∈ Lx := by
      rw [hLx, List.mem_filter]
      exact ⟨(ERed_mem_keptV b x).2 ⟨hxn, h2, _, hsc, hx⟩, by simpa using hx⟩
    have hperm : (effSc b.dom (b.scope k)).Perm Lx := by
      refine (List.perm_ext_iff_of_nodup (l₁ := effSc b.dom (b.scope k)) (hnd.filter _)
        (hLxp.imp (fun h => ne_of_lt h))).2 ?_
      intro y
      rw [hLx]
      simp only [effSc, List.mem_filter, decide_eq_true_eq, List.contains_iff_mem, ERed_mem_keptV]
      constructor
      · rintro ⟨hy, hy2⟩
        exact ⟨⟨ERed_scope_lt b hb k y hy, hy2, _, hsc, hy⟩, hy⟩
      · rintro ⟨⟨_, hy2, _⟩, hy⟩
        exact ⟨hy, hy2⟩
    rw [hperm.countP_eq]
    have hr := ERed_rank Lx hLxp x hxL
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hr]
    rfl
  · exact (ERed_val_small b φ x (by unfold BCsp.domAt; omega)).symm

private theorem ERed_kept (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (K N : ℕ) (deg : List Unit) (a F : ℕ) (φ : b.Asg) :
    (List.finRange (shapeOfSD (redSD b)).m).map (fun c =>
      redF ev ((redSD b, b.dat, b.dom, b.sc, keptC b, K, N, deg, a, F) : EPrep) c
        (fun x => (ERed_E b φ).1 x.1)) = (keptC b).map (ERed_T ev b φ) := by
  refine (List.map_congr_left (fun c _ => ERed_redF ev b hb K N deg a F φ c)).trans ?_
  apply List.ext_getElem (by simp [shapeOfSD, redSD])
  intro i h1 h2
  simp

private theorem ERed_keptV_nil (b : BCsp) (h : keptC b = []) : keptV b = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro x hx
  obtain ⟨hxn, hx2, s, hs, hxs⟩ := (ERed_mem_keptV b x).1 hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  have : k ∈ keptC b := (ERed_mem_keptC b k).2
    ⟨hk, x, by simpa [BCsp.scope, List.getElem?_eq_getElem hk] using hxs, hx2⟩
  rw [h] at this; simp at this

/-- **E09.** Immediate answers are correct. -/
theorem eSel_inl (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (l : List ℕ)
    (h : eSel ev b = .inl l) : l = gf ev b := by
  unfold eSel at h
  unfold gf
  split at h
  · rename_i ha
    cases h
    apply List.ext_getElem (by simp)
    intro i _ _
    simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
    unfold gfCoef
    symm
    rw [Finset.card_eq_zero]
    apply Finset.filter_false_of_mem
    intro φ _
    rw [ERed_bWt_none ev b φ ha]; simp
  · rename_i a ha
    split_ifs at h with h1 h2
    · cases h
      apply List.ext_getElem (by simp)
      intro i _ hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
      unfold gfCoef
      symm
      rw [Finset.card_eq_zero]
      apply Finset.filter_false_of_mem
      intro φ _ hφ
      have := ((ERed_bWt_some ev b φ a ha i).1 hφ).1
      omega
    · cases h
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_map, List.getElem_range]
      unfold gfCoef
      have hc : ∀ φ : b.Asg, bWt ev b φ = some i ↔ i = a := by
        intro φ
        rw [ERed_bWt_some ev b φ a ha i, h2]
        simp only [List.map_nil, optSum, Option.some.injEq]
        omega
      simp only [hc]
      split_ifs with hia
      · have h1 := ERed_count b (fun _ => True)
        simp only [Finset.filter_true, Finset.card_univ] at h1
        simp only [hia, Finset.filter_true, Finset.card_univ, h1]
        have hn : (shapeOfSD (redSD b)).n = 0 := by
          show (keptV b).length = 0
          rw [ERed_keptV_nil b h2]; rfl
        have : IsEmpty (Fin (shapeOfSD (redSD b)).n) := by rw [hn]; infer_instance
        rw [Fintype.card_unique, one_mul]
      · simp [hia]

/-- **E09.** The coefficients of the instance from those of the reduced instance. -/
theorem gfCoef_red (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (p : EPrep)
    (h : eSel ev b = .inr p) (e : ℕ) :
    gfCoef ev b e = if p.a0 ≤ e then p.F * redCoef ev p (e - p.a0) else 0 := by
  unfold eSel at h
  split at h
  · simp at h
  rename_i a ha
  split_ifs at h with h1 h2
  cases h
  show _ = if a ≤ e then freeF b * redCoef ev
    ((redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b), KV (redSD b) * (b.D - a + 1), b.deg, a,
      freeF b) : EPrep) (e - a) else 0
  unfold gfCoef redCoef
  have hf : (Finset.univ.filter fun φ : b.Asg => bWt ev b φ = some e) =
      Finset.univ.filter fun φ : b.Asg => (fun φ' : (shapeOfSD (redSD b)).FullAssign => a ≤ e ∧
        optSum ((List.finRange (shapeOfSD (redSD b)).m).map fun c =>
          redF ev ((redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b), KV (redSD b) * (b.D - a + 1),
            b.deg, a, freeF b) : EPrep) c (fun x => φ' x.1)) = some (e - a)) (ERed_E b φ).1 := by
    apply Finset.filter_congr
    intro φ _
    have hk := ERed_kept ev b hb (KV (redSD b)) (KV (redSD b) * (b.D - a + 1)) b.deg a (freeF b) φ
    refine (ERed_bWt_some ev b φ a ha e).trans (and_congr_right fun _ => ?_)
    exact Eq.to_iff (congrArg (fun l => optSum l = some (e - a)) hk.symm)
  rw [hf]
  refine (ERed_count b (fun φ' : (shapeOfSD (redSD b)).FullAssign => a ≤ e ∧
        optSum ((List.finRange (shapeOfSD (redSD b)).m).map fun c =>
          redF ev ((redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b), KV (redSD b) * (b.D - a + 1),
            b.deg, a, freeF b) : EPrep) c (fun x => φ' x.1)) = some (e - a))).trans ?_
  split_ifs with hae
  · rw [mul_comm]
    congr 2
    apply Finset.filter_congr
    intro φ' _
    exact and_iff_right hae
  · rw [Finset.card_eq_zero.2, zero_mul]
    apply Finset.filter_false_of_mem
    intro φ' _ h
    exact hae h.1

end RingCSP.Cont
