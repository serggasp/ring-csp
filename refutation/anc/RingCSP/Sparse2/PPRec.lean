module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.PPSplit
public import RingCSP.Sparse2.PPBase
public import RingCSP.Sparse2.PPMerge
public import RingCSP.Sparse2.PPOmega

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-! ## Helpers (prefix `PPRec_`) -/

/-- The correctness predicate for one frame `(ctx, ρ, g)`. -/
def PPRec_Spec (ctx : PCtx) (ρ : ℕ) (g : List ℕ) : Prop :=
  (ppVal ctx ρ g = none ↔ ∀ F, (toSP ctx.2.1).IsPackIn g.toFinset F → F.card ≠ ρ) ∧
    ∀ l, ppVal ctx ρ g = some l →
      l.Pairwise (· < ·) ∧ (toSP ctx.2.1).IsPreferred ρ g.toFinset l.toFinset

/-- Fold step: keep the `ω`-best of the accumulator and a candidate. -/
def PPRec_upd (I : PI) (best c : Option (List ℕ)) : Option (List ℕ) :=
  match c with
  | none => best
  | some C => better I best C

/-- One step of `ppRec` at fuel `k + 1`, `ρ ≥ 2`. -/
def PPRec_body (ctx : PCtx) (ρ k : ℕ) (g : List ℕ) (best : Option (List ℕ)) (g' : List ℕ) :
    Option (List ℕ) :=
  match ppRec ctx k ((ρ + 1) / 2) (lOut g g') with
  | none => best
  | some F₁ =>
    match ppRec ctx k (ρ / 2) (lIn g g') with
    | none => best
    | some F₂ => better ctx.2.1 best (mergeL F₁ F₂)

/-- The candidate of one entry `g'` (values of the children at their own fuel). -/
def PPRec_cand (ctx : PCtx) (ρ : ℕ) (g g' : List ℕ) : Option (List ℕ) :=
  match ppVal ctx ((ρ + 1) / 2) (lOut g g') with
  | none => none
  | some F₁ =>
    match ppVal ctx (ρ / 2) (lIn g g') with
    | none => none
    | some F₂ => some (mergeL F₁ F₂)

theorem PPRec_better_isSome (I : PI) (b : Option (List ℕ)) (C : List ℕ) :
    ∃ Y, better I b C = some Y := by
  cases b with
  | none => exact ⟨C, rfl⟩
  | some G =>
    by_cases h : omegaL I G < omegaL I C
    · exact ⟨C, by simp [better, h]⟩
    · exact ⟨G, by simp [better, h]⟩

theorem PPRec_better_eq (I : PI) (b : Option (List ℕ)) (C X : List ℕ)
    (h : better I b C = some X) : b = some X ∨ C = X := by
  cases b with
  | none =>
    right
    simp only [better] at h
    exact Option.some.inj h
  | some G =>
    by_cases hl : omegaL I G < omegaL I C
    · right
      simp [better, hl] at h
      exact h
    · left
      simp [better, hl] at h
      rw [h]

theorem PPRec_better_le_C (I : PI) (b : Option (List ℕ)) (C X : List ℕ)
    (h : better I b C = some X) : omegaL I C ≤ omegaL I X := by
  cases b with
  | none =>
    have e : C = X := Option.some.inj (by simpa [better] using h)
    subst e
    exact le_refl _
  | some G =>
    by_cases hl : omegaL I G < omegaL I C
    · simp [better, hl] at h
      subst h
      exact le_refl _
    · simp [better, hl] at h
      subst h
      exact not_lt.1 hl

theorem PPRec_better_le_B (I : PI) (B C X : List ℕ)
    (h : better I (some B) C = some X) : omegaL I B ≤ omegaL I X := by
  by_cases hl : omegaL I B < omegaL I C
  · simp [better, hl] at h
    subst h
    exact le_of_lt hl
  · simp [better, hl] at h
    subst h
    exact le_refl _

theorem PPRec_fold_none_all (I : PI) (cs : List (Option (List ℕ))) :
    ∀ b : Option (List ℕ), (∀ c ∈ cs, c = none) → cs.foldl (PPRec_upd I) b = b := by
  induction cs with
  | nil => intro b _; rfl
  | cons c cs ih =>
    intro b h
    have hc : c = none := h c (by simp)
    subst hc
    exact ih b (fun c' hc' => h c' (by simp [hc']))

theorem PPRec_fold_none (I : PI) (cs : List (Option (List ℕ))) :
    ∀ b : Option (List ℕ), cs.foldl (PPRec_upd I) b = none → b = none ∧ ∀ c ∈ cs, c = none := by
  induction cs with
  | nil => intro b h; exact ⟨h, fun c hc => absurd hc (by simp)⟩
  | cons c cs ih =>
    intro b h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h
    cases c with
    | none =>
      refine ⟨h1, fun c' hc' => ?_⟩
      rcases List.mem_cons.1 hc' with e | e
      · exact e
      · exact h2 c' e
    | some C =>
      exfalso
      obtain ⟨Y, hY⟩ := PPRec_better_isSome I b C
      have h3 : better I b C = none := h1
      rw [hY] at h3
      simp at h3

theorem PPRec_fold_some (I : PI) (cs : List (Option (List ℕ))) :
    ∀ (b : Option (List ℕ)) (X : List ℕ), cs.foldl (PPRec_upd I) b = some X →
      (b = some X ∨ ∃ c ∈ cs, c = some X) ∧
        (∀ B, b = some B → omegaL I B ≤ omegaL I X) ∧
        (∀ C, some C ∈ cs → omegaL I C ≤ omegaL I X) := by
  induction cs with
  | nil =>
    intro b X h
    rw [List.foldl_nil] at h
    subst h
    refine ⟨Or.inl rfl, fun B hB => ?_, fun C hC => absurd hC (by simp)⟩
    cases hB
    exact le_refl _
  | cons c cs ih =>
    intro b X h
    rw [List.foldl_cons] at h
    obtain ⟨hA, hB, hC⟩ := ih _ X h
    cases c with
    | none =>
      have hu : PPRec_upd I b none = b := rfl
      rw [hu] at hA hB
      refine ⟨?_, hB, fun C' hC' => ?_⟩
      · rcases hA with hA | ⟨c', hc', hc'eq⟩
        · exact Or.inl hA
        · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hc'eq⟩
      · rcases List.mem_cons.1 hC' with e | e
        · simp at e
        · exact hC C' e
    | some C =>
      obtain ⟨Y, hY⟩ := PPRec_better_isSome I b C
      have hu : PPRec_upd I b (some C) = better I b C := rfl
      rw [hu, hY] at hA hB
      refine ⟨?_, ?_, ?_⟩
      · rcases hA with hA | ⟨c', hc', hc'eq⟩
        · have hYX : Y = X := Option.some.inj hA
          rcases PPRec_better_eq I b C Y hY with h1 | h1
          · exact Or.inl (by rw [h1, hYX])
          · exact Or.inr ⟨some C, List.mem_cons_self, by rw [h1, hYX]⟩
        · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hc'eq⟩
      · intro B hB'
        have hY' := hY
        rw [hB'] at hY'
        exact le_trans (PPRec_better_le_B I B C Y hY') (hB Y rfl)
      · intro C'' hC''
        rcases List.mem_cons.1 hC'' with e | e
        · have hCe : C'' = C := Option.some.inj e
          subst hCe
          exact le_trans (PPRec_better_le_C I b C'' Y hY) (hB Y rfl)
        · exact hC C'' e

theorem PPRec_ctx_mono (ctx : PCtx) (ρ ρ' : ℕ) (hok : PCtxOK ctx ρ) (h1 : 1 ≤ ρ')
    (h2 : ρ' ≤ ρ) : PCtxOK ctx ρ' := by
  obtain ⟨hI, hd, -, hn, hpad, hp⟩ := hok
  refine ⟨hI, hd, h1, le_trans h2 hn, ?_, hp⟩
  unfold ppPadLen at hpad ⊢
  have : ctx.2.2.1 * ρ' ≤ ctx.2.2.1 * ρ := Nat.mul_le_mul_left _ h2
  omega

theorem PPRec_ppRec_succ (ctx : PCtx) (ρ k : ℕ) (g : List ℕ) (hρ : 2 ≤ ρ) :
    ppRec ctx (k + 1) ρ g =
      (lopListC (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).foldl (PPRec_body ctx ρ k g) none := by
  rw [ppRec, if_neg (by omega)]
  rfl

theorem PPRec_fuel_pos (ctx : PCtx) : ∀ ρ k g, 1 ≤ ρ → ρ ≤ k → ppRec ctx k ρ g = ppVal ctx ρ g := by
  intro ρ
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    intro k g h1 hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hρ : ρ ≤ 1
    · have hρ1 : ρ = 1 := by omega
      subst hρ1
      simp [ppRec, ppVal]
    · have h2 : 2 ≤ ρ := by omega
      rw [PPRec_ppRec_succ ctx ρ k' g h2]
      have hR := PPRec_ppRec_succ ctx ρ (ρ - 1) g h2
      rw [show ρ - 1 + 1 = ρ by omega] at hR
      unfold ppVal
      rw [hR]
      congr 1
      funext best g'
      unfold PPRec_body
      have e1 := ih ((ρ + 1) / 2) (by omega) k' (lOut g g') (by omega) (by omega)
      have e2 := ih ((ρ + 1) / 2) (by omega) (ρ - 1) (lOut g g') (by omega) (by omega)
      have e3 := ih (ρ / 2) (by omega) k' (lIn g g') (by omega) (by omega)
      have e4 := ih (ρ / 2) (by omega) (ρ - 1) (lIn g g') (by omega) (by omega)
      rw [e1, e2, e3, e4]

theorem PPRec_unfold (ctx : PCtx) (ρ : ℕ) (hρ : 2 ≤ ρ) (g : List ℕ) :
    ppVal ctx ρ g = ((lopListC (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).map
      (PPRec_cand ctx ρ g)).foldl (PPRec_upd ctx.2.1) none := by
  have h := PPRec_ppRec_succ ctx ρ (ρ - 1) g hρ
  rw [show ρ - 1 + 1 = ρ by omega] at h
  unfold ppVal
  rw [h, List.foldl_map]
  congr 1
  funext best g'
  unfold PPRec_body PPRec_cand PPRec_upd
  rw [PPRec_fuel_pos ctx ((ρ + 1) / 2) (ρ - 1) (lOut g g') (by omega) (by omega),
    PPRec_fuel_pos ctx (ρ / 2) (ρ - 1) (lIn g g') (by omega) (by omega)]
  generalize ppVal ctx ((ρ + 1) / 2) (lOut g g') = o1
  generalize ppVal ctx (ρ / 2) (lIn g g') = o2
  cases o1 <;> cases o2 <;> rfl

theorem PPRec_lOut_sub (g g' : List ℕ) : (lOut g g').toFinset ⊆ g.toFinset := by
  intro v hv
  simp only [lOut, List.mem_toFinset, List.mem_filter] at hv ⊢
  exact hv.1

theorem PPRec_lIn_sub (g g' : List ℕ) : (lIn g g').toFinset ⊆ g.toFinset := by
  intro v hv
  simp only [lIn, List.mem_toFinset, List.mem_filter] at hv ⊢
  exact hv.1

theorem PPRec_cross (I : PI) (g g' : List ℕ) (P Q : Finset ℕ)
    (hP : (toSP I).IsPackIn (lOut g g').toFinset P) (hQ : (toSP I).IsPackIn (lIn g g').toFinset Q)
    (i j : ℕ) (hi : i ∈ P) (hj : j ∈ Q) : Disjoint ((toSP I).setOf i) ((toSP I).setOf j) := by
  rw [Finset.disjoint_left]
  intro v hvi hvj
  have h1 := (hP.1 i hi).2 hvi
  have h2 := (hQ.1 j hj).2 hvj
  simp [lOut, lIn] at h1 h2
  simp_all

theorem PPRec_setOf_ne (I : PI) (d : ℕ) (hI : PIOK I d) (i : ℕ) (hi : i < (piSets I).length) :
    ∃ v, v ∈ (toSP I).setOf i := by
  have hmem : (piSets I).getD i [] ∈ piSets I := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hne := (hI.2 _ hmem).1
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨v, List.mem_toFinset.2 hv⟩

theorem PPRec_sep (I : PI) (d : ℕ) (hI : PIOK I d) (g g' : List ℕ) (P Q : Finset ℕ)
    (hP : (toSP I).IsPackIn (lOut g g').toFinset P) (hQ : (toSP I).IsPackIn (lIn g g').toFinset Q) :
    Disjoint P Q := by
  rw [Finset.disjoint_left]
  intro i hiP hiQ
  have hd := PPRec_cross I g g' P Q hP hQ i i hiP hiQ
  obtain ⟨v, hv⟩ := PPRec_setOf_ne I d hI i (hP.1 i hiP).1
  exact Finset.disjoint_left.1 hd hv hv

theorem PPRec_union_pack (I : PI) (g g' : List ℕ) (P Q : Finset ℕ)
    (hP : (toSP I).IsPackIn (lOut g g').toFinset P) (hQ : (toSP I).IsPackIn (lIn g g').toFinset Q) :
    (toSP I).IsPackIn g.toFinset (P ∪ Q) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases Finset.mem_union.1 hi with h | h
    · exact ⟨(hP.1 i h).1, (hP.1 i h).2.trans (PPRec_lOut_sub g g')⟩
    · exact ⟨(hQ.1 i h).1, (hQ.1 i h).2.trans (PPRec_lIn_sub g g')⟩
  · intro i hi j hj hij
    have hi' := Finset.mem_union.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_union.1 (Finset.mem_coe.1 hj)
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
    · exact hP.2 (Finset.mem_coe.2 hi') (Finset.mem_coe.2 hj') hij
    · exact PPRec_cross I g g' P Q hP hQ i j hi' hj'
    · exact (PPRec_cross I g g' P Q hP hQ j i hj' hi').symm
    · exact hQ.2 (Finset.mem_coe.2 hi') (Finset.mem_coe.2 hj') hij

theorem PPRec_omega_union (I : SPInst) (P Q : Finset ℕ) (h : Disjoint P Q) :
    I.omega (P ∪ Q) = I.omega P + I.omega Q := by
  unfold SPInst.omega
  exact Finset.sum_union h

theorem PPRec_omegaL_eq (I : PI) (C : List ℕ) (hC : C.Pairwise (· < ·))
    (hlt : ∀ i ∈ C, i < (piSets I).length) : omegaL I C = (toSP I).omega C.toFinset :=
  PPOmega_eq I C (hC.imp (fun h => ne_of_lt h)) hlt

theorem PPRec_cand_F1 (ctx : PCtx) (ρ : ℕ) (g g' : List ℕ) (hI : PIOK ctx.2.1 ctx.2.2.1)
    (hS1 : ∀ h, PPRec_Spec ctx ((ρ + 1) / 2) h) (hS2 : ∀ h, PPRec_Spec ctx (ρ / 2) h)
    (C : List ℕ) (hC : PPRec_cand ctx ρ g g' = some C) :
    C.Pairwise (· < ·) ∧ (toSP ctx.2.1).IsPackIn g.toFinset C.toFinset ∧
      C.toFinset.card = ρ := by
  unfold PPRec_cand at hC
  cases hA : ppVal ctx ((ρ + 1) / 2) (lOut g g') with
  | none => rw [hA] at hC; simp at hC
  | some F₁ =>
    cases hB : ppVal ctx (ρ / 2) (lIn g g') with
    | none => rw [hA, hB] at hC; simp at hC
    | some F₂ =>
      rw [hA, hB] at hC
      have hCe : mergeL F₁ F₂ = C := Option.some.inj hC
      subst hCe
      have hA2 := (hS1 (lOut g g')).2 F₁ hA
      have hB2 := (hS2 (lIn g g')).2 F₂ hB
      have hdisj : Disjoint F₁.toFinset F₂.toFinset :=
        PPRec_sep ctx.2.1 ctx.2.2.1 hI g g' _ _ hA2.2.1 hB2.2.1
      obtain ⟨hsort, htof⟩ := PPMerge_spec F₁ F₂ hA2.1 hB2.1 hdisj
      refine ⟨hsort, ?_, ?_⟩
      · rw [htof]
        exact PPRec_union_pack ctx.2.1 g g' _ _ hA2.2.1 hB2.2.1
      · rw [htof, Finset.card_union_of_disjoint hdisj, hA2.2.2.1, hB2.2.2.1]
        omega

theorem PPRec_split_F2 (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (hρ : 2 ≤ ρ)
    (hS1 : ∀ h, PPRec_Spec ctx ((ρ + 1) / 2) h) (hS2 : ∀ h, PPRec_Spec ctx (ρ / 2) h)
    (g : List ℕ) (F : Finset ℕ) (hF : (toSP ctx.2.1).IsPackIn g.toFinset F) (hc : F.card = ρ) :
    ∃ g' ∈ lopListC (ppLc ctx ρ (fieldOf (ppMu ctx ρ))), ∃ C : List ℕ,
      PPRec_cand ctx ρ g g' = some C ∧
        (toSP ctx.2.1).omega F ≤ (toSP ctx.2.1).omega C.toFinset := by
  obtain ⟨t, htF, htc⟩ := Finset.exists_subset_card_eq (n := (ρ + 1) / 2) (s := F) (by omega)
  have hsplit : t ∪ (F \ t) = F := Finset.union_sdiff_of_subset htF
  have hdt : Disjoint t (F \ t) := Finset.disjoint_sdiff
  have hcard2 : (F \ t).card = ρ / 2 := by
    have := Finset.card_union_of_disjoint hdt
    rw [hsplit, hc, htc] at this
    omega
  have hF' : (toSP ctx.2.1).IsPackIn g.toFinset (t ∪ (F \ t)) := by
    rw [hsplit]; exact hF
  obtain ⟨g', hg', hP, hQ⟩ := PPSplit_exists ctx ρ hok hρ g t (F \ t) hF' hdt htc hcard2
  refine ⟨g', hg', ?_⟩
  have hI := hok.1
  have hne1 : ppVal ctx ((ρ + 1) / 2) (lOut g g') ≠ none := by
    intro h0
    exact (hS1 (lOut g g')).1.1 h0 t hP htc
  have hne2 : ppVal ctx (ρ / 2) (lIn g g') ≠ none := by
    intro h0
    exact (hS2 (lIn g g')).1.1 h0 (F \ t) hQ hcard2
  obtain ⟨A, hA⟩ : ∃ A, ppVal ctx ((ρ + 1) / 2) (lOut g g') = some A := by
    cases h : ppVal ctx ((ρ + 1) / 2) (lOut g g') with
    | none => exact absurd h hne1
    | some A => exact ⟨A, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, ppVal ctx (ρ / 2) (lIn g g') = some B := by
    cases h : ppVal ctx (ρ / 2) (lIn g g') with
    | none => exact absurd h hne2
    | some B => exact ⟨B, rfl⟩
  have hA2 := (hS1 (lOut g g')).2 A hA
  have hB2 := (hS2 (lIn g g')).2 B hB
  have hdisj : Disjoint A.toFinset B.toFinset :=
    PPRec_sep ctx.2.1 ctx.2.2.1 hI g g' _ _ hA2.2.1 hB2.2.1
  refine ⟨mergeL A B, ?_, ?_⟩
  · unfold PPRec_cand
    rw [hA, hB]
  · obtain ⟨-, htof⟩ := PPMerge_spec A B hA2.1 hB2.1 hdisj
    have hFeq : (toSP ctx.2.1).omega F = (toSP ctx.2.1).omega t + (toSP ctx.2.1).omega (F \ t) := by
      rw [← PPRec_omega_union _ _ _ hdt, hsplit]
    rw [htof, PPRec_omega_union _ _ _ hdisj, hFeq]
    exact add_le_add (hA2.2.2.2 t hP htc) (hB2.2.2.2 (F \ t) hQ hcard2)

theorem PPRec_main (ctx : PCtx) (ρ : ℕ) : ∀ g, PCtxOK ctx ρ → PPRec_Spec ctx ρ g := by
  induction ρ using Nat.strong_induction_on with
  | _ ρ ih =>
    intro g hok
    by_cases h1 : ρ = 1
    · subst h1
      have e : ppVal ctx 1 g = ppBase ctx.2.1 g := by simp [ppVal, ppRec]
      unfold PPRec_Spec
      rw [e]
      exact PPBase_spec ctx.2.1 g
    · have hρ0 := hok.2.2.1
      have h2 : 2 ≤ ρ := by omega
      have hS : ∀ r, r < ρ → 1 ≤ r → ∀ h, PPRec_Spec ctx r h := fun r hr hr1 h =>
        ih r hr h (PPRec_ctx_mono ctx ρ r hok hr1 (by omega))
      have hS1 : ∀ h, PPRec_Spec ctx ((ρ + 1) / 2) h := fun h => hS _ (by omega) (by omega) h
      have hS2 : ∀ h, PPRec_Spec ctx (ρ / 2) h := fun h => hS _ (by omega) (by omega) h
      have hI := hok.1
      have hU := PPRec_unfold ctx ρ h2 g
      unfold PPRec_Spec
      rw [hU]
      constructor
      · constructor
        · intro hnone F hF hc
          obtain ⟨g', hg', C, hC, -⟩ := PPRec_split_F2 ctx ρ hok h2 hS1 hS2 g F hF hc
          have hmem : PPRec_cand ctx ρ g g' ∈ (lopListC (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).map
              (PPRec_cand ctx ρ g) := List.mem_map_of_mem hg'
          have hv := (PPRec_fold_none ctx.2.1 _ _ hnone).2 _ hmem
          rw [hC] at hv
          simp at hv
        · intro hno
          cases hR : ((lopListC (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).map
              (PPRec_cand ctx ρ g)).foldl (PPRec_upd ctx.2.1) none with
          | none => rfl
          | some X =>
            exfalso
            obtain ⟨hA, -, -⟩ := PPRec_fold_some ctx.2.1 _ none X hR
            rcases hA with hA | ⟨c, hc, hcX⟩
            · simp at hA
            · obtain ⟨g', hg', hcg⟩ := List.mem_map.1 hc
              rw [← hcg] at hcX
              obtain ⟨hpk, hpk2, hcard⟩ := PPRec_cand_F1 ctx ρ g g' hI hS1 hS2 X hcX
              exact hno X.toFinset hpk2 hcard
      · intro l hl
        obtain ⟨hA, -, hCs⟩ := PPRec_fold_some ctx.2.1 _ none l hl
        rcases hA with hA | ⟨c, hc, hcl⟩
        · simp at hA
        obtain ⟨g', hg', hcg⟩ := List.mem_map.1 hc
        rw [← hcg] at hcl
        obtain ⟨hsort, hpl, hcard⟩ := PPRec_cand_F1 ctx ρ g g' hI hS1 hS2 l hcl
        refine ⟨hsort, ?_⟩
        unfold SPInst.IsPreferred
        refine ⟨hpl, hcard, ?_⟩
        intro F' hF' hcF'
        obtain ⟨g'', hg'', C, hC', hle⟩ := PPRec_split_F2 ctx ρ hok h2 hS1 hS2 g F' hF' hcF'
        have hCmem : some C ∈ (lopListC (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).map
            (PPRec_cand ctx ρ g) := List.mem_map.2 ⟨g'', hg'', hC'⟩
        obtain ⟨hsC, hpC, -⟩ := PPRec_cand_F1 ctx ρ g g'' hI hS1 hS2 C hC'
        have hltC : ∀ i ∈ C, i < (piSets ctx.2.1).length :=
          fun i hi => (hpC.1 i (List.mem_toFinset.2 hi)).1
        have hltl : ∀ i ∈ l, i < (piSets ctx.2.1).length :=
          fun i hi => (hpl.1 i (List.mem_toFinset.2 hi)).1
        have e1 := PPRec_omegaL_eq ctx.2.1 C hsC hltC
        have e2 := PPRec_omegaL_eq ctx.2.1 l hsort hltl
        calc (toSP ctx.2.1).omega F' ≤ (toSP ctx.2.1).omega C.toFinset := hle
          _ = omegaL ctx.2.1 C := e1.symm
          _ ≤ omegaL ctx.2.1 l := hCs C hCmem
          _ = (toSP ctx.2.1).omega l.toFinset := e2

/-- The divide-and-colour recursion is correct (proof of `lem:preferred-packing`). -/
theorem PPRec_spec (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (g : List ℕ) :
    (ppVal ctx ρ g = none ↔ ∀ F, (toSP ctx.2.1).IsPackIn g.toFinset F → F.card ≠ ρ) ∧
      ∀ l, ppVal ctx ρ g = some l →
        l.Pairwise (· < ·) ∧ (toSP ctx.2.1).IsPreferred ρ g.toFinset l.toFinset :=
  PPRec_main ctx ρ g hok

/-- Counterexample (ρ = 0, k = 1): the hypothesis `1 ≤ ρ` was
missing (`ppRec ctx 1 0 [1] = some [0]` but `ppVal ctx 0 [1] = none` for
`ctx = ([], (1, 0, [[1]], [0]), 1, 2)`). -/
theorem PPRec_fuel (ctx : PCtx) (k ρ : ℕ) (hρ : 1 ≤ ρ) (hk : ρ ≤ k) (g : List ℕ) :
    ppRec ctx k ρ g = ppVal ctx ρ g :=
  PPRec_fuel_pos ctx ρ k g hρ hk

end RingCSP.Sparse2
