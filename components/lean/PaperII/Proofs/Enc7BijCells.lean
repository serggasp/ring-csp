import PaperII.Proofs.Enc7BijPrim

/-! `enc:bijection-fixed`: the constraint and test cells. The relations received on *outcome*
links are the relations `oc_ε` of the fields; (C3) is `ϖ_c = 1` and (C4) fixes `oc_u`. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

lemma relOfWord_relWord (r : Rel) : relOfWord (relWord r) = some r := by
  cases r <;> simp [relOfWord, relWord]

lemma destCell_inl (t : Fin (r' x)) (c : Fin (nc x)) :
    destCell x t = .inr (.inl c) ↔ t ∈ testsOfCon c := by
  unfold destCell testsOfCon
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split <;> rename_i h <;> simp only [List.get_eq_getElem] at h <;> simp [h]

lemma k_le_r' : k x ≤ r' x := by
  simp only [r', tests, List.length_append, List.length_ofFn]; omega

/-- The test pair `(⊥, u)`. -/
def tU (u : Fin (k x)) : Fin (r' x) :=
  ⟨(tests x).length - k x + u, by simp only [r', tests, List.length_append, List.length_ofFn]; omega⟩

lemma tests_tU (u : Fin (k x)) : (tests x).get (tU u) = (NF.bot x, uT x u, Sum.inr u) := by
  unfold tU
  simp only [List.get_eq_getElem]
  unfold tests
  rw [List.getElem_append_right (by simp only [tests, List.length_append, List.length_ofFn]; omega)]
  simp only [List.getElem_ofFn, List.length_append, List.length_ofFn]
  congr 2 <;> simp

lemma destCell_tU (u : Fin (k x)) : destCell x (tU u) = .inr (.inr u) := by
  unfold destCell; rw [tests_tU]

lemma aU_eq (𝔣 : Fields x C) (u : Fin (k x)) : aU 𝔣 u = decide (oc 𝔣 (itemOfTest x (tU u)) = .lt) :=
  rfl

/-- The relation received on the *outcome* link of `t`. -/
lemma recvO_eq (tm : (δ : Cell x) → LV x C δ) (δ : Cell x) (t : Fin (r' x)) :
    recvO (rcOf tm δ) t = if destCell x t = δ then
      some (ocOf (zOf tm (port x (itemOfTest x t) false)).1.own) else none := by
  unfold recvO
  have hr : rcv x ⟨.inr (.inl t), trivial⟩ = destCell x t := rfl
  by_cases h : destCell x t = δ
  · rw [dif_pos (hr.trans h), if_pos h]
    show (some (relWord _)).bind relOfWord = _
    rw [Option.bind_some, relOfWord_relWord]
    rfl
  · rw [dif_neg (by rw [hr]; exact h), if_neg h]

lemma ocOf_primData (pr : Fin (nV x) → Prim x C) (i : Fin (nI x)) :
    ocOf (pr (port x i false)).own = oc (primData pr).1 i := rfl

lemma ocOf_primOf (a : FD x C) (i : Fin (nI x)) : ocOf (primOf a (port x i false)).own = oc a.1 i := by
  simp only [primOf]; rw [desEdge_port]
  show ocOf (einfoOf _ _ _ (itemE i)) = _
  rw [einfoOf_itemE]; rfl

lemma choose_congr {α : Type*} {P Q : α → Prop} (h : P = Q) (h1 : ∃ a, P a) (h2 : ∃ a, Q a) :
    h1.choose = h2.choose := by subst h; rfl

lemma varpiRel_congr (c : Fin (nc x)) {rel rel' : Fin (r' x) → Rel}
    (h : ∀ t ∈ testsOfCon c, rel t = rel' t) : varpiRel c rel = varpiRel c rel' := by
  unfold varpiRel
  simp only []
  have hPQ : (fun bb => bb ∈ scopeBox ((cons1 x).get c).scope (NF.lo1 x) (NF.hi1 x) ∧
      ∀ t ∈ testsOfCon c, ∀ (h1 : ((tests x).get t).1 ∈ ((cons1 x).get c).scope)
        (h2 : ((tests x).get t).2.1 ∈ ((cons1 x).get c).scope),
        relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = rel t) =
      (fun bb => bb ∈ scopeBox ((cons1 x).get c).scope (NF.lo1 x) (NF.hi1 x) ∧
      ∀ t ∈ testsOfCon c, ∀ (h1 : ((tests x).get t).1 ∈ ((cons1 x).get c).scope)
        (h2 : ((tests x).get t).2.1 ∈ ((cons1 x).get c).scope),
        relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = rel' t) := by
    funext bb
    apply propext
    constructor
    · rintro ⟨hb, hh⟩; exact ⟨hb, fun t ht h1 h2 => (hh t ht h1 h2).trans (h t ht)⟩
    · rintro ⟨hb, hh⟩; exact ⟨hb, fun t ht h1 h2 => (hh t ht h1 h2).trans (h t ht).symm⟩
  by_cases h1 : ∃ bb, bb ∈ scopeBox ((cons1 x).get c).scope (NF.lo1 x) (NF.hi1 x) ∧
      ∀ t ∈ testsOfCon c, ∀ (h1 : ((tests x).get t).1 ∈ ((cons1 x).get c).scope)
        (h2 : ((tests x).get t).2.1 ∈ ((cons1 x).get c).scope),
        relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = rel t
  · have h2 : ∃ bb, bb ∈ scopeBox ((cons1 x).get c).scope (NF.lo1 x) (NF.hi1 x) ∧
        ∀ t ∈ testsOfCon c, ∀ (h1 : ((tests x).get t).1 ∈ ((cons1 x).get c).scope)
          (h2 : ((tests x).get t).2.1 ∈ ((cons1 x).get c).scope),
          relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = rel' t := by
      obtain ⟨bb, hb⟩ := h1; exact ⟨bb, cast (congrFun hPQ bb) hb⟩
    rw [dif_pos h1, dif_pos h2, choose_congr hPQ h1 h2]
  · have h2 : ¬ ∃ bb, bb ∈ scopeBox ((cons1 x).get c).scope (NF.lo1 x) (NF.hi1 x) ∧
        ∀ t ∈ testsOfCon c, ∀ (h1 : ((tests x).get t).1 ∈ ((cons1 x).get c).scope)
          (h2 : ((tests x).get t).2.1 ∈ ((cons1 x).get c).scope),
          relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = rel' t := by
      rintro ⟨bb, hb⟩; exact h1 ⟨bb, cast (congrFun hPQ bb).symm hb⟩
    rw [dif_neg h1, dif_neg h2]

/-- The received relations at a constraint cell give `ϖ_c` of the fields of the primary fields. -/
lemma varpi_recv (tm : (δ : Cell x) → LV x C δ) (c : Fin (nc x)) :
    varpiRel c (fun t => (recvO (rcOf tm (.inr (.inl c))) t).getD .eq) =
      varpiC (primData fun w => (zOf tm w).1).1 c := by
  unfold varpiC
  apply varpiRel_congr
  intro t ht
  rw [recvO_eq, if_pos ((destCell_inl t c).2 ht)]
  rfl

lemma recv_isSome (tm : (δ : Cell x) → LV x C δ) (c : Fin (nc x)) :
    ∀ t ∈ testsOfCon c, (recvO (rcOf tm (.inr (.inl c))) t).isSome := by
  intro t ht
  rw [recvO_eq, if_pos ((destCell_inl t c).2 ht)]; rfl

/-- (C3) at the constraint cell `δ_c`. -/
lemma chk_con_iff (X : Expo.Cand (nV x)) (tm : (δ : Cell x) → LV x C δ) (c : Fin (nc x)) :
    Chk x C X (.inr (.inl c)) (tm (.inr (.inl c))) (rcOf tm (.inr (.inl c))) ↔
      varpiC (primData fun w => (zOf tm w).1).1 c = 1 := by
  simp only [Chk]
  rw [varpi_recv]
  exact ⟨fun h => h.2, fun h => ⟨recv_isSome tm c, h⟩⟩

/-- (C4) at the test cell `δ_u`. -/
lemma chk_test_iff (X : Expo.Cand (nV x)) (tm : (δ : Cell x) → LV x C δ) (u : Fin (k x)) :
    Chk x C X (.inr (.inr u)) (tm (.inr (.inr u))) (rcOf tm (.inr (.inr u))) ↔
      (tm (.inr (.inr u)) : Rel) = oc (primData fun w => (zOf tm w).1).1 (itemOfTest x (tU u)) := by
  simp only [Chk]
  have : (⟨(tests x).length - k x + u, by
      simp only [r', tests, List.length_append, List.length_ofFn]; omega⟩ : Fin (r' x)) = tU u := rfl
  rw [this, recvO_eq, if_pos (destCell_tU u)]
  constructor
  · intro h; exact (Option.some.inj h).symm
  · intro h; rw [h]; rfl

end

end PaperII.Batch7.Proofs.Bij
