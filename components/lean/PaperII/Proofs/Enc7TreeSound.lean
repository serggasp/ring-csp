import PaperII.Proofs.Enc7TreeLocal

/-! `enc:tree-part` (i), first steps: under (C5)-(C7), copies and records are those of the primary
fields, and so are the stored records (induction on `|out_v|`); the node words received are
decoded to the senders' sets and records. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof

open Classical

variable {x : RedInput} {C : ℕ}

/-! ### Received payloads -/

lemma rcEz_eq (z : Fin (nV x) → Prim x C × Comp x C) {v : Fin (nV x)} {e : Fin (M1 x)}
    (h : inEdge x v = some e) : rcEz z v e = some (payWord C e (z (ends x e).1).1.own) := by
  unfold rcEz
  rw [if_pos (inEdge_eq_some.1 h)]

lemma mem_rcAz (z : Fin (nV x) → Prim x C × Comp x C) (v : Fin (nV x))
    (q : Fin (nV x) × ℕ × List Bool) :
    q ∈ rcAz z v ↔ ∃ (k : Fin (Kmax x + 1)) (w : Fin (nV x)),
      LinkOK x (.inr (.inr (k, w, v))) ∧ (z w).2.ptr = some (v, k) ∧
      q = (w, (k : ℕ), nodeWord x w ((z w).2.out w) (z w).2.recs) := by
  unfold rcAz
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨k, w, ⟨h1, h2⟩, rfl⟩; exact ⟨k, w, h1, h2, rfl⟩
  · rintro ⟨k, w, h1, h2, rfl⟩; exact ⟨k, w, ⟨h1, h2⟩, rfl⟩

/-! ### The setting: vertex values passing (C5)-(C7) -/

variable {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C} {cp : Fin (nV x) → Comp x C}

/-- The raw vertex values. -/
abbrev zz (pr : Fin (nV x) → Prim x C) (cp : Fin (nV x) → Comp x C) :
    Fin (nV x) → Prim x C × Comp x C := fun w => (pr w, cp w)

/-- (C5)-(C7) at every vertex. -/
def Pass (X : Expo.Cand (nV x)) (pr : Fin (nV x) → Prim x C) (cp : Fin (nV x) → Comp x C) :
    Prop :=
  ∀ v, VChecks567 x C X v (pr v) (cp v) (rcEz (zz pr cp) v) (rcAz (zz pr cp) v)

lemma own_WF (hP : ∀ v, PrimShape v (pr v)) (e : Fin (M1 x)) (h : ¬ IsCopy x e) :
    (pr (ends x e).1).own.WF e := by
  have := (hP (ends x e).1).1
  rwa [desEdge_ends e h] at this

/-- (C5): the record of `v` is the record of the primary fields. -/
lemma rcd_true (hP : ∀ v, PrimShape v (pr v)) (hV : Pass X pr cp) (v : Fin (nV x)) :
    (cp v).rcd.toL = trueRec pr v := by
  obtain ⟨inc, hinc, hrcd⟩ := (hV v).c5rec
  rw [hrcd, trueRec]
  congr 1
  unfold trueD
  congr 1
  cases hi : inEdge x v with
  | none => rw [hi] at hinc; simpa using hinc
  | some e =>
    rw [hi] at hinc
    obtain ⟨w, ei, hw, hd, rfl⟩ := hinc
    have hc := (hV v).c5copy e hi
    rw [rcEz_eq _ hi, hw] at hc
    cases hc
    have he := (inEdge_eq_some.1 hi).1
    rw [decPay_payWord (own_WF hP e he)] at hd
    cases hd
    rfl

lemma mem_out_self (hC : ∀ v, CompShape v (cp v)) (w : Fin (nV x)) : w ∈ (cp w).out w := by
  unfold Comp.out
  split_ifs
  · exact (hC w).2.1
  · exact Finset.mem_singleton_self w

lemma recs_nil (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp) (w y : Fin (nV x))
    (hy : y ∉ (cp w).out w) : (cp w).recs y = [] := by
  unfold Comp.recs
  have hn : (cp w).srec y = BW.nil _ := by
    unfold Comp.out at hy
    split_ifs at hy with ha
    · exact (hC w).2.2.2.2.2.1 y hy
    · have hS := ((hV w).a2 (by simpa using ha)).1
      exact (hC w).2.2.2.2.2.1 y (by rw [hS]; exact hy)
  rw [hn]
  rfl

lemma reach_out (hC : ∀ v, CompShape v (cp v)) (w y : Fin (nV x)) (hy : y ∈ (cp w).out w) :
    (restr (Γ x) ((cp w).out w)).Reachable w y := by
  unfold Comp.out at hy ⊢
  split_ifs at hy ⊢
  · exact (hC w).2.2.2.1 w (hC w).2.1 y hy
  · rw [Finset.mem_singleton] at hy; rw [hy]

lemma linkOK_of_ptr (hC : ∀ v, CompShape v (cp v)) {w v : Fin (nV x)} {k : Fin (Kmax x + 1)}
    (h : (cp w).ptr = some (v, k)) : LinkOK x (.inr (.inr (k, w, v))) := by
  obtain ⟨a, b, c, -⟩ := (hC w).2.2.2.2.2.2 v k h
  exact ⟨b, a.symm, c⟩

lemma out_card_lt (hC : ∀ v, CompShape v (cp v)) {w v : Fin (nV x)} {k : Fin (Kmax x + 1)}
    (h : (cp w).ptr = some (v, k)) : ((cp w).out w).card < 2 ^ (k : ℕ) :=
  ((hC w).2.2.2.2.2.2 v k h).2.2.2

lemma decNode_sender (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v))
    (hV : Pass X pr cp) (w : Fin (nV x))
    (hok : ∀ y ∈ (cp w).out w, (cp w).recs y = trueRec pr y) :
    decNode (C := C) w (nodeWord x w ((cp w).out w) (cp w).recs) =
      some ((cp w).out w, (cp w).recs) := by
  apply decNode_nodeWord w _ _ (mem_out_self hC w) (fun y hy => reach_out hC w y hy)
  · intro y hy
    rw [hok y hy, trueRec, decRec_recWord (trueD_WF hP y)]; rfl
  · exact recs_nil hC hV w

/-- **The stored records are true** (induction on `|out_v|`). -/
theorem recs_true (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v))
    (hV : Pass X pr cp) : ∀ v, ∀ y ∈ (cp v).out v, (cp v).recs y = trueRec pr y := by
  suffices h : ∀ m v, ((cp v).out v).card ≤ m → ∀ y ∈ (cp v).out v, (cp v).recs y = trueRec pr y
    from fun v => h _ v le_rfl
  intro m
  induction m with
  | zero =>
    intro v hv
    have := Finset.card_pos.2 ⟨v, mem_out_self hC v⟩
    omega
  | succ m ih =>
    intro v hv y hy
    by_cases ha : (cp v).act = true
    · obtain ⟨dec, hdec, hsv, hsrec, -, -, hS, vw, -, -, -, -, hmass⟩ := (hV v).c6 ha
      have hout : (cp v).out v = (cp v).S := by simp [Comp.out, ha]
      rw [hout] at hy hv
      rw [hS, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · unfold Comp.recs; rw [hsv]; exact rcd_true hP hV y
      · obtain ⟨q, hq, hyq⟩ := Finset.mem_biUnion.1 hy
        obtain ⟨k, w, -, hptr, rfl⟩ := (mem_rcAz _ v q).1 hq
        have hlt := out_card_lt hC hptr
        have hm := (hmass _ hq).1
        have hokw := ih w (by simp only at hm; omega)
        have h1 := hdec _ hq
        rw [decNode_sender hP hC hV w hokw] at h1
        have h2 := Option.some.inj h1
        have hs := hsrec _ hq y hyq
        rw [← h2] at hyq hs
        unfold Comp.recs
        rw [hs]
        exact hokw y hyq
    · have hout : (cp v).out v = {v} := by simp [Comp.out, ha]
      rw [hout, Finset.mem_singleton] at hy
      subst hy
      unfold Comp.recs
      rw [(hV y).c5node (by simpa using ha)]
      exact rcd_true hP hV y

end PaperII.Batch7.Proofs.TreePart
