import PaperII.Proofs.Enc7TreeII2

/-! `enc:tree-part` (ii), existence: the computed fields of `(𝔣, T)` pass (C5) and (C6). -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

variable {x : RedInput} {C : ℕ} {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C}

namespace Hyp2

variable (H : Hyp2 X pr)
include H

lemma asmOf_cpOf : asmOf (cpOf X pr) = cAD pr := by
  have hp : (fun v => (cpOf X pr v).ptr.map fun q => (q.1, (q.2 : ℕ))) = (cAD pr).ptr :=
    funext H.ptr_map
  simp only [asmOf, hp]
  rfl

lemma out_cAD (w : Fin (nV x)) : (cpOf X pr w).out w = (cAD pr).out w := by
  rw [H.out_eq, (H.asm_facts.2.1 w).1]

lemma mem_R (v w : Fin (nV x)) :
    w ∈ (cAD pr).R v ↔ ∃ q ∈ rcAz (zz pr (cpOf X pr)) v, q.1 = w := by
  rw [← H.asmOf_cpOf]
  exact mem_R_iff H.compShape v w

lemma decNode_cp (w : Fin (nV x)) :
    decNode (C := C) w (nodeWord x w ((cpOf X pr w).out w) (cpOf X pr w).recs) =
      some ((cpOf X pr w).out w, (cpOf X pr w).recs) := by
  apply decNode_nodeWord w _ _ (mem_out_self H.compShape w)
    (fun y hy => reach_out H.compShape w y hy)
  · intro y hy
    rw [H.out_eq] at hy
    rw [H.recs_S w y hy, trueRec, decRec_recWord (trueD_WF H.hP y)]; rfl
  · intro y hy
    rw [H.out_eq] at hy
    exact H.recs_notS w y hy

lemma rcA_sender {v : Fin (nV x)} {q : Fin (nV x) × ℕ × List Bool}
    (hq : q ∈ rcAz (zz pr (cpOf X pr)) v) :
    q.1 ∈ (cAD pr).R v ∧ q.2.2 = nodeWord x q.1 ((cpOf X pr q.1).out q.1) (cpOf X pr q.1).recs ∧
      (cAD pr).ptr q.1 = some (v, q.2.1) := by
  obtain ⟨kk, w, -, h, rfl⟩ := (mem_rcAz _ v q).1 hq
  exact ⟨(H.mem_R v w).2 ⟨_, hq, rfl⟩, rfl, H.ptr_iff.1 h⟩

lemma image_out (v : Fin (nV x)) :
    (rcAz (zz pr (cpOf X pr)) v).image (fun q => (cpOf X pr q.1).out q.1) =
      ((cAD pr).R v).image (cAD pr).out := by
  ext Y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, (H.rcA_sender hq).1, (H.out_cAD q.1).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (H.mem_R v w).1 hw
    exact ⟨q, hq, H.out_cAD q.1⟩

lemma biUnion_out (v : Fin (nV x)) :
    (rcAz (zz pr (cpOf X pr)) v).biUnion (fun q => (cpOf X pr q.1).out q.1) =
      ((cAD pr).R v).biUnion (cAD pr).out := by
  ext y
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hy⟩
    exact ⟨q.1, (H.rcA_sender hq).1, by rwa [← H.out_cAD]⟩
  · rintro ⟨w, hw, hy⟩
    obtain ⟨q, hq, rfl⟩ := (H.mem_R v w).1 hw
    exact ⟨q, hq, by rwa [H.out_cAD]⟩

set_option maxHeartbeats 2000000 in
/-- (C5) and (C6) for the computed fields of `(𝔣, T)` (the parts of `VChecks567` other than
(C7)). -/
theorem checks56 (v : Fin (nV x)) :
    let c := cpOf X pr v
    let rcE := rcEz (zz pr (cpOf X pr)) v
    let rcA := rcAz (zz pr (cpOf X pr)) v
    (∀ e, inEdge x v = some e → (c.copy.map BW.toL) = rcE e) ∧
    (∃ inc : Option (EInfo x C),
      (match inEdge x v with
        | some e => ∃ w ei, c.copy.map BW.toL = some w ∧ decPay e w = some ei ∧ inc = some ei
        | none => inc = none) ∧
      c.rcd.toL = recWord C v ⟨(pr v).own, inc, (pr v).bdm, (pr v).bdp⟩) ∧
    ((v ∈ X.hosts → c.ptr = none ∧ (X.exposed v = true ∨ X.hmass v = 1 → c.act = false)) ∧
      (v ∉ X.hosts → c.ptr ≠ none)) ∧
    (c.act = false → c.S = {v} ∧ rcA = ∅) ∧
    (c.act = false → (c.srec v).toL = c.rcd.toL) ∧
    (v ∉ X.hosts → (c.Fv : ℕ) = 0) ∧
    (c.act = true → ∃ dec : Fin (nV x) × ℕ × List Bool →
      Finset (Fin (nV x)) × (Fin (nV x) → List Bool),
      (∀ q ∈ rcA, decNode (C := C) q.1 q.2.2 = some (dec q)) ∧
      (c.srec v).toL = c.rcd.toL ∧
      (∀ q ∈ rcA, ∀ y ∈ (dec q).1, (c.srec y).toL = (dec q).2 y) ∧
      (∀ q ∈ rcA, ∀ q' ∈ rcA, q.1 ≠ q'.1 → Disjoint (dec q).1 (dec q').1) ∧
      (∀ q ∈ rcA, v ∉ (dec q).1) ∧
      c.S = insert v (rcA.biUnion fun q => (dec q).1) ∧
      ∃ vw, view (C := C) c.S c.recs = some vw ∧
        Asm.IsTreeOn (grS c.S vw.2.1) c.S ∧ Expo.IsLC (frame vw.1) (grS c.S vw.2.1) c.S v ∧
        Asm.Fr (frame vw.1) (grS c.S vw.2.1) (ℓ0 x) c.S =
          ↑(insert {v} (rcA.image fun q => (dec q).1)) ∧
        ∀ q ∈ rcA, 2 ^ q.2.1 ≤ c.S.card ∧ c.S.card < 2 ^ (q.2.1 + 1)) := by
  intro c rcE rcA
  obtain ⟨hwf, hA1, hA2, hA3, -, -⟩ := H.asm_facts.1
  have hvS : v ∈ (cAD pr).S v := (hwf v).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [c, rcE, cpOf, he, Option.map_some, BW.toL_ofList, rcEz_eq _ he]
  · refine ⟨(inEdge x v).map fun e => (pr (ends x e).1).own, ?_, ?_⟩
    · cases he : inEdge x v with
      | none => rfl
      | some e =>
        refine ⟨payWord C e (pr (ends x e).1).own, (pr (ends x e).1).own, ?_, ?_, rfl⟩
        · simp only [c, cpOf, he, Option.map_some, BW.toL_ofList]
        · exact decPay_payWord (own_WF H.hP e (inEdge_eq_some.1 he).1)
    · simp only [c, cpOf, BW.toL_ofList]; exact BW.toL_ofList _ _
  · obtain ⟨a, b⟩ := hA1 v
    refine ⟨fun hv => ⟨?_, (a hv).2⟩, fun hv => ?_⟩
    · have := (a hv).1
      rw [← H.ptr_map v] at this
      exact Option.map_eq_none_iff.1 this
    · intro h0
      apply b hv
      rw [← H.ptr_map v]
      show Option.map _ (cpOf X pr v).ptr = none
      rw [h0]; rfl
  · intro ha
    obtain ⟨hS, hR⟩ := hA2 v ha
    refine ⟨hS, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have := (H.rcA_sender hq).1
    rw [hR] at this
    exact Finset.notMem_empty _ this
  · intro _
    simp only [c, cpOf, hvS, if_true]
  · intro hv
    rw [H.Fv_eq v, if_neg hv]
  · intro ha
    obtain ⟨hdisj, hnot, hS, htree, hlc, hfr, hmass⟩ := hA3 v ha
    refine ⟨fun q => ((cpOf X pr q.1).out q.1, (cpOf X pr q.1).recs), fun q hq => ?_,
      by simp only [c, cpOf, hvS, if_true], fun q hq y hy => ?_, fun q hq q' hq' hne => ?_,
      fun q hq => ?_, ?_, ?_⟩
    · rw [(H.rcA_sender hq).2.1]; exact H.decNode_cp q.1
    · simp only at hy ⊢
      have hyS : y ∈ (cAD pr).S v := by
        rw [hS]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨q.1, (H.rcA_sender hq).1,
          by rwa [← H.out_cAD]⟩)
      have hyw : y ∈ (cAD pr).S q.1 := by rwa [← H.out_eq]
      show ((cpOf X pr v).srec y).toL = (cpOf X pr q.1).recs y
      rw [H.recs_S q.1 y hyw]
      simp only [cpOf, hyS, if_true]
      exact BW.toL_ofList _ _
    · show Disjoint ((cpOf X pr q.1).out q.1) ((cpOf X pr q'.1).out q'.1)
      rw [H.out_cAD, H.out_cAD]
      exact hdisj _ (H.rcA_sender hq).1 _ (H.rcA_sender hq').1 hne
    · show v ∉ (cpOf X pr q.1).out q.1
      rw [H.out_cAD]
      exact hnot _ (H.rcA_sender hq).1
    · show (cAD pr).S v = _
      rw [hS, H.biUnion_out]
    · obtain ⟨vw, hvw, hA, hrestr, -, -⟩ := view_true_agree H.hP ((cAD pr).S v)
        (cpOf X pr v).recs (fun y hy => H.recs_S v y hy)
      have hrr : restr (grS ((cAD pr).S v) vw.2.1) ((cAD pr).S v) =
          restr (gr x (primData pr).2.1) ((cAD pr).S v) := by
        unfold grS; rw [restr_restr _ subset_rfl, hrestr]
      refine ⟨vw, hvw, (isTreeOn_congr hrr).2 htree, (isLC_congr rfl hrr subset_rfl v).2 hlc,
        ?_, ?_⟩
      · show Fr (frame vw.1) (grS ((cAD pr).S v) vw.2.1) (ℓ0 x) ((cAD pr).S v) =
          ↑(insert {v} ((rcAz (zz pr (cpOf X pr)) v).image fun q => (cpOf X pr q.1).out q.1))
        rw [fr_congr (F := frame vw.1) (F' := frame (primData pr).1) rfl hrr, hfr, H.image_out]
      · intro q hq
        have := hmass q.1 q.2.1 (H.rcA_sender hq).2.2
        rw [massOf_frame] at this
        exact this

end Hyp2

end PaperII.Batch7.Proofs.TreePart
