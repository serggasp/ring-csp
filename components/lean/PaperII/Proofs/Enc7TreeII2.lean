import PaperII.Proofs.Enc7TreeII1

/-! `enc:tree-part` (ii), existence: the computed fields of `(𝔣, T)` (copies, records, the
canonical assembly data, stored records, local free counts) and their domains. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

variable {x : RedInput} {C : ℕ}

/-- The canonical assembly data of the primary fields. -/
noncomputable abbrev cAD (pr : Fin (nV x) → Prim x C) : AsmData (nV x) :=
  canon (frame (primData pr).1) (gr x (primData pr).2.1) (ℓ0 x) (Be x)

/-- **The computed fields of `(𝔣, T)`**. -/
noncomputable def cpOf (X : Expo.Cand (nV x)) (pr : Fin (nV x) → Prim x C) (v : Fin (nV x)) :
    Comp x C where
  copy := (inEdge x v).map fun e =>
    BW.ofList (payWord C e (pr (ends x e).1).own) (payWord_le_Wc _ _)
  rcd := BW.ofList (trueRec pr v) (recWord_le _ _)
  act := (cAD pr).act v
  S := (cAD pr).S v
  srec := fun z => if z ∈ (cAD pr).S v then BW.ofList (trueRec pr z) (recWord_le _ _) else BW.nil _
  ptr := ((cAD pr).ptr v).map fun q => (q.1, ⟨min q.2 (Kmax x), by omega⟩)
  Fv := ⟨min (if v ∈ X.hosts then Expo.Floc (frame (primData pr).1) (gr x (primData pr).2.1)
      (Be x) (D x C) (Expo.pieceOf (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) v)
      else 0) (D x C * Be x), by omega⟩

/-- The hypotheses of (ii) on the primary fields. -/
structure Hyp2 (X : Expo.Cand (nV x)) (pr : Fin (nV x) → Prim x C) : Prop where
  hX : X ∈ candSet x C
  hE : X.E (Be x) (D x C)
  hP : ∀ v, PrimShape v (pr v)
  hST : (primData pr).2.1 ∈ STC x
  hXeq : X = Xof (primData pr).1 (primData pr).2.1
  hPin : PinCons (primData pr).1 (primData pr).2.1
  hcodes : ∀ e ∉ (primData pr).2.1, ∀ cd, (primData pr).2.2 e = some cd →
    cd.1.check (wν x) (νF x C (primData pr).1 (primData pr).2.1 e (ends x e).1) ∧
    cd.1.check (wν x) (νF x C (primData pr).1 (primData pr).2.1 e (ends x e).2)

variable {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C}

namespace Hyp2

variable (H : Hyp2 X pr)
include H

lemma tree : (gr x (primData pr).2.1).IsTree := by
  have := H.hST
  simp only [STC, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this.2.1

lemma h0 : H0 (frame (primData pr).1) (gr x (primData pr).2.1) :=
  ⟨H.tree, fun _ => by simp [frame]⟩

lemma agree : X.AgreeCore (extData (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) 0) := by
  have hX := H.hXeq
  refine ⟨?_, fun h hh => ?_, ?_⟩
  · conv_lhs => rw [hX]
    rfl
  · have hh' : h ∈ (extData (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) (D x C)).hosts := by
      have := hh; rw [hX] at this; exact this
    constructor
    · conv_lhs => rw [hX]
      simp only [Xof, normC]; rw [if_pos hh']; rfl
    · conv_lhs => rw [hX]
      simp only [Xof, normC]; rw [decide_eq_true hh', Bool.true_and]; rfl
  · conv_lhs => rw [hX]
    rfl

lemma asm_facts :
    Conds (frame (primData pr).1) (gr x (primData pr).2.1) (ℓ0 x) (Be x) X (cAD pr) ∧
    (∀ v, (cAD pr).out v = (cAD pr).S v ∧
      ((∃ Q, IsHost (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) Q v) →
        (cAD pr).out v = pieceOf (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) v)) ∧
    (∀ v p k, (cAD pr).ptr v = some (p, k) →
      2 * ((cAD pr).out v).card ≤ ((cAD pr).S p).card ∧ ((cAD pr).S p).card < 2 ^ (k + 1) ∧
      (Γ x).dist p v < 2 ^ (k + 1)) := by
  have hA := Assembly.encAssemblyFixedM (nV x) (frame (primData pr).1) (Γ x)
    (gr x (primData pr).2.1) (Be x) (ℓ0 x) X (gammaHyp _) Be_pos' ℓ0_pos (gr_le_Γ _) H.hE.1
    H.hE.2.1 (candSet_spec H.hX).1.2.2.1
  obtain ⟨huniq, hdesc, -, -, -, -, -, hd, -⟩ := hA.2 H.tree H.agree
  refine ⟨(huniq _).2 rfl, fun v => ⟨(hdesc v).1, (hdesc v).2.1⟩, fun v p k h => ?_⟩
  obtain ⟨d1, d2, -, d4⟩ := hd v p k h
  rw [massOf_frame, massOf_frame] at d1
  rw [massOf_frame] at d2
  exact ⟨d1, d2, d4 (fun _ => by simp [frame])⟩

lemma hosts_iff (v : Fin (nV x)) :
    v ∈ X.hosts ↔ ∃ Q, IsHost (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) Q v := by
  rw [H.agree.1]; simp [extData]

lemma k_le {v p : Fin (nV x)} {k : ℕ} (h : (cAD pr).ptr v = some (p, k)) : k ≤ Kmax x := by
  have h3 := ((H.asm_facts.1.1 v).2.2 p k h).2.2
  exact Nat.le_log_of_pow_le (by norm_num) h3

lemma ptr_map (v : Fin (nV x)) :
    (cpOf X pr v).ptr.map (fun q => (q.1, (q.2 : ℕ))) = (cAD pr).ptr v := by
  simp only [cpOf, Option.map_map]
  rcases hq : (cAD pr).ptr v with _ | ⟨p, k⟩
  · rfl
  · simp only [Option.map_some, Function.comp]
    rw [Nat.min_eq_left (H.k_le hq)]

lemma ptr_iff {v p : Fin (nV x)} {kk : Fin (Kmax x + 1)} :
    (cpOf X pr v).ptr = some (p, kk) ↔ (cAD pr).ptr v = some (p, (kk : ℕ)) := by
  rw [← H.ptr_map v]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    rcases hq : (cpOf X pr v).ptr with _ | ⟨p', kk'⟩
    · rw [hq] at h; cases h
    · rw [hq] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1, Fin.ext h.2]

lemma out_eq (v : Fin (nV x)) : (cpOf X pr v).out v = (cAD pr).S v := by
  rw [← (H.asm_facts.2.1 v).1]
  by_cases h : (cAD pr).act v = true <;> simp [Comp.out, AsmData.out, cpOf, h]

lemma recs_S (v z : Fin (nV x)) (hz : z ∈ (cAD pr).S v) :
    (cpOf X pr v).recs z = trueRec pr z := by
  simp only [Comp.recs, cpOf, hz, if_true]
  exact BW.toL_ofList _ _

lemma recs_notS (v z : Fin (nV x)) (hz : z ∉ (cAD pr).S v) : (cpOf X pr v).recs z = [] := by
  simp only [Comp.recs, cpOf, hz, if_false, BW.toL_nil]

lemma piece_card_le {P : Finset (Fin (nV x))}
    (hP : IsPiece (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) P) : P.card ≤ Be x := by
  rcases hP with ⟨-, hm⟩ | ⟨S, c, -, -, -, rfl⟩
  · rwa [massOf_frame] at hm
  · simp only [Finset.card_singleton]; exact Be_pos' (x := x)

lemma floc_le (v : Fin (nV x)) :
    Expo.Floc (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) (D x C)
      (Expo.pieceOf (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) v) ≤ D x C * Be x := by
  have hc := H.piece_card_le (pieceOf_spec H.h0 _ v).1
  unfold Floc
  calc _ ≤ ∑ _j ∈ Finset.Icc 1 (D x C), Be x := Finset.sum_le_sum (fun j _ =>
        ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans hc)
    _ = D x C * Be x := by simp

lemma Fv_eq (v : Fin (nV x)) :
    ((cpOf X pr v).Fv : ℕ) = if v ∈ X.hosts then Expo.Floc (frame (primData pr).1)
      (gr x (primData pr).2.1) (Be x) (D x C)
      (Expo.pieceOf (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) v) else 0 := by
  simp only [cpOf]
  apply Nat.min_eq_left
  split_ifs
  · exact H.floc_le v
  · exact Nat.zero_le _

lemma out_card_le (v : Fin (nV x)) : ((cAD pr).out v).card ≤ Be x := by
  by_cases hv : v ∈ X.hosts
  · rw [(H.asm_facts.2.1 v).2 ((H.hosts_iff v).1 hv)]
    exact H.piece_card_le (pieceOf_spec H.h0 _ v).1
  · have hne := (H.asm_facts.1.2.1 v).2 hv
    obtain ⟨⟨p, k⟩, hq⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨d1, d2, -⟩ := H.asm_facts.2.2 v p k hq
    have hk := ((H.asm_facts.1.1 v).2.2 p k hq).2.2
    have : ((cAD pr).out v).card < 2 ^ k := by
      have : 2 * ((cAD pr).out v).card < 2 * 2 ^ k := by rw [← pow_succ']; omega
      omega
    omega

lemma restr_Γ_mono (T : Finset (Fin (M1 x))) (S : Finset (Fin (nV x))) :
    restr (gr x T) S ≤ restr (Γ x) S := by
  intro u v h
  rw [restr_adj] at h ⊢
  exact ⟨gr_le_Γ T h.1, h.2⟩

/-- The computed fields of `(𝔣, T)` lie in their domains. -/
theorem compShape (v : Fin (nV x)) : CompShape v (cpOf X pr v) := by
  obtain ⟨hwf, hA1, hA2, hA3, -, -⟩ := H.asm_facts.1
  refine ⟨fun h => by simp [cpOf, h], (hwf v).1, ?_, ?_, (hwf v).2.1, ?_, ?_⟩
  · show ((cAD pr).S v).card ≤ Be x
    rw [← (H.asm_facts.2.1 v).1]; exact H.out_card_le v
  · show ∀ a ∈ (cAD pr).S v, ∀ b ∈ (cAD pr).S v, (restr (Γ x) ((cAD pr).S v)).Reachable a b
    by_cases ha : (cAD pr).act v = true
    · obtain ⟨-, -, -, htree, -⟩ := hA3 v ha
      intro a hav b hb
      exact (htree.1.2 a hav b hb).mono (H.restr_Γ_mono _ _)
    · rw [(hA2 v (by simpa using ha)).1]
      intro a hav b hb
      rw [Finset.mem_singleton] at hav hb
      rw [hav, hb]
  · intro z hz
    simp only [cpOf] at hz ⊢
    rw [if_neg hz]
  · intro p kk h
    have h' := H.ptr_iff.1 h
    obtain ⟨a, b, -⟩ := (hwf v).2.2 p kk h'
    obtain ⟨d1, d2, d3⟩ := H.asm_facts.2.2 v p kk h'
    refine ⟨a, b, by rw [SimpleGraph.dist_comm]; exact d3, ?_⟩
    rw [H.out_eq v, ← (H.asm_facts.2.1 v).1]
    have : 2 * ((cAD pr).out v).card < 2 * 2 ^ (kk : ℕ) := by rw [← pow_succ']; omega
    omega

end Hyp2

end PaperII.Batch7.Proofs.TreePart
