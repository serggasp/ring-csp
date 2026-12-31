import PaperII.Proofs.Enc8BijGMainZ01

/-! `enc:bijection` (Part G), vertex part: **the computed fields of the vertex part.** At the
potential vertex `emb y` of a vertex `y` of `Γ(𝔟,𝔯)`, the computed fields (`compA`) hold a given copy
and record word, the canonical assembly data `a_y`, `S_y`, `ptr_y` of `(𝔣, T)` (`asmA`) carried to
`V^pot(𝔟)` along the embedding, the stored records of `S_y` (the record words of its vertices) and
`F_y = F_loc(Π_y)` at a host (`FvA`). They lie in their domains (`asmData_compShape`): `S_y ∋ y`
has mass at most `B_e` and is connected in `Γ^pot(𝔟)`, and a pointer `(p, k)` has `p ≠ y`,
`1 ≤ k`, `m(out_y) < 2^k` and gives a pair of `pot_k` (`enc:assembly-fixed` (d): `m(y) ≤ m(out_y) < 2^k` and a path of
`T[S_p]` of mass less than `2^{k+1}`, carried to `Γ^pot(𝔟)`). -/

set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo
open PaperII.Batch6.CentroidsProof

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-- `F_y`: `F_loc` of the piece of a host, `0` at other vertices. -/
def FvA (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) (y : Fin (CG b r).nV) : ℕ :=
  if ∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y then
    Floc (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be (CG b r).D
      (pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y)
  else 0

/-- **The computed fields at `emb y`** for the record words `rw` of all potential vertices and the
copy `cp`: the canonical assembly data along the embedding, the stored records of `S_y`, and `F_y`. -/
def compA (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) : CompG b where
  copy := cp
  rcd := rw (emb hb hr y)
  act := (asmA hb hr 𝔣 T).act y
  S := Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y)
  srec := fun w => if w ∈ Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y) then rw w else Batch7.PF.BW.nil _
  ptr := ((asmA hb hr 𝔣 T).ptr y).map fun q =>
    (emb hb hr q.1, ⟨min q.2 (KmaxG x), Nat.lt_succ_of_le (min_le_right _ _)⟩)
  Fv := ⟨min (FvA hb hr 𝔣 T y) (DG x C * (params x).Be), Nat.lt_succ_of_le (min_le_right _ _)⟩

variable {hb hr}

lemma compA_S (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) :
    (compA hb hr 𝔣 T rw cp y).S = Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y) := by
  simp only [compA]

lemma compA_srec (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) (w : PV x C b) :
    (compA hb hr 𝔣 T rw cp y).srec w =
      if w ∈ Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y) then rw w else Batch7.PF.BW.nil _ := by
  simp only [compA]

lemma compA_copy (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) : (compA hb hr 𝔣 T rw cp y).copy = cp := by
  simp only [compA]

lemma compA_act (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) : (compA hb hr 𝔣 T rw cp y).act = (asmA hb hr 𝔣 T).act y := by
  simp only [compA]

lemma compA_rcd (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) : (compA hb hr 𝔣 T rw cp y).rcd = rw (emb hb hr y) := by
  simp only [compA]

section Facts

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r))
include hT

lemma asmA_wf (y : Fin (CG b r).nV) :
    y ∈ (asmA hb hr 𝔣 T).S y ∧ ((asmA hb hr 𝔣 T).act y = true → 2 ≤ ((asmA hb hr 𝔣 T).S y).card) ∧
      ∀ p k, (asmA hb hr 𝔣 T).ptr y = some (p, k) → p ≠ y ∧ 1 ≤ k ∧ 2 ^ k ≤ (params x).Be :=
  (asmData_facts hb hr 𝔣 hT).1.1 y

lemma asmA_k_le {y p : Fin (CG b r).nV} {k : ℕ} (h : (asmA hb hr 𝔣 T).ptr y = some (p, k)) :
    k ≤ KmaxG x :=
  Nat.le_log_of_pow_le (by norm_num) ((asmA_wf hT y).2.2 p k h).2.2

lemma asmA_out (y : Fin (CG b r).nV) : (asmA hb hr 𝔣 T).out y = (asmA hb hr 𝔣 T).S y :=
  ((asmData_facts hb hr 𝔣 hT).2.1 y).1

lemma massOf_pieceOf_le (y : Fin (CG b r).nV) :
    (frD hb hr 𝔣).massOf (pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y) ≤ (params x).Be := by
  rcases (ExpoBase.pieceOf_spec (h0_frD hb hr 𝔣 hT) (params x).Be y).1 with h | ⟨S, c, -, -, -, h⟩
  · exact h.2
  · rw [h]; simp only [Frame.massOf, sum_singleton]; exact frD_mass_le_Be hb hr 𝔣 c

lemma massOf_asmA_S_le (y : Fin (CG b r).nV) :
    (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).S y) ≤ (params x).Be := by
  rw [← asmA_out hT]
  by_cases hh : ∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y
  · rw [((asmData_facts hb hr 𝔣 hT).2.1 y).2.1 hh]; exact massOf_pieceOf_le hT y
  · obtain ⟨p, k, hp, -⟩ := ((asmData_facts hb hr 𝔣 hT).2.1 y).2.2 hh
    obtain ⟨d1, d2, -⟩ := (asmData_facts hb hr 𝔣 hT).2.2.2.2 y p k hp
    have hk := ((asmA_wf hT y).2.2 p k hp).2.2
    have : 2 * (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).out y) < 2 * 2 ^ k := by
      rw [← pow_succ']; omega
    omega

omit hT in
lemma card_le_massOf (S : Finset (Fin (CG b r).nV)) : S.card ≤ (frD hb hr 𝔣).massOf S := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun y _ => frD_mass_pos hb hr 𝔣 y

lemma FvA_le (y : Fin (CG b r).nV) : FvA hb hr 𝔣 T y ≤ DG x C * (params x).Be := by
  unfold FvA
  split_ifs
  · have hc := (card_le_massOf (hb := hb) (hr := hr) (𝔣 := 𝔣) _).trans
      (massOf_pieceOf_le (hb := hb) (hr := hr) (𝔣 := 𝔣) hT y)
    unfold Floc
    rw [DG_eq (b := b) (r := r)]
    calc _ ≤ ∑ _j ∈ Finset.Icc 1 (CG b r).D, (params x).Be := Finset.sum_le_sum (fun j _ =>
          ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans hc)
      _ = (CG b r).D * (params x).Be := by simp
  · exact Nat.zero_le _

/-- **`F_y` of the computed fields is `F_loc` of the piece at a host, `0` elsewhere.** -/
theorem asmData_Fv (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) : ((compA hb hr 𝔣 T rw cp y).Fv : ℕ) = FvA hb hr 𝔣 T y :=
  Nat.min_eq_left (FvA_le hT y)

/-- **`out` of the computed fields** is the image of `out_y`. -/
theorem asmData_out (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) :
    (compA hb hr 𝔣 T rw cp y).out (emb hb hr y) = Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).out y) := by
  unfold CompG.out Asm.AsmData.out
  by_cases h : (asmA hb hr 𝔣 T).act y = true
  · simp [compA, h]
  · simp only [compA, h, ite_false, Bool.false_eq_true]
    rw [Tr.sm_singleton]; rfl

/-- `out` of the computed fields is their set `S`. -/
theorem asmData_out_S (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) :
    (compA hb hr 𝔣 T rw cp y).out (emb hb hr y) = (compA hb hr 𝔣 T rw cp y).S := by
  rw [asmData_out hT, asmA_out hT]; rfl

/-- **The stored records** of the vertices of `out` are their record words. -/
theorem asmData_recs (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) {w : PV x C b} (hw : w ∈ (compA hb hr 𝔣 T rw cp y).out (emb hb hr y)) :
    (compA hb hr 𝔣 T rw cp y).recs w = (rw w).toL := by
  rw [asmData_out_S hT, compA_S] at hw
  unfold CompG.recs
  rw [compA_srec, if_pos hw]

/-- **The pointer of the computed fields** is the image of `ptr_y`. -/
theorem asmData_ptr (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) {p : PV x C b} {kk : Fin (KmaxG x + 1)} :
    (compA hb hr 𝔣 T rw cp y).ptr = some (p, kk) ↔
      ∃ q, (asmA hb hr 𝔣 T).ptr y = some (q, (kk : ℕ)) ∧ emb hb hr q = p := by
  simp only [compA]
  constructor
  · intro h
    rcases hq : (asmA hb hr 𝔣 T).ptr y with _ | ⟨q, k⟩
    · rw [hq] at h; cases h
    · rw [hq] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hk : (kk : ℕ) = k := by rw [← h2]; exact Nat.min_eq_left (asmA_k_le hT hq)
      exact ⟨q, by rw [hk], h1⟩
  · rintro ⟨q, hq, rfl⟩
    rw [hq]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact Fin.ext (Nat.min_eq_left (asmA_k_le hT hq))

lemma asmData_ptr_none (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) :
    (compA hb hr 𝔣 T rw cp y).ptr = none ↔ (asmA hb hr 𝔣 T).ptr y = none := by
  simp [compA]

end Facts

/-! ### Walks into `Γ^pot(𝔟)` -/

lemma potGraph_adj_of {z w : PV x C b} (h : (potGr b).Adj z w) :
    (potGraph x C b).Adj (pcode z) (pcode w) := by
  unfold potGr at h
  rw [SimpleGraph.fromRel_adj] at h
  unfold potGraph
  rw [SimpleGraph.fromRel_adj]
  have key : potAdj x C b (pcode z) (pcode w) ∨ potAdj x C b (pcode w) (pcode z) := by
    rcases h.2 with h' | h' <;> rcases h' with h'' | h'' <;> simp [h'']
  refine ⟨?_, key⟩
  rcases key with k | k
  · exact k.2.2.1
  · exact fun e => k.2.2.1 e.symm

lemma vpot_of_adj {a c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (h : (potGraph x C b).Adj a c) : a ∈ Vpot x C b := by
  unfold potGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with k | k
  · exact k.1
  · exact k.2.1

lemma vpot_of_walk {a c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (w : (potGraph x C b).Walk a c) (hw : w.length ≠ 0) :
    a ∈ Vpot x C b := by
  cases w with
  | nil => exact absurd rfl hw
  | cons h _ => exact vpot_of_adj h

variable (hb hr) in
/-- The embedding of a restricted subgraph of `T` into `Γ^pot(𝔟)` on vertex codes. -/
def homPot (T : Finset (Fin (CG b r).M1)) (S : Finset (Fin (CG b r).nV)) :
    restr ((CG b r).gr T) S →g potGraph x C b where
  toFun a := pcode (emb hb hr a)
  map_rel' {a c} h := by
    rw [restr_adj] at h
    exact potGraph_adj_of (emb_adj hb hr h.1)

lemma homPot_apply (T : Finset (Fin (CG b r).M1)) (S : Finset (Fin (CG b r).nV)) (a : Fin (CG b r).nV) :
    homPot hb hr T S a = pcode (emb hb hr a) := by
  simp only [homPot, RelHom.coeFn_mk]

variable (hb hr) in
/-- The embedding of a restricted subgraph of `T` into the restriction of `Γ^pot(𝔟)`. -/
def homRestr (T : Finset (Fin (CG b r).M1)) (S : Finset (Fin (CG b r).nV)) :
    restr ((CG b r).gr T) S →g restr (potGr b) (Tr.sm (embO hb hr) S) where
  toFun a := emb hb hr a
  map_rel' {a c} h := by
    rw [restr_adj] at h ⊢
    exact ⟨emb_adj hb hr h.1, Tr.mem_sm.2 h.2.1, Tr.mem_sm.2 h.2.2⟩

/-- **The computed fields lie in their domains** (`CompShapeG`), for a copy that is `none` at a
vertex without incoming slot. -/
theorem asmData_compShape {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    (hT : T ∈ CopyData.STC (CG b r))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    (y : Fin (CG b r).nV) (hcp : incSlot (emb hb hr y) = none → cp = none) :
    CompShapeG (emb hb hr y) (compA hb hr 𝔣 T rw cp y) := by
  have hF := asmData_facts hb hr 𝔣 hT
  obtain ⟨hwf, -, hA2, hA3, -, -⟩ := hF.1
  unfold CompShapeG
  simp only [compA_copy, compA_S, compA_act, compA_srec]
  refine ⟨hcp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Tr.mem_sm.2 (hwf y).1
  · unfold massG
    rw [Finset.sum_map]
    refine le_trans (le_of_eq ?_) (massOf_asmA_S_le (hb := hb) (hr := hr) (𝔣 := 𝔣) hT y)
    unfold Frame.massOf
    refine sum_congr rfl fun a _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, embO_apply]
    rw [pMass_emb hb hr 𝔣 a, frD_mass]
  · intro a ha a' ha'
    obtain ⟨a0, ha0, rfl⟩ := Tr.mem_sm'.1 ha
    obtain ⟨a1, ha1, rfl⟩ := Tr.mem_sm'.1 ha'
    have hreach : (restr ((CG b r).gr T) ((asmA hb hr 𝔣 T).S y)).Reachable a0 a1 := by
      by_cases hact : (asmA hb hr 𝔣 T).act y = true
      · exact (hA3 y hact).2.2.2.1.1.2 a0 ha0 a1 ha1
      · rw [(hA2 y (by simpa using hact)).1, mem_singleton] at ha0 ha1
        rw [ha0, ha1]
    exact hreach.map (homRestr hb hr T _)
  · intro h
    rw [Tr.card_sm]; exact (hwf y).2.1 h
  · intro w hw
    rw [if_neg hw]
  · intro p kk hp
    obtain ⟨q, hq, rfl⟩ := (asmData_ptr hT rw cp y).1 hp
    obtain ⟨hne, hk1, -⟩ := (hwf y).2.2 q kk hq
    obtain ⟨d1, d2, ⟨w, hwp, hws⟩⟩ := hF.2.2.2.2 y q kk hq
    have hmo : massG ((compA hb hr 𝔣 T rw cp y).out (emb hb hr y)) =
        (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).out y) := by
      rw [asmData_out hT]
      unfold massG Frame.massOf
      rw [Finset.sum_map]
      refine sum_congr rfl fun a _ => ?_
      simp only [RelEmbedding.coe_toEmbedding, embO_apply]
      rw [pMass_emb hb hr 𝔣 a, frD_mass]
    have hout : (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).out y) < 2 ^ (kk : ℕ) := by
      have : 2 * (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).out y) < 2 * 2 ^ (kk : ℕ) := by
        rw [← pow_succ']; omega
      omega
    refine ⟨fun h => hne ((emb_inj hb hr) h), hk1, ?_, hmo ▸ hout⟩
    have hmy : (frD hb hr 𝔣).mass y ≤ (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).out y) := by
      unfold Frame.massOf
      exact single_le_sum (f := (frD hb hr 𝔣).mass) (fun _ _ => Nat.zero_le _)
        (by rw [asmA_out hT]; exact (hwf y).1)
    have hpm : ∀ a, potMass (pcode (emb hb hr a)) = (frD hb hr 𝔣).mass a := by
      intro a; rw [frD_mass, ← pMass_emb hb hr 𝔣 a]; rfl
    let wp0 := w.reverse.map (homPot hb hr T ((asmA hb hr 𝔣 T).S q))
    let wp := wp0.copy (homPot_apply T _ y) (homPot_apply T _ q)
    have hlen : wp.length ≠ 0 := by
      simp only [wp, wp0, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map,
        SimpleGraph.Walk.length_reverse]
      intro h0
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
    have hf : (fun a => potMass (homPot hb hr T ((asmA hb hr 𝔣 T).S q) a)) = (frD hb hr 𝔣).mass := by
      funext a; rw [homPot_apply]; exact hpm a
    have hsum : (wp.support.map potMass).sum = ∑ z ∈ w.support.toFinset, (frD hb hr 𝔣).mass z := by
      simp only [wp, wp0, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
        SimpleGraph.Walk.support_reverse, List.map_map, List.map_reverse, List.sum_reverse]
      rw [List.sum_toFinset _ hwp.support_nodup]
      have : (potMass ∘ ⇑(homPot hb hr T ((asmA hb hr 𝔣 T).S q))) = (frD hb hr 𝔣).mass := hf
      rw [this]
    rw [potPairs, Set.mem_setOf_eq]
    refine ⟨vpot_of_walk wp hlen, ?_, ?_, wp, hsum.trans_lt hws⟩
    · exact vpot_of_walk wp.reverse (by simpa only [SimpleGraph.Walk.length_reverse] using hlen)
    · rw [hpm]
      have : 2 * (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).out y) < 2 * 2 ^ (kk : ℕ) := by
        rw [← pow_succ']; omega
      omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.asmData_compShape
#print axioms PaperII.Batch8.G.BijG.asmData_Fv
#print axioms PaperII.Batch8.G.BijG.asmData_ptr
#print axioms PaperII.Batch8.G.BijG.asmData_recs
