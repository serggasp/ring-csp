import PaperII.Proofs.Enc7TreePartI

/-! `enc:tree-part` (ii), first part: bounded words, lengths of payloads and records, and the
uniqueness of the computed fields. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

/-! ### Bounded words -/

/-- A word of length at most `m` as a bounded word. -/
def BW.ofList {m : ℕ} (l : List Bool) (h : l.length ≤ m) : BW m :=
  ⟨⟨l.length, by omega⟩, l.get⟩

lemma BW.toL_ofList {m : ℕ} (l : List Bool) (h : l.length ≤ m) : (BW.ofList l h).toL = l := by
  unfold BW.ofList BW.toL
  exact List.ofFn_get l

lemma BW.ext_toL {m : ℕ} {w w' : BW m} (h : w.toL = w'.toL) : w = w' := by
  obtain ⟨⟨l, hl⟩, b⟩ := w
  obtain ⟨⟨l', hl'⟩, b'⟩ := w'
  unfold BW.toL at h
  simp only at h
  have hll : l = l' := by simpa using congrArg List.length h
  subst hll
  have := List.ofFn_injective h
  subst this
  rfl

lemma BW.toL_nil (m : ℕ) : (BW.nil m).toL = [] := rfl

variable {x : RedInput} {C : ℕ}

/-! ### Lengths -/

lemma codeWord_le_codeMax (c : CodeT x) : (codeWord (wν x) c.val).length ≤ codeMax x := by
  obtain ⟨h1, h2, h3⟩ := codeSet_spec c.mem
  unfold codeWord codeMax lν
  simp only [List.length_append, natBits_length, List.length_cons, h3, Codes.Code.sumLen,
    Codes.Code.rho']
  split_ifs <;> omega

lemma codePart_le (ei : EInfo x C) : (codePart ei).length ≤ codeMax x := by
  unfold codePart
  split_ifs
  · simp
  · rcases ei.code with _ | c
    · simp
    · exact codeWord_le_codeMax c

lemma payWord_le_Wc (e : Fin (M1 x)) (ei : EInfo x C) : (payWord C e ei).length ≤ Wc x C := by
  have := codePart_le ei
  unfold payWord Wc
  split_ifs
  · simp only [List.length_append, natBits_length, List.length_cons, List.length_nil]; omega
  · simp only [List.length_cons]; omega

lemma entry_le (e : Fin (M1 x)) (ei : EInfo x C) (pb : Bool) :
    (entry e ei pb).length ≤ dB x C + 3 + (1 + codeMax x) := by
  have := codePart_le ei
  unfold entry
  split_ifs <;> simp only [List.length_cons, List.length_append, natBits_length,
    List.length_nil] <;> omega

lemma recWord_le (y : Fin (nV x)) (d : RecD x C) : (recWord C y d).length ≤ rmax x C := by
  unfold recWord
  have hpiece : ∀ e ∈ edgesAt x y, ((if desEdge x y = some e then entry e d.own d.own.b
      else if inEdge x y = some e then (d.inc.map fun ei => entry e ei (!ei.b)).getD []
      else [])).length ≤ dB x C + 3 + (1 + codeMax x) := by
    intro e _
    split_ifs
    · exact entry_le _ _ _
    · rcases d.inc with _ | ei
      · simp
      · exact entry_le _ _ _
    · simp
  have hfl : ((edgesAt x y).flatMap fun e => (if desEdge x y = some e then entry e d.own d.own.b
      else if inEdge x y = some e then (d.inc.map fun ei => entry e ei (!ei.b)).getD []
      else [])).length ≤ 3 * (dB x C + 3 + (1 + codeMax x)) := by
    rw [List.length_flatMap]
    calc _ ≤ ((edgesAt x y).map fun _ => dB x C + 3 + (1 + codeMax x)).sum :=
          List.sum_le_sum (fun e he => hpiece e he)
      _ = (edgesAt x y).length * (dB x C + 3 + (1 + codeMax x)) := by simp
      _ ≤ 3 * (dB x C + 3 + (1 + codeMax x)) :=
          Nat.mul_le_mul_right _ (edgesAt_length y)
  rw [List.length_append]
  unfold rmax r0
  split_ifs
  · simp only [List.length_append, natBits_length]; omega
  · simp only [List.length_nil]; omega

/-! ### Uniqueness and description of the computed fields -/

lemma comp_ext {c c' : Comp x C} (h1 : c.copy = c'.copy) (h2 : c.rcd = c'.rcd) (h3 : c.act = c'.act)
    (h4 : c.S = c'.S) (h5 : c.srec = c'.srec) (h6 : c.ptr = c'.ptr) (h7 : c.Fv = c'.Fv) : c = c' := by
  cases c; cases c'; simp_all

variable {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C}

lemma mem_out_of_mem_S {cp : Fin (nV x) → Comp x C} (hV : Pass X pr cp) {v z : Fin (nV x)}
    (hz : z ∈ (cp v).S) : z ∈ (cp v).out v := by
  unfold Comp.out
  split_ifs with ha
  · exact hz
  · rw [((hV v).a2 (by simpa using ha)).1] at hz; exact hz

/-- The computed fields passing (C5)-(C7) are the canonical assembly data and `F_h = F_loc(Π_h)`
at hosts, `0` elsewhere. -/
theorem good_descr (hX : X ∈ candSet x C) (hE : X.E (Be x) (D x C)) {cp : Fin (nV x) → Comp x C}
    (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp)
    (v : Fin (nV x)) :
    let ad := canon (frame (primData pr).1) (gr x (primData pr).2.1) (ℓ0 x) (Be x)
    (cp v).act = ad.act v ∧ (cp v).S = ad.S v ∧
      (cp v).ptr.map (fun q => (q.1, (q.2 : ℕ))) = ad.ptr v ∧
      ((cp v).Fv : ℕ) = if v ∈ X.hosts then Expo.Floc (frame (primData pr).1)
        (gr x (primData pr).2.1) (Be x) (D x C)
        (Expo.pieceOf (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) v) else 0 := by
  intro ad
  obtain ⟨-, -, hcan, -⟩ := sound_core hX hE hP hC hV
  refine ⟨congrArg (fun A => A.act v) hcan, congrArg (fun A => A.S v) hcan,
    congrArg (fun A => A.ptr v) hcan, ?_⟩
  split_ifs with hh
  · exact (c7_global hX hE hP hC hV hh).2.2.2.1
  · exact (hV v).c5F hh

/-- **Uniqueness** of the computed fields passing (C5)-(C7). -/
theorem good_unique (hX : X ∈ candSet x C) (hE : X.E (Be x) (D x C))
    (hP : ∀ v, PrimShape v (pr v)) {cp cp' : Fin (nV x) → Comp x C}
    (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp)
    (hC' : ∀ v, CompShape v (cp' v)) (hV' : Pass X pr cp') : cp = cp' := by
  funext v
  obtain ⟨a1, a2, a3, a4⟩ := good_descr hX hE hP hC hV v
  obtain ⟨b1, b2, b3, b4⟩ := good_descr hX hE hP hC' hV' v
  apply comp_ext
  · cases hi : inEdge x v with
    | none => rw [(hC v).1 hi, (hC' v).1 hi]
    | some e =>
      have h1 := (hV v).c5copy e hi
      have h2 := (hV' v).c5copy e hi
      rw [rcEz_eq _ hi] at h1 h2
      rcases hc : (cp v).copy with _ | w <;> rcases hc' : (cp' v).copy with _ | w' <;>
        rw [hc] at h1 <;> rw [hc'] at h2 <;> simp at h1 h2
      rw [BW.ext_toL (h1.trans h2.symm)]
  · exact BW.ext_toL ((rcd_true hP hV v).trans (rcd_true hP hV' v).symm)
  · exact a1.trans b1.symm
  · exact a2.trans b2.symm
  · funext z
    have hS : (cp v).S = (cp' v).S := a2.trans b2.symm
    by_cases hz : z ∈ (cp v).S
    · have e1 := recs_true hP hC hV v z (mem_out_of_mem_S hV hz)
      have e2 := recs_true hP hC' hV' v z (mem_out_of_mem_S hV' (hS ▸ hz))
      exact BW.ext_toL (e1.trans e2.symm)
    · rw [(hC v).2.2.2.2.2.1 z hz, (hC' v).2.2.2.2.2.1 z (hS ▸ hz)]
  · have := a3.trans b3.symm
    exact Option.map_injective (fun q q' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)) this
  · exact Fin.ext (a4.trans b4.symm)

end PaperII.Batch7.Proofs.TreePart
