import PaperII.Proofs.Enc8BijGMainO09

/-! `enc:bijection` (Part G), vertex part, onto: **the soundness core** (as `sound_core` of Part F).
By (A1)-(A4) for the assembly data of a term (`conds_E`) and `enc:assembly-fixed`, the edge set
`TE t` read off the primary fields is a spanning tree containing the copy edges, the pulled-back
candidate agrees with the exterior data of `(fE t, TE t)` in hosts, masses, flags and cut edges, and
the assembly data are the canonical ones `asmA` (`sound_E`). Hence the active bits, the stored sets
and the pointers at the embedded vertices are those of `compD` (`act_E`, `S_E`, `ptr_E`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

attribute [local irreducible] cpE prE

variable {t : (Lsys b S X).Term}

/-- **Soundness core**: `TE t` is a spanning tree containing the copy edges, `XP X` agrees with the
exterior data of `(fE t, TE t)`, and the assembly data of the term are canonical. -/
theorem sound_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    TE hb hr t ∈ CopyData.STC (CG b r) ∧
    (XP hb hr X).AgreeCore (Expo.extData (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be 0) ∧
    AE hb hr t = asmA hb hr (fE hb hr t) (TE hb hr t) := by
  have hcond := conds_E h hX hE
  have hXE := XP_E h hX hE
  have hcuts : ∀ e ∈ (XP hb hr X).cuts, e.u < e.v := by
    intro e he
    have := (candSetG_nf hX).1.2.2.1 _ (mem_XP_cuts.1 he)
    simp only [Tr.cutMap, embO_apply] at this
    exact (emb_lt_iff (hb := hb) (hr := hr)).1 this
  have hA := Assembly.encAssemblyFixedM (CG b r).nV (frD hb hr (fE hb hr t)) (CG.Gam (CG b r))
    ((CG b r).gr (TE hb hr t)) (params x).Be 1 (XP hb hr X) (gammaHyp_frD hb hr _) (Be_pos' x) le_rfl
    (CG.gr_le_gam _ _) hXE.1 hXE.2.1 hcuts
  obtain ⟨ht, hag⟩ := hA.1.1 ⟨_, hcond⟩
  obtain ⟨huniq, -⟩ := hA.2 ht hag
  have hcan := (huniq (AE hb hr t)).1 hcond
  refine ⟨?_, hag, by rw [hcan, asmA_eq]⟩
  simp only [CopyData.STC, mem_filter, mem_univ, true_and]
  refine ⟨fun e he => ?_, ht, Enc8RecId.card_of_tree (items_ne' hb hr) _ ht⟩
  simp only [CopyData.copyEdges, mem_filter, mem_univ, true_and] at he
  exact copy_TOf _ he

lemma act_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    (a : Fin (CG b r).nV) :
    (cpE hb hr t a).act = (asmA hb hr (fE hb hr t) (TE hb hr t)).act a := by
  rw [← (sound_E h hX hE).2.2]; rfl

lemma S_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    (a : Fin (CG b r).nV) :
    (cpE hb hr t a).S = SD hb hr (fE hb hr t) (TE hb hr t) a := by
  rw [SD_eq, ← (sound_E h hX hE).2.2, sm_S h]

lemma ptr_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    (a : Fin (CG b r).nV) :
    (cpE hb hr t a).ptr = (compD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) a).ptr := by
  have hcan := (sound_E h hX hE).2.2
  show _ = ((asmA hb hr (fE hb hr t) (TE hb hr t)).ptr a).map _
  rw [← hcan]
  cases hp : (cpE hb hr t a).ptr with
  | none =>
    rw [(AE_ptr_none h).2 hp]; rfl
  | some q =>
    obtain ⟨p, kk⟩ := q
    obtain ⟨c, rfl⟩ := emb_of_ptr h hp
    rw [AE_ptr.2 ⟨kk, hp, rfl⟩]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    ext
    simp only
    exact (min_eq_left (Nat.lt_succ_iff.1 kk.2)).symm

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.sound_E
#print axioms PaperII.Batch8.G.BijG.ptr_E
