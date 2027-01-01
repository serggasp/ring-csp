import PaperII.Proofs.Enc8BijGMainO12

/-! `enc:bijection` (Part G), vertex part, onto: **the fields at the embedded vertices are those of
the encoding.** In the setting `OSet`, the primary fields at `emb y` are `primD y` of the data read
off the term (`primE`), and the computed fields are `compD y` (`cp_E`): the copy is the received
*edge* payload (`edgeIn_gen`), the record is the record word (`rcd_true`), the active bit, the
stored set and the pointer are those of the canonical assembly data (`act_E`, `S_E`, `ptr_E`), the
stored records are the record words on the stored set (`good_all`), and `F_z` is `F_loc` of the
piece at a host ((C7), `c7F_vpD`) and `0` elsewhere ((C5)). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

lemma compG_ext {c c' : CompG b} (h1 : c.copy = c'.copy) (h2 : c.rcd = c'.rcd) (h3 : c.act = c'.act)
    (h4 : c.S = c'.S) (h5 : c.srec = c'.srec) (h6 : c.ptr = c'.ptr) (h7 : c.Fv = c'.Fv) : c = c' := by
  cases c; cases c'; simp_all

variable {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

attribute [local irreducible] cpE prE

variable {t : (Lsys b S X).Term}

set_option maxHeartbeats 4000000 in
/-- **The computed fields at `emb y` are `compD y`.** -/
theorem cp_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C))
    (y : Fin (CG b r).nV) :
    cpE hb hr t y = compD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y := by
  obtain ⟨hT, -, hcan⟩ := sound_E h hX hE
  have hXeq := X_eq_XN h hX hE
  have hcuts := congrArg Expo.Cand.cuts hXeq
  have hsh := (shapeE h y).2
  obtain ⟨-, nb, -, c⟩ := chkE h y
  apply compG_ext
  · -- the copy
    cases hs : incSlot (emb hb hr y) with
    | none =>
      rw [hsh.1 hs]
      simp only [compD, hs, Option.map_none]
    | some s =>
      have hc := c.c5copy (by rw [hs]; simp)
      have hvp : ∀ y', ∃ val, vAt (vpOf t) (emb hb hr y') = some val ∧
          val.1.1.own = (recD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y').own := by
        intro y'
        obtain ⟨val, hv, h1, -⟩ := vAt_E h y'
        exact ⟨val, hv, by rw [h1]; exact ownE' h y'⟩
      rw [edgeIn_gen (vpOf t) hvp (coresM t) h.sl hs] at hc
      cases hcp : (cpE hb hr t y).copy with
      | none => rw [hcp] at hc; cases hc
      | some w =>
        rw [hcp, Option.map_some] at hc
        simp only [compD, hs, Option.map_some, Option.some.injEq]
        apply Batch7.Proofs.TreePart.BW.ext_toL
        rw [bwOf_payWordG]
        exact Option.some.inj hc
  · exact Batch7.Proofs.TreePart.BW.ext_toL (by rw [rcd_true h y, rcd_compD])
  · exact act_E h hX hE y
  · exact S_E h hX hE y
  · funext z
    apply Batch7.Proofs.TreePart.BW.ext_toL
    rw [srec_compD, ← S_E h hX hE y]
    split_ifs with hz
    · have hz' : z ∈ (cpE hb hr t y).out (emb hb hr y) := by rw [out_eq_S h]; exact hz
      exact (good_all h y z hz').2.1
    · rw [hsh.2.2.2.2.2.1 z hz]; rfl
  · exact ptr_E h hX hE y
  · apply Fin.ext
    show ((cpE hb hr t y).Fv : ℕ) = min (FvY hb hr (fE hb hr t) (TE hb hr t) y) (DG x C * (params x).Be)
    by_cases hz : emb hb hr y ∈ X.hosts
    · obtain ⟨hpc, hy⟩ := AE_S_host h hX hE hz
      obtain ⟨vw, hvw, hag⟩ := view_E h y
      have hpcA : (asmA hb hr (fE hb hr t) (TE hb hr t)).S y =
          pieceOf (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) (params x).Be y := by
        rw [← hcan]; exact hpc
      rw [hcan] at hag
      have hzN : emb hb hr y ∈ (XN hb hr (fE hb hr t) (TE hb hr t)).hosts := by rw [← hXeq]; exact hz
      have hF := c7F_vpD (tc := tcE hb hr t) hT y hzN hag hpcA
      simp only at hF
      obtain ⟨vw0, hvw0, -, -, -, -, -, -, -, -, hFv, -⟩ := c.c7 hz
      have hout : (cpE hb hr t y).out (emb hb hr y) =
          (compD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y).out (emb hb hr y) := by
        rw [out_compD hT, out_eq_S h, ← sm_S h, hcan]
      rw [hout] at hvw0 hFv
      rw [← sm_S h, hcan, ← out_compD (tc := tcE hb hr t) hT] at hvw
      rw [hvw] at hvw0
      have hvv : vw = vw0 := Option.some.inj hvw0
      subst hvv
      rw [hFv, termsAtN_congr hcuts, ← hF]
      show _ = ((compD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y).Fv : ℕ)
      rfl
    · rw [c.c5F hz]
      have hn : ¬ HostY hb hr (fE hb hr t) (TE hb hr t) y := by
        intro hy
        apply hz
        rw [hXeq]
        exact (asmData_host_iff y).2 hy
      unfold FvY
      rw [if_neg hn]
      simp

/-- **The primary fields at `emb y` are `primD y`.** -/
theorem pr_E (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    prE hb hr t y = primD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y :=
  (primE h y).symm

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.cp_E
