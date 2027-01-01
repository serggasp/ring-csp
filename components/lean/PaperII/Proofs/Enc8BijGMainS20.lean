import PaperII.Proofs.Enc8BijGMainS19
import PaperII.Proofs.Enc8BijGMainO04
import PaperII.Proofs.Enc8BijGMainK3

/-! `enc:bijection` (Part G), vertex part, soundness: **the checks at the port cells of the encoded
term.** The vertex of a port cell `q` is a permanent port `emb y` of `Γ(𝔟,𝔯)`, its value in the
encoded vertex part is `(primD y, compD y)` (`pxD_val`), and with the neighbours read by the port
cell (`nbP_eq`, the *copy* payload of the task cell, `rcv_copy`), the incoming *edge* payload
(`rcE_port`) and the assembly payloads (`rcA_port`) it passes (C1), (C2) (`primD_checks12`) and
(C5)-(C7) (`vchecks567_vpD`) (`portChk_vpD`). With `vertChk_vpD`, `conChk_vpD` and `testChk_vpD`
this gives the soundness part of `VertSO` (`vert_sound`), so `VertSO` reduces to its onto part
(`vertSO_of_onto`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

set_option maxHeartbeats 4000000 in
/-- **The checks at a port cell of the encoded term.** -/
theorem portChk_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (hpcons : CopyData.PinCons 𝔣 T) (hA : 𝔣.Allowed) (hD : 𝔣.Dir)
    (hvv : ∀ e (h : e ∉ T),
      (tc e h).check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e ((CG b r).ends e).1) ∧
      (tc e h).check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e ((CG b r).ends e).2))
    {τ' : TrialTerm (keyData x C) (params x) S} (hτ : τ'.r = r) (q : Fin (2 * (keyData x C).r')) :
    let t := tD hb 𝔣 T tc hr τ'
    ChkM b S (XN hb hr 𝔣 T) (.inr (.inl q)) (t (.inr (.inl q))) (rcvM t (.inr (.inl q))) := by
  intro t
  have hCS := cSh_of (hb := hb) (hr := hr) (𝔣 := 𝔣) (tc := tc) hT
  have hPres : ∀ w, Pres hb hr (vsD hb hr 𝔣 T tc w) := fun w => pres_vsD hc hCS w
  have hsl : ∀ w, (coresM t w).sl = fun i => r i w := fun w => by
    show (fun i => τ'.r i w) = _; rw [hτ]
  have hvp : vpOf t = vpD hb hr 𝔣 T tc := rfl
  simp only [ChkM]
  split
  · rename_i zz hpv
    obtain ⟨y, hy, h1, h2, hw⟩ := pxD_val hc hCS zz
    have hval : ((t (.inr (.inl q)) : PX b q) zz).1 = (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) := hw
    have e1 := rcE_port t q zz
    have e2 := rcA_port t q zz
    obtain ⟨z, hk, hzq⟩ := zz
    simp only at hy hval e1 e2 ⊢
    subst hy
    rw [hval]
    refine ⟨primD_checks12 hb hr hc hA hD y, ?_⟩
    set v := (CG b r).task y with hv
    have htk : pTask (emb hb hr y) = v := pTask_emb hb hr y
    have h' : pA (emb hb hr y) < 2 * (keyData x C).r' := by rw [hzq]; exact q.2
    have hq : q = ⟨pA (emb hb hr y), h'⟩ := Fin.ext hzq.symm
    have c567 := vchecks567_vpD hc hT hpcons hvv (coresM t) hsl y
      (nbP (emb hb hr y) (rcvM t (.inr (.inl q)) (.copy (pTask (emb hb hr y))))) (fun s hs => by
        rw [← nbP_eq hb hr h1 h2 hv.symm (hPres v) s hs]
        cases s with
        | nextC =>
          simp only [nbP]
          split_ifs with hl
          · rw [htk] at hl ⊢
            rw [hq, rcv_copy t hk h' hl]
            rfl
          · rfl
        | _ => rfl)
    rw [hvp] at e1 e2
    rw [← e1, ← e2] at c567
    exact c567
  · trivial

variable {B : ℕ}

/-- **Soundness of the vertex checks** for the canonical encoding `encV hb` (the first part of
`VertSO x C b B hb`): for a vertex datum meeting `VCond` and `VValid` and a trial term of the same
record, the term of `ℒ_{𝔟,F,𝔛}` assembled from the encoded candidate and vertex part passes the
vertex checks `VOk`, under the hypotheses `x.Hyp B C` of the reduction. -/
theorem vert_sound (hb : b ∈ extBranches (keyData x C) (params x)) (hH : x.Hyp B C) :
    ∀ d : VertD x C b, VCond d → VValid d →
      ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = d.r →
        VOk (encV hb d).1
          (asmM (S := rowsOf (P := params x) b) (encV hb d).1 (encT b hb τ') (encV hb d).2) := by
  intro d hV hv τ' hτ
  obtain ⟨hr, hA, hD, hT, hpc, hc⟩ := hV
  rw [encV_eq hb d hr]
  exact ⟨fun v => vertChk_vpD hc hT hpc hA hD hv.2 hτ v,
    fun p => portChk_vpD hc hT hpc hA hD hv.2 hτ p,
    fun c => conChk_vpD hc hT hH hv.1 τ' c,
    fun u => testChk_vpD hc hT τ' u⟩

/-- `VertSO` reduces to its onto part. -/
theorem vertSO_of_onto (hb : b ∈ extBranches (keyData x C) (params x))
    (hO : x.Hyp B C → ∀ r ∈ recs (P := params x) b, ∀ X ∈ candSetG x C b, X.E (params x).Be (DG x C) →
      ∀ vp : VP b, ∀ τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b), τ'.r = r →
        VOk X (asmM (S := rowsOf (P := params x) b) X (encT b hb τ') vp) →
        ∃ d, d.r = r ∧ VCond d ∧ VValid d ∧ encV hb d = (X, vp)) :
    VertSO x C b B hb :=
  fun hH => ⟨vert_sound hb hH, hO hH⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.portChk_vpD
#print axioms PaperII.Batch8.G.BijG.vert_sound
#print axioms PaperII.Batch8.G.BijG.vertSO_of_onto
