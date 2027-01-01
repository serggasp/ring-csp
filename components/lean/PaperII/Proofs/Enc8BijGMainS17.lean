import PaperII.Proofs.Enc8BijGMainS16

/-! `enc:bijection` (Part G), vertex part: **(C5)-(C7) at an embedded vertex of the encoded vertex
part.** With the neighbours at the slots, the incoming edge payload `edgeIn` and the received
assembly payloads `inA` of `vpD`, the local value `(primD y, compD y)` at `emb y` passes
`VChecks567G` for the candidate `XN 𝔣 T` (`vchecks567_vpD`): (C5) by `c5_vpD`, (C6) by `c6_vpD`
and (C7) by `c7a_vpD`, `c7c_vpD`, `c7F_vpD` and `c7code_vpD`. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

set_option maxHeartbeats 1600000 in
/-- **(C5)-(C7) at an embedded vertex of the encoded vertex part.** -/
theorem vchecks567_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (hpcons : CopyData.PinCons 𝔣 T)
    (hvv : ∀ e (h : e ∉ T),
      (tc e h).check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e ((CG b r).ends e).1) ∧
      (tc e h).check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e ((CG b r).ends e).2))
    (cr : Fin (keyData x C).n → TaskCore x C) (hcr : ∀ w, (cr w).sl = fun i => r i w)
    (y : Fin (CG b r).nV) (nb : ESlot → Option (PV x C b))
    (hnb : ∀ s ∈ slotsOf b (emb hb hr y), nb s = nbE hb hr y s) :
    VChecks567G b (XN hb hr 𝔣 T) (emb hb hr y) (primD hb hr 𝔣 T tc y) (compD hb hr 𝔣 T tc y) nb
      (edgeIn (vpD hb hr 𝔣 T tc) cr (emb hb hr y)) (inA (vpD hb hr 𝔣 T tc) (emb hb hr y)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := c5_vpD hc hT cr hcr y nb hnb
  refine ⟨h1, h2, h3, h4, h5, h6, c6_vpD hc hT y, fun hz => ?_⟩
  obtain ⟨vw, hvw, hag, -, hpc, hm, hex, hreach, hcut, hcutp⟩ := c7a_vpD hc hT y hz
  obtain ⟨k1, k2, k3⟩ := c7c_vpD (tc := tc) hT hpcons y hz hag hpc
  exact ⟨vw, hvw, hm, hex, hreach, hcut, hcutp, k1, k2, k3, c7F_vpD hT y hz hag hpc,
    c7code_vpD hc hT hvv y hz hvw hpc⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.vchecks567_vpD
