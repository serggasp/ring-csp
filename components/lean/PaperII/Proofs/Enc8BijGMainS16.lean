import PaperII.Proofs.Enc8BijGMainS15

/-! `enc:bijection` (Part G), vertex part: **(C7) at a host, the evaluation checks of the codes.**
At a host `emb y`, an edge listed by the view of the genuine records on `out_{emb y}` (the image of
the piece `Π` of `y`) and not in `T` is the image of an edge `e ∉ T` of `Γ(𝔟,𝔯)` at a vertex `a ∈ Π`;
its code is the tree code `tc e`; its priority is `prioD e`; and the name computed locally at
`emb a` above this cutoff is the image of `ν_{θ_e}(a)` (`nuLocN_gm`, `nuLocN_eq_nu`,
`nu_congr_mass`, `above_frD`), so the check holds by the validity of the vertex datum (`c7code_vpD`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo Enc8PotEmbed Enc8CopyGraph
open PaperII.Batch6.CentroidsProof

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma check_cast {κ : Codes.Code} {k k' : ℕ} (h : k = k') {f : Fin k → Bool} {g : Fin k' → Bool}
    (hfg : ∀ j : Fin k, f j = g (Fin.cast h j)) (hc : κ.check k' g) : κ.check k f := by
  subst h
  have : f = g := funext hfg
  subst this
  exact hc

lemma wN_eq : wN x C = wNu (keyData x C) (params x) := by unfold wN; rfl

/-- The name of `emb a` in `w_ν^G` bits is `nuPot` of `a`. -/
lemma pName_emb_check {κ : Codes.Code} {e : Fin (CG b r).M1} {a : Fin (CG b r).nV}
    (h : κ.check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e a)) :
    κ.check (wN x C) (pName (emb hb hr (Expo.nu (CopyData.frame 𝔣) ((CG b r).gr T) (params x).Be
      (.prio (toLex (CopyData.weight 𝔣 e, (e : ℕ)))) a))) := by
  refine check_cast wN_eq (fun j => ?_) h
  unfold pName nuPot
  rw [Fin.val_cast, emb_val]
  have key : ∀ (k : ℕ), k = wNu (keyData x C) (params x) → ∀ (N i : ℕ),
      (natBits k N).getD i false = (natBits (wNu (keyData x C) (params x)) N).getD i false := by
    intro k hk; subst hk; intro N i; rfl
  exact key _ wN_eq _ _

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1600000 in
/-- **(C7) at a host, the evaluation checks of the codes.** -/
theorem c7code_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (hvv : ∀ e (h : e ∉ T),
      (tc e h).check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e ((CG b r).ends e).1) ∧
      (tc e h).check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e ((CG b r).ends e).2))
    (y : Fin (CG b r).nV) (hz : emb hb hr y ∈ (XN hb hr 𝔣 T).hosts) {vw : ViewG x C b}
    (hvw : viewG ((compD hb hr 𝔣 T tc y).out (emb hb hr y)) (compD hb hr 𝔣 T tc y).recs = some vw)
    (hpc : (asmA hb hr 𝔣 T).S y = pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y) :
    let c := compD hb hr 𝔣 T tc y
    let z := emb hb hr y
    let X := XN hb hr 𝔣 T
    let P := c.out z
    let G := restr vw.grT P
    let Fr := vw.fr
    let Tm := termsAtN X z
    ∀ y' ∈ P, ∀ w, vw.gr.Adj y' w → ¬ vw.grT.Adj y' w → ∀ cd, vw.code y' w = some cd →
      cd.1.check (wN x C) (pName (nuLocN X Fr G P Tm (.prio (Fr.prio s(y', w))) y')) := by
  intro c z X P G Fr Tm
  have hy := (asmData_host_iff y).1 hz
  have hh := h0_frD hb hr 𝔣 hT
  obtain ⟨hPpiece, hyP⟩ := ExpoBase.pieceOf_spec hh (params x).Be y
  have hTm0 := termsAtN_XN hT hy
  have hg := genW_compD (hb := hb) (hr := hr) (𝔣 := 𝔣) (tc := tc) y
  obtain ⟨Pc, hPc⟩ : ∃ Pc, Pc = pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y := ⟨_, rfl⟩
  rw [← hPc] at hPpiece hyP hTm0 hpc
  rw [hpc] at hg
  obtain ⟨Tc, hTc⟩ : ∃ Tc, Tc = terminalsOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Pc := ⟨_, rfl⟩
  rw [← hTc] at hTm0
  have hP : P = Tr.sm (embO hb hr) Pc := by
    show c.out z = _
    rw [out_compD hT y, hpc]
  have hTm : Tm = Tr.sm (embO hb hr) Tc := hTm0
  -- the view
  obtain ⟨vw', hvw', hrng, hgr, hgrT, hpr, -, -, hcode⟩ := viewG_gen _ hc hT hg
  obtain ⟨vw'', hvw'', hag⟩ := view_ag hc hT hg
  have hvw0 : viewG (Tr.sm (embO hb hr) Pc) c.recs = some vw := by rw [← hP]; exact hvw
  rw [hvw0] at hvw' hvw''
  cases Option.some_inj.1 hvw'
  cases Option.some_inj.1 hvw''
  intro y' hy' w hadjw hnT cd hcd
  rw [hP] at hy'
  obtain ⟨a, haP, rfl⟩ := Tr.mem_sm'.1 hy'
  obtain ⟨a0, c0, ha0, rfl⟩ := hrng _ _ hadjw
  have ha0' : a0 = a := emb_inj hb hr ha0
  subst ha0'
  simp only [embO_apply] at hadjw hnT hcd ⊢
  obtain ⟨e, hn, hs⟩ := (hgr a0 c0).1 hadjw
  have heT : e ∉ T := fun h => hnT ((hgrT a0 c0).2 ⟨e, h, hn, hs⟩)
  -- the code
  rw [hcode e a0 c0 hn hs] at hcd
  have hv : tc e heT ∈ Batch7.PF.codeSet (wN x C) := by
    rw [mem_codeSet_iff]; unfold wN; exact hc e heT
  have hcd1 : cd.1 = tc e heT := by
    unfold eiOf at hcd
    simp only [dif_pos heT, dif_pos hv, Option.some.injEq] at hcd
    rw [← hcd]
  -- the priority
  have hprio : Fr.prio s(emb hb hr a0, emb hb hr c0) = prioD hb hr 𝔣 e := by
    rw [← hpr e hn]
    rcases sym2_cases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
  -- the name
  have hadj : ∀ a ∈ Pc, ∀ c' ∈ Pc, G.Adj (embO hb hr a) (embO hb hr c') ↔ ((CG b r).gr T).Adj a c' := by
    intro a ha c' hc'
    show (restr vw.grT P).Adj _ _ ↔ _
    rw [restr_adj, hP, Tr.mem_sm, Tr.mem_sm, embO_apply, embO_apply, hag.adjT a ha c']
    simp [ha, hc']
  have hpr' : ∀ a ∈ Pc, ∀ c' ∈ Pc, ((CG b r).gr T).Adj a c' →
      Fr.prio s(embO hb hr a, embO hb hr c') = (frD hb hr 𝔣).prio s(a, c') := by
    intro a ha c' _ h
    exact hag.prio a ha c' h
  have hA := Tr.restr_above_sm (frD hb hr 𝔣) ((CG b r).gr T) Pc Fr G (.prio (prioD hb hr 𝔣 e)) hadj hpr'
  have hnu : nuLocN X Fr G P Tm (.prio (prioD hb hr 𝔣 e)) (emb hb hr a0) =
      emb hb hr (Expo.nu (CopyData.frame 𝔣) ((CG b r).gr T) (params x).Be
        (.prio (toLex (CopyData.weight 𝔣 e, (e : ℕ)))) a0) := by
    rw [hP, hTm]
    show nuLocN (Batch7.PF.normC (DG x C) (Tr.cmap (embO hb hr) (extD hb hr 𝔣 T))) Fr G
      (Tr.sm (embO hb hr) Pc) (Tr.sm (embO hb hr) Tc) (.prio (prioD hb hr 𝔣 e)) (embO hb hr a0) = _
    rw [Tr.nuLocN_normC, Tr.nuLocN_gm _ hA a0, hTc]
    unfold extD
    rw [Tr.nuLocN_eq_nu hh (D := (CG b r).D) rfl rfl hPpiece haP,
      Tr.nu_congr_mass (F := frD hb hr 𝔣) (F' := CopyData.frame 𝔣) rfl _ _
        (above_frD hb hr 𝔣 (CG.gr_le_gam (CG b r) T) e)]
    rfl
  rw [hprio, hnu, hcd1]
  rcases sym2_cases hs with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]; exact pName_emb_check (hvv e heT).1
  · rw [h1]; exact pName_emb_check (hvv e heT).2

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.c7code_vpD
