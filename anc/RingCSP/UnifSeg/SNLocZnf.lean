module

public import RingCSP.UnifSeg.SNodeMean
public import RingCSP.UnifSeg.SNSumIota
public import RingCSP.UnifSeg.SNSigmaZ
public import RingCSP.UnifSeg.SegProps
public import RingCSP.UnifSeg.SStab
public import RingCSP.Unif.UNLocZnf

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable {R : Type} [CommRing R] (env : UO → R)

private theorem SNLocZnf_le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

private theorem SNLocZnf_tbl_le (T : List (List ℕ)) (a b : ℕ) : tbl T a b ≤ maxTable T := by
  unfold tbl maxTable
  by_cases ha : a < T.length
  · rw [List.getD_eq_getElem _ _ ha]
    by_cases hb : b < T[a].length
    · rw [List.getD_eq_getElem _ _ hb]
      refine le_trans (SNLocZnf_le_foldr_max _ _ (List.getElem_mem hb)) ?_
      exact SNLocZnf_le_foldr_max _ _ (List.mem_map.2 ⟨T[a], List.getElem_mem ha, rfl⟩)
    · rw [List.getD_eq_default _ _ (show T[a].length ≤ b by omega)]; exact Nat.zero_le _
  · rw [List.getD_eq_default _ _ (show T.length ≤ a by omega)]
    simp

private theorem SNLocZnf_tbl_tableOf (K : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < K)
    (hb : b < K) : tbl (tableOf K d) a b = d a b := by
  simp [tbl, tableOf, List.getD_eq_getElem?_getD, ha, hb]

private theorem SNLocZnf_tbl_offTable (K : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < K)
    (hb : b < K) (hab : a ≠ b) : tbl (offTable K d) a b = d a b := by
  simp [tbl, offTable, List.getD_eq_getElem?_getD, ha, hb, hab]

private theorem SNLocZnf_gridD (g : ℕ) (dN : ℕ → ℕ → ℕ) (e : Sym2 (Grid.Cell g))
    (he : ¬ e.IsDiag) : ∃ a b, a < b ∧ b < g * g ∧ gridD g dN e = dN a b := by
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x ≠ y := fun h => he (Sym2.mk_isDiag_iff.2 h)
    have hne : (finProdFinEquiv x).val ≠ (finProdFinEquiv y).val :=
      fun h => hxy (finProdFinEquiv.injective (Fin.ext h))
    refine ⟨min (finProdFinEquiv x).val (finProdFinEquiv y).val,
      max (finProdFinEquiv x).val (finProdFinEquiv y).val, min_lt_max.2 hne,
      max_lt (finProdFinEquiv x).isLt (finProdFinEquiv y).isLt, ?_⟩
    rfl

private theorem SNLocZnf_amp (G : CG R) (g : ℕ) (st : STab) {c₀ DP : ℕ}
    (hp : PiecesProps c₀ DP st.lam st.NC st.AC st.crC st.ccC st.FrC st.HrC st.FcC st.HcC)
    (hK : G.N = g * g) (hpos : ∀ a b, a < b → b < G.N → 0 < G.d a b)
    (hle : ∀ a b, a < b → b < G.N → G.d a b ≤ 2 ^ st.lam) :
    G.Z = ∑ s ∈ Finset.range (st.NC ^ nRect g), (ampBaseS (tableOf G.N G.d) st g s G.F).Z := by
  set T := tableOf G.N G.d with hTdef
  have hT : ∀ a b, a < b → b < g * g → tbl T a b = G.d a b := fun a b hab hb =>
    SNLocZnf_tbl_tableOf _ _ _ _ (by omega) (by omega)
  have hZ1 : G.Z = (⟨g * g, tbl T, G.F⟩ : CG R).Z :=
    CG_Z_congr _ _ hK (fun a b hab hb => (hT a b hab (by rw [← hK]; exact hb)).symm)
      (fun _ _ => rfl)
  rw [hZ1, ← ZNF_nfEnvOf]
  have hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g (tbl T) e := by
    intro e he
    obtain ⟨a, b, hab, hb, h⟩ := SNLocZnf_gridD g (tbl T) e he
    rw [h, hT a b hab hb]
    exact hpos a b hab (by rw [hK]; exact hb)
  have hdle : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → gridD g (tbl T) e ≤ 2 ^ st.lam := by
    intro e he
    obtain ⟨a, b, hab, hb, h⟩ := SNLocZnf_gridD g (tbl T) e he
    rw [h, hT a b hab hb]
    exact hle a b hab (by rw [hK]; exact hb)
  dsimp only
  rw [ZNF_eq_sum_iotaS g (tbl T) st hp hd hdle]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ampBaseS_Z g T st hp hd hdle]

/-- **N05.** The local recurrence at an amplified `znf` whose pad suffices for its level. -/
theorem localRecS_znf_amp (c1 cp : ℕ) (hc1 : C1OK c1) (ks : List SLevel) (pad : List Unit)
    (fr : SFrame) (ctx : SCtx) (h : ampOKS ks fr = true) (hl0 : 1 ≤ hL0 ks)
    (hpad : 2 ^ (cp * hL0 ks) ≤ pad.length) :
    (uTreeS c1 cp).LocalRec env (SNode.mean env) (.znf ks pad (fr :: ctx)) := by
  unfold UTree.LocalRec
  rcases ks with _ | ⟨⟨K', g', l0'⟩, ks⟩
  · simp [ampOKS] at h
  have h' := h
  simp only [ampOKS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  obtain ⟨⟨⟨hK1, hg1⟩, hK⟩, hall⟩ := h'
  have hpos : ∀ a b, a < b → b < fr.K → 0 < fr.d a b := fun a b hab hb =>
    hall (a, b) ((mem_pairs _ _ _).2 ⟨hab, hb⟩)
  have hlam : 1 ≤ lamFrS fr := le_max_left _ _
  obtain ⟨c₀, DP, hS⟩ := stabOf_props c1 hc1
  obtain ⟨hstl, hstm, hM, hL, -, -⟩ := hS cp pad (lamFrS fr) _ hlam hl0 hpad
  set st := stabOf c1 cp pad (lamFrS fr) (hL0 ((K', g', l0') :: ks)) with hst
  have hp := segProps st (by rw [hstl]; exact hlam)
    (by rw [hstm]; exact segLen_pos _ _)
    (by rw [hstm, hstl]; unfold segLen; omega) hM hL
  have hsig : sigOKS ((K', g', l0') :: ks) (fr :: ctx) = true := by simp [sigOKS, hK1]
  simp only [uTreeS, SNode.kind, SNode.mean, SNode.arity, SNode.child, h, ite_true, hsig,
    Finset.sum_range_one]
  have hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ st.lam := by
    intro a b hab hb
    rw [hstl, ← SNLocZnf_tbl_offTable fr.K fr.d a b (by omega) hb (by omega)]
    calc tbl (offTable fr.K fr.d) a b ≤ maxTable (offTable fr.K fr.d) := SNLocZnf_tbl_le _ a b
      _ ≤ 2 ^ Nat.clog 2 (maxTable (offTable fr.K fr.d)) := Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ lamFrS fr := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  exact SNLocZnf_amp (fr.frameCG env (envCtxS env ctx)) g' st hp hK hpos hle

end RingCSP.UnifSeg
