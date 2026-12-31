import PaperII.Proofs.Enc8BijGMainY15

/-! `enc:bijection` (Part G), vertex part: **injectivity of the encoding for a fixed record.** The
primary fields of the encoded vertex part determine `(𝔣, T, tc)`: the designated end of an edge
that is not a copy edge holds its fields (digit, bit, membership in `T`, code), and the anchors hold
the bound records. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

/-- Equal encoded vertex parts have equal primary fields. -/
lemma primD_eq_of_vpD {𝔣 𝔣' : (CG b r).Fields} {T T' : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} {tc' : (e : Fin (CG b r).M1) → e ∉ T' → Codes.Code}
    (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (hc' : CodesOK T' tc') (hT' : T' ∈ CopyData.STC (CG b r))
    (h : vpD hb hr 𝔣 T tc = vpD hb hr 𝔣' T' tc') (y : Fin (CG b r).nV) :
    primD hb hr 𝔣 T tc y = primD hb hr 𝔣' T' tc' y := by
  obtain ⟨v1, h1, w1⟩ := vAt_vpD_emb (hb := hb) (hr := hr) (𝔣 := 𝔣) hc hT y
  obtain ⟨v2, h2, w2⟩ := vAt_vpD_emb (hb := hb) (hr := hr) (𝔣 := 𝔣') hc' hT' y
  rw [h, h2] at h1
  obtain rfl := Option.some.inj h1
  exact congrArg Prod.fst (w2.symm.trans w1).symm

lemma own_eq_of_desE {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} {y : Fin (CG b r).nV} {e : Fin (CG b r).M1}
    (hy : desE hb hr y = some e) : (primD hb hr 𝔣 T tc y).own = eiOf 𝔣 T tc e := by
  have hp : (primD hb hr 𝔣 T tc y).own = (recD hb hr 𝔣 T tc y).own := by simp only [primD]
  rw [hp, own_recD, hy, Option.elim_some]

/-- **Injectivity of the encoding for a fixed record.** -/
theorem encV_inj (d d' : VertD x C b) (hV : VCond d) (hV' : VCond d') (hrr : d.r = d'.r)
    (he : encV hb d = encV hb d') : d = d' := by
  obtain ⟨r, f, T, tc⟩ := d
  obtain ⟨r', f', T', tc'⟩ := d'
  simp only at hrr
  subst hrr
  obtain ⟨hr, -, -, hT, -, hc⟩ := hV
  obtain ⟨-, -, -, hT', -, hc'⟩ := hV'
  simp only at hr hT hc hT' hc'
  rw [encV_eq hb _ hr, encV_eq hb _ hr] at he
  have hvp : vpD hb hr f T tc = vpD hb hr f' T' tc' := congrArg Prod.snd he
  have hP := primD_eq_of_vpD hc hT hc' hT' hvp
  have hO : ∀ e, ¬ (CG b r).IsCopy e → eiOf f T tc e = eiOf f' T' tc' e := by
    intro e hne
    obtain ⟨y, hy⟩ := desE_surj (hb := hb) (hr := hr) hne
    rw [← own_eq_of_desE (𝔣 := f) (tc := tc) hy, ← own_eq_of_desE (𝔣 := f') (tc := tc') hy, hP y]
  have hcp : ∀ {T0 : Finset (Fin (CG b r).M1)}, T0 ∈ CopyData.STC (CG b r) → ∀ e,
      (CG b r).IsCopy e → e ∈ T0 := fun hT0 e hce =>
    (Finset.mem_filter.1 hT0).2.1 (by simp [CopyData.copyEdges, hce])
  have hTT : T = T' := by
    ext e
    by_cases hce : (CG b r).IsCopy e
    · exact ⟨fun _ => hcp hT' e hce, fun _ => hcp hT e hce⟩
    · have := congrArg EI.mb (hO e hce)
      unfold eiOf at this
      simpa using this
  subst hTT
  have htc : tc = tc' := by
    funext e h
    have hne : ¬ (CG b r).IsCopy e := fun hce => h (hcp hT e hce)
    have := congrArg EI.code (hO e hne)
    have hv : tc e h ∈ Batch7.PF.codeSet (wN x C) := by
      rw [mem_codeSet_iff]; unfold wN; exact hc e h
    have hv' : tc' e h ∈ Batch7.PF.codeSet (wN x C) := by
      rw [mem_codeSet_iff]; unfold wN; exact hc' e h
    unfold eiOf at this
    simp only [h, not_false_eq_true, dite_true, hv, hv'] at this
    exact congrArg Subtype.val (Option.some.inj this)
  subst htc
  have hff : f = f' := by
    obtain ⟨j, bb, bdm, bdp⟩ := f
    obtain ⟨j', bb', bdm', bdp'⟩ := f'
    have hI := (CG b r).M1_eq
    have hitem : ∀ k : Fin (CG b r).nI, ¬ (CG b r).IsCopy ⟨2 * (CG b r).nI + k, by omega⟩ := by
      intro k; unfold CopyData.IsCopy; simp
    have hidx : ∀ k : Fin (CG b r).nI,
        (⟨2 * (CG b r).nI + (k : ℕ) - 2 * (CG b r).nI, by omega⟩ : Fin (CG b r).nI) = k :=
      fun k => Fin.ext (by simp)
    have hc1 : ∀ k : Fin (CG b r).nI, 2 * (CG b r).nI ≤ 2 * (CG b r).nI + (k : ℕ) ∧
        2 * (CG b r).nI + (k : ℕ) < 3 * (CG b r).nI := fun k => by omega
    have hj : j = j' := by
      funext k
      have := congrArg EI.j (hO _ (hitem k))
      unfold eiOf at this
      simp only at this
      rw [dif_pos (hc1 k), dif_pos (hc1 k)] at this
      simp only [hidx] at this
      exact Fin.cast_injective _ this
    have hbb : bb = bb' := by
      funext k
      have := congrArg EI.b (hO _ (hitem k))
      unfold eiOf at this
      simp only at this
      rw [dif_pos (hc1 k), dif_pos (hc1 k)] at this
      simpa only [hidx] using this
    have hV := (CG b r).nV_eq
    have hbd : ∀ v : Fin (CG b r).n, bdmOf (b := b) (r := r) ⟨j, bb, bdm, bdp⟩ ⟨v, by omega⟩ =
        bdmOf ⟨j', bb', bdm', bdp'⟩ ⟨v, by omega⟩ ∧
        bdpOf (b := b) (r := r) ⟨j, bb, bdm, bdp⟩ ⟨v, by omega⟩ =
        bdpOf ⟨j', bb', bdm', bdp'⟩ ⟨v, by omega⟩ := fun v =>
      ⟨congrArg PrimG.bdm (hP ⟨v, by omega⟩), congrArg PrimG.bdp (hP ⟨v, by omega⟩)⟩
    have hm : bdm = bdm' := by
      funext v
      have := (hbd v).1
      unfold bdmOf at this
      simp only [Fin.is_lt, dite_true] at this
      exact Option.map_injective (Fin.cast_injective _) this
    have hp : bdp = bdp' := by
      funext v
      have := (hbd v).2
      unfold bdpOf at this
      simp only [Fin.is_lt, dite_true] at this
      exact Option.map_injective (Fin.cast_injective _) this
    rw [hj, hbb, hm, hp]
  subst hff
  rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.encV_inj
