import PaperII.Proofs.Enc8BijGMainY02

/-! `enc:bijection` (Part G), vertex part: **the values of the encoded vertex part.** If the
computed fields `compD` have their shapes (`CSh`), then the vertex `z` of a task cell is present in
`vpD` exactly if it is the image of a vertex `y` of `Γ(𝔟,𝔯)`, and then its value is
`(primD y, compD y)`; the value of a port cell is that of its (embedded) permanent port. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

variable (hb hr 𝔣 T tc) in
/-- The computed fields have the shapes of local values. -/
def CSh : Prop := ∀ y, CompShapeG (emb hb hr y) (compD hb hr 𝔣 T tc y)

lemma valAt_val {z : PV x C b} {w : VValG b z} (h : valAt hb hr 𝔣 T tc z = some w) :
    w.1 = (primAt hb hr 𝔣 T tc z, compAt hb hr 𝔣 T tc z) := by
  unfold valAt at h
  split_ifs at h with h1
  cases h; rfl

lemma valAt_emb_isSome (hc : CodesOK T tc) (hCS : CSh hb hr 𝔣 T tc) (y : Fin (CG b r).nV) :
    (valAt hb hr 𝔣 T tc (emb hb hr y)).isSome := by
  unfold valAt
  rw [dif_pos ⟨by rw [primAt_emb]; exact primD_shape hb hr hc y, by rw [compAt_emb]; exact hCS y⟩]
  rfl

lemma valAt_emb_val {y : Fin (CG b r).nV} {w : VValG b (emb hb hr y)}
    (h : valAt hb hr 𝔣 T tc (emb hb hr y) = some w) :
    w.1 = (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) := by
  rw [valAt_val h, primAt_emb, compAt_emb]

lemma vsD_isSome (hc : CodesOK T tc) (hCS : CSh hb hr 𝔣 T tc) {v : Fin (keyData x C).n}
    (z : AtTask b v) : (vsD hb hr 𝔣 T tc v z).isSome ↔ ∃ y, emb hb hr y = z.1 := by
  unfold vsD
  constructor
  · intro h
    split_ifs at h with h1
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
      exact ⟨y, preE_some hy⟩
    · cases h
  · rintro ⟨y, hy⟩
    have h1 : (preE hb hr z.1).isSome := by rw [← hy, preE_emb]; rfl
    rw [if_pos h1, ← hy]
    exact valAt_emb_isSome hc hCS y

lemma vsD_none_iff (hc : CodesOK T tc) (hCS : CSh hb hr 𝔣 T tc) {v : Fin (keyData x C).n}
    (z : AtTask b v) : vsD hb hr 𝔣 T tc v z = none ↔ ∀ y, emb hb hr y ≠ z.1 := by
  rw [← Option.not_isSome_iff_eq_none, vsD_isSome hc hCS]
  simp

lemma vsD_some {v : Fin (keyData x C).n} {z : AtTask b v} {w : VValG b z.1}
    (h : vsD hb hr 𝔣 T tc v z = some w) :
    ∃ y, emb hb hr y = z.1 ∧ w.1 = (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) := by
  unfold vsD at h
  split_ifs at h with h1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h1
  refine ⟨y, preE_some hy, ?_⟩
  rw [valAt_val h]
  simp only [primAt, compAt, hy, Option.elim_some]

/-- The value of an embedded vertex at its task cell. -/
lemma vsD_emb (hc : CodesOK T tc) (hCS : CSh hb hr 𝔣 T tc) {v : Fin (keyData x C).n}
    {z : AtTask b v} {y : Fin (CG b r).nV} (hy : emb hb hr y = z.1) :
    ∃ w, vsD hb hr 𝔣 T tc v z = some w ∧
      w.1 = (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((vsD_isSome hc hCS z).2 ⟨y, hy⟩)
  obtain ⟨y', hy', hw'⟩ := vsD_some hw
  have : y' = y := emb_inj hb hr (hy'.trans hy.symm)
  subst this
  exact ⟨w, hw, hw'⟩

lemma pres_vsD (hc : CodesOK T tc) (hCS : CSh hb hr 𝔣 T tc) (v : Fin (keyData x C).n) :
    Pres hb hr (vsD hb hr 𝔣 T tc v) := fun z => vsD_isSome hc hCS z

/-- The value of a port cell. -/
lemma pxD_val (hc : CodesOK T tc) (hCS : CSh hb hr 𝔣 T tc) {p : ℕ} (z : AtPort b p) :
    ∃ y, emb hb hr y = z.1 ∧ (keyData x C).n ≤ (y : ℕ) ∧
      ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' ∧
      (pxD hb hr 𝔣 T tc p z).1 = (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) := by
  obtain ⟨y, hy1, hy2, hy⟩ := emb_of_kind1 hb hr z.2.1
  refine ⟨y, hy, hy1, hy2, ?_⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (valAt_emb_isSome hc hCS y (𝔣 := 𝔣) (T := T) (tc := tc))
  have hw' := valAt_emb_val hw
  unfold pxD
  rcases z with ⟨z, hz⟩
  simp only at hy
  subst hy
  simp only [hw]
  exact hw'

end

end PaperII.Batch8.G.BijG
