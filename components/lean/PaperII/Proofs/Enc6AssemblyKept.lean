/-
Kept nodes of decomposition trees (Paper II, Appendix A, paragraph *Assembly*), for
`enc:assembly-fixed`: the kept children of a kept internal node are its frontier, kept parents
exist and are unique, the least centroid of a node is a frontier element.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6AsmTree

namespace PaperII.Batch6.AsmKept

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase AsmTree

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {ℓ0 : ℕ}

lemma div_aux {ℓ0 m e : ℕ} (h0 : 1 ≤ ℓ0) (he1 : 1 ≤ e) (he : e ≤ ℓ0) :
    ℓ0 * ((ℓ0 * m + e - 1) / ℓ0) = ℓ0 * m := by
  congr 1
  rw [show ℓ0 * m + e - 1 = (e - 1) + ℓ0 * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega)]
  simp

/-- The depth of a kept child below its kept parent. -/
lemma depth_split (h0 : 1 ≤ ℓ0) {m d' : ℕ} (h1 : 1 ≤ d') (he : ℓ0 * m = ℓ0 * ((d' - 1) / ℓ0)) :
    ∃ e, 1 ≤ e ∧ e ≤ ℓ0 ∧ d' = ℓ0 * m + e := by
  have hm : m = (d' - 1) / ℓ0 := Nat.eq_of_mul_eq_mul_left (by omega) he
  have h2 := Nat.div_add_mod (d' - 1) ℓ0
  have h3 := Nat.mod_lt (d' - 1) (show ℓ0 > 0 by omega)
  rw [← hm] at h2
  refine ⟨(d' - 1) % ℓ0 + 1, by omega, by omega, by omega⟩

lemma not_dvd_aux (_h0 : 1 ≤ ℓ0) {m e : ℕ} (he1 : 1 ≤ e) (he : e < ℓ0) : ¬ ℓ0 ∣ ℓ0 * m + e := by
  intro hd
  have := (Nat.dvd_add_right (dvd_mul_right ℓ0 m)).mp hd
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

/-- **The kept children of a kept internal node are its frontier.** -/
lemma kept_children (hh : H0 F T) (h0 : 1 ≤ ℓ0) {Q Y : Finset (Fin n)} (hQ : IsSubtree T Q)
    (hY : KeptInt F T ℓ0 Q Y) :
    {Y' | Kept F T ℓ0 Q Y' ∧ KeptParent F T ℓ0 Q Y' Y} = Fr F T ℓ0 Y := by
  obtain ⟨d, hd, h2, ⟨m, rfl⟩⟩ := hY
  have hYs := dec_subtree hQ hd
  ext Y'
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hK, d', hd', h1, hpar, hsub⟩
    have hdd := dec_depth_unique hh hQ hd hpar
    obtain ⟨e, he1, he2, rfl⟩ := depth_split h0 h1 hdd
    have hl := dec_lower hh hQ hd e hd' hsub
    rcases Nat.lt_or_ge e ℓ0 with hlt | hge
    · refine Or.inr ⟨e, hlt, hl, ?_⟩
      rcases hK with ⟨d3, h3, _, hdv⟩ | ⟨d3, _, hc⟩
      · have := dec_depth_unique hh hQ h3 hd'
        subst this
        exact absurd hdv (not_dvd_aux h0 he1 hlt)
      · exact hc
    · rw [show e = ℓ0 by omega] at hl
      exact Or.inl hl
  · intro hF
    have key : ∀ e, 1 ≤ e → e ≤ ℓ0 → DecNode F T Y Y' e →
        KeptParent F T ℓ0 Q Y' (Y) := by
      intro e he1 he2 hl
      exact ⟨ℓ0 * m + e, dec_lift hd hl, by omega, by rw [div_aux h0 he1 he2]; exact hd,
        dec_sub hl⟩
    rcases hF with hl | ⟨e, hlt, hl, hc⟩
    · refine ⟨?_, key ℓ0 h0 le_rfl hl⟩
      by_cases h2' : 2 ≤ Y'.card
      · exact Or.inl ⟨ℓ0 * m + ℓ0, dec_lift hd hl, h2', ⟨m + 1, by ring⟩⟩
      · refine Or.inr ⟨_, dec_lift hd hl, ?_⟩
        have := (dec_nonempty hYs hl).card_pos
        omega
    · have he1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with rfl | hp
        · rw [dec_zero hl] at hc; omega
        · exact hp
      exact ⟨Or.inr ⟨_, dec_lift hd hl, hc⟩, key e he1 hlt.le hl⟩

/-- A kept node below the root has a kept parent, a kept internal node. -/
lemma exists_keptParent (hh : H0 F T) {Q Y' : Finset (Fin n)} (hQ : IsSubtree T Q) {d' : ℕ}
    (h : DecNode F T Q Y' d') (h1 : 1 ≤ d') :
    ∃ Y, KeptInt F T ℓ0 Q Y ∧ KeptParent F T ℓ0 Q Y' Y := by
  have hle : ℓ0 * ((d' - 1) / ℓ0) ≤ d' - 1 := Nat.mul_div_le (d' - 1) ℓ0
  obtain ⟨Z, hZ, hsub⟩ := dec_anc h (ℓ0 * ((d' - 1) / ℓ0)) (by omega)
  have h2 := dec_internal_of_desc hh hQ hZ h (by omega) hsub
  exact ⟨Z, ⟨_, hZ, h2, dvd_mul_right _ _⟩, ⟨d', h, h1, hZ, hsub⟩⟩

/-- Kept parents are unique. -/
lemma keptParent_unique (hh : H0 F T) {Q Y' Y1 Y2 : Finset (Fin n)} (hQ : IsSubtree T Q)
    (h1 : KeptParent F T ℓ0 Q Y' Y1) (h2 : KeptParent F T ℓ0 Q Y' Y2) : Y1 = Y2 := by
  obtain ⟨d, hd, _, hY1, hs1⟩ := h1
  obtain ⟨d', hd', _, hY2, hs2⟩ := h2
  have := dec_depth_unique hh hQ hd hd'; subst this
  obtain ⟨y, hy⟩ := dec_nonempty hQ hd
  exact dec_same_depth hh hY1 hY2 ⟨y, Finset.mem_inter.mpr ⟨hs1 hy, hs2 hy⟩⟩

/-- The least centroid of an internal node is a frontier element. -/
lemma lc_mem_fr (h0 : 1 ≤ ℓ0) {Y : Finset (Fin n)} {c : Fin n} (h2 : 2 ≤ Y.card)
    (hc : IsLC F T Y c) : {c} ∈ Fr F T ℓ0 Y := by
  have hl : DecNode F T Y {c} 1 := DecNode.leaf DecNode.root h2 hc
  rcases Nat.lt_or_ge 1 ℓ0 with hlt | hge
  · exact Or.inr ⟨1, hlt, hl, by simp⟩
  · rw [show ℓ0 = 1 by omega]; exact Or.inl hl

/-- The root's least centroid lies in no node below the root but its own leaf. -/
lemma root_lc_only {Q Y' : Finset (Fin n)} {c : Fin n} {d' : ℕ} (hc : IsLC F T Q c)
    (h : DecNode F T Q Y' d') (h1 : 1 ≤ d') (hcY : c ∈ Y') (hQ : IsSubtree T Q) : Y' = {c} := by
  obtain ⟨Z, hZ, hsub⟩ := dec_anc h 1 h1
  obtain ⟨S', c', hS', _, hc', hZ'⟩ := dec_inv (show DecNode F T Q Z (0 + 1) from hZ)
  rw [dec_zero hS'] at hc'
  have := lc_unique F T hc hc'; subst this
  rcases hZ' with rfl | ⟨y, _, rfl⟩
  · exact (Finset.subset_singleton_iff.mp hsub).resolve_left
      (Finset.nonempty_iff_ne_empty.mp (dec_nonempty hQ h))
  · exact absurd (hsub hcY) (not_mem_child T)

/-- A node determines its depth parity class: a kept internal node is at a multiple of `ℓ0`. -/
lemma keptInt_depth (hh : H0 F T) {Q Y : Finset (Fin n)} (hQ : IsSubtree T Q)
    (hY : KeptInt F T ℓ0 Q Y) {d : ℕ} (hd : DecNode F T Q Y d) : ℓ0 ∣ d := by
  obtain ⟨d', hd', _, hdv⟩ := hY
  rw [dec_depth_unique hh hQ hd hd']; exact hdv

end PaperII.Batch6.AsmKept
