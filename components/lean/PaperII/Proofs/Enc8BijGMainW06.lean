import PaperII.Proofs.Enc8BijGMainW05

/-! `enc:bijection` (Part G), vertex part, records: **the neighbours read by a task cell.** If the
present vertices of the task cell `δ_v` are the images of the vertices of `Γ(𝔟,𝔯)` at `v` and its
slots are those of `𝔯` at `v`, then at every vertex `emb y` of the cell the neighbours that the
cell reads at the slots (`nbT`: copy path, item edge, dummy edges) are the images of the
neighbours of `y` in `Γ(𝔟,𝔯)` at the slots (`nbT_eq`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

lemma anchorOf_eq' {a : ℕ} (ha : a < (keyData x C).n) :
    anchorOf (b := b) a = some (emb hb hr ⟨a, nV_ge_anchor a ha⟩) :=
  anchorOf_eq hb hr ⟨a, ha⟩

/-- **The neighbours read by a task cell are the images of the neighbours in `Γ(𝔟,𝔯)`.** -/
theorem nbT_eq {v : Fin (keyData x C).n} {vs : VS b v} (hP : Pres hb hr vs) {y : Fin (CG b r).nV}
    (hyv : (CG b r).task y = v) (hk : pKind (emb hb hr y) ≠ 1) (s : ESlot) :
    nbT (fun i => r i v) vs (emb hb hr y) s = nbE hb hr y s := by
  have hn : (CG b r).n = (keyData x C).n := rfl
  have hkind := pKind_emb hb hr y
  unfold nbE
  cases s with
  | prevC =>
    simp only [nbT, CG.cnb]
    by_cases h1 : (y : ℕ) < (keyData x C).n
    · rw [if_pos ((pKind_emb_eq0 hb hr y).2 h1), if_neg (by omega)]; rfl
    · rw [if_neg (fun h => h1 ((pKind_emb_eq0 hb hr y).1 h)), if_pos (by omega),
        prevIn_chain hb hr hP hyv (by omega)]; rfl
  | nextC =>
    simp only [nbT, CG.cnb]
    exact nextIn_chain hb hr hP hyv
  | item =>
    simp only [nbT, CG.cnb]
    by_cases h1 : (y : ℕ) < (keyData x C).n
    · rw [if_neg (by rw [(pKind_emb_eq0 hb hr y).2 h1]; omega), if_neg (by omega)]; rfl
    · have h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2 := by
        by_contra h2
        rw [if_neg h1, if_pos (by omega)] at hkind
        exact hk hkind
      rw [if_neg h1, if_neg (by omega)] at hkind
      rw [if_pos hkind, if_pos (show (CG b r).n ≤ (y : ℕ) by omega), Option.map_some]
      have := item_host hb hr (by omega) h2
      rw [hyv] at this
      exact this
  | dumL =>
    simp only [nbT, CG.cnb]
    by_cases h1 : (y : ℕ) < (keyData x C).n ∧ 0 < (y : ℕ)
    · have hk0 := (pKind_emb_eq0 hb hr y).2 h1.1
      rw [if_pos ⟨hk0, by rw [pA_emb_anchor hb hr h1.1]; exact h1.2⟩, pA_emb_anchor hb hr h1.1,
        dif_pos (show (y : ℕ) < (CG b r).n ∧ 0 < (y : ℕ) from h1), Option.map_some,
        anchorOf_eq' hb hr (by omega)]
    · rw [dif_neg (show ¬ ((y : ℕ) < (CG b r).n ∧ 0 < (y : ℕ)) from h1), if_neg]
      · rfl
      · rintro ⟨h3, h4⟩
        have h5 := (pKind_emb_eq0 hb hr y).1 h3
        rw [pA_emb_anchor hb hr h5] at h4
        exact h1 ⟨h5, h4⟩
  | dumR =>
    simp only [nbT, CG.cnb]
    by_cases h1 : (y : ℕ) + 1 < (keyData x C).n
    · have hk0 := (pKind_emb_eq0 hb hr y).2 (by omega)
      rw [if_pos ⟨hk0, by rw [pA_emb_anchor hb hr (by omega)]; exact h1⟩,
        pA_emb_anchor hb hr (by omega), dif_pos (show (y : ℕ) + 1 < (CG b r).n from h1),
        Option.map_some, anchorOf_eq' hb hr h1]
    · rw [dif_neg (show ¬ ((y : ℕ) + 1 < (CG b r).n) from h1), if_neg]
      · rfl
      · rintro ⟨h3, h4⟩
        have h5 := (pKind_emb_eq0 hb hr y).1 h3
        rw [pA_emb_anchor hb hr h5] at h4
        exact h1 h4

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.nbT_eq
