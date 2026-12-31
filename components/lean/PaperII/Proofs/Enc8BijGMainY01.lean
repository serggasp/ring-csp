import PaperII.Proofs.Enc8BijGMainW09
import PaperII.Proofs.Enc8BijGMainX03

/-! `enc:bijection` (Part G), vertex part: **(C1), (C2) for the primary fields of a vertex datum.**
For allowed fields passing the direction checks and valid codes, the primary fields `primD` at
every embedded vertex pass (C1) (a code exactly if the designated edge is not in `T`; `b_ε = 0` at
the issuer's port of a retained arc) and (C2) (bound records allowed by `α^𝔟_v`, `ω^𝔟_v`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

lemma nPerm_CG : (CG b r).nPerm = (keyData x C).r' := rfl

/-- The designated slot of an embedded hosted port is its item slot, and the edge there is its
item edge. -/
lemma desSlot_host {y : Fin (CG b r).nV} {s : ESlot} (hs : desSlot (emb hb hr y) = some s)
    (hk : pKind (emb hb hr y) = 2) :
    s = .item ∧ ∃ h1 : (keyData x C).n ≤ (y : ℕ), (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2 ∧
      CG.cedge (CG b r) y .item = some ⟨2 * (CG b r).nI + ((y : ℕ) - (keyData x C).n) / 2, by
        have := y.2; have := (CG b r).nV_eq; have := (CG b r).M1_eq; simp only [n_CG] at *; omega⟩ := by
  have hkind := pKind_emb hb hr y
  have h1 : (keyData x C).n ≤ (y : ℕ) := by
    by_contra h; rw [if_pos (not_le.1 h)] at hkind; omega
  have h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2 := by
    by_contra h; rw [if_neg (by omega), if_pos (not_le.1 h)] at hkind; omega
  have hsI : s = .item := by
    unfold desSlot at hs
    split_ifs at hs with ha hb'
    · cases hs; rfl
    · rw [hk] at hb'; exact absurd hb'.1 (by norm_num)
  refine ⟨hsI, h1, h2, ?_⟩
  simp only [CG.cedge, dif_pos (show (CG b r).n ≤ (y : ℕ) from h1)]
  rfl

/-- **(C1), (C2) for the primary fields** of allowed fields passing the direction checks. -/
theorem primD_checks12 {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} (hc : CodesOK T tc) (hA : 𝔣.Allowed)
    (hD : 𝔣.Dir) (y : Fin (CG b r).nV) : VChecks12G b (emb hb hr y) (primD hb hr 𝔣 T tc y) := by
  constructor
  · intro s hs
    obtain ⟨hse, -⟩ := cedge_isSome_of_desSlot hb hr hs
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hse
    have hown : (primD hb hr 𝔣 T tc y).own = eiOf 𝔣 T tc e := by
      have h0 := recD_fieldsAt_des hb hr hs (𝔣 := 𝔣) (T := T) (tc := tc)
      simp only [eiAt, he, Option.map_some, Option.getD_some] at h0
      simp only [primD]; exact h0
    rw [hown]
    refine ⟨fun hk => ?_, eiOf_code_isSome hc e⟩
    obtain ⟨rfl, h1, h2, hce⟩ := desSlot_host hb hr hs hk
    rw [hce] at he; cases he
    have hnI : (CG b r).nI = (keyData x C).r' + (retList x C b r).length := nI_CG
    have hlt : ((y : ℕ) - (keyData x C).n) / 2 < (CG b r).nI := by
      have := y.2; have := (CG b r).nV_eq; simp only [n_CG] at *; omega
    unfold eiOf
    simp only
    rw [dif_pos ⟨by omega, by omega⟩]
    refine hD _ ?_
    rw [nPerm_CG]; simp only; omega
  · intro hk
    have hy := (pKind_emb_eq0 hb hr y).1 hk
    have ht : pTask (emb hb hr y) = ⟨y, hy⟩ := by
      rw [pTask_emb]; unfold CopyData.task; rw [dif_pos (show (y : ℕ) < (CG b r).n from hy)]; rfl
    rw [ht]
    obtain ⟨hA1, hA2⟩ := hA ⟨y, hy⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · change bdmOf 𝔣 y = some j at hj
      unfold bdmOf at hj; rw [dif_pos (show (y : ℕ) < (CG b r).n from hy)] at hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hj
      have := hA1 j' hj'
      unfold CopyData.dig at this
      simp only [Fin.coe_cast]
      rw [DG_eq (b := b) (r := r)]
      exact this
    · change bdpOf 𝔣 y = some j at hj
      unfold bdpOf at hj; rw [dif_pos (show (y : ℕ) < (CG b r).n from hy)] at hj
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hj
      have := hA2 j' hj'
      unfold CopyData.dig at this
      simp only [Fin.coe_cast]
      rw [DG_eq (b := b) (r := r)]
      exact this

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.primD_checks12
