/-
Paper II, Appendix A, Part G, `enc:locality`: the first conjunct of `LocalityM` (balls, colours,
retained arcs) and the sizes `|V(Γ(𝔟,𝔯))| ≤ V_max`, `|E(Γ(𝔟,𝔯))| ≤ M_tr`, `|V^pot(𝔟)| ≤ V^pot_max` of
the second conjunct. Open: the bound on `|𝓡_𝔟|` (the last part of the second conjunct).
-/
import PaperII.Proofs.Enc8Locality
import PaperII.Proofs.Enc8Retained

namespace PaperII.Batch8

namespace G

namespace Enc8LocalityParts

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

/-- The first conjunct of `LocalityM`. -/
theorem locality_part1 : ∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P,
    (∀ (R : ℕ) (u : Fin K.n), (ball P b R u).card ≤ (2 * P.Δs + 1) ^ R) ∧
    (∀ (i : ℕ) (u : Fin K.n), Set.InjOn (col P b i) (ball P b (16 * 4 ^ i) u) ∧
      ∀ v ∈ ball P b (16 * 4 ^ i) u, ∀ w ∈ ball P b (16 * 4 ^ i) u,
        (col P b i v < col P b i w ↔ ordT P b i v < ordT P b i w)) ∧
    (∀ i u, col P b i u < 2 ^ (wcol P i - 1)) ∧
    ∀ r ∈ recs (P := P) b,
      (retained (P := P) b r).card ≤ mRet K P ∧
      (∑ e ∈ retained (P := P) b r, 2 * 4 ^ e.lvl) ≤ mHost K P := by
  intro K P _ hP b hb
  refine ⟨Enc8Locality.card_ball_le hb, fun i u => ⟨Enc8Locality.col_injOn b i u,
    Enc8Locality.col_order b i u⟩, fun i u => Enc8Locality.col_lt hP hb i u, ?_⟩
  intro r hr
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  exact ⟨Enc8Retained.card_retained hI hD hP.2.1, Enc8Retained.mass_retained hI hD hP.2.1⟩

variable (x : RedInput) (C : ℕ)

lemma nV_le {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)} (hr : r ∈ recs b) :
    (copyData x C b r).nV ≤ Vmax (keyData x C) (params x) := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hret := Enc8Retained.card_retained hI hD (P := params x) (fun i => Enc8Retained.tStd_pos i)
  simp only [CopyData.nV, CopyData.nI, copyData, List.length_append, List.length_map, retList,
    List.length_mergeSort, length_toList, Vmax, KeyData.r']
  omega

lemma M1_le {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)} (hr : r ∈ recs b) :
    (copyData x C b r).M1 ≤ Mtr (keyData x C) (params x) := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hret := Enc8Retained.card_retained hI hD (P := params x) (fun i => Enc8Retained.tStd_pos i)
  have hn1 : 1 ≤ (keyData x C).n := by show 1 ≤ NF.nT x; unfold NF.nT; omega
  simp only [CopyData.M1, CopyData.nI, copyData, List.length_append, List.length_map, retList,
    List.length_mergeSort, length_toList, Mtr, KeyData.r'] at hn1 ⊢
  omega

set_option maxHeartbeats 1000000 in
lemma Vpot_card_le {b : ExtBranch (keyData x C)} (hb : b ∈ extBranches (keyData x C) (params x)) :
    (Vpot x C b).card ≤ VpotMax (keyData x C) (params x) := by
  classical
  unfold Vpot VpotMax
  set K := keyData x C
  set P := params x
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))) ?_)
  refine card_biUnion_le.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  refine card_biUnion_le.trans ?_
  calc _
      ≤ ∑ _ρ ∈ range 4, K.n * (P.t i * (2 * P.Δs + 1) ^ (2 * 4 ^ i)) := by
        apply sum_le_sum; intro ρ _
        refine card_biUnion_le.trans ?_
        calc _ ≤ ∑ _y : Fin K.n, P.t i * (2 * P.Δs + 1) ^ (2 * 4 ^ i) := by
              apply sum_le_sum; intro y _
              refine card_image_le.trans ?_
              rw [card_product]
              apply Nat.mul_le_mul
              · simp only [Nat.card_Icc]
                split_ifs
                · exact Enc8Retained.tStd_pos i
                · omega
              · have := Enc8Locality.card_ball_le hb (2 * 4 ^ i) y
                exact this
          _ = K.n * (P.t i * (2 * P.Δs + 1) ^ (2 * 4 ^ i)) := by simp
    _ = 4 * K.n * (P.t i * (2 * P.Δs + 1) ^ (2 * 4 ^ i)) := by simp; ring

end Enc8LocalityParts

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8LocalityParts.locality_part1
#print axioms PaperII.Batch8.G.Enc8LocalityParts.nV_le
#print axioms PaperII.Batch8.G.Enc8LocalityParts.M1_le
#print axioms PaperII.Batch8.G.Enc8LocalityParts.Vpot_card_le
