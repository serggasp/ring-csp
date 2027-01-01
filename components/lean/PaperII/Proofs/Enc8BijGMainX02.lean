import PaperII.Proofs.Enc8BijGMainX01
import PaperII.Proofs.Enc8Retained

/-! `enc:bijection` (Part G), vertex part: **masses of the copy graph.** Every vertex of `Γ(𝔟,𝔯)`
has mass at most `4^h`, and the total mass is at most `m_tot = n + 2r' + m_host` (the masses
`4^i` of the ports of the retained arcs of level `i`, `enc:locality` (ii)). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

lemma mem_retList {e : RArc (keyData x C).n} (he : e ∈ retList x C b r) :
    e ∈ retained (P := params x) b r := by
  unfold retList at he
  rw [List.mem_mergeSort, Finset.mem_toList] at he
  exact he

lemma lvl_lt_of_retained {e : RArc (keyData x C).n} (he : e ∈ retained (P := params x) b r) :
    e.lvl < (params x).h := by
  unfold retained at he
  simp only [mem_biUnion, mem_univ, true_and] at he
  obtain ⟨i, hi⟩ := he
  rw [Enc8Retained.lvl_of_mem_retainedAt i e hi]
  exact i.2

lemma one_le_four_pow (k : ℕ) : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)

lemma CG_mass_le (i : ℕ) : (CG b r).mass i ≤ 4 ^ (params x).h := by
  show (if i < (keyData x C).r' then 1 else
    (((retList x C b r)[i - (keyData x C).r']?).map fun e => 4 ^ e.lvl).getD 1) ≤ _
  split_ifs
  · exact one_le_four_pow _
  · cases h : (retList x C b r)[i - (keyData x C).r']? with
    | none => exact one_le_four_pow _
    | some e =>
      simp only [Option.map_some, Option.getD_some]
      have he : e ∈ retList x C b r := List.mem_of_getElem? h
      exact Nat.pow_le_pow_right (by norm_num) (lvl_lt_of_retained (mem_retList he)).le

/-- **Every vertex of `Γ(𝔟,𝔯)` has mass at most `4^h`.** -/
lemma frame_mass_le (𝔣 : (CG b r).Fields) (y : Fin (CG b r).nV) :
    (CopyData.frame 𝔣).mass y ≤ 4 ^ (params x).h := by
  rw [frame_mass]
  split_ifs
  · exact one_le_four_pow _
  · exact CG_mass_le _

lemma sum_range_half (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ range (2 * m), f (k / 2) = 2 * ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m) / 2 = m := by omega
    rw [h1, h2]; ring

lemma nI_CG : (CG b r).nI = (keyData x C).r' + (retList x C b r).length := by
  show ((keyData x C).tests ++ (retList x C b r).map fun e => (e.tail, e.head)).length = _
  simp [KeyData.r']

lemma sum_list_range {α : Type*} (l : List α) (f : α → ℕ) :
    ∑ k ∈ range l.length, ((l[k]?).map f).getD 1 = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    ring

lemma sum_CG_mass :
    ∑ i ∈ range (CG b r).nI, (CG b r).mass i =
      (keyData x C).r' + ∑ e ∈ retained (P := params x) b r, 4 ^ e.lvl := by
  rw [nI_CG, sum_range_add]
  have h1 : ∑ i ∈ range (keyData x C).r', (CG b r).mass i = (keyData x C).r' := by
    rw [sum_congr rfl fun i hi => (show (CG b r).mass i = 1 from if_pos (mem_range.1 hi))]
    simp
  have h2 : ∑ k ∈ range (retList x C b r).length, (CG b r).mass ((keyData x C).r' + k) =
      ∑ k ∈ range (retList x C b r).length,
        (((retList x C b r)[k]?).map fun e => 4 ^ e.lvl).getD 1 := by
    refine sum_congr rfl fun k _ => ?_
    show (if (keyData x C).r' + k < (keyData x C).r' then 1 else
      (((retList x C b r)[(keyData x C).r' + k - (keyData x C).r']?).map fun e => 4 ^ e.lvl).getD 1) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [h1, h2, sum_list_range]
  congr 1
  unfold retList
  rw [(List.mergeSort_perm _ _).map _ |>.sum_eq, Finset.sum_map_toList]

/-- The total mass of the frame of `Γ(𝔟,𝔯)`. -/
lemma massOf_frame_univ (𝔣 : (CG b r).Fields) :
    (CopyData.frame 𝔣).massOf univ =
      (keyData x C).n + 2 * ((keyData x C).r' + ∑ e ∈ retained (P := params x) b r, 4 ^ e.lvl) := by
  unfold Expo.Frame.massOf
  simp only [frame_mass]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < (CG b r).n then 1 else (CG b r).mass ((k - (CG b r).n) / 2)),
    CopyData.nV_eq, sum_range_add]
  have h1 : ∑ k ∈ range (CG b r).n, (if k < (CG b r).n then 1 else (CG b r).mass ((k - (CG b r).n) / 2))
      = (CG b r).n := by
    rw [sum_congr rfl fun k hk => if_pos (mem_range.1 hk)]; simp
  have h2 : ∑ k ∈ range (2 * (CG b r).nI), (if (CG b r).n + k < (CG b r).n then 1 else
      (CG b r).mass (((CG b r).n + k - (CG b r).n) / 2)) =
      ∑ k ∈ range (2 * (CG b r).nI), (CG b r).mass (k / 2) := by
    refine sum_congr rfl fun k _ => ?_
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [h1, h2, sum_range_half, sum_CG_mass]
  rfl

/-- **The total mass of `Γ(𝔟,𝔯)` is at most `m_tot`.** -/
lemma massOf_frame_le (hr : r ∈ recs (P := params x) b) (𝔣 : (CG b r).Fields) :
    (CopyData.frame 𝔣).massOf univ ≤ mTot (keyData x C) (params x) := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hm := Enc8Retained.mass_retained hI hD (P := params x) (fun i => Enc8Retained.tStd_pos i)
  rw [massOf_frame_univ]
  unfold mTot
  rw [← Finset.mul_sum] at hm
  omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.massOf_frame_le
#print axioms PaperII.Batch8.G.BijG.frame_mass_le
