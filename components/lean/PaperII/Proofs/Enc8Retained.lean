/-
Paper II, Appendix A, Part G: the sizes of the levels `V_i(𝔯)` and the number and mass of the
retained arcs of a record of `𝓡_𝔟` (`enc:scan-exact` (iii), `enc:locality` (ii)); proof of
`PaperII.Batch8.G.ProofClassesGM`.
-/
import PaperII.Spec.Batch8h

namespace PaperII.Batch8

namespace G

open Finset

namespace Enc8Retained

variable {K : KeyData} {P : GParams}

/-- Outside `V_i(𝔯)` the slots are fixed ((D7)). -/
lemma slot_fixed {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) (i : Fin P.h) (u : Fin K.n)
    (hu : u ∉ Vr r i) : r i u = Slot.fixed K.n i :=
  (hD i u).2.2.2.2.2.2.2.2.2.2.2.2.2 hu

lemma mem_Vr_of_own {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) (i : Fin P.h) (v : Fin K.n)
    (h : (r i v).own ≠ none) : v ∈ Vr r i := by
  by_contra hn
  rw [slot_fixed hD i v hn] at h
  exact h rfl

lemma Vr_succ_eq {r : ORec K P} (i : ℕ) (hi : i < P.h) :
    Vr r (i + 1) = (Vr r i).filter fun u => (r ⟨i, hi⟩ u).sel = true := by
  simp [Vr, hi]

/-- `(t_i + 1) |V_{i+1}(𝔯)| ≤ |V_i(𝔯)|`. -/
lemma card_Vr_succ {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) (i : ℕ) (hi : i < P.h) :
    (P.t i + 1) * (Vr r (i + 1)).card ≤ (Vr r i).card := by
  set O : Fin K.n → Finset (Fin K.n) := fun u => univ.filter fun v => (r ⟨i, hi⟩ v).own = some u
  have hdisj : ((Vr r (i + 1) : Finset (Fin K.n)) : Set (Fin K.n)).PairwiseDisjoint O := by
    intro u _ w _ huw
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv hw
    simp only [O, mem_filter, mem_univ, true_and] at hv hw
    exact huw (Option.some.inj (hv.symm.trans hw))
  have hsub : (Vr r (i + 1)).biUnion O ⊆ Vr r i := by
    intro v hv
    simp only [mem_biUnion, O, mem_filter, mem_univ, true_and] at hv
    obtain ⟨u, _, hu⟩ := hv
    exact mem_Vr_of_own hD ⟨i, hi⟩ v (by rw [hu]; simp)
  calc (P.t i + 1) * (Vr r (i + 1)).card = ∑ u ∈ Vr r (i + 1), (P.t i + 1) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ Vr r (i + 1), (O u).card := by
        apply sum_le_sum
        intro u hu
        rw [Vr_succ_eq i hi, mem_filter] at hu
        exact (hD ⟨i, hi⟩ u).1 hu.2
    _ = ((Vr r (i + 1)).biUnion O).card := (card_biUnion hdisj).symm
    _ ≤ (Vr r i).card := card_le_card hsub

lemma Vr_eq_empty {r : ORec K P} (i : ℕ) (hi : P.h ≤ i) : Vr r (i + 1) = ∅ := by
  simp [Vr, show ¬ i < P.h by omega]

/-- `|V_i(𝔯)| P_i ≤ n` (thresholds at least `1`). -/
lemma card_Vr_mul {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) (ht : ∀ i, 1 ≤ P.t i) :
    ∀ i, (Vr r i).card * P.Pp i ≤ K.n
  | 0 => by simp [Vr, GParams.Pp]
  | i + 1 => by
    have ih := card_Vr_mul hD ht i
    by_cases hi : i < P.h
    · have h1 := card_Vr_succ hD i hi
      have : P.Pp (i + 1) = P.Pp i * P.t i := by simp [GParams.Pp, prod_range_succ]
      rw [this]
      calc (Vr r (i + 1)).card * (P.Pp i * P.t i) ≤ ((P.t i + 1) * (Vr r (i + 1)).card) * P.Pp i := by
            nlinarith [Nat.zero_le (P.Pp i), Nat.zero_le (Vr r (i + 1)).card]
        _ ≤ (Vr r i).card * P.Pp i := Nat.mul_le_mul_right _ h1
        _ ≤ K.n := ih
    · rw [Vr_eq_empty i (by omega)]; simp

lemma Pp_pos (ht : ∀ i, 1 ≤ P.t i) (i : ℕ) : 0 < P.Pp i := by
  unfold GParams.Pp
  exact prod_pos fun j _ => ht j

lemma card_Vr_le {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) (ht : ∀ i, 1 ≤ P.t i) (i : ℕ) :
    (Vr r i).card ≤ nP K P i := by
  unfold nP
  rw [Nat.le_div_iff_mul_le (Pp_pos ht i)]
  exact card_Vr_mul hD ht i

/-- A union over the tasks of finsets that are empty outside `V` and of size at most `m`. -/
lemma card_biUnion_V {α : Type} [DecidableEq α] (V : Finset (Fin K.n)) (g : Fin K.n → Finset α)
    (m : ℕ) (h0 : ∀ v, v ∉ V → g v = ∅) (hm : ∀ v ∈ V, (g v).card ≤ m) :
    (univ.biUnion g).card ≤ m * V.card := by
  have : univ.biUnion g = V.biUnion g := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩
      by_cases hvV : v ∈ V
      · exact ⟨v, hvV, hv⟩
      · rw [h0 v hvV] at hv; simp at hv
    · rintro ⟨v, _, hv⟩; exact ⟨v, hv⟩
  rw [this, mul_comm]
  exact card_biUnion_le_card_mul _ _ _ hm

/-- At most `(2t_i+2)|V_i(𝔯)|` retained arcs of level `i`. -/
lemma card_retainedAt {b : ExtBranch K} {r : ORec K P} (hI : InDom b r) (hD : Direct b r)
    (i : Fin P.h) : (retainedAt b r i).card ≤ (2 * P.t i + 2) * (Vr r i).card := by
  classical
  have hfix := slot_fixed hD i
  have hU : ∀ (A B C D : Finset (RArc K.n)),
      (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by
    intro A B C D
    have := card_union_le (A ∪ B ∪ C) D
    have := card_union_le (A ∪ B) C
    have := card_union_le A B
    omega
  unfold retainedAt
  refine (hU _ _ _ _).trans ?_
  have h1 : (univ.biUnion fun v => match (r i v).own with
      | some w => ({⟨i, .own, v, 1, w, v⟩} : Finset (RArc K.n))
      | none => ∅).card ≤ 1 * (Vr r i).card := by
    apply card_biUnion_V
    · intro v hv; rw [hfix v hv]; rfl
    · intro v _; split <;> simp
  have h2 : (univ.biUnion fun u => (r i u).lst.image fun v =>
      (⟨i, .list, u, entryPos (P := P) b i (r i u).lst v, u, v⟩ : RArc K.n)).card ≤
        P.t i * (Vr r i).card := by
    apply card_biUnion_V
    · intro v hv; rw [hfix v hv]; simp [Slot.fixed]
    · intro v _; exact card_image_le.trans (hI i v).2.2.1
  have h3 : (univ.biUnion fun u => (r i u).lst.biUnion fun v => match (r i v).own with
      | some w => ({⟨i, .guard, u, entryPos (P := P) b i (r i u).lst v, w, u⟩} : Finset (RArc K.n))
      | none => ∅).card ≤ P.t i * (Vr r i).card := by
    apply card_biUnion_V
    · intro v hv; rw [hfix v hv]; simp [Slot.fixed]
    · intro v _
      refine (card_biUnion_le_card_mul _ _ 1 ?_).trans ?_
      · intro w _; split <;> simp
      · rw [mul_one]; exact (hI i v).2.2.1
  have h4 : (univ.biUnion fun u => match (r i u).thr with
      | some x => ({⟨i, .thr, u, 1, u, x⟩} : Finset (RArc K.n))
      | none => ∅).card ≤ 1 * (Vr r i).card := by
    apply card_biUnion_V
    · intro v hv; rw [hfix v hv]; rfl
    · intro v _; split <;> simp
  calc _ ≤ 1 * (Vr r i).card + P.t i * (Vr r i).card + P.t i * (Vr r i).card +
        1 * (Vr r i).card := by
        exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = (2 * P.t i + 2) * (Vr r i).card := by ring

lemma lvl_of_mem_retainedAt {b : ExtBranch K} {r : ORec K P} (i : Fin P.h) (e : RArc K.n)
    (he : e ∈ retainedAt b r i) : e.lvl = i := by
  classical
  unfold retainedAt at he
  simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_image] at he
  rcases he with ((⟨v, hv⟩ | ⟨u, v, _, rfl⟩) | ⟨u, v, _, hv⟩) | ⟨u, hu⟩
  · split at hv
    · simp only [mem_singleton] at hv; subst hv; rfl
    · simp at hv
  · rfl
  · split at hv
    · simp only [mem_singleton] at hv; subst hv; rfl
    · simp at hv
  · split at hu
    · simp only [mem_singleton] at hu; subst hu; rfl
    · simp at hu

lemma retained_disj {b : ExtBranch K} {r : ORec K P} :
    ((univ : Finset (Fin P.h)) : Set (Fin P.h)).PairwiseDisjoint (retainedAt b r) := by
  intro i _ j _ hij
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro e hi hj
  exact hij (Fin.ext ((lvl_of_mem_retainedAt i e hi).symm.trans (lvl_of_mem_retainedAt j e hj)))

/-- `|retained| ≤ m_ret`. -/
lemma card_retained {b : ExtBranch K} {r : ORec K P} (hI : InDom b r) (hD : Direct b r)
    (ht : ∀ i, 1 ≤ P.t i) : (retained b r).card ≤ mRet K P := by
  classical
  unfold retained mRet
  rw [card_biUnion retained_disj, ← Fin.sum_univ_eq_sum_range (fun i => (2 * P.t i + 2) * nP K P i)]
  apply sum_le_sum
  intro i _
  exact (card_retainedAt hI hD i).trans (Nat.mul_le_mul_left _ (card_Vr_le hD ht i))

/-- The total mass of hosted ports is at most `m_host`. -/
lemma mass_retained {b : ExtBranch K} {r : ORec K P} (hI : InDom b r) (hD : Direct b r)
    (ht : ∀ i, 1 ≤ P.t i) : (∑ e ∈ retained b r, 2 * 4 ^ e.lvl) ≤ mHost K P := by
  classical
  unfold retained mHost
  rw [sum_biUnion retained_disj,
    ← Fin.sum_univ_eq_sum_range (fun i => 2 * 4 ^ i * (2 * P.t i + 2) * nP K P i)]
  apply sum_le_sum
  intro i _
  rw [sum_congr rfl fun e he => by rw [lvl_of_mem_retainedAt i e he], sum_const, smul_eq_mul]
  have h := (card_retainedAt hI hD i).trans (Nat.mul_le_mul_left (2 * P.t i + 2) (card_Vr_le hD ht i))
  calc (retainedAt b r i).card * (2 * 4 ^ (i : ℕ)) = 2 * 4 ^ (i : ℕ) * (retainedAt b r i).card := by
        ring
    _ ≤ 2 * 4 ^ (i : ℕ) * ((2 * P.t i + 2) * nP K P i) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

lemma tStd_pos (i : ℕ) : 1 ≤ tStd i := Nat.one_le_two_pow

end Enc8Retained

open Enc8Retained in
/-- **The classes of the proof of `enc:reduction`** (`ProofClassesGM`): `F(𝔣,T) ≤ D V_max`. -/
theorem proofClassesGM : ProofClassesGM := by
  intro B C x _ _ b _ r hr 𝔣 T
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hret := card_retained hI hD (P := params x) (fun i => tStd_pos i)
  have hnV : (copyData x C b r).nV ≤ Vmax (keyData x C) (params x) := by
    simp only [CopyData.nV, CopyData.nI, copyData, List.length_append, List.length_map, retList,
      List.length_mergeSort, length_toList, Vmax, KeyData.r']
    omega
  unfold CopyData.Fcount
  calc _ ≤ ∑ j ∈ Icc 1 (copyData x C b r).D, (copyData x C b r).nV := by
        apply sum_le_sum
        intro j _
        refine (card_filter_le _ _).trans ?_
        unfold CopyData.comps
        exact card_image_le.trans (by simp)
    _ = (copyData x C b r).D * (copyData x C b r).nV := by simp
    _ ≤ (keyData x C).D * Vmax (keyData x C) (params x) := by
        exact Nat.mul_le_mul (le_of_eq rfl) hnV

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.proofClassesGM
