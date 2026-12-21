module

public import RingCSP.Steps.HamDefs
public import RingCSP.Cont.TTriples

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

private lemma F1_find {α : Type} (L : List α) (f : α → ℕ) (x : ℕ) :
    ∀ n, x < ((L.take n).map f).sum →
      ∃ k, k < n ∧ ((L.take k).map f).sum ≤ x ∧ x < ((L.take (k + 1)).map f).sum := by
  intro n
  induction n with
  | zero => intro h; simp at h
  | succ n ih =>
    intro h
    by_cases hn : x < ((L.take n).map f).sum
    · obtain ⟨k, hk, h1, h2⟩ := ih hn
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, h⟩

private lemma F1_bSet_congr (G : Digraph) (r : List ℕ) (φ ψ : ℕ → ℕ) (b : ℕ × ℕ × ℕ)
    (h : ∀ i < bBits G r b, φ (bOff G r b + i) = ψ (bOff G r b + i)) :
    bSet G r φ b = bSet G r ψ b := by
  have hv : bVal G r φ b = bVal G r ψ b := by
    unfold bVal
    congr 1
    apply List.map_congr_left
    intro i hi
    exact h i (List.mem_range.1 hi)
  unfold bSet
  rw [hv]

private lemma F1_toFinset_map_inj (D : List (ℕ × ℕ × ℕ)) (hD : D.Nodup) (l1 l2 : List ℕ)
    (h1 : ∀ i ∈ l1, i < D.length) (h2 : ∀ i ∈ l2, i < D.length)
    (heq : (l1.map (fun i => D.getD i (0, 0, 0))).toFinset =
      (l2.map (fun i => D.getD i (0, 0, 0))).toFinset) : l1.toFinset = l2.toFinset := by
  have hinj : ∀ i j, i < D.length → j < D.length →
      D.getD i (0, 0, 0) = D.getD j (0, 0, 0) → i = j := by
    intro i j hi hj h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
    exact (List.Nodup.getElem_inj_iff hD).1 h
  ext i
  simp only [List.mem_toFinset]
  have key : ∀ (la lb : List ℕ), (∀ i ∈ la, i < D.length) → (∀ i ∈ lb, i < D.length) →
      (la.map (fun i => D.getD i (0, 0, 0))).toFinset =
        (lb.map (fun i => D.getD i (0, 0, 0))).toFinset → i ∈ la → i ∈ lb := by
    intro la lb ha hb he hi
    have : D.getD i (0, 0, 0) ∈ (lb.map (fun i => D.getD i (0, 0, 0))).toFinset := by
      rw [← he]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨i, hi, rfl⟩
    simp only [List.mem_toFinset, List.mem_map] at this
    obtain ⟨j, hj, hji⟩ := this
    rw [hinj j i (hb j hj) (ha i hi) hji] at hj
    exact hj
  exact ⟨key l1 l2 h1 h2 heq, key l2 l1 h2 h1 heq.symm⟩

private lemma F1_bVal_eq (G : Digraph) (r : List ℕ) (φ ψ : ℕ → ℕ) (b : ℕ × ℕ × ℕ)
    (T : Finset (ℕ × ℕ × ℕ)) (hφ : (bSet G r φ b).map List.toFinset = some T)
    (hψ : (bSet G r ψ b).map List.toFinset = some T) :
    bVal G r φ b = bVal G r ψ b := by
  unfold bSet at hφ hψ
  by_cases h1 : bVal G r φ b < bCodes G r b
  · by_cases h2 : bVal G r ψ b < bCodes G r b
    · rw [if_pos h1] at hφ
      rw [if_pos h2] at hψ
      simp only [Option.map_some, Option.some.injEq] at hφ hψ
      unfold bCodes at h1 h2
      have hu := F1_toFinset_map_inj (tDom G b.1 b.2.1 b.2.2) (tDom_nodup G _ _ _)
        (unrankSub (tDom G b.1 b.2.1 b.2.2).length (rAt (tZ G.n) r b.1 b.2.1 b.2.2) (bVal G r φ b))
        (unrankSub (tDom G b.1 b.2.1 b.2.2).length (rAt (tZ G.n) r b.1 b.2.1 b.2.2) (bVal G r ψ b))
        (fun i hi => (SC.unrankSub_spec _ _ _ h1).2.2 i hi)
        (fun i hi => (SC.unrankSub_spec _ _ _ h2).2.2 i hi) (hφ.trans hψ.symm)
      exact (SC.unrankSub_bijOn (tDom G b.1 b.2.1 b.2.2).length
        (rAt (tZ G.n) r b.1 b.2.1 b.2.2)).injOn (Set.mem_Iio.2 h1) (Set.mem_Iio.2 h2) hu
    · rw [if_neg h2] at hψ; simp at hψ
  · rw [if_neg h1] at hφ; simp at hφ

private lemma F1_bits_eq (G : Digraph) (r : List ℕ) (φ ψ : ℕ → ℕ) (b : ℕ × ℕ × ℕ)
    (hφb : ∀ i, φ i ≤ 1) (hψb : ∀ i, ψ i ≤ 1)
    (heq : bVal G r φ b = bVal G r ψ b) :
    ∀ i < bBits G r b, φ (bOff G r b + i) = ψ (bOff G r b + i) := by
  have hbij := SC.ofBitsL_bijOn (bBits G r b)
  have hmem : ∀ (f : ℕ → ℕ), (∀ i, f i ≤ 1) →
      ((List.range (bBits G r b)).map fun i => f (bOff G r b + i)) ∈
        {vs : List ℕ | vs.length = bBits G r b ∧ ∀ v ∈ vs, v < 2} := by
    intro f hf
    refine ⟨by simp, ?_⟩
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
    have := hf (bOff G r b + i)
    omega
  have hl := hbij.injOn (hmem φ hφb) (hmem ψ hψb) heq
  intro i hi
  have h := congrArg (fun l => l[i]?) hl
  simpa [List.getElem?_map, List.getElem?_range hi] using h

private lemma F1_bitsFn_le (N : ℕ) (φ : Fin N → Bool) (x : ℕ) : bitsFn N φ x ≤ 1 := by
  unfold bitsFn
  split
  · exact Bool.toNat_le _
  · omega

private lemma F1_mem_bList (δ z : ℕ) (b : ℕ × ℕ × ℕ) (hb : b ∈ bList δ z) :
    b.1 < δ ∧ b.2.1 < z ∧ b.2.2 < z := by
  simp only [bList, List.mem_flatMap, List.mem_map, List.mem_range] at hb
  obtain ⟨ℓ, hℓ, p, hp, q, hq, rfl⟩ := hb
  exact ⟨hℓ, hp, hq⟩

theorem blk_props (G : Digraph) (r : List ℕ) (hr : r ∈ tGuesses G) :
    (∀ b b', b ≠ b' → Disjoint (blkF G r b) (blkF G r b')) ∧
    (∀ x : Fin (tNv G r), ∃ ℓ < tDelta G.n, ∃ p < tZ G.n, ∃ q < tZ G.n, x ∈ blkF G r (ℓ, p, q)) ∧
    (∀ b φ φ', (∀ x ∈ blkF G r b, φ x = φ' x) → decF G r b φ = decF G r b φ') ∧
    (∀ b φ φ' T, decF G r b φ = some T → decF G r b φ' = some T → ∀ x ∈ blkF G r b, φ x = φ' x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b b' hne
    unfold blkF
    by_cases hb : b ∈ bList (tDelta G.n) (tZ G.n)
    · by_cases hb' : b' ∈ bList (tDelta G.n) (tZ G.n)
      · rw [if_pos hb, if_pos hb']
        have hd := (bOff_disjoint G r b b' hb hb').2 hne
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
        omega
      · rw [if_neg hb']; exact Finset.disjoint_empty_right _
    · rw [if_neg hb]; exact Finset.disjoint_empty_left _
  · intro x
    set L := bList (tDelta G.n) (tZ G.n) with hL
    have htot : tNv G r = ((L.take L.length).map (bBits G r)).sum := by simp [tNv, hL]
    obtain ⟨k, hk, h1, h2⟩ := F1_find L (bBits G r) x.val L.length (htot ▸ x.isLt)
    have hbk : L[k] ∈ L := List.getElem_mem hk
    obtain ⟨hℓ, hp, hq⟩ := F1_mem_bList _ _ _ hbk
    obtain ⟨_, hget, hnd⟩ := bList_getD (tDelta G.n) (tZ G.n) _ _ _ hℓ hp hq
    rw [← hL] at hget hnd
    have hb1 : bOff G r L[k] + bBits G r L[k] ≤ tNv G r := (bOff_disjoint G r _ _ hbk hbk).1
    -- the index of `L[k]` is `k`
    have hidx : bIdx (tZ G.n) L[k].1 L[k].2.1 L[k].2.2 = k := by
      have hlt : bIdx (tZ G.n) L[k].1 L[k].2.1 L[k].2.2 < L.length := by
        by_contra hc
        rw [List.getD_eq_default _ _ (by omega)] at hget
        have h0 : L[k] = (0, 0, 0) := hget.symm
        have hb2 : bIdx (tZ G.n) L[k].1 L[k].2.1 L[k].2.2 = 0 := by
          rw [h0]; simp [bIdx]
        omega
      rw [List.getD_eq_getElem _ _ hlt] at hget
      exact (List.Nodup.getElem_inj_iff hnd).1 hget
    have hoff : bOff G r L[k] = ((L.take k).map (bBits G r)).sum := by
      unfold bOff; rw [← hL, hidx]
    have hsucc : ((L.take (k + 1)).map (bBits G r)).sum =
        ((L.take k).map (bBits G r)).sum + bBits G r L[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]
      simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      omega
    refine ⟨L[k].1, hℓ, L[k].2.1, hp, L[k].2.2, hq, ?_⟩
    show x ∈ blkF G r L[k]
    unfold blkF
    rw [if_pos (by rw [← hL]; exact hbk)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> omega
  · intro b φ φ' h
    unfold decF
    by_cases hb : b ∈ bList (tDelta G.n) (tZ G.n)
    · rw [if_pos hb, if_pos hb]
      congr 1
      apply F1_bSet_congr
      intro i hi
      have hlt := (bOff_disjoint G r b b hb hb).1
      have hx : bOff G r b + i < tNv G r := by omega
      unfold bitsFn
      rw [dif_pos hx, dif_pos hx]
      congr 1
      apply h
      unfold blkF
      rw [if_pos hb]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [if_neg hb, if_neg hb]
  · intro b φ φ' T h1 h2 x hx
    unfold blkF at hx
    by_cases hb : b ∈ bList (tDelta G.n) (tZ G.n)
    · rw [if_pos hb] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      unfold decF at h1 h2
      rw [if_pos hb] at h1 h2
      have hv := F1_bVal_eq G r _ _ b T h1 h2
      have hbits := F1_bits_eq G r _ _ b (F1_bitsFn_le _ φ) (F1_bitsFn_le _ φ') hv
        (x.val - bOff G r b) (by omega)
      rw [show bOff G r b + (x.val - bOff G r b) = x.val by omega] at hbits
      unfold bitsFn at hbits
      rw [dif_pos x.isLt, dif_pos x.isLt] at hbits
      have := congrArg (fun n : ℕ => decide (n = 1)) hbits
      cases hφ : φ x <;> cases hφ' : φ' x <;> simp_all
    · rw [if_neg hb] at hx; simp at hx

end RingCSP.Steps
