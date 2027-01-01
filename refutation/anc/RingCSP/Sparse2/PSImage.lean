module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.LIdx
public import RingCSP.Sparse2.PPOmega
public import RingCSP.Sparse.HashColl

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

private theorem PSImage_filter_any {α β : Type} (c : β → α → Bool) (ps : List β) (L : List α) :
    (L.filter fun h => ps.any fun p => c p h).length ≤
      (ps.map fun p => (L.filter fun h => c p h).length).sum := by
  induction ps with
  | nil => simp
  | cons p0 ps ih =>
    have key : ∀ L' : List α, (L'.filter fun h => c p0 h || ps.any fun p => c p h).length ≤
        (L'.filter fun h => c p0 h).length + (L'.filter fun h => ps.any fun p => c p h).length := by
      intro L'
      induction L' with
      | nil => simp
      | cons x xs ihx =>
        by_cases h1 : c p0 x = true <;> by_cases h2 : ps.any (fun p => c p x) = true <;>
          simp [h1, h2] <;> omega
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact (key L).trans (Nat.add_le_add_left ih _)

private theorem PSImage_sum_mul {α : Type} (f : α → ℕ) (ps : List α) (N H : ℕ)
    (h : ∀ p ∈ ps, f p * N ≤ H) :
    (ps.map f).sum * N ≤ ps.length * H := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h1 := h p (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith [h1, h2]

private theorem PSImage_arith (S a H N : ℕ) (hH : 1 ≤ H) (ha : a < N) (hS : S * N ≤ a * H) :
    S < H := by
  by_contra hc
  rw [not_lt] at hc
  have ha' : a + 1 ≤ N := ha
  nlinarith [Nat.mul_le_mul hc (le_refl N), Nat.mul_le_mul ha' (le_refl H)]

private theorem PSImage_bd (P N hi x : ℕ) (hN : 1 ≤ N) :
    1 ≤ hashP P N hi x ∧ hashP P N hi x ≤ N := by
  unfold hashP
  have h := Nat.mod_lt (((1 + hi / P) * x + hi % P) % P) hN
  generalize (((1 + hi / P) * x + hi % P) % P) % N = z at h ⊢
  omega

private theorem PSImage_m (I : PI) (N P hi : ℕ) :
    (toSP (imgInst I N P hi)).m = (toSP I).m := by
  simp [SPInst.m, toSP, imgInst, piSets]

private theorem PSImage_setOf (I : PI) (N P hi i : ℕ) :
    (toSP (imgInst I N P hi)).setOf i = ((toSP I).setOf i).image (hashP P N hi) := by
  have e : ((piSets I).map fun A => (A.map (hashP P N hi)).dedup).getD i [] =
      (((piSets I).getD i []).map (hashP P N hi)).dedup := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hc : (piSets I)[i]? with
    | none => simp
    | some A => simp
  have fin : ∀ (l : List ℕ) (f : ℕ → ℕ), ((l.map f).dedup).toFinset = (l.toFinset).image f := by
    intro l f
    ext x
    simp
  unfold SPInst.setOf
  show ((((piSets I).map fun A => (A.map (hashP P N hi)).dedup)).getD i []).toFinset =
    ((((piSets I).getD i []).toFinset)).image (hashP P N hi)
  rw [e, fin]

theorem PSImage_inj (n N : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) (U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 n)
    (hUN : U.card ^ 2 ≤ N) :
    ∃ hi < (leastPrimeAbove n - 1) * leastPrimeAbove n,
      Set.InjOn (hashP (leastPrimeAbove n) N hi) (U : Set ℕ) := by
  have hH1 : 1 ≤ (hashList n).length := by
    rw [RingCSP.Sparse.HashLen_length]
    have hP2 : 2 ≤ leastPrimeAbove n := (RingCSP.Sparse.HashLen_prime n hn).1.two_le
    exact Nat.mul_pos (by omega) (by omega)
  have hH : (hashList n).length = (leastPrimeAbove n - 1) * leastPrimeAbove n :=
    RingCSP.Sparse.HashLen_length n
  have hUu := RingCSP.Sparse.hash_universal
  unfold HashUniversal at hUu
  obtain ⟨-, hUu⟩ := hUu n N hn hN
  have hcount : ∀ p ∈ U.offDiag.toList,
      ((hashList n).filter fun h => decide (hashApply n N h p.1 = hashApply n N h p.2)).length * N ≤
        (hashList n).length := by
    intro p hp
    rw [Finset.mem_toList, Finset.mem_offDiag] at hp
    exact hUu p.1 p.2 (hU hp.1) (hU hp.2.1) hp.2.2
  have hsum := PSImage_sum_mul
    (fun p : ℕ × ℕ => ((hashList n).filter fun h => decide (hashApply n N h p.1 = hashApply n N h p.2)).length)
    U.offDiag.toList N (hashList n).length hcount
  have hsub := PSImage_filter_any
    (fun (p : ℕ × ℕ) (h : ℕ × ℕ) => decide (hashApply n N h p.1 = hashApply n N h p.2))
    U.offDiag.toList (hashList n)
  have hlen : U.offDiag.toList.length = U.card * U.card - U.card := by
    rw [Finset.length_toList, Finset.offDiag_card]
  have ha : U.card * U.card - U.card < N := by
    rcases Nat.eq_zero_or_pos U.card with hk | hk
    · rw [hk]; omega
    · have h1 := Nat.sub_lt (Nat.mul_pos hk hk) hk
      have h2 : U.card * U.card ≤ N := by rw [← pow_two]; exact hUN
      omega
  have hSN : (U.offDiag.toList.map fun p =>
      ((hashList n).filter fun h => decide (hashApply n N h p.1 = hashApply n N h p.2)).length).sum * N
        ≤ (U.card * U.card - U.card) * (hashList n).length := by
    rw [← hlen]; exact hsum
  have hlt := PSImage_arith _ _ _ _ hH1 ha hSN
  have hbad : ((hashList n).filter fun h =>
      U.offDiag.toList.any fun p => decide (hashApply n N h p.1 = hashApply n N h p.2)).length
        < (hashList n).length :=
    lt_of_le_of_lt hsub hlt
  obtain ⟨h0, hh0, hgood⟩ : ∃ h0 ∈ hashList n,
      ¬ (U.offDiag.toList.any fun p => decide (hashApply n N h0 p.1 = hashApply n N h0 p.2)) = true := by
    by_contra hcon
    have hall : (hashList n).filter (fun h => U.offDiag.toList.any fun p =>
        decide (hashApply n N h p.1 = hashApply n N h p.2)) = hashList n := by
      apply List.filter_eq_self.mpr
      intro h hh
      by_contra hne
      exact hcon ⟨h, hh, hne⟩
    rw [hall] at hbad
    exact lt_irrefl _ hbad
  obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hh0
  have hi' : i < (leastPrimeAbove n - 1) * leastPrimeAbove n := by rw [← hH]; exact hi
  have hget := LIdx_hash n i hn hi'
  rw [List.getElem?_eq_getElem hi, hieq] at hget
  have hh : h0 = (1 + i / leastPrimeAbove n, i % leastPrimeAbove n) := Option.some.inj hget
  subst hh
  refine ⟨i, hi', ?_⟩
  intro v hv v' hv' heq
  by_contra hne
  apply hgood
  rw [List.any_eq_true]
  refine ⟨(v, v'), ?_, ?_⟩
  · rw [Finset.mem_toList, Finset.mem_offDiag]
    exact ⟨Finset.mem_coe.mp hv, Finset.mem_coe.mp hv', hne⟩
  · simpa only [decide_eq_true_eq, LIdx_hashP] using heq

theorem PSImage_ok (I : PI) (d N P hi : ℕ) (hI : PIOK I d) (hN : 1 ≤ N) :
    PIOK (imgInst I N P hi) d := by
  obtain ⟨hlen, hA⟩ := hI
  have hw : piWt (imgInst I N P hi) = piWt I := rfl
  have hs : piSets (imgInst I N P hi) = (piSets I).map (fun A => (A.map (hashP P N hi)).dedup) := rfl
  have hn' : piN (imgInst I N P hi) = N := rfl
  refine ⟨?_, ?_⟩
  · rw [hw, hs, List.length_map]; exact hlen
  · rw [hn', hs]
    intro B hB
    obtain ⟨A, hAmem, rfl⟩ := List.mem_map.mp hB
    obtain ⟨hne, hcard, -⟩ := hA A hAmem
    have hfin : ((A.map (hashP P N hi)).dedup).toFinset = (A.toFinset).image (hashP P N hi) := by
      ext x
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [List.dedup_eq_nil, List.map_eq_nil_iff] at h
      exact hne h
    · rw [hfin]
      exact Finset.card_image_le.trans hcard
    · intro v hv
      rw [List.mem_dedup, List.mem_map] at hv
      obtain ⟨x, -, rfl⟩ := hv
      exact PSImage_bd P N hi x hN

theorem PSImage_back (I : PI) (d N P hi : ℕ) (hI : PIOK I d) (g F : Finset ℕ)
    (h : (toSP (imgInst I N P hi)).IsPackIn g F) :
    (toSP I).IsPackIn (Finset.Icc 1 (piN I)) F ∧
      (toSP (imgInst I N P hi)).weight F = (toSP I).weight F ∧
      (toSP (imgInst I N P hi)).omega F = (toSP I).omega F := by
  obtain ⟨h1, h2⟩ := h
  have hm := PSImage_m I N P hi
  have hmemA : ∀ i, i < (toSP I).m → ∀ v ∈ (piSets I).getD i [], 1 ≤ v ∧ v ≤ piN I := by
    intro i hlt v hv
    obtain ⟨-, hA⟩ := hI
    have hmem : (piSets I).getD i [] ∈ piSets I := by
      have hlt' : i < (piSets I).length := hlt
      simp [List.getD_eq_getElem?_getD, hlt']
    exact (hA _ hmem).2.2 v hv
  have hdisj : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      Disjoint ((toSP I).setOf i) ((toSP I).setOf j) := by
    intro i hi' j hj' hij
    have h3 : Disjoint ((toSP (imgInst I N P hi)).setOf i)
        ((toSP (imgInst I N P hi)).setOf j) := h2 hi' hj' hij
    rw [PSImage_setOf, PSImage_setOf] at h3
    exact Finset.disjoint_left.mpr fun x hx hx' =>
      Finset.disjoint_left.mp h3 (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hx')
  refine ⟨?_, ?_, ?_⟩
  · unfold SPInst.IsPackIn
    refine ⟨?_, ?_⟩
    · intro i hi'
      obtain ⟨hlt, -⟩ := h1 i hi'
      have hlt2 : i < (toSP I).m := by rw [← hm]; exact hlt
      refine ⟨hlt2, ?_⟩
      intro v hv
      rw [Finset.mem_Icc]
      have hv' : v ∈ (piSets I).getD i [] := by
        have hv2 := hv
        unfold SPInst.setOf at hv2
        exact List.mem_toFinset.mp hv2
      exact hmemA i hlt2 v hv'
    · exact fun i hi' j hj' hij => hdisj i hi' j hj' hij
  · rfl
  · unfold SPInst.omega
    rw [hm]
    rfl

theorem PSImage_fwd (I : PI) (d N P hi : ℕ) (hI : PIOK I d) (hN : 1 ≤ N) (F : Finset ℕ)
    (hF : (toSP I).IsPackIn (Finset.Icc 1 (piN I)) F)
    (hinj : Set.InjOn (hashP P N hi) ((F.biUnion (toSP I).setOf : Finset ℕ) : Set ℕ)) :
    (toSP (imgInst I N P hi)).IsPackIn (Finset.Icc 1 N) F := by
  obtain ⟨h1, h2⟩ := hF
  have hm := PSImage_m I N P hi
  unfold SPInst.IsPackIn
  refine ⟨?_, ?_⟩
  · intro i hi'
    obtain ⟨hlt, -⟩ := h1 i hi'
    refine ⟨by rw [hm]; exact hlt, ?_⟩
    intro v hv
    rw [PSImage_setOf, Finset.mem_image] at hv
    obtain ⟨x, -, rfl⟩ := hv
    rw [Finset.mem_Icc]
    exact PSImage_bd P N hi x hN
  · intro i hi' j hj' hij
    show Disjoint ((toSP (imgInst I N P hi)).setOf i) ((toSP (imgInst I N P hi)).setOf j)
    rw [PSImage_setOf, PSImage_setOf]
    refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    rw [Finset.mem_image] at hv hv'
    obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨y, hy, hxy⟩ := hv'
    have hyx : y = x := hinj (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj', hy⟩))
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi', hx⟩)) hxy
    subst hyx
    exact Finset.disjoint_left.mp (h2 hi' hj' hij) hx hy

end RingCSP.Sparse2
