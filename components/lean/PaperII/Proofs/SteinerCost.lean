/-
Proof of `cor:steiner-cost-values`: the reduction form (`PaperII.Batch3.CorSteinerCostValuesR`).

* `Gi_eq_prev`, `kInd_Gi_zero`: a class that is not kept adds no edge, so `G_i = G_{i-1}`, and
  `k(G_0[U]) = |U|` for the first class when it adds no edge.
* `cond_iff`: `k(G_i[U]) = a_i` for all `i` iff `a_i = a_{i-1}` for the classes not kept and
  `k(G_i[U]) = a_i` for the kept classes.
* `count_eq`: the count identity; `kept_length_le`: `t ≤ m + 1`.
-/
import PaperII.Proofs.ConnTools
import PaperII.Proofs.ConnCommon

namespace PaperII.Batch3.SteinerCostProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.ConnTools

variable (X : VGraph) (r : ℕ) (ecl : Sym2 (Fin X.n) → Fin r)

lemma Gi_adj (i : Fin r) (u v : Fin X.n) :
    (SteinerCost.Gi X r ecl i).Adj u v ↔ X.G.Adj u v ∧ ecl s(u, v) ≤ i := by
  rw [SteinerCost.Gi, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩

lemma mem_kept (i : Fin r) : i ∈ SteinerCost.kept X r ecl ↔
    (∃ u v, X.G.Adj u v ∧ ecl s(u, v) = i) ∨ (i : ℕ) + 1 = r := by
  simp [SteinerCost.kept]

lemma Gi_eq_prev (i : Fin r) (hi : i ∉ SteinerCost.kept X r ecl) (_h0 : (i : ℕ) ≠ 0) :
    SteinerCost.Gi X r ecl i = SteinerCost.Gi X r ecl ⟨i - 1, by omega⟩ := by
  rw [mem_kept, not_or] at hi
  ext u v
  rw [Gi_adj, Gi_adj]
  refine and_congr_right fun hadj => ?_
  have hne : ecl s(u, v) ≠ i := fun h => hi.1 ⟨u, v, hadj, h⟩
  rw [Fin.le_def, Fin.le_def]
  have : (ecl s(u, v) : ℕ) ≠ i := fun h => hne (Fin.ext h)
  simp only
  omega

lemma kInd_no_edges {V : Type} [Fintype V] (H : SimpleGraph V) (hH : ∀ u v, ¬ H.Adj u v)
    (U : Finset V) : kInd H (U : Set V) = U.card := by
  unfold kInd
  have hinj : Function.Injective (H.induce (U : Set V)).connectedComponentMk := by
    intro u v h
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
    cases w with
    | nil => rfl
    | cons ha _ => exact absurd ha (hH _ _)
  have hsurj : Function.Surjective (H.induce (U : Set V)).connectedComponentMk := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u => exact ⟨u, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)]
  simp

lemma kInd_Gi_zero (i : Fin r) (hi : i ∉ SteinerCost.kept X r ecl) (h0 : (i : ℕ) = 0)
    (U : Finset (Fin X.n)) : kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n)) = U.card := by
  refine kInd_no_edges _ (fun u v hadj => ?_) U
  rw [mem_kept, not_or] at hi
  rw [Gi_adj] at hadj
  apply hi.1 ⟨u, v, hadj.1, Fin.ext ?_⟩
  have := hadj.2; rw [Fin.le_def] at this; omega

lemma mem_kept_iff_get (i : Fin r) : i ∈ SteinerCost.kept X r ecl ↔
    ∃ j : Fin (SteinerCost.kept X r ecl).length, (SteinerCost.kept X r ecl).get j = i := by
  rw [List.mem_iff_get]

lemma cond_iff (U : Finset (Fin X.n)) (s : ℤ) (hs : (U.card : ℤ) = s) (a : Fin r → ℤ) :
    (∀ i, (kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n)) : ℤ) = a i) ↔
      (∀ i, i ∉ SteinerCost.kept X r ecl → a i = SteinerCost.aPrev r s a i) ∧
      ∀ j : Fin (SteinerCost.kept X r ecl).length,
        (kInd (SteinerCost.Gi X r ecl ((SteinerCost.kept X r ecl).get j)) (U : Set (Fin X.n)) : ℤ) =
          a ((SteinerCost.kept X r ecl).get j) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j => h _⟩
    rw [← h i]
    unfold SteinerCost.aPrev
    split_ifs with h0
    · rw [kInd_Gi_zero X r ecl i hi h0 U, hs]
    · rw [Gi_eq_prev X r ecl i hi h0, h]
  · rintro ⟨h1, h2⟩ i
    obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k := ⟨_, rfl⟩
    induction k generalizing i with
    | zero =>
      by_cases hi : i ∈ SteinerCost.kept X r ecl
      · obtain ⟨j, rfl⟩ := (mem_kept_iff_get X r ecl i).mp hi
        exact h2 j
      · rw [kInd_Gi_zero X r ecl i hi hk U, h1 i hi]
        unfold SteinerCost.aPrev
        rw [dif_pos hk, hs]
    | succ k ih =>
      by_cases hi : i ∈ SteinerCost.kept X r ecl
      · obtain ⟨j, rfl⟩ := (mem_kept_iff_get X r ecl i).mp hi
        exact h2 j
      · have h0 : (i : ℕ) ≠ 0 := by omega
        rw [Gi_eq_prev X r ecl i hi h0, h1 i hi]
        unfold SteinerCost.aPrev
        rw [dif_neg h0]
        exact ih _ (by simp; omega)

lemma mem_singles {n : ℕ} (K : Finset (Fin n)) (F : Finset (Fin n)) :
    F ∈ singles K ↔ ∃ v ∈ K, F = {v} := by
  simp [singles, eq_comm]

lemma meets_iff (K U : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) :
    (∀ F ∈ 𝓕 ++ singles K, (U ∩ F).Nonempty) ↔ K ⊆ U ∧ ∀ F ∈ 𝓕, (U ∩ F).Nonempty := by
  simp only [List.mem_append, mem_singles]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun F hF => h F (Or.inl hF)⟩
    obtain ⟨w, hw⟩ := h {v} (Or.inr ⟨v, hv, rfl⟩)
    simp only [Finset.mem_inter, Finset.mem_singleton] at hw
    exact hw.2 ▸ hw.1
  · rintro ⟨hK, hF⟩ F (hF' | ⟨v, hv, rfl⟩)
    · exact hF F hF'
    · exact ⟨v, by simp [hK hv]⟩

lemma count_eq (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) (s h : ℤ) (a : Fin r → ℤ) :
    (SteinerCost.count X r ecl K 𝓕 s h a : ℚ) =
      if ∀ i, i ∉ SteinerCost.kept X r ecl → a i = SteinerCost.aPrev r s a i then
        (SteinerCost.data X r ecl K 𝓕).Phi s h (fun j => a ((SteinerCost.kept X r ecl).get j))
      else 0 := by
  classical
  split_ifs with hA
  · rw [phi_eq_sum, SteinerCost.count, card_filter_eq_sum]
    refine (Equiv.sum_comp (boolEquiv X.n) _).symm.trans ?_
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hU : (SteinerCost.data X r ecl K 𝓕).U φ = boolEquiv X.n φ := rfl
    have hk : ∀ j, (SteinerCost.data X r ecl K 𝓕).Dk.D.kSel φ j =
        kInd (SteinerCost.Gi X r ecl ((SteinerCost.kept X r ecl).get j))
          (boolEquiv X.n φ : Set (Fin X.n)) := by
      intro j
      show kInd _ {v | φ v = true} = _
      congr 1; ext v; simp [boolEquiv]
    have hw : (SteinerCost.data X r ecl K 𝓕).Dk.weight φ = 1 := by
      show (if ∀ c ∈ ([] : List (Clause X.n)), c.holds φ then 1 else 0) * 1 * 1 = 1
      simp
    have hF : (SteinerCost.data X r ecl K 𝓕).F = 𝓕 ++ singles K := rfl
    rw [hw, hU]
    simp only [hk, hF]
    have key : ∀ U : Finset (Fin X.n), (K ⊆ U ∧ (∀ F ∈ 𝓕, (U ∩ F).Nonempty) ∧ (U.card : ℤ) = s ∧
        (costOf X.κ U : ℤ) = h ∧ ∀ i, (kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n)) : ℤ) = a i) ↔
        ((U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
          (∀ j : Fin (SteinerCost.kept X r ecl).length,
            (kInd (SteinerCost.Gi X r ecl ((SteinerCost.kept X r ecl).get j)) (U : Set (Fin X.n)) : ℤ) =
              a ((SteinerCost.kept X r ecl).get j)) ∧ ∀ F ∈ 𝓕 ++ singles K, (U ∩ F).Nonempty) := by
      intro U
      rw [meets_iff]
      constructor
      · rintro ⟨h1, h2, hs, h3, h4⟩
        exact ⟨hs, h3, ((cond_iff X r ecl U s hs a).mp h4).2, h1, h2⟩
      · rintro ⟨hs, h3, h4, h1, h2⟩
        exact ⟨h1, h2, hs, h3, (cond_iff X r ecl U s hs a).mpr ⟨hA, h4⟩⟩
    exact if_congr (key _) rfl rfl
  · rw [SteinerCost.count]
    norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro U - ⟨-, -, hs, -, hk⟩
    exact hA ((cond_iff X r ecl U s hs a).mp hk).1

/-! ## Sizes -/

lemma kept_pos (hr : 1 ≤ r) : 1 ≤ (SteinerCost.kept X r ecl).length := by
  have : (⟨r - 1, by omega⟩ : Fin r) ∈ SteinerCost.kept X r ecl := by
    rw [mem_kept]; right; simp; omega
  exact List.length_pos_of_mem this

lemma kept_le : (SteinerCost.kept X r ecl).length ≤ r := by
  unfold SteinerCost.kept
  exact (List.length_filter_le _ _).trans (by simp)

lemma kept_le_m (hr : 1 ≤ r) : (SteinerCost.kept X r ecl).length ≤ X.m + 1 := by
  classical
  have hnd : (SteinerCost.kept X r ecl).Nodup := (List.nodup_finRange r).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : (SteinerCost.kept X r ecl).toFinset ⊆
      insert (⟨r - 1, by omega⟩ : Fin r)
        ((edgeList X.G).map fun e => ecl s(e.1, e.2)).toFinset := by
    intro i hi
    rw [List.mem_toFinset, mem_kept] at hi
    rw [Finset.mem_insert, List.mem_toFinset, List.mem_map]
    rcases hi with ⟨u, v, hadj, rfl⟩ | hi
    · right
      rcases lt_trichotomy u v with h | h | h
      · exact ⟨(u, v), (ConnCommon.mem_edgeList X.G _).mpr ⟨h, hadj⟩, rfl⟩
      · subst h; exact absurd hadj (X.G.irrefl)
      · exact ⟨(v, u), (ConnCommon.mem_edgeList X.G _).mpr ⟨h, hadj.symm⟩, by rw [Sym2.eq_swap]⟩
    · left; ext; simp; omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  have := List.toFinset_card_le ((edgeList X.G).map fun e => ecl s(e.1, e.2))
  simp only [List.length_map] at this
  unfold VGraph.m
  omega

lemma S_eq (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) :
    (SteinerCost.data X r ecl K 𝓕).S =
      X.n + (SteinerCost.kept X r ecl).length * X.n + 𝓕.length + K.card := by
  show X.n + 0 + ∑ _j : Fin (SteinerCost.kept X r ecl).length, X.n + (𝓕 ++ singles K).length = _
  have : (singles K).length = K.card := by
    simp only [singles, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext v; simp
  simp [this]; ring

theorem corSteinerCostValuesR : CorSteinerCostValuesR := by
  intro C hC
  refine ⟨C + 3 + (2 * 1 + 2 ^ 1 * 0 + 16 + 3 + 0), fun X r ecl K 𝓕 hr hκ => ?_⟩
  have hS := S_eq X r ecl K 𝓕
  have ht1 := kept_pos X r ecl hr
  have htr := kept_le X r ecl
  have hKn : K.card ≤ X.n := (Finset.card_le_univ K).trans (by simp)
  refine ⟨count_eq X r ecl K 𝓕, ht1, htr, kept_le_m X r ecl hr, ?_, by rw [hS]; omega, fun hn => ?_⟩
  · rw [hS]
    have : (SteinerCost.kept X r ecl).length * X.n ≤ r * X.n := Nat.mul_le_mul_right _ htr
    have : X.n ≤ r * X.n := Nat.le_mul_of_pos_left _ hr
    omega
  · set S := (SteinerCost.data X r ecl K 𝓕).S
    have htn : (SteinerCost.kept X r ecl).length ≤ (SteinerCost.kept X r ecl).length * X.n :=
      Nat.le_mul_of_pos_right _ hn
    have hnS : X.n ≤ S := by rw [hS]; omega
    have hS2 : 2 ≤ S := by rw [hS]; nlinarith
    refine ⟨ht1, fun c hc => absurd hc List.not_mem_nil, fun a b h => h,
      fun v => (hκ v).trans (Nat.pow_le_pow_left hnS C), ?_⟩
    refine absorb hS2 (encLen_bound _ S 1 0 C 3 0 (by omega) hnS (by rw [hS]; omega)
      (fun _ => hnS) hnS (fun c hc => absurd hc List.not_mem_nil) (by simp [SteinerCost.data])
      (by simp [SteinerCost.data]) (fun v => (hκ v).trans (Nat.pow_le_pow_left hnS C)) ?_
      (by simp [SteinerCost.data]))
    have hfl := ConnCommon.famLen_le (𝓕 ++ singles K)
    have hlen : (𝓕 ++ singles K).length ≤ S := by
      have : (𝓕 ++ singles K).length = 𝓕.length + K.card := by
        have h' : (singles K).length = K.card := by
          simp only [singles, List.length_map]
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          congr 1; ext v; simp
        simp [h']
      rw [this, hS]; omega
    have h3 : S ^ 3 ≤ S ^ (C + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    calc ((SteinerCost.data X r ecl K 𝓕).F.map fun F =>
          F.card * (Nat.size (SteinerCost.data X r ecl K 𝓕).nV + 1) + 1).sum
        ≤ (𝓕 ++ singles K).length * (X.n * (X.n + 1) + 1) := hfl
      _ ≤ S * (S * (S + 1) + S) := Nat.mul_le_mul hlen (by nlinarith)
      _ = S ^ 3 + 2 * S ^ 2 := by ring
      _ ≤ 3 * S ^ 3 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ S) (show 2 ≤ 3 by omega); omega
      _ ≤ 3 * S ^ (C + 3) := Nat.mul_le_mul_left _ h3

end PaperII.Batch3.SteinerCostProof

#print axioms PaperII.Batch3.SteinerCostProof.corSteinerCostValuesR
