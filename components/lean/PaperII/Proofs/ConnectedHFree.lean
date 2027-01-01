/-
Proof of `cor:connected-H-free`, reduction form (`PaperII.Batch3.CorConnectedHFreeR`). Does not
depend on `TandonHyp`.

* `mem_pairs`: the pairs are `(R, {A ⊆ R : A ≠ R})` for exactly the sets `R` with a copy of a graph
  of `𝓗` on all of `R`.
* `induced_iff`, `copy_iff`: `G[U]` has an induced copy (a copy) of `H` iff some `R ⊆ U` with
  `|R| = |V(H)|` has `G[R] ≅ H` (a bijective homomorphism `H → G[R]`).
* `nodup_pairs`: distinct sublists of `0, …, n-1` have distinct sets.
-/
import PaperII.Proofs.ConnTools

namespace PaperII.Batch3.HFreeProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3

variable (X : VGraph)

lemma mem_sublists_toFinset (R : Finset (Fin X.n)) :
    R ∈ (List.finRange X.n).sublists.map List.toFinset := by
  rw [List.mem_map]
  refine ⟨(List.finRange X.n).filter (· ∈ R), List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext v; simp

lemma nodup_sublists_toFinset : ((List.finRange X.n).sublists.map List.toFinset).Nodup := by
  refine List.Nodup.map_on (fun l₁ h₁ l₂ h₂ h => ?_) (List.nodup_sublists.mpr (List.nodup_finRange _))
  have hp : (List.finRange X.n).Pairwise (· < ·) := (List.sortedLT_finRange X.n).pairwise
  have p₁ := hp.sublist (List.mem_sublists.mp h₁)
  have p₂ := hp.sublist (List.mem_sublists.mp h₂)
  refine p₁.eq_of_mem_iff p₂ fun a => ?_
  rw [← List.mem_toFinset, h, List.mem_toFinset]

lemma induced_iff (U : Finset (Fin X.n)) (q : ℕ) (H : SimpleGraph (Fin q)) :
    (∃ R ⊆ U, R.card = q ∧ Nonempty (X.G.induce (R : Set (Fin X.n)) ≃g H)) ↔
      Nonempty (H ↪g X.G.induce (U : Set (Fin X.n))) := by
  classical
  constructor
  · rintro ⟨R, hRU, -, ⟨e⟩⟩
    have hle : (R : Set (Fin X.n)) ≤ (U : Set (Fin X.n)) := Finset.coe_subset.mpr hRU
    exact ⟨(X.G.induceHomOfLE hle).comp e.symm.toEmbedding⟩
  · rintro ⟨f⟩
    let g : H ↪g X.G := (SimpleGraph.Embedding.induce (U : Set (Fin X.n))).comp f
    let R : Finset (Fin X.n) := Finset.univ.image g
    have hR : (R : Set (Fin X.n)) = Set.range g := by ext v; simp [R]
    refine ⟨R, fun v hv => ?_, ?_, ?_⟩
    · simp only [R, Finset.mem_image] at hv
      obtain ⟨a, -, rfl⟩ := hv
      exact (f a).2
    · rw [Finset.card_image_of_injective _ g.injective]; simp
    · rw [hR]; exact ⟨g.isoInduceRange.symm⟩

lemma copy_iff (U : Finset (Fin X.n)) (q : ℕ) (H : SimpleGraph (Fin q)) :
    (∃ R ⊆ U, R.card = q ∧ ∃ f : Fin q → (R : Set (Fin X.n)), Function.Bijective f ∧
        ∀ a b, H.Adj a b → X.G.Adj (f a) (f b)) ↔
      ∃ f : Fin q → (U : Set (Fin X.n)), Function.Injective f ∧
        ∀ a b, H.Adj a b → X.G.Adj (f a) (f b) := by
  classical
  constructor
  · rintro ⟨R, hRU, -, f, hf, hadj⟩
    refine ⟨fun a => ⟨(f a).1, Finset.mem_coe.mpr (hRU (f a).2)⟩, fun a b h => ?_, hadj⟩
    exact hf.1 (Subtype.ext (congrArg Subtype.val h :))
  · rintro ⟨f, hf, hadj⟩
    let R : Finset (Fin X.n) := Finset.univ.image fun a => (f a).1
    have hinj : Function.Injective fun a => (f a).1 := fun a b h => hf (Subtype.ext h)
    refine ⟨R, fun v hv => ?_, ?_, fun a => ⟨(f a).1, by simp [R]⟩, ⟨fun a b h => ?_, ?_⟩, hadj⟩
    · simp only [R, Finset.mem_image] at hv
      obtain ⟨a, -, rfl⟩ := hv
      exact (f a).2
    · rw [Finset.card_image_of_injective _ hinj]; simp
    · exact hinj (congrArg Subtype.val h :)
    · rintro ⟨v, hv⟩
      simp only [R, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hv
      obtain ⟨a, rfl⟩ := hv
      exact ⟨a, rfl⟩

open Classical in
lemma mem_pairs (𝓗 : HFree.GraphFam) (induced : Bool)
    (p : Finset (Fin X.n) × Finset (Finset (Fin X.n))) :
    p ∈ HFree.pairs X 𝓗 induced ↔ ∃ R : Finset (Fin X.n),
      (∃ H ∈ 𝓗, R.card = H.1 ∧
        if induced then Nonempty (X.G.induce (R : Set (Fin X.n)) ≃g H.2)
        else ∃ f : Fin H.1 → (R : Set (Fin X.n)), Function.Bijective f ∧
          ∀ a b, H.2.Adj a b → X.G.Adj (f a) (f b)) ∧ p = (R, R.powerset.erase R) := by
  unfold HFree.pairs
  rw [List.mem_map]
  constructor
  · rintro ⟨R, hR, rfl⟩
    rw [List.mem_filter, decide_eq_true_iff] at hR
    exact ⟨R, hR.2, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, List.mem_filter.mpr ⟨mem_sublists_toFinset X R, decide_eq_true_iff.mpr hR⟩, rfl⟩

theorem corConnectedHFreeR : CorConnectedHFreeR := by
  intro 𝓗 p hp h𝓗 X induced
  classical
  refine ⟨fun s h => ?_, ?_, ?_⟩
  · unfold HFree.count Local.count
    congr 1
    refine Finset.filter_congr fun U _ => ?_
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro hno q hq
      obtain ⟨R, ⟨H, hH, hcard, hc⟩, rfl⟩ := (mem_pairs X 𝓗 induced q).mp hq
      simp only [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨fun hRU => hno ⟨H, hH, ?_⟩, Finset.inter_subset_right⟩
      have hRU' : R ⊆ U := by rw [← hRU]; exact Finset.inter_subset_left
      cases induced
      · simp only [Bool.false_eq_true, ite_false] at hc ⊢
        exact (copy_iff X U H.1 H.2).mp ⟨R, hRU', hcard, hc⟩
      · simp only [ite_true] at hc ⊢
        exact (induced_iff X U H.1 H.2).mp ⟨R, hRU', hcard, hc⟩
    · rintro hall ⟨H, hH, hc⟩
      have key : ∃ R ⊆ U, R.card = H.1 ∧
          if induced then Nonempty (X.G.induce (R : Set (Fin X.n)) ≃g H.2)
          else ∃ f : Fin H.1 → (R : Set (Fin X.n)), Function.Bijective f ∧
            ∀ a b, H.2.Adj a b → X.G.Adj (f a) (f b) := by
        cases induced
        · simp only [Bool.false_eq_true, ite_false] at hc ⊢
          exact (copy_iff X U H.1 H.2).mpr hc
        · simp only [ite_true] at hc ⊢
          exact (induced_iff X U H.1 H.2).mpr hc
      obtain ⟨R, hRU, hcard, hR⟩ := key
      have hmem := hall _ ((mem_pairs X 𝓗 induced _).mpr ⟨R, ⟨H, hH, hcard, hR⟩, rfl⟩)
      simp only [Finset.mem_erase, Finset.mem_powerset] at hmem
      exact hmem.1 (Finset.inter_eq_right.mpr hRU)
  · unfold HFree.pairs
    refine List.Nodup.map (fun R₁ R₂ h => (Prod.ext_iff.mp h).1) ?_
    exact (nodup_sublists_toFinset X).filter _
  · intro q hq
    obtain ⟨R, ⟨H, hH, hcard, -⟩, rfl⟩ := (mem_pairs X 𝓗 induced q).mp hq
    exact ⟨hcard ▸ h𝓗 H hH, Finset.erase_subset _ _⟩

end PaperII.Batch3.HFreeProof

#print axioms PaperII.Batch3.HFreeProof.corConnectedHFreeR
