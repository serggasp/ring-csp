module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.PSCount
public import RingCSP.Sparse2.PSExchange
public import RingCSP.Sparse2.PSImage
public import RingCSP.Sparse2.PPOmega
public import RingCSP.Cont.KLemma
public import RingCSP.Cont.KMConts

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

private theorem PSCover_flat {α : Type} (g : ℕ → List α) (B : ℕ) (hg : ∀ i, (g i).length < B) :
    ∀ k, ((List.range (k + 1)).flatMap g).length < (k + 1) * B := by
  intro k
  induction k with
  | zero => simpa using hg 0
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 := hg (k + 1)
    have h2 : (k + 1 + 1) * B = (k + 1) * B + B := by ring
    omega

theorem PSCover_spec (D : PSD) (hok : PSDOK D)
    (hρ : Real.logb 2 ((psDd D : ℝ) * psJ D) ≤ psRho D) :
    (∀ s ∈ psList D, s.Nodup ∧ (∀ i ∈ s, i < (piSets (psI D)).length) ∧
        s.length < 2 * psRho D * psDN (psDd D) (psJ D) (psRho D)) ∧
      ((∃ F, (toSP (psI D)).IsPackIn (Finset.Icc 1 (piN (psI D))) F ∧ F.card = psJ D) →
        ∃ s ∈ psList D, ∃ F ⊆ s.toFinset,
          (toSP (psI D)).IsPackIn (Finset.Icc 1 (piN (psI D))) F ∧ F.card = psJ D ∧
          ∀ F', (toSP (psI D)).IsPackIn (Finset.Icc 1 (piN (psI D))) F' → F'.card = psJ D →
            (toSP (psI D)).weight F' ≤ (toSP (psI D)).weight F) ∧
      (psList D).length < psHL D * psDN (psDd D) (psJ D) (psRho D) ^ psRho D := by
  classical
  obtain ⟨hI, hd, hr1, hj2, hjm, -, hPn, -, -⟩ := id hok
  have hPn2 : 2 ≤ psPn D := by
    rw [hPn]; exact (RingCSP.Sparse.HashLen_spec _).2.two_le
  have hHL : 1 ≤ psHL D := by
    unfold psHL; exact Nat.mul_pos (by omega) (by omega)
  -- the containers of each hash entry
  have hconts : ∀ hi, (psConts D hi).toFinset =
      containers (piSets (psI D)).length (psRho D)
        (psDN (psDd D) (psJ D) (psRho D)) (psMem D hi) :=
    fun hi => contsSpec_toFinset _ _ _ _ (PSCount_down D hi) hr1
  have hcontS : ∀ hi, ∀ C ∈ psConts D hi,
      C.card < 2 * psRho D * psDN (psDd D) (psJ D) (psRho D) ∧
        C ⊆ Finset.range (piSets (psI D)).length := by
    intro hi C hC
    have hC' : C ∈ containers (piSets (psI D)).length (psRho D)
        (psDN (psDd D) (psJ D) (psRho D)) (psMem D hi) := by
      rw [← hconts hi, List.mem_toFinset]; exact hC
    exact (container_lemma (piSets (psI D)).length (psRho D)
      (psDN (psDd D) (psJ D) (psRho D)) (psMem D hi) (PSCount_down D hi) hr1
      (PSCount_lt D hok hρ hi)).2.2 C hC'
  refine ⟨?_, ?_, ?_⟩
  · -- sizes, indices and count of the listed sets
    intro s hs
    unfold psList at hs
    obtain ⟨hi, -, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hcard, hsub⟩ := hcontS hi C hC
    refine ⟨Finset.sort_nodup _ _, ?_, ?_⟩
    · intro i hi'
      exact Finset.mem_range.mp (hsub ((Finset.mem_sort _).mp hi'))
    · rw [sortL_length]; exact hcard
  · -- the covering part
    rintro ⟨F0, hF0, hF0c⟩
    set I := toSP (psI D) with hIdef
    have hcardset : ∀ i, i < (piSets (psI D)).length →
        (I.setOf i).card ≤ psDd D := by
      intro i hi
      have hmem : (piSets (psI D)).getD i [] ∈ piSets (psI D) := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact (hI.2 _ hmem).2.1
    let Fam : Finset (Finset ℕ) := (Finset.range (piSets (psI D)).length).powerset.filter
      (fun F => I.IsPackIn (Finset.Icc 1 (piN (psI D))) F ∧ F.card = psJ D)
    have hmemFam : ∀ F, F ∈ Fam ↔ I.IsPackIn (Finset.Icc 1 (piN (psI D))) F ∧ F.card = psJ D := by
      intro F
      unfold Fam
      rw [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨fun i hi => Finset.mem_range.mpr (h.1.1 i hi).1, h⟩
    have hF0Fam : F0 ∈ Fam := (hmemFam F0).mpr ⟨hF0, hF0c⟩
    obtain ⟨F, hFFam, hFmax⟩ := Finset.exists_max_image Fam (fun F => I.omega F) ⟨F0, hF0Fam⟩
    obtain ⟨hFpk, hFc⟩ := (hmemFam F).mp hFFam
    have hpref : I.IsPreferred (psJ D) (Finset.Icc 1 (piN (psI D))) F := by
      unfold SPInst.IsPreferred
      refine ⟨hFpk, hFc, fun F' hF' hF'c => ?_⟩
      exact hFmax F' ((hmemFam F').mpr ⟨hF', hF'c⟩)
    have hFm : ∀ i ∈ F, i < (piSets (psI D)).length := fun i hi => (hFpk.1 i hi).1
    have hn : 1 ≤ piN (psI D) := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
      have hmem : (piSets (psI D)).getD i [] ∈ piSets (psI D) := by
        rw [List.getD_eq_getElem _ _ (hFm i hi)]; exact List.getElem_mem (hFm i hi)
      obtain ⟨hne, -, -⟩ := hI.2 _ hmem
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      have hxS : x ∈ I.setOf i := List.mem_toFinset.mpr hx
      have hx' := Finset.mem_Icc.mp ((hFpk.1 i hi).2 hxS)
      omega
    have hU : F.biUnion I.setOf ⊆ Finset.Icc 1 (piN (psI D)) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      exact (hFpk.1 i hi).2 hxi
    have hUc : (F.biUnion I.setOf).card ≤ psDd D * psJ D := by
      calc (F.biUnion I.setOf).card ≤ ∑ i ∈ F, (I.setOf i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ F, psDd D := Finset.sum_le_sum fun i hi => hcardset i (hFm i hi)
        _ = psDd D * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = psDd D * psJ D := by rw [hFc]
    have hN : 1 ≤ psN (psDd D) (psJ D) := by
      unfold psN; exact Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
    have hUN : (F.biUnion I.setOf).card ^ 2 ≤ psN (psDd D) (psJ D) := by
      unfold psN; exact Nat.pow_le_pow_left hUc 2
    obtain ⟨hi, hhi, hinj⟩ := PSImage_inj (piN (psI D)) (psN (psDd D) (psJ D)) hn hN
      (F.biUnion I.setOf) hU hUN
    have hhi' : hi < psHL D := by
      unfold psHL; rw [hPn]; exact hhi
    have hinj' : Set.InjOn (hashP (psPn D) (psN (psDd D) (psJ D)) hi)
        ((F.biUnion I.setOf : Finset ℕ) : Set ℕ) := by
      rw [hPn]; exact hinj
    have hmem := PSExchange_mem D hok hi F hpref hinj'
    have hFsub : F ⊆ Finset.range (piSets (psI D)).length :=
      fun i hi' => Finset.mem_range.mpr (hFm i hi')
    obtain ⟨C, hCmem, hFC⟩ := (container_lemma (piSets (psI D)).length (psRho D)
      (psDN (psDd D) (psJ D) (psRho D)) (psMem D hi) (PSCount_down D hi) hr1
      (PSCount_lt D hok hρ hi)).1 F hFsub hmem
    have hCc : C ∈ psConts D hi := by
      rw [← List.mem_toFinset, hconts hi]; exact hCmem
    refine ⟨sortL C, ?_, F, ?_, hFpk, hFc, ?_⟩
    · unfold psList
      exact List.mem_flatMap.mpr ⟨hi, List.mem_range.mpr hhi', List.mem_map.mpr ⟨C, hCc, rfl⟩⟩
    · rw [sortL_toFinset]; exact hFC
    · intro F' hF' hF'c
      exact PPOmega_weight I F' F (fun i hi' => (hF'.1 i hi').1) hFm (hpref.2.2 F' hF' hF'c)
  · -- the count
    have hlen : ∀ hi, ((psConts D hi).map sortL).length < psDN (psDd D) (psJ D) (psRho D) ^ psRho D := by
      intro hi
      rw [List.length_map]
      exact lt_of_le_of_lt (contsSpec_length_le _ _ _ _ (PSCount_down D hi))
        (PSCount_lt D hok hρ hi)
    obtain ⟨k, hk⟩ : ∃ k, psHL D = k + 1 := ⟨psHL D - 1, by omega⟩
    unfold psList
    rw [hk]
    have key := PSCover_flat (fun hi => (psConts D hi).map sortL)
      (psDN (psDd D) (psJ D) (psRho D) ^ psRho D) hlen k
    exact key

end RingCSP.Sparse2
