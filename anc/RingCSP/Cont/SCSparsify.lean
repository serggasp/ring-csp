module

public import RingCSP.Cont.SCDown
public import RingCSP.Cont.SCSize
public import RingCSP.Cont.KLemma
public import RingCSP.Cont.KMConts

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

/-- A fold of `max` starts at or above its initial value. -/
private theorem le_foldl_max_acc (g : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl (fun acc j => max acc (g j)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (le_max_left _ _) (ih _)

/-- A fold of `max` dominates each of its list entries. -/
private theorem le_foldl_max_mem (g : ℕ → ℕ) (l : List ℕ) (a i : ℕ) (hi : i ∈ l) :
    g i ≤ l.foldl (fun acc j => max acc (g j)) a := by
  induction l generalizing a with
  | nil => simp at hi
  | cons x l ih =>
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact le_trans (le_max_right _ _) (le_foldl_max_acc g l _)
    · exact ih _ hi'

/-- Every set has at most `scK` elements. -/
private theorem card_le_scK (I : SCInst) (i : ℕ) (hi : i < I.m) : (I.setOf i).card ≤ scK I :=
  le_trans (le_foldl_max_mem (fun i => (I.setOf i).card) (List.range I.m) 0 i
    (List.mem_range.mpr hi)) (le_max_right _ _)

private theorem scK_pos (I : SCInst) : 1 ≤ scK I := le_max_left _ _

private theorem scConts_eq (I : SCInst) :
    scConts I = contsSpec I.m (scL I.n) (scD I.n (scK I)) (memSC I) := rfl

private theorem scConts_mem_iff (I : SCInst) (hℓ : 1 ≤ scL I.n) (C : Finset ℕ) :
    C ∈ scConts I ↔ C ∈ containers I.m (scL I.n) (scD I.n (scK I)) (memSC I) := by
  rw [← List.mem_toFinset, scConts_eq, contsSpec_toFinset I.m (scL I.n) (scD I.n (scK I))
    (memSC I) (memSC_downClosed I) hℓ]

private theorem container_facts (I : SCInst) (hwf : I.WellFormed) (hℓ : 1 ≤ scL I.n)
    (h2 : 2 * scK I * scL I.n ≤ I.n) :
    (∀ S, S ⊆ range I.m → memSC I S = true →
        ∃ C ∈ containers I.m (scL I.n) (scD I.n (scK I)) (memSC I), S ⊆ C) ∧
      ∀ C ∈ containers I.m (scL I.n) (scD I.n (scK I)) (memSC I),
        C.card < 2 * scL I.n * scD I.n (scK I) ∧ C ⊆ range I.m := by
  have hsmall := famLe_memSC_card_lt I (scK I) hwf (scK_pos I) (fun i hi => card_le_scK I i hi) hℓ h2
  have h := container_lemma I.m (scL I.n) (scD I.n (scK I)) (memSC I) (memSC_downClosed I) hℓ hsmall
  exact ⟨h.1, h.2.2⟩

theorem scConts_cover (I : SCInst) (hwf : I.WellFormed) (hℓ : 1 ≤ scL I.n)
    (h2 : 2 * scK I * scL I.n ≤ I.n) (S : Finset ℕ) (hS : I.IsCover S) :
    ∃ C ∈ scConts I, ∃ S' ⊆ C, I.IsCover S' ∧ I.weight S' ≤ I.weight S := by
  have hSr : S ⊆ range I.m := fun i hi => mem_range.mpr (hS.1 i hi)
  let F : Finset (Finset ℕ) :=
    (range I.m).powerset.filter fun T => unionOf I T = range I.n
  have hSF : S ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hSr, hS.2⟩
  obtain ⟨T, hTF, hmin⟩ := Finset.exists_min_image F (setWt (scW I)) ⟨S, hSF⟩
  have hT := mem_filter.mp hTF
  have hTr : T ⊆ range I.m := mem_powerset.mp hT.1
  have hTU : unionOf I T = range I.n := hT.2
  have hmemT : memSC I T = true := by
    unfold memSC
    simp only [decide_eq_true_eq]
    refine ⟨hTr, fun S' hS' hU => ?_⟩
    rw [hTU] at hU
    exact hmin S' (mem_filter.mpr ⟨hS', hU⟩)
  have hC := (container_facts I hwf hℓ h2).1 T hTr hmemT
  obtain ⟨C, hCmem, hTC⟩ := hC
  refine ⟨C, (scConts_mem_iff I hℓ C).mpr hCmem, T, hTC,
    ⟨fun i hi => mem_range.mp (hTr hi), hTU⟩, ?_⟩
  by_contra hcon
  have hlt : I.weight S < I.weight T := not_le.mp hcon
  have hsc : setWt (scW I) S < setWt (scW I) T :=
    (lexWt_lt_iff (I.m * 2 ^ I.m) I.m I.wtOf le_rfl S T hSr hTr).mpr (Or.inl hlt)
  have := hmin S hSF
  omega

theorem scConts_bounds (I : SCInst) (hwf : I.WellFormed) (hℓ : 1 ≤ scL I.n)
    (h2 : 2 * scK I * scL I.n ≤ I.n) :
    (scConts I).length < scD I.n (scK I) ^ scL I.n ∧
      ∀ C ∈ scConts I, C.card < 2 * scL I.n * scD I.n (scK I) ∧ C ⊆ range I.m := by
  refine ⟨?_, fun C hC => (container_facts I hwf hℓ h2).2 C ((scConts_mem_iff I hℓ C).mp hC)⟩
  have h1 := contsSpec_length_le I.m (scL I.n) (scD I.n (scK I)) (memSC I) (memSC_downClosed I)
  have h3 := famLe_memSC_card_lt I (scK I) hwf (scK_pos I) (fun i hi => card_le_scK I i hi) hℓ h2
  rw [scConts_eq]
  exact lt_of_le_of_lt h1 h3

end RingCSP.Cont.SC
