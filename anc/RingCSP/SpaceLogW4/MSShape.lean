module

public import RingCSP.SpaceLogW4.W4Defs

@[expose] public section

namespace RingCSP.SpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW4

variable {n m : ℕ} (F : Fin m → List (Fin n × Bool))

theorem MSShape_pos (hm : 1 ≤ m) (hne : ∀ j, F j ≠ []) : 0 < litOcc F := by
  unfold litOcc
  have h0 : 0 < (F ⟨0, hm⟩).length := List.length_pos_iff.mpr (hne ⟨0, hm⟩)
  exact lt_of_lt_of_le h0
    (Finset.single_le_sum (f := fun j : Fin m => (F j).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m)))

theorem MSShape_msLit_occ (j : Fin m) (i : Fin (F j).length) :
    msLit F (msOcc F ⟨j, i⟩) = (F j).get i := by
  unfold msLit msJ msI
  rw [Equiv.symm_apply_apply]

theorem MSShape_mem_X (o : Fin (litOcc F)) : msX F o ∈ msScope F o := by
  unfold msScope
  split <;> simp

theorem MSShape_mem_Z (o : Fin (litOcc F)) : msZ F o ∈ msScope F o := by
  unfold msScope
  split <;> simp

theorem MSShape_card_pos (o : Fin (litOcc F)) : 0 < (msScope F o).card :=
  Finset.card_pos.mpr ⟨msX F o, MSShape_mem_X F o⟩

theorem MSShape_card_le (o : Fin (litOcc F)) : (msScope F o).card ≤ 3 := by
  unfold msScope
  have h1 : ({msX F o, msZ F o} : Finset (Fin (n + litOcc F))).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  split
  · refine (Finset.card_union_le _ _).trans ?_
    simp only [Finset.card_singleton]
    omega
  · simp only [Finset.union_empty]
    omega

theorem MSShape_cwidth (o : Fin (litOcc F)) :
    (msShape F).cwidth o = ((msScope F o).card : ℝ) := by
  unfold Shape.cwidth Shape.width
  simp [msShape]

theorem ms_reduced (hm : 1 ≤ m) (hne : ∀ j, F j ≠ []) (hcov : ∀ x, ∃ j, ∃ l ∈ F j, l.1 = x) :
    (msShape F).Reduced := by
  refine ⟨MSShape_pos F hm hne, fun o => ⟨msX F o, MSShape_mem_X F o⟩, fun _ => le_rfl, ?_⟩
  intro x
  refine Fin.addCases (motive := fun x => ∃ c, x ∈ (msShape F).scope c) (fun i => ?_)
    (fun o => ⟨o, MSShape_mem_Z F o⟩) x
  obtain ⟨j, l, hl, hx⟩ := hcov i
  obtain ⟨ii, hii⟩ := List.mem_iff_get.mp hl
  refine ⟨msOcc F ⟨j, ii⟩, ?_⟩
  have hX : msX F (msOcc F ⟨j, ii⟩) = Fin.castAdd (litOcc F) i := by
    unfold msX
    rw [MSShape_msLit_occ, hii, hx]
  rw [← hX]
  exact MSShape_mem_X F (msOcc F ⟨j, ii⟩)

theorem ms_costNu : costNu (msShape F) = n + litOcc F + 1 := by
  simp [costNu, Shape.FullAssign, msShape, Fintype.card_pi, Nat.size_pow]

theorem ms_costBeta (W : ℕ) : costBeta (msShape F) W = betaFor 1 (litOcc F * W) := by
  unfold costBeta
  rfl

theorem ms_m_le (hne : ∀ j, F j ≠ []) : m ≤ litOcc F := by
  unfold litOcc
  calc m = ∑ _j : Fin m, 1 := by simp
    _ ≤ ∑ j, (F j).length := Finset.sum_le_sum fun j _ => by
        have := List.length_pos_iff.mpr (hne j)
        omega

theorem ms_n_le (hcov : ∀ x, ∃ j, ∃ l ∈ F j, l.1 = x) : n ≤ litOcc F := by
  have hs : Function.Surjective (fun o : Fin (litOcc F) => (msLit F o).1) := by
    intro x
    obtain ⟨j, l, hl, hx⟩ := hcov x
    obtain ⟨ii, hii⟩ := List.mem_iff_get.mp hl
    refine ⟨msOcc F ⟨j, ii⟩, ?_⟩
    show (msLit F (msOcc F ⟨j, ii⟩)).1 = x
    rw [MSShape_msLit_occ, hii, hx]
  have := Fintype.card_le_of_surjective _ hs
  simpa using this

theorem ms_width (hm : 1 ≤ m) (hne : ∀ j, F j ≠ []) :
    (litOcc F : ℝ) ≤ (msShape F).totalWidth ∧ (msShape F).totalWidth ≤ 3 * litOcc F ∧
      0 < (msShape F).maxWidth ∧ (msShape F).maxWidth ≤ 3 := by
  have hp := MSShape_pos F hm hne
  have hlo : ∀ o : Fin (litOcc F), (1 : ℝ) ≤ (msShape F).cwidth o := fun o => by
    rw [MSShape_cwidth]
    exact_mod_cast Nat.succ_le_of_lt (MSShape_card_pos F o)
  have hhi : ∀ o : Fin (litOcc F), (msShape F).cwidth o ≤ 3 := fun o => by
    rw [MSShape_cwidth]
    exact_mod_cast MSShape_card_le F o
  have hsum_lo : (litOcc F : ℝ) ≤ ∑ o : Fin (litOcc F), (msShape F).cwidth o := by
    calc (litOcc F : ℝ) = ∑ _o : Fin (litOcc F), (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun o _ => hlo o
  have hsum_hi : ∑ o : Fin (litOcc F), (msShape F).cwidth o ≤ 3 * litOcc F := by
    calc ∑ o : Fin (litOcc F), (msShape F).cwidth o ≤ ∑ _o : Fin (litOcc F), (3 : ℝ) :=
          Finset.sum_le_sum fun o _ => hhi o
      _ = 3 * litOcc F := by simp [mul_comm]
  have : Nonempty (Fin (litOcc F)) := ⟨⟨0, hp⟩⟩
  have hmax_pos : 0 < (msShape F).maxWidth := by
    have hbdd : BddAbove (Set.range (msShape F).cwidth) := (Set.finite_range _).bddAbove
    have h := le_ciSup hbdd (⟨0, hp⟩ : Fin (litOcc F))
    have h1 := hlo ⟨0, hp⟩
    unfold Shape.maxWidth
    linarith
  have hmax_le : (msShape F).maxWidth ≤ 3 := by
    unfold Shape.maxWidth
    apply ciSup_le
    intro o
    exact hhi o
  unfold Shape.totalWidth
  exact ⟨hsum_lo, hsum_hi, hmax_pos, hmax_le⟩

end RingCSP.SpaceLogW4
