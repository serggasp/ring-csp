module

public import RingCSP.HS.Basic

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

theorem A06_range_sum (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ∑ j ∈ Finset.range n, if p j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]

theorem A06_countP_zip (L : List (ℕ × ℕ × ℤ)) (M : List Bool) (v : ℕ) :
    (((L.zip M).filter fun p => p.2).map Prod.fst).countP (fun a => decide (a.1 = v)) =
      (List.range L.length).countP
        (fun j => M.getD j false && decide ((L.getD j (0, 0, 0)).1 = v)) := by
  induction L generalizing M with
  | nil => simp
  | cons a L ih =>
    cases M with
    | nil => simp [List.range_succ_eq_map, List.countP_map]
    | cons b M =>
      cases b <;>
        simp [List.zip_cons_cons, List.range_succ_eq_map, List.countP_cons,
          List.countP_map, Function.comp_def, ih]

theorem length_maskZ (r : ℕ) (Z : Finset ℕ) : (G.maskZ r Z).length = G.arcs.length := by
  simp [maskZ, m]

theorem A06_mask_getD (r : ℕ) (Z : Finset ℕ) {j : ℕ} (hj : j < G.m) :
    (G.maskZ r Z).getD j false = decide (G.InH r Z j) := by
  simp [maskZ, List.getD_eq_getElem?_getD, hj]

theorem A06_outDeg (r : ℕ) (Z : Finset ℕ) (v : ℕ) :
    (G.sub (G.maskZ r Z)).outDeg v =
      ∑ j ∈ Finset.range G.m, if G.InH r Z j ∧ G.tl j = v then 1 else 0 := by
  unfold outDeg
  rw [← List.countP_eq_length_filter]
  simp only [sub]
  rw [A06_countP_zip, A06_range_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < G.m := Finset.mem_range.mp hj
  rw [A06_mask_getD r Z hj']
  by_cases h : G.InH r Z j <;> simp [tl, h]

theorem outDeg_le (hG : G.WellFormed) {r : ℕ} {Z : Finset ℕ} (hZ : (G.FamZ r Z).Nonempty)
    (v : ℕ) : (G.sub (G.maskZ r Z)).outDeg v ≤ alsxD G.n r := by
  rw [A06_outDeg]
  have hc : 0 < (G.FamZ r Z).card := Finset.card_pos.mpr hZ
  have hF : ∀ j, G.FamZ r (insert j Z) = (G.FamZ r Z).filter (fun N => j ∈ N) := by
    intro j
    ext N
    simp only [FamZ, Fam, Finset.mem_filter, Finset.insert_subset_iff]
    tauto
  -- members of F_Z are connector sets
  have hconn : ∀ N ∈ G.FamZ r Z, G.IsConn r N := by
    intro N hN
    have h := (Finset.mem_filter.mp hN).1
    have h' := (Finset.mem_filter.mp h).2
    exact h'.1
  -- the counting bound: at most one arc of each member leaves v
  have hone : ∀ N ∈ G.FamZ r Z,
      ∑ j ∈ Finset.range G.m,
        (if (G.InH r Z j ∧ G.tl j = v) ∧ j ∈ N then 1 else 0) ≤ 1 := by
    intro N hN
    have hcN := hconn N hN
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact hcN.2.2.1 ha.2.2 hb.2.2 (by rw [ha.2.1.2, hb.2.1.2])
  -- double counting
  have hdouble : ∑ j ∈ Finset.range G.m,
      (if G.InH r Z j ∧ G.tl j = v then 1 else 0) *
        (G.FamZ r (insert j Z)).card ≤ (G.FamZ r Z).card := by
    calc ∑ j ∈ Finset.range G.m,
          (if G.InH r Z j ∧ G.tl j = v then 1 else 0) * (G.FamZ r (insert j Z)).card
        = ∑ j ∈ Finset.range G.m, ∑ N ∈ G.FamZ r Z,
            (if G.InH r Z j ∧ G.tl j = v then 1 else 0) * (if j ∈ N then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hF j, Finset.card_filter, Finset.mul_sum]
      _ = ∑ N ∈ G.FamZ r Z, ∑ j ∈ Finset.range G.m,
            (if G.InH r Z j ∧ G.tl j = v then 1 else 0) * (if j ∈ N then 1 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ N ∈ G.FamZ r Z, 1 := by
          apply Finset.sum_le_sum
          intro N hN
          have : ∀ j, (if G.InH r Z j ∧ G.tl j = v then 1 else 0) * (if j ∈ N then 1 else 0)
              = (if (G.InH r Z j ∧ G.tl j = v) ∧ j ∈ N then 1 else 0) := by
            intro j
            by_cases h1 : G.InH r Z j ∧ G.tl j = v <;> by_cases h2 : j ∈ N <;> simp [h1, h2]
          simp only [this]
          exact hone N hN
      _ = (G.FamZ r Z).card := by simp
  -- conclude
  have hK : (∑ j ∈ Finset.range G.m, if G.InH r Z j ∧ G.tl j = v then 1 else 0) *
      (G.FamZ r Z).card ≤ alsxD G.n r * (G.FamZ r Z).card := by
    rw [Finset.sum_mul]
    calc ∑ j ∈ Finset.range G.m, (if G.InH r Z j ∧ G.tl j = v then 1 else 0) * (G.FamZ r Z).card
        ≤ ∑ j ∈ Finset.range G.m, alsxD G.n r *
            ((if G.InH r Z j ∧ G.tl j = v then 1 else 0) * (G.FamZ r (insert j Z)).card) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases h1 : G.InH r Z j ∧ G.tl j = v
          · simp only [h1, and_self, ite_true, one_mul]
            exact h1.1
          · simp [h1]
      _ = alsxD G.n r * ∑ j ∈ Finset.range G.m,
            (if G.InH r Z j ∧ G.tl j = v then 1 else 0) *
              (G.FamZ r (insert j Z)).card := by
          rw [Finset.mul_sum]
      _ ≤ alsxD G.n r * (G.FamZ r Z).card := Nat.mul_le_mul_left _ hdouble
  exact Nat.le_of_mul_le_mul_right hK hc

end RingCSPSpecHamSparse.ZDigraph
