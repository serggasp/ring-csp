module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpecSpaceLogW3

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

def BondTwo_P (y : ℕ → ℕ) (k : ℕ) : ℕ := ∑ t ∈ Finset.range k, y t

theorem BondTwo_P_zero (y : ℕ → ℕ) : BondTwo_P y 0 = 0 := by simp [BondTwo_P]

theorem BondTwo_P_succ (y : ℕ → ℕ) (k : ℕ) : BondTwo_P y (k + 1) = BondTwo_P y k + y k := by
  simp [BondTwo_P, Finset.sum_range_succ]

theorem BondTwo_P_le (y : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) : BondTwo_P y j ≤ BondTwo_P y k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem BondTwo_last_ne_zero {eo : Bool} {r i a y b : ℕ} (h : i + 1 = r)
    (hne : bondTwo eo r i a y b ≠ 0) :
    ((eo && decide ((if i = 0 then 0 else a) + y = 1)) ||
      (!eo && decide ((if i = 0 then 0 else a) + y ≤ 1))) = true := by
  unfold bondTwo at hne
  dsimp only at hne
  rw [if_pos h] at hne
  by_contra hc
  exact hne (if_neg hc)

theorem BondTwo_mid_ne_zero {eo : Bool} {r i a y b : ℕ} (h : ¬ i + 1 = r)
    (hne : bondTwo eo r i a y b ≠ 0) :
    b = (if i = 0 then 0 else a) + y ∧ (if i = 0 then 0 else a) + y ≤ 1 := by
  unfold bondTwo at hne
  dsimp only at hne
  rw [if_neg h] at hne
  by_contra hc
  exact hne (if_neg hc)

theorem BondTwo_last_val {eo : Bool} {r i a y b : ℕ} (h : i + 1 = r)
    (hc : ((eo && decide ((if i = 0 then 0 else a) + y = 1)) ||
      (!eo && decide ((if i = 0 then 0 else a) + y ≤ 1))) = true) :
    bondTwo eo r i a y b = 1 := by
  unfold bondTwo
  dsimp only
  rw [if_pos h, if_pos hc]

theorem BondTwo_mid_val {eo : Bool} {r i a y b : ℕ} (h : ¬ i + 1 = r)
    (hc : b = (if i = 0 then 0 else a) + y ∧ (if i = 0 then 0 else a) + y ≤ 1) :
    bondTwo eo r i a y b = 1 := by
  unfold bondTwo
  dsimp only
  rw [if_neg h, if_pos hc]

theorem BondTwo_chainN (eo : Bool) (n : ℕ) (B : ℕ → ℕ)
    (hB : ∀ k, B k = if k = 0 ∨ k = n + 1 then 1 else 2) (y : ℕ → ℕ) :
    ∑ ℓ : (j : Fin (n + 2)) → Fin (B j), ∏ i : Fin (n + 1),
      bondTwo eo (n + 1) i (ℓ ⟨i.val, by omega⟩) (y i.val) (ℓ ⟨i.val + 1, by omega⟩) =
    if (eo && decide (BondTwo_P y (n + 1) = 1)) || (!eo && decide (BondTwo_P y (n + 1) ≤ 1))
    then 1 else 0 := by
  classical
  have hB0 : B 0 = 1 := by rw [hB]; simp
  have hBn : B (n + 1) = 1 := by rw [hB]; simp
  have hcond_le : ∀ P : ℕ, ((eo && decide (P = 1)) || (!eo && decide (P ≤ 1))) = true → P ≤ 1 := by
    intro P h
    cases eo <;> simp at h <;> omega
  let v : (j : Fin (n + 2)) → ℕ :=
    fun j => if j.val = 0 ∨ j.val = n + 1 then 0 else min (BondTwo_P y j.val) 1
  have hv : ∀ j : Fin (n + 2), v j < B j := by
    intro j
    rw [hB]
    simp only [v]
    split_ifs <;> omega
  let ls : (j : Fin (n + 2)) → Fin (B j) := fun j => ⟨v j, hv j⟩
  have hls : BondTwo_P y (n + 1) ≤ 1 → ∀ k (hk : k < n + 2), k ≤ n →
      ((ls ⟨k, hk⟩ : Fin (B k)) : ℕ) = BondTwo_P y k := by
    intro hP k hk hkn
    have hPk := BondTwo_P_le y (show k ≤ n + 1 by omega)
    show v ⟨k, hk⟩ = BondTwo_P y k
    by_cases h0 : k = 0
    · subst h0
      simp [v, BondTwo_P_zero]
    · simp only [v]
      rw [if_neg (show ¬(k = 0 ∨ k = n + 1) by omega)]
      omega
  have hsls : BondTwo_P y (n + 1) ≤ 1 → ∀ k (hk : k < n + 1),
      (if k = 0 then 0 else ((ls ⟨k, by omega⟩ : Fin (B k)) : ℕ)) = BondTwo_P y k := by
    intro hP k hk
    by_cases h0 : k = 0
    · subst h0
      simp [BondTwo_P_zero]
    · rw [if_neg h0, hls hP k (by omega) (by omega)]
  have key : ∀ ℓ : (j : Fin (n + 2)) → Fin (B j),
      (∏ i : Fin (n + 1), bondTwo eo (n + 1) i (ℓ ⟨i.val, by omega⟩) (y i.val)
        (ℓ ⟨i.val + 1, by omega⟩)) ≠ 0 →
      ℓ = ls ∧ ((eo && decide (BondTwo_P y (n + 1) = 1)) ||
        (!eo && decide (BondTwo_P y (n + 1) ≤ 1))) = true := by
    intro ℓ hne
    have hf : ∀ i : Fin (n + 1), bondTwo eo (n + 1) i (ℓ ⟨i.val, by omega⟩) (y i.val)
        (ℓ ⟨i.val + 1, by omega⟩) ≠ 0 :=
      fun i => (Finset.prod_ne_zero_iff.mp hne) i (Finset.mem_univ _)
    have hA : ∀ k (hk : k < n + 1), ((ℓ ⟨k, by omega⟩ : Fin (B k)) : ℕ) = BondTwo_P y k := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 : ((ℓ ⟨0, by omega⟩ : Fin (B 0)) : ℕ) < 1 :=
          lt_of_lt_of_eq (ℓ ⟨0, by omega⟩).isLt hB0
        rw [BondTwo_P_zero]
        omega
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        clear ih
        have hfk : bondTwo eo (n + 1) k (ℓ ⟨k, by omega⟩) (y k) (ℓ ⟨k + 1, by omega⟩) ≠ 0 :=
          hf ⟨k, by omega⟩
        obtain ⟨hb, _⟩ := BondTwo_mid_ne_zero (by omega) hfk
        have hs : (if k = 0 then 0 else ((ℓ ⟨k, by omega⟩ : Fin (B k)) : ℕ)) = BondTwo_P y k := by
          by_cases h0 : k = 0
          · subst h0
            simp [BondTwo_P_zero]
          · rw [if_neg h0, ih']
        rw [hb, hs, BondTwo_P_succ]
    have hS : ∀ k (hk : k < n + 1),
        (if k = 0 then 0 else ((ℓ ⟨k, by omega⟩ : Fin (B k)) : ℕ)) = BondTwo_P y k := by
      intro k hk
      by_cases h0 : k = 0
      · subst h0
        simp [BondTwo_P_zero]
      · rw [if_neg h0, hA k hk]
    have hlast : bondTwo eo (n + 1) n (ℓ ⟨n, by omega⟩) (y n) (ℓ ⟨n + 1, by omega⟩) ≠ 0 :=
      hf ⟨n, by omega⟩
    have hcond := BondTwo_last_ne_zero (by omega) hlast
    rw [hS n (by omega), ← BondTwo_P_succ y n] at hcond
    have hPle := hcond_le _ hcond
    refine ⟨?_, hcond⟩
    funext j
    apply Fin.ext
    show ((ℓ j : Fin (B j)) : ℕ) = v j
    by_cases hj : j.val = 0 ∨ j.val = n + 1
    · have hBj : B j = 1 := by
        rw [hB]
        simp only [if_pos hj]
      have h1 : ((ℓ j : Fin (B j)) : ℕ) < 1 := lt_of_lt_of_eq (ℓ j).isLt hBj
      have h2 : v j = 0 := by
        simp only [v]
        rw [if_pos hj]
      rw [h2]
      omega
    · have hjlt : j.val < n + 1 := by omega
      have hA' : ((ℓ j : Fin (B j)) : ℕ) = BondTwo_P y j.val := hA j.val hjlt
      have hPj := BondTwo_P_le y (show j.val ≤ n + 1 by omega)
      rw [hA']
      simp only [v]
      rw [if_neg hj]
      omega
  by_cases hg : ((eo && decide (BondTwo_P y (n + 1) = 1)) ||
      (!eo && decide (BondTwo_P y (n + 1) ≤ 1))) = true
  · rw [if_pos hg, Finset.sum_eq_single ls]
    · apply Finset.prod_eq_one
      intro i _
      have hPle : BondTwo_P y (n + 1) ≤ 1 := hcond_le _ hg
      by_cases hl : i.val + 1 = n + 1
      · apply BondTwo_last_val hl
        have hs := hsls hPle (i.val) (by omega)
        rw [hs, ← BondTwo_P_succ, show i.val + 1 = n + 1 from hl]
        exact hg
      · have hbi := hls hPle (i.val + 1) (by omega) (by omega)
        have hsi := hsls hPle (i.val) (by omega)
        have hPs := BondTwo_P_succ y i.val
        have hPle' := BondTwo_P_le y (show i.val + 1 ≤ n + 1 by omega)
        refine BondTwo_mid_val hl ⟨?_, ?_⟩
        · rw [hsi, hbi, hPs]
        · rw [hsi, ← hPs]
          exact le_trans hPle' hPle
    · intro ℓ _ hne
      by_contra hf0
      exact hne (key ℓ hf0).1
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro ℓ _
    by_contra hf0
    exact hg (key ℓ hf0).2

theorem BondTwo_chain (eo : Bool) (r : ℕ) (hr : 1 ≤ r) (B : ℕ → ℕ)
    (hB : ∀ k, B k = if k = 0 ∨ k = r then 1 else 2) (y : ℕ → ℕ) :
    ∑ ℓ : (j : Fin (r + 1)) → Fin (B j), ∏ i : Fin r,
      bondTwo eo r i (ℓ ⟨i.val, by omega⟩) (y i.val) (ℓ ⟨i.val + 1, by omega⟩) =
    if (eo && decide (BondTwo_P y r = 1)) || (!eo && decide (BondTwo_P y r ≤ 1))
    then 1 else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  exact BondTwo_chainN eo n B hB y

theorem BondTwo_sum_list {α : Type} (f : α → ℕ) (l : List α) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  calc ∑ i : Fin l.length, f (l.get i) = (List.ofFn fun i => f (l.get i)).sum :=
        (List.sum_ofFn).symm
    _ = ((List.ofFn l.get).map f).sum := by rw [List.map_ofFn]; rfl
    _ = (l.map f).sum := by rw [List.ofFn_get]

theorem BondTwo_filter_sum {α : Type} (f : α → ℕ) (hf : ∀ x, f x ≤ 1) (l : List α) :
    (l.map f).sum = (l.filter fun x => decide (f x = 1)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hf x
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases h1 : f x = 1
    · simp [h1]; omega
    · have h0 : f x = 0 := by omega
      simp [h0]

theorem BondTwo_P_list {α : Type} (f : α → ℕ) (hf : ∀ x, f x ≤ 1) (l : List α) :
    BondTwo_P (fun k => if h : k < l.length then f (l.get ⟨k, h⟩) else 0) l.length =
      (l.filter fun x => decide (f x = 1)).length := by
  unfold BondTwo_P
  rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < l.length then f (l.get ⟨k, h⟩) else 0)
    l.length]
  have h2 : ∀ i : Fin l.length,
      (if h : (i : ℕ) < l.length then f (l.get ⟨i, h⟩) else 0) = f (l.get i) := fun i => dif_pos i.isLt
  simp only [h2]
  rw [BondTwo_sum_list, BondTwo_filter_sum f hf]

/-- `rem:bond-two`: the factors give "exactly one" on the edge constraints and "at most one" on the
others. -/
theorem lec_constraintFn {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (hL : ∀ j, (L j).Nonempty) (c : Fin (lecMPS E L).S.m) (φ : (lecMPS E L).S.FullAssign) :
    (lecMPS E L).constraintFn (lecFactors E L) c φ =
      if c.val < m then
        (if (((lecMPS E L).ord c).filter fun x => decide ((φ x : ℕ) = 1)).length = 1 then 1 else 0)
      else
        (if (((lecMPS E L).ord c).filter fun x => decide ((φ x : ℕ) = 1)).length ≤ 1 then 1 else 0) := by
  have hscope : ∀ s ∈ lecScopes E L, s.Nonempty := by
    intro s hs
    unfold lecScopes at hs
    rcases List.mem_append.mp hs with h | h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      obtain ⟨c0, hc0⟩ := hL j
      exact ⟨⟨j, ⟨c0, hc0⟩⟩, by simp [edgeScope]⟩
    · exact of_decide_eq_true (List.mem_filter.mp h).2
  have hsc : ∀ c : Fin (lecMPS E L).S.m, ((lecMPS E L).S.scope c).Nonempty := fun c => by
    show (((lecScopes E L).get c).map (Fintype.equivFin (LVar L)).toEmbedding).Nonempty
    exact Finset.map_nonempty.mpr (hscope _ (List.get_mem _ _))
  have harity : ∀ c : Fin (lecMPS E L).S.m, 1 ≤ (lecMPS E L).arity c := by
    intro c
    have h1 : (lecMPS E L).arity c = ((lecMPS E L).S.scope c).card :=
      Finset.length_toList _
    rw [h1]
    exact Finset.card_pos.mpr (hsc c)
  have hB : ∀ k, (lecMPS E L).bond c k =
      if k = 0 ∨ k = (lecMPS E L).arity c then 1 else 2 := fun k => rfl
  set r := (lecMPS E L).arity c with hr
  let y : ℕ → ℕ := fun k =>
    if h : k < (lecMPS E L).arity c then (φ (((lecMPS E L).ord c).get ⟨k, h⟩)).val else 0
  have hprod : ∀ ℓ : (j : Fin (r + 1)) → Fin ((lecMPS E L).bond c j),
      (∏ i : Fin r, bondTwo (decide (c.val < m)) r i (ℓ ⟨i.val, by omega⟩)
          (φ (((lecMPS E L).ord c).get i)).val (ℓ ⟨i.val + 1, by omega⟩)) =
        ∏ i : Fin r, bondTwo (decide (c.val < m)) r i (ℓ ⟨i.val, by omega⟩)
          (y i.val) (ℓ ⟨i.val + 1, by omega⟩) := by
    intro ℓ
    apply Finset.prod_congr rfl
    intro i _
    simp only [y]
    rw [dif_pos i.isLt]
  have hcon : (lecMPS E L).constraintFn (lecFactors E L) c φ =
      ∑ ℓ : (j : Fin (r + 1)) → Fin ((lecMPS E L).bond c j),
        ∏ i : Fin r, bondTwo (decide (c.val < m)) r i (ℓ ⟨i.val, by omega⟩)
          (φ (((lecMPS E L).ord c).get i)).val (ℓ ⟨i.val + 1, by omega⟩) := rfl
  rw [hcon, Finset.sum_congr rfl (fun ℓ _ => hprod ℓ)]
  rw [BondTwo_chain (decide (c.val < m)) r (harity c) ((lecMPS E L).bond c) hB y]
  have hy : BondTwo_P y r = ((((lecMPS E L).ord c)).filter fun x => decide ((φ x : ℕ) = 1)).length := by
    have h1 := BondTwo_P_list (fun x => (φ x : ℕ)) (fun x => by
      have := (φ x).isLt
      show (φ x : ℕ) ≤ 1
      have h2 : (φ x : ℕ) < 2 := this
      omega) ((lecMPS E L).ord c)
    exact h1
  rw [hy]
  by_cases hc : c.val < m
  · simp [hc]
  · simp [hc]

end RingCSP.SpaceLogW3
