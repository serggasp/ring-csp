module

public import RingCSP.ContSp.KSDfs

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSP.Cont

/-! ### Helpers -/

/-- The visitor's test on a sorted member `sortL T` is the predicate `F ⊆ T`, `T ∩ R = ∅`. -/
private theorem K2_cond (F R : List ℕ) (T : Finset ℕ) :
    ((F.all fun y => (sortL T).contains y) && !((sortL T).any fun y => R.contains y)) = true ↔
      (F.toFinset ⊆ T ∧ Disjoint T R.toFinset) := by
  have hm : ∀ y, y ∈ sortL T ↔ y ∈ T := fun y => by simp [sortL]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_false,
    List.contains_iff_mem, hm, Finset.subset_iff, Finset.disjoint_left, List.mem_toFinset]

/-- The count of the fold: the accumulator keeps `(F, R)` and adds the listed matches. -/
private theorem K2_fold_eq {C : Type} (x : C) (F R : List ℕ) (L : List (Finset ℕ)) (n : ℕ) :
    L.foldl (fun acc T => cntUpd (x, (sortL T, acc))) ((F, R), n) =
      ((F, R), n + (L.filter fun T => decide (F.toFinset ⊆ T ∧ Disjoint T R.toFinset)).length) := by
  induction L generalizing n with
  | nil => simp
  | cons T L ih =>
    rw [List.foldl_cons]
    have hc : cntUpd (x, (sortL T, ((F, R), n))) =
        ((F, R), n + if (F.toFinset ⊆ T ∧ Disjoint T R.toFinset) then 1 else 0) := by
      simp only [cntUpd]
      by_cases h : F.toFinset ⊆ T ∧ Disjoint T R.toFinset
      · rw [if_pos ((K2_cond F R T).2 h), if_pos h]
      · rw [if_neg (fun e => h ((K2_cond F R T).1 e)), if_neg h]
    rw [hc, ih]
    by_cases h : F.toFinset ⊆ T ∧ Disjoint T R.toFinset
    · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, if_pos h]
      congr 1
      omega
    · rw [List.filter_cons_of_neg (by simpa using h), if_neg h, Nat.add_zero]

/-- The count of the listing is the card of the filtered family. -/
private theorem K2_count_card (u ℓ : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem)
    (F R : List ℕ) :
    ((dfsList u ℓ mem).filter fun T => decide (F.toFinset ⊆ T ∧ Disjoint T R.toFinset)).length =
      ((famLe u ℓ mem).filter fun T => F.toFinset ⊆ T ∧ Disjoint T R.toFinset).card := by
  have hnd := (dfsList_nodup u ℓ mem).filter
    (fun T => decide (F.toFinset ⊆ T ∧ Disjoint T R.toFinset))
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter, dfsList_toFinset u ℓ mem hdc]
  simp only [decide_eq_true_eq]

/-- Members of the listing have at most `ℓ` elements, all `< u`. -/
private theorem K2_mem_bounds (u ℓ : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem)
    (T : Finset ℕ) (hT : T ∈ dfsList u ℓ mem) : T ⊆ Finset.range u ∧ T.card ≤ ℓ := by
  rw [← List.mem_toFinset, dfsList_toFinset u ℓ mem hdc, famLe, Finset.mem_filter,
    Finset.mem_powerset] at hT
  exact ⟨hT.1, hT.2.1⟩

/-- **K2.** `cntM` counts the members `T ⊇ F` disjoint from `R`. -/
theorem cntM_runs : ∃ c : ℕ, ∀ {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (x : C)
    (u ℓ : ℕ) (mem : Finset ℕ → Bool) (F R : List ℕ) (tO SO : ℕ), DownClosed u mem →
    (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
    ∃ T S : ℕ, (cntM O).Runs (x, ((u, ℓ), (F, R))) T S
        ((famLe u ℓ mem).filter fun T => F.toFinset ⊆ T ∧ Disjoint T R.toFinset).card ∧
      T ≤ c * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) ∧
      S ≤ c * (size x + SO + size F + size R + size (dfsList u ℓ mem).length +
        (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2)) := by
  obtain ⟨c1, hc1⟩ := dfsVisitM_runs
  refine ⟨3 * c1, ?_⟩
  intro C _ O x u ℓ mem F R tO SO hdc hO
  -- the visitor's space: the member `sortL T` has at most `ℓ` entries, each of size `≤ size u + 1`
  have hvis : ∀ T ∈ dfsList u ℓ mem, ∀ acc : CntAcc,
      (Stepped.ofFun cntUpd).Runs (x, (sortL T, acc)) 1
        ((size x + ℓ * (size u + 1) + 2) + size acc + size (cntUpd (x, (sortL T, acc))))
        (cntUpd (x, (sortL T, acc))) := by
    intro T hT acc
    obtain ⟨hTu, hTc⟩ := K2_mem_bounds u ℓ mem hdc T hT
    have hm : ∀ y, y ∈ sortL T ↔ y ∈ T := fun y => by simp [sortL]
    have hlen : (sortL T).length ≤ ℓ := by
      unfold sortL; rw [Finset.length_sort]; exact hTc
    have hle : ∀ t ∈ (sortL T).map (fun y => size y + 1), t ≤ size u + 1 := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      have hyu : y < u := Finset.mem_range.1 (hTu ((hm y).1 hy))
      have := Nat.size_le_size (le_of_lt hyu)
      simp only [size_nat]
      omega
    have hsum : ((sortL T).map fun y => size y + 1).sum ≤ (sortL T).length * (size u + 1) := by
      rw [← smul_eq_mul]
      exact (List.sum_le_card_nsmul _ _ hle).trans (le_of_eq (by rw [List.length_map]))
    have hsz : size (sortL T) ≤ ℓ * (size u + 1) + 1 := by
      rw [size_list]
      have h2 : (sortL T).length * (size u + 1) ≤ ℓ * (size u + 1) :=
        Nat.mul_le_mul_right _ hlen
      omega
    have h0 := Stepped.ofFun_runs cntUpd (x, (sortL T, acc))
    refine h0.mono le_rfl ?_
    have ha : size (x, (sortL T, acc)) = size x + (size (sortL T) + size acc) := by
      simp only [size_prod]
    rw [ha]
    omega
  -- the invariant: the first component `(F, R)` is kept
  have hP : ∀ (T : List ℕ) (acc : CntAcc), acc.1 = (F, R) →
      (cntUpd (x, (T, acc))).1 = (F, R) := by
    intro T acc h
    simpa [cntUpd] using h
  have hpre : ∀ l, l <+: dfsList u ℓ mem → size (l.foldl
      (fun acc T => cntUpd (x, (sortL T, acc))) ((F, R), 0)) ≤
      size F + size R + size (dfsList u ℓ mem).length := by
    intro l hl
    rw [K2_fold_eq, zero_add]
    simp only [size_prod, size_nat]
    have hk : (l.filter fun T => decide (F.toFinset ⊆ T ∧ Disjoint T R.toFinset)).length ≤
        (dfsList u ℓ mem).length :=
      ((List.length_filter_le _ _).trans hl.length_le)
    have := Nat.size_le_size hk
    omega
  have hV := hc1 (C := C) (γ := CntAcc) O (Stepped.ofFun cntUpd) x u ℓ mem
    (fun T acc => cntUpd (x, (T, acc))) (fun acc => acc.1 = (F, R)) ((F, R), 0) tO SO
    (size x + ℓ * (size u + 1) + 2) (size F + size R + size (dfsList u ℓ mem).length) (fun _ => 1)
    hO rfl hP (fun T hT acc hacc => hvis T hT acc) hpre
  obtain ⟨T1, S1, hr, hT1, hS1⟩ := hV
  have hr' : (dfsVisitM O (Stepped.ofFun cntUpd)).Runs (x, ((u, ℓ), ((F, R), 0))) T1 S1
      ((dfsList u ℓ mem).foldl (fun acc T => cntUpd (x, (sortL T, acc))) ((F, R), 0)) := hr
  refine ⟨T1, S1, ?_, ?_, ?_⟩
  · have h := Stepped.mapOut_runs (f := Prod.snd)
      (Stepped.mapIn_runs (f := cntIn) (a := (x, ((u, ℓ), (F, R)))) hr')
    rw [K2_fold_eq, zero_add, K2_count_card u ℓ mem hdc F R] at h
    exact h
  · -- time: the listing costs `(|dfsList| + 1)(u + 2)(tO + 2)` per the visitor, plus two per member
    have hle : ∀ t ∈ List.map (fun T => 1 + 1) (dfsList u ℓ mem), t ≤ 2 := by
      intro t ht
      obtain ⟨T, _, rfl⟩ := List.mem_map.1 ht
      simp
    have hs2 : (List.map (fun T => 1 + 1) (dfsList u ℓ mem)).sum ≤
        2 * (dfsList u ℓ mem).length := by
      refine (List.sum_le_card_nsmul _ _ hle).trans (le_of_eq ?_)
      rw [List.length_map, smul_eq_mul, mul_comm]
    have hA : (dfsList u ℓ mem).length + 1 ≤
        ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) := by
      have h1 : 1 ≤ (u + 2) * (tO + 2) := Nat.mul_pos (by omega) (by omega)
      have h2 : ((dfsList u ℓ mem).length + 1) * 1 ≤
          ((dfsList u ℓ mem).length + 1) * ((u + 2) * (tO + 2)) := Nat.mul_le_mul_left _ h1
      nlinarith
    have hm2 := Nat.mul_le_mul_left c1 hs2
    have e : 3 * c1 * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) =
        c1 * (((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2)) +
          c1 * (2 * (((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2))) := by ring
    have hm3 : c1 * (2 * (dfsList u ℓ mem).length) ≤
        c1 * (2 * (((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2))) :=
      Nat.mul_le_mul_left _ (by linarith)
    rw [e]
    have hm1 : c1 * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) =
        c1 * (((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2)) := by ring
    rw [hm1] at hT1
    exact hT1.trans (Nat.add_le_add_left (hm2.trans hm3) _)
  · -- space: the visitor's space is `≤ 2 ·` the target bracket (the `SV` term is `≤` the bracket)
    have hQ : ℓ * (size u + 1) + 2 ≤ (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2) := by
      have h1 : ℓ * (size u + 1) ≤ (ℓ + 2) * (ℓ + 2) * (size u + 1) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have h2 : (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2) =
          (ℓ + 2) * (ℓ + 2) * (size u + 1) + (ℓ + 2) * (ℓ + 2) * (size ℓ + 1) := by ring
      have h3 : 4 ≤ (ℓ + 2) * (ℓ + 2) * (size ℓ + 1) := by nlinarith
      omega
    have hin : size x + SO + (size x + ℓ * (size u + 1) + 2) +
        (size F + size R + size (dfsList u ℓ mem).length) +
          (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2) ≤
        2 * (size x + SO + size F + size R + size (dfsList u ℓ mem).length +
          (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2)) := by
      nlinarith
    calc S1 ≤ c1 * (size x + SO + (size x + ℓ * (size u + 1) + 2) +
        (size F + size R + size (dfsList u ℓ mem).length) +
          (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2)) := hS1
      _ ≤ c1 * (2 * (size x + SO + size F + size R + size (dfsList u ℓ mem).length +
          (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2))) := Nat.mul_le_mul_left _ hin
      _ ≤ 3 * c1 * (size x + SO + size F + size R + size (dfsList u ℓ mem).length +
          (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2)) := by
        nlinarith [Nat.zero_le (c1 * (size x + SO + size F + size R + size (dfsList u ℓ mem).length +
          (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2)))]

end RingCSP.ContSp
