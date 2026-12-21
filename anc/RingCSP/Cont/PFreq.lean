module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset

theorem sum_count_le (r : ℕ) (F : Finset ℕ) (T : List (Finset ℕ)) (hT : ∀ R ∈ T, R.card ≤ r) :
    ∑ a ∈ F, (T.filter fun R => decide (a ∈ R)).length ≤ T.length * r := by
  induction T with
  | nil => simp
  | cons R T ih =>
    have hR : R.card ≤ r := hT R (List.mem_cons_self)
    have ih' := ih (fun R' hR' => hT R' (List.mem_cons_of_mem _ hR'))
    have hsplit : ∀ a, ((R :: T).filter fun R' => decide (a ∈ R')).length =
        (if a ∈ R then 1 else 0) + (T.filter fun R' => decide (a ∈ R')).length := by
      intro a
      by_cases h : a ∈ R <;> simp [h, Nat.add_comm]
    have hb : ∑ a ∈ F, (if a ∈ R then 1 else 0) ≤ r := by
      rw [Finset.sum_boole]
      exact_mod_cast (Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2).trans hR
    simp only [hsplit, Finset.sum_add_distrib, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    linarith

theorem freqSet_card_le (m D r : ℕ) (T : List (Finset ℕ)) (hT : ∀ R ∈ T, R.card ≤ r)
    (hpos : 0 < T.length) :
    ((range m).filter fun a => T.length ≤ D * (T.filter fun R => decide (a ∈ R)).length).card
      ≤ r * D := by
  set F := (range m).filter fun a => T.length ≤ D * (T.filter fun R => decide (a ∈ R)).length
    with hF
  have hsum := sum_count_le r F T hT
  have hpt : ∀ a ∈ F, T.length ≤ D * (T.filter fun R => decide (a ∈ R)).length := by
    intro a ha
    exact (Finset.mem_filter.1 ha).2
  have key : F.card * T.length ≤ D * (T.length * r) := by
    calc F.card * T.length = ∑ a ∈ F, T.length := by simp [mul_comm]
      _ ≤ ∑ a ∈ F, D * (T.filter fun R => decide (a ∈ R)).length := Finset.sum_le_sum hpt
      _ = D * ∑ a ∈ F, (T.filter fun R => decide (a ∈ R)).length := by rw [Finset.mul_sum]
      _ ≤ D * (T.length * r) := Nat.mul_le_mul_left _ hsum
  apply Nat.le_of_mul_le_mul_right (c := T.length) _ hpos
  calc F.card * T.length ≤ D * (T.length * r) := key
    _ = r * D * T.length := by ring

theorem mem_freqOut_of (m D : ℕ) (L : List (Finset ℕ)) (R : Finset ℕ) (hR : R ∈ L) (s : List ℕ)
    (hs : s.Sublist (R.sort (· ≤ ·))) (hlen : s.length < R.card) :
    freqSet m D L s.toFinset ∈ freqOut m D L := by
  unfold freqOut
  rw [List.mem_flatMap]
  refine ⟨R, hR, ?_⟩
  rw [List.mem_map]
  refine ⟨s, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_sublists.2 hs, decide_eq_true hlen⟩

theorem freqOut_length (m D r : ℕ) (L : List (Finset ℕ)) (hL : ∀ Q ∈ L, Q.card = r) :
    (freqOut m D L).length ≤ 2 ^ r * L.length := by
  unfold freqOut
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 ^ r) (fun n hn => ?_)).trans (le_of_eq (by simp [mul_comm]))
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hn
  have hQ' : Q.card = r := hL Q hQ
  rw [List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_sublists, Finset.length_sort, hQ']

theorem freqOut_card (m D r : ℕ) (L : List (Finset ℕ)) (hL : ∀ Q ∈ L, Q.card = r) :
    ∀ F ∈ freqOut m D L, F.card ≤ r * D := by
  intro F hF
  unfold freqOut at hF
  rw [List.mem_flatMap] at hF
  obtain ⟨Q, hQ, hF⟩ := hF
  rw [List.mem_map] at hF
  obtain ⟨s, hs, rfl⟩ := hF
  have hsQ : s.Sublist (Q.sort (· ≤ ·)) := List.mem_sublists.1 (List.mem_filter.1 hs).1
  have hmemQ : Q ∈ subL L s.toFinset := by
    unfold subL
    refine List.mem_filter.2 ⟨hQ, decide_eq_true ?_⟩
    intro x hx
    have hx' : x ∈ Q.sort (· ≤ ·) := hsQ.subset (List.mem_toFinset.1 hx)
    exact (Finset.mem_sort _).1 hx'
  unfold freqSet
  refine freqSet_card_le m D r (subL L s.toFinset) ?_ (List.length_pos_of_mem hmemQ)
  intro R hR
  unfold subL at hR
  have hRL := (List.mem_filter.1 hR).1
  rw [hL R hRL]

theorem freqOut_sub (m D : ℕ) (L : List (Finset ℕ)) : ∀ F ∈ freqOut m D L, F ⊆ range m := by
  intro F hF
  unfold freqOut at hF
  rw [List.mem_flatMap] at hF
  obtain ⟨Q, _, hF⟩ := hF
  rw [List.mem_map] at hF
  obtain ⟨s, _, rfl⟩ := hF
  unfold freqSet
  exact Finset.filter_subset _ _

theorem freqOut_covers (m D r : ℕ) (L : List (Finset ℕ)) (hr : 1 ≤ r) (hL : ∀ Q ∈ L, Q.card = r)
    (hLD : L.length ≤ D ^ r) (S : Finset ℕ) (hSm : S ⊆ range m) (hS : r ≤ S.card)
    (hSL : ∀ Q ⊆ S, Q.card = r → Q ∈ L) : ∃ F ∈ freqOut m D L, S ⊆ F := by
  by_contra H
  push_neg at H
  -- every `Z ⊆ S` with `|Z| ≤ r` lies in some member of `L`
  have F1 : ∀ Z ⊆ S, Z.card ≤ r → 1 ≤ (subL L Z).length := by
    intro Z hZ hZr
    obtain ⟨R, hZR, hRS, hRc⟩ := Finset.exists_subsuperset_card_eq hZ hZr hS
    have hRL : R ∈ L := hSL R hRS hRc
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hRL, decide_eq_true hZR⟩)
  have hD : 1 ≤ D := by
    by_contra hD0
    have hD0' : D = 0 := by omega
    subst hD0'
    have hr0 : (0 : ℕ) ^ r = 0 := zero_pow (by omega)
    have h1 := F1 ∅ (Finset.empty_subset _) (by simp)
    have hL0 : (subL L ∅).length = L.length := by simp [subL]
    omega
  have cc_eq : ∀ (Z : Finset ℕ) (a : ℕ), ((subL L Z).filter fun Q => decide (a ∈ Q)).length =
      (subL L (insert a Z)).length := by
    intro Z a
    unfold subL
    rw [List.filter_filter]
    congr 1
    refine List.filter_congr fun Q _ => ?_
    simp [Finset.insert_subset_iff, Bool.and_comm]
  have step : ∀ Z ⊆ S, Z.card < r → ∃ a ∈ S,
      D * ((subL L Z).filter fun Q => decide (a ∈ Q)).length < (subL L Z).length := by
    intro Z hZS hZr
    obtain ⟨R, hZR, hRS, hRc⟩ := Finset.exists_subsuperset_card_eq hZS (by omega) hS
    have hRL : R ∈ L := hSL R hRS hRc
    have hmem : freqSet m D L Z ∈ freqOut m D L := by
      have hnd : ((R.sort (· ≤ ·)).filter fun x => decide (x ∈ Z)).Nodup :=
        (Finset.sort_nodup _ _).filter _
      have hsZ : ((R.sort (· ≤ ·)).filter fun x => decide (x ∈ Z)).toFinset = Z := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hZR h, h⟩⟩
      have hlen' : ((R.sort (· ≤ ·)).filter fun x => decide (x ∈ Z)).length = Z.card := by
        rw [← List.toFinset_card_of_nodup hnd, hsZ]
      have := mem_freqOut_of m D L R hRL
        (List.filter (fun x => decide (x ∈ Z)) (R.sort (· ≤ ·))) List.filter_sublist (by omega)
      rw [hsZ] at this
      exact this
    obtain ⟨a, haS, haF⟩ := Finset.not_subset.1 (H _ hmem)
    refine ⟨a, haS, ?_⟩
    unfold freqSet at haF
    rw [Finset.mem_filter] at haF
    by_contra hc
    push_neg at hc
    exact haF ⟨hSm haS, hc⟩
  have step2 : ∀ Z ⊆ S, Z.card < r → ∃ Z' ⊆ S, Z'.card = Z.card + 1 ∧
      D * (subL L Z').length < (subL L Z).length := by
    intro Z hZS hZr
    obtain ⟨a, haS, hlt⟩ := step Z hZS hZr
    have haZ : a ∉ Z := by
      intro haZ
      rw [cc_eq, Finset.insert_eq_of_mem haZ] at hlt
      have := Nat.le_mul_of_pos_left (subL L Z).length (by omega : 0 < D)
      omega
    refine ⟨insert a Z, Finset.insert_subset haS hZS, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem haZ]
    · rw [← cc_eq]
      exact hlt
  have inv : ∀ i, i ≤ r - 1 → ∃ Z ⊆ S, Z.card = i ∧ D ^ i * (subL L Z).length ≤ L.length := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset _, by simp, by simp [subL]⟩
    | succ i ih =>
      intro hi
      obtain ⟨Z, hZS, hZc, hZv⟩ := ih (by omega)
      obtain ⟨Z', hZ'S, hZ'c, hlt⟩ := step2 Z hZS (by omega)
      refine ⟨Z', hZ'S, by omega, ?_⟩
      calc D ^ (i + 1) * (subL L Z').length = D ^ i * (D * (subL L Z').length) := by ring
        _ ≤ D ^ i * (subL L Z).length := Nat.mul_le_mul_left _ hlt.le
        _ ≤ L.length := hZv
  obtain ⟨Z, hZS, hZc, hZv⟩ := inv (r - 1) le_rfl
  obtain ⟨Z', hZ'S, hZ'c, hlt⟩ := step2 Z hZS (by omega)
  have hpos := F1 Z' hZ'S (by omega)
  have hpowr : D ^ r = D ^ (r - 1) * D := by
    rw [← pow_succ]
    congr 1
    omega
  have hpow_pos : 0 < D ^ (r - 1) := pow_pos (by omega) _
  have h1 : D ^ (r - 1) * (D * (subL L Z').length) < D ^ (r - 1) * (subL L Z).length :=
    mul_lt_mul_of_pos_left hlt hpow_pos
  have h2 : D ^ r ≤ D ^ r * (subL L Z').length := Nat.le_mul_of_pos_right _ hpos
  have h4 : D ^ r * (subL L Z').length = D ^ (r - 1) * (D * (subL L Z').length) := by
    rw [hpowr]; ring
  linarith

end RingCSP.Cont.Pack
