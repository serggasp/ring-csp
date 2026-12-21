module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- Helper: the length of the first `k` blocks-rows. -/
theorem RLayout_len (z k : ℕ) :
    ((List.range k).flatMap fun p => (List.range z).map fun q => (p, q)).length = k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.succ_mul]

/-- Helper: the block `(p, q)` sits at index `p z + q` of the first `k` rows. -/
theorem RLayout_getD_flat (z k : ℕ) : ∀ p q : ℕ, p < k → q < z →
    ((List.range k).flatMap fun p => (List.range z).map fun q => (p, q)).getD (p * z + q) (0, 0)
      = (p, q) := by
  induction k with
  | zero => intro p q hp; omega
  | succ k ih =>
    intro p q hp hq
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | h
    · have h1 : (p + 1) * z ≤ k * z := Nat.mul_le_mul_right z h
      have h2 : p * z + q < k * z := by nlinarith
      rw [List.getD_append _ _ _ _ (by rw [RLayout_len]; exact h2)]
      exact ih p q h hq
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [RLayout_len]; omega)]
      simp [hq]

/-- Helper: an index into a list gives the element. -/
theorem RLayout_getElem? (L : List (ℕ × ℕ)) (k : ℕ) (b : ℕ × ℕ) (hk : k < L.length)
    (h : L.getD k (0, 0) = b) : L[k]? = some b := by
  rw [List.getElem?_eq_getElem hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at h
  simpa using h

/-- Helper: prefix sums are monotone. -/
theorem RLayout_sum_mono (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (k d : ℕ) :
    ((L.take k).map f).sum ≤ ((L.take (k + d)).map f).sum := by
  rw [List.take_add]
  simp [List.map_append, List.sum_append]

/-- Helper: one more block adds its size to the prefix sum. -/
theorem RLayout_pref (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (k : ℕ) (b : ℕ × ℕ)
    (hget : L[k]? = some b) :
    ((L.take k).map f).sum + f b = ((L.take (k + 1)).map f).sum := by
  rw [List.take_add_one, hget]
  simp [List.map_append, List.sum_append]

/-- The blocks are the pairs `(p, q)` with `p, q < z`. -/
theorem rBList_mem (z : ℕ) (b : ℕ × ℕ) : b ∈ rBList z ↔ b.1 < z ∧ b.2 < z := by
  obtain ⟨p, q⟩ := b
  simp [rBList, List.mem_flatMap, List.mem_map, List.mem_range]

/-- Block `(p, q)` sits at index `p z + q`. -/
theorem rBList_getD (z p q : ℕ) (hp : p < z) (hq : q < z) :
    (rBList z).getD (p * z + q) (0, 0) = (p, q) ∧ p * z + q < (rBList z).length := by
  unfold rBList
  refine ⟨RLayout_getD_flat z z p q hp hq, ?_⟩
  rw [RLayout_len]
  have h1 : (p + 1) * z ≤ z * z := Nat.mul_le_mul_right z hp
  nlinarith

theorem rBList_nodup (z : ℕ) : (rBList z).Nodup := by
  unfold rBList
  rw [List.nodup_flatMap]
  constructor
  · intro p _
    exact List.Nodup.map (fun a b h => by simpa using h) (List.nodup_range)
  · have hpr : (List.range z).Pairwise (fun a b => a < b) := List.pairwise_lt_range
    refine List.Pairwise.imp (fun {a b} hab => ?_) hpr
    simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
    rintro x ⟨q, _, rfl⟩ ⟨q', _, h⟩
    simp at h
    omega

theorem rBList_length (z : ℕ) : (rBList z).length = z * z := by
  unfold rBList
  rw [RLayout_len]

/-- Every block lies within the variables. -/
theorem rOff_add_le (P : Digraph) (r : List ℕ) (b : ℕ × ℕ) (hb : b ∈ rBList (tZ P.n)) :
    rOff P r b + rBits P r b ≤ rNv P r := by
  obtain ⟨p, q⟩ := b
  obtain ⟨hp, hq⟩ := (rBList_mem _ _).1 hb
  obtain ⟨hg, hlt⟩ := rBList_getD (tZ P.n) p q hp hq
  have hget := RLayout_getElem? _ _ _ hlt hg
  have key := RLayout_pref (rBList (tZ P.n)) (rBits P r) (p * tZ P.n + q) (p, q) hget
  have h2 := RLayout_sum_mono (rBList (tZ P.n)) (rBits P r) (p * tZ P.n + q + 1)
    ((rBList (tZ P.n)).length - (p * tZ P.n + q + 1))
  rw [Nat.add_sub_of_le (Nat.succ_le_of_lt hlt), List.take_length] at h2
  unfold rOff rNv
  linarith

/-- Distinct blocks have disjoint ranges. -/
theorem rOff_disj (P : Digraph) (r : List ℕ) (b b' : ℕ × ℕ) (hb : b ∈ rBList (tZ P.n))
    (hb' : b' ∈ rBList (tZ P.n)) (hne : b ≠ b') (i i' : ℕ) (hi : i < rBits P r b)
    (hi' : i' < rBits P r b') : rOff P r b + i ≠ rOff P r b' + i' := by
  obtain ⟨p, q⟩ := b
  obtain ⟨p', q'⟩ := b'
  obtain ⟨hp, hq⟩ := (rBList_mem _ _).1 hb
  obtain ⟨hp', hq'⟩ := (rBList_mem _ _).1 hb'
  obtain ⟨hg, hlt⟩ := rBList_getD (tZ P.n) p q hp hq
  obtain ⟨hg', hlt'⟩ := rBList_getD (tZ P.n) p' q' hp' hq'
  -- monotonicity across two distinct blocks
  have key : ∀ (p q p' q' : ℕ) (hg : (rBList (tZ P.n)).getD (p * tZ P.n + q) (0, 0) = (p, q))
      (hlt : p * tZ P.n + q < (rBList (tZ P.n)).length)
      (hg' : (rBList (tZ P.n)).getD (p' * tZ P.n + q') (0, 0) = (p', q'))
      (hlt' : p' * tZ P.n + q' < (rBList (tZ P.n)).length),
      p * tZ P.n + q < p' * tZ P.n + q' →
      rOff P r (p, q) + rBits P r (p, q) ≤ rOff P r (p', q') := by
    intro p q p' q' hg hlt hg' hlt' hlt2
    have hget := RLayout_getElem? _ _ _ hlt hg
    have key := RLayout_pref (rBList (tZ P.n)) (rBits P r) (p * tZ P.n + q) (p, q) hget
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt2)
    have h2 := RLayout_sum_mono (rBList (tZ P.n)) (rBits P r) (p * tZ P.n + q + 1) d
    rw [← hd] at h2
    unfold rOff
    linarith
  rcases lt_trichotomy (p * tZ P.n + q) (p' * tZ P.n + q') with h | h | h
  · have := key p q p' q' hg hlt hg' hlt' h
    unfold rOff at this
    intro heq
    unfold rOff at heq
    omega
  · exfalso
    apply hne
    have e : (p, q) = (p', q') := by
      rw [← hg, ← hg', h]
    exact e
  · have := key p' q' p q hg' hlt' hg hlt h
    unfold rOff at this
    intro heq
    unfold rOff at heq
    omega

/-- Every variable lies in some block. -/
theorem rOff_cover (P : Digraph) (r : List ℕ) (x : ℕ) (hx : x < rNv P r) :
    ∃ b ∈ rBList (tZ P.n), ∃ i < rBits P r b, x = rOff P r b + i := by
  classical
  set L := rBList (tZ P.n) with hLdef
  set f := rBits P r with hfdef
  have hex : ∃ m, x < ((L.take m).map f).sum := by
    refine ⟨L.length, ?_⟩
    rw [List.take_length]
    exact hx
  obtain ⟨m, hm, hmin⟩ : ∃ m, x < ((L.take m).map f).sum ∧
      ∀ k < m, ¬ x < ((L.take k).map f).sum :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hmne : m ≠ 0 := by
    rintro rfl
    simp at hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hle : ((L.take j).map f).sum ≤ x := not_lt.1 (hmin j (by omega))
  have hjlen : j < L.length := by
    by_contra hc
    have hc' : L.length ≤ j := by omega
    have hS : ((L.take j).map f).sum = rNv P r := by
      rw [List.take_of_length_le hc']
      rfl
    omega
  have hb : L[j] ∈ L := List.getElem_mem _
  obtain ⟨h1, h2⟩ := (rBList_mem _ _).1 hb
  have hidx := rBList_getD (tZ P.n) (L[j]).1 (L[j]).2 h1 h2
  have hget := RLayout_getElem? _ _ _ hidx.2 hidx.1
  have hjget : L[j]? = some (L[j]) := List.getElem?_eq_getElem hjlen
  have hpref := RLayout_pref L f j (L[j]) hjget
  have hinj : (L[j]).1 * tZ P.n + (L[j]).2 = j := by
    have e1 : L[(L[j]).1 * tZ P.n + (L[j]).2]'hidx.2 = L[j] := by
      rw [List.getElem?_eq_getElem hidx.2] at hget
      simpa using hget
    exact (List.Nodup.getElem_inj_iff (rBList_nodup _)).1 e1
  refine ⟨L[j], hb, x - ((L.take j).map f).sum, ?_, ?_⟩
  · omega
  · have hr : rOff P r (L[j]) = ((L.take j).map f).sum := by
      unfold rOff
      rw [hinj]
    rw [hr]
    omega

end RingCSP.TspRand
