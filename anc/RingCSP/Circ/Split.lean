module

public import RingCSP.Circ.Defs

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork
variable {n : ℕ}

theorem Split_bitAt_le (z : Fin n → Bool) (q : ℕ) : bitAt z q ≤ 1 := by
  unfold bitAt
  split_ifs <;> norm_num

theorem Split_bit_idx (z : Fin n → Bool) : ∀ qs : List ℕ, qs.Nodup → ∀ q ∈ qs,
    localIdx qs z / 2 ^ qs.idxOf q % 2 = bitAt z q := by
  intro qs
  induction qs with
  | nil => intro _ q hq; simp at hq
  | cons a l ih =>
    intro hnd q hq
    have hal : a ∉ l := (List.nodup_cons.mp hnd).1
    have hl : l.Nodup := (List.nodup_cons.mp hnd).2
    have hL : localIdx (a :: l) z = bitAt z a + 2 * localIdx l z := by
      simp [localIdx, Nat.ofDigits_cons]
    rw [hL]
    rcases List.mem_cons.mp hq with rfl | hql
    · rw [List.idxOf_cons_self, pow_zero, Nat.div_one]
      have := Split_bitAt_le z q
      omega
    · have hne : q ≠ a := fun h => hal (h ▸ hql)
      rw [List.idxOf_cons_ne _ (Ne.symm hne), pow_succ', ← Nat.div_div_eq_div_mul]
      have hb := Split_bitAt_le z a
      have h1 : (bitAt z a + 2 * localIdx l z) / 2 = localIdx l z := by omega
      rw [h1]
      exact ih hl q hql

theorem localIdx_lt (qs : List ℕ) (z : Fin n → Bool) : localIdx qs z < 2 ^ qs.length := by
  unfold localIdx
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := qs.map (bitAt z)) (by norm_num) (by
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_succ_of_le (Split_bitAt_le z q))
  simpa using h

theorem localIdx_congr (qs : List ℕ) (z z' : Fin n → Bool)
    (h : ∀ i : Fin n, (i : ℕ) ∈ qs → z i = z' i) : localIdx qs z = localIdx qs z' := by
  unfold localIdx
  congr 1
  apply List.map_congr_left
  intro q hq
  unfold bitAt
  by_cases hlt : q < n
  · simp only [dif_pos hlt]
    rw [h ⟨q, hlt⟩ hq]
  · simp only [dif_neg hlt]

theorem setLoc_outside (qs : List ℕ) (z : Fin n → Bool) (v : ℕ) (i : Fin n)
    (hi : (i : ℕ) ∉ qs) : setLoc qs z v i = z i := by
  simp [setLoc, hi]

-- The hypothesis `hqn` is needed: without it, n = 0, qs = [0], v = 1 is a counterexample.
theorem localIdx_setLoc (qs : List ℕ) (hq : qs.Nodup) (hqn : ∀ q ∈ qs, q < n) (z : Fin n → Bool) (v : ℕ)
    (hv : v < 2 ^ qs.length) : localIdx qs (setLoc qs z v) = v := by
  induction qs generalizing v with
  | nil =>
    simp at hv
    subst hv
    simp [localIdx]
  | cons a l ih =>
    have hal : a ∉ l := (List.nodup_cons.mp hq).1
    have hl : l.Nodup := (List.nodup_cons.mp hq).2
    have ha : a < n := hqn a List.mem_cons_self
    have hln : ∀ q ∈ l, q < n := fun q hq' => hqn q (List.mem_cons_of_mem a hq')
    have hv' : v / 2 < 2 ^ l.length := by
      rw [List.length_cons, pow_succ] at hv
      omega
    have hIH : localIdx l (setLoc l z (v / 2)) = v / 2 := ih hl hln (v / 2) hv'
    have hbit : bitAt (setLoc (a :: l) z v) a = v % 2 := by
      have hmem : a ∈ a :: l := List.mem_cons_self
      unfold bitAt setLoc
      rw [dif_pos ha]
      simp only [hmem, if_true, List.idxOf_cons_self, pow_zero, Nat.div_one]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
    have hcongr : localIdx l (setLoc (a :: l) z v) = localIdx l (setLoc l z (v / 2)) := by
      apply localIdx_congr
      intro i hi
      have hia : (i : ℕ) ≠ a := fun h => hal (h ▸ hi)
      unfold setLoc
      simp only [List.mem_cons, hi, or_true, if_true]
      rw [List.idxOf_cons_ne _ (Ne.symm hia), pow_succ', ← Nat.div_div_eq_div_mul]
    have hL : localIdx (a :: l) (setLoc (a :: l) z v) =
        bitAt (setLoc (a :: l) z v) a + 2 * localIdx l (setLoc (a :: l) z v) := by
      simp [localIdx, Nat.ofDigits_cons]
    rw [hL, hbit, hcongr, hIH]
    omega

theorem setLoc_localIdx (qs : List ℕ) (hq : qs.Nodup) (z : Fin n → Bool) :
    setLoc qs z (localIdx qs z) = z := by
  funext i
  unfold setLoc
  by_cases hi : (i : ℕ) ∈ qs
  · simp only [hi, if_true]
    have h1 := Split_bit_idx z qs hq i.val hi
    unfold bitAt at h1
    rw [dif_pos i.isLt] at h1
    simp only [Fin.eta] at h1
    rw [h1]
    cases z i <;> simp
  · simp [hi]

theorem setLoc_eq_of_agree (qs : List ℕ) (hq : qs.Nodup) (z z' : Fin n → Bool)
    (h : ∀ i : Fin n, (i : ℕ) ∉ qs → z i = z' i) : setLoc qs z (localIdx qs z') = z' := by
  funext i
  unfold setLoc
  by_cases hi : (i : ℕ) ∈ qs
  · simp only [hi, if_true]
    have h1 := Split_bit_idx z' qs hq i.val hi
    unfold bitAt at h1
    rw [dif_pos i.isLt] at h1
    simp only [Fin.eta] at h1
    rw [h1]
    cases z' i <;> simp
  · simp only [hi, if_false]
    exact h i hi

/-- The sum over the basis states that agree with `z` outside `qs` is the sum over the local
index. -/
theorem sum_split {M : Type} [AddCommMonoid M] (qs : List ℕ) (hq : qs.Nodup)
    (hqn : ∀ q ∈ qs, q < n) (f : (Fin n → Bool) → M) (z : Fin n → Bool) :
    ∑ v ∈ Finset.range (2 ^ qs.length), f (setLoc qs z v) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n → Bool => ∀ i : Fin n, (i : ℕ) ∉ qs → u i = z i),
        f u := by
  -- Planner fix: `hqn` added (false without it: n = 0, qs = [0], f = 1).
  refine Finset.sum_nbij' (fun v => setLoc qs z v) (fun u => localIdx qs u) ?_ ?_ ?_ ?_ ?_
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact setLoc_outside qs z v i hi
  · intro u _
    rw [Finset.mem_range]
    exact localIdx_lt qs u
  · intro v hv
    rw [Finset.mem_range] at hv
    exact localIdx_setLoc qs hq hqn z v hv
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact setLoc_eq_of_agree qs hq z u (fun i hi => (hu i hi).symm)
  · intro v _
    rfl

end RingCSP.Circ
