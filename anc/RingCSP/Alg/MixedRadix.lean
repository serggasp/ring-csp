module

public import RingCSP.Alg.CombDefs

@[expose] public section

namespace RingCSP.Alg

private theorem MixedRadix_digit_zero (d : ℕ) (ds : List ℕ) (code : ℕ) :
    mrDigit (d :: ds) code 0 = code % d := by
  simp [mrDigit]

private theorem MixedRadix_digit_succ (d : ℕ) (ds : List ℕ) (code i : ℕ) :
    mrDigit (d :: ds) code (i + 1) = mrDigit ds (code / d) i := by
  simp [mrDigit, List.take_succ_cons, List.prod_cons, Nat.div_div_eq_div_mul]

theorem mrEncode_lt (ds xs : List ℕ) (hlen : xs.length = ds.length)
    (hlt : ∀ i < xs.length, xs.getD i 0 < ds.getD i 1) : mrEncode ds xs < ds.prod := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp_all [mrEncode]
  | cons d ds ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx : x < d := by simpa using hlt 0 (by simp)
      have hE : mrEncode ds xs < ds.prod := ih xs hlen (fun i hi => by
        simpa using hlt (i + 1) (by simp; omega))
      simp only [mrEncode, List.prod_cons]
      calc x + d * mrEncode ds xs < d + d * mrEncode ds xs := by omega
        _ = d * (mrEncode ds xs + 1) := by ring
        _ ≤ d * ds.prod := Nat.mul_le_mul_left _ hE

theorem mrDigit_mrEncode (ds xs : List ℕ) (hlen : xs.length = ds.length)
    (hlt : ∀ i < xs.length, xs.getD i 0 < ds.getD i 1) (i : ℕ) (hi : i < ds.length) :
    mrDigit ds (mrEncode ds xs) i = xs.getD i 0 := by
  induction ds generalizing xs i with
  | nil => simp at hi
  | cons d ds ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx : x < d := by simpa using hlt 0 (by simp)
      have hd : 0 < d := by omega
      cases i with
      | zero =>
        simp [MixedRadix_digit_zero, mrEncode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      | succ i =>
        rw [MixedRadix_digit_succ]
        simp only [mrEncode]
        rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hx, Nat.zero_add]
        simp only [List.getD_cons_succ]
        exact ih xs hlen (fun j hj => by simpa using hlt (j + 1) (by simp; omega)) i
          (by simp at hi; omega)

theorem mrDigit_lt (ds : List ℕ) (code i : ℕ) (hpos : 0 < ds.getD i 1) :
    mrDigit ds code i < ds.getD i 1 := by
  exact Nat.mod_lt _ hpos

theorem mrDigit_of_le (ds : List ℕ) (code i : ℕ) (hi : ds.length ≤ i) : mrDigit ds code i = 0 := by
  simp [mrDigit, List.getElem?_eq_none hi, Nat.mod_one]

theorem mrEncode_mrDigit (ds : List ℕ) (code : ℕ) (hc : code < ds.prod) :
    mrEncode ds ((List.range ds.length).map (mrDigit ds code)) = code := by
  induction ds generalizing code with
  | nil => simp at hc; simp [mrEncode, hc]
  | cons d ds ih =>
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · simp [h] at hc
      · exact h
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [mrEncode, MixedRadix_digit_zero]
    have hfun : (mrDigit (d :: ds) code ∘ Nat.succ) = mrDigit ds (code / d) := by
      funext j; simp [MixedRadix_digit_succ]
    rw [hfun, ih (code / d) (by
      rw [Nat.div_lt_iff_lt_mul hd]; simpa [List.prod_cons, Nat.mul_comm] using hc)]
    exact Nat.mod_add_div code d

theorem mrDigit_inj (ds : List ℕ) (k k' : ℕ) (hk : k < ds.prod) (hk' : k' < ds.prod)
    (h : ∀ i < ds.length, mrDigit ds k i = mrDigit ds k' i) : k = k' := by
  rw [← mrEncode_mrDigit ds k hk, ← mrEncode_mrDigit ds k' hk']
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

private theorem MixedRadix_getD_eq (ds : List ℕ) (i : Fin ds.length) :
    ds.getD i 1 = ds.get i := by
  simp [List.getD_eq_getElem?_getD]

private theorem MixedRadix_pos (ds : List ℕ) (hp : 0 < ds.prod) (i : Fin ds.length) :
    0 < ds.get i := by
  rcases Nat.eq_zero_or_pos (ds.get i) with h | h
  · have : (0 : ℕ) ∈ ds := h ▸ List.get_mem ds i
    rw [List.prod_eq_zero this] at hp
    exact absurd hp (lt_irrefl 0)
  · exact h

/-- A sum over the codes `k < ∏ ds` is the sum over the digit functions. -/
theorem sum_range_prod_mrDigit {M : Type} [AddCommMonoid M] (ds : List ℕ) (f : (ℕ → ℕ) → M) :
    ∑ k ∈ Finset.range ds.prod, f (mrDigit ds k) =
      ∑ x : (i : Fin ds.length) → Fin (ds.get i),
        f (fun i => if h : i < ds.length then (x ⟨i, h⟩).val else 0) := by
  classical
  let enc : ((i : Fin ds.length) → Fin (ds.get i)) → ℕ := fun x =>
    mrEncode ds (List.ofFn fun i => (x i).val)
  have henc_len : ∀ x : (i : Fin ds.length) → Fin (ds.get i),
      (List.ofFn fun i => (x i).val).length = ds.length := fun x => by simp
  have henc_lt : ∀ x : (i : Fin ds.length) → Fin (ds.get i),
      ∀ i < (List.ofFn fun i => (x i).val).length,
        (List.ofFn fun i => (x i).val).getD i 0 < ds.getD i 1 := by
    intro x i hi
    simp only [List.length_ofFn] at hi
    simp [List.getD_eq_getElem?_getD, hi]
  refine Finset.sum_bij' (fun k hk i => ⟨mrDigit ds k i, ?_⟩) (fun x _ => enc x) ?_ ?_ ?_ ?_ ?_
  · have hp : 0 < ds.prod := by
      have := Finset.mem_range.mp hk; omega
    have := mrDigit_lt ds k i (by rw [MixedRadix_getD_eq]; exact MixedRadix_pos ds hp i)
    rwa [MixedRadix_getD_eq] at this
  · intro k hk; exact Finset.mem_univ _
  · intro x _
    exact Finset.mem_range.mpr (mrEncode_lt ds _ (henc_len x) (henc_lt x))
  · intro k hk
    show mrEncode ds (List.ofFn fun i : Fin ds.length => mrDigit ds k i) = k
    have : (List.ofFn fun i : Fin ds.length => mrDigit ds k i) =
        (List.range ds.length).map (mrDigit ds k) := by
      apply List.ext_getElem <;> simp
    rw [this]
    exact mrEncode_mrDigit ds k (Finset.mem_range.mp hk)
  · intro x _
    funext i
    apply Fin.ext
    show mrDigit ds (enc x) i = (x i).val
    rw [mrDigit_mrEncode ds _ (henc_len x) (henc_lt x) i i.isLt]
    simp [List.getD_eq_getElem?_getD]
  · intro k hk
    congr 1
    funext i
    split
    · rfl
    · exact mrDigit_of_le ds k i (by omega)

end RingCSP.Alg
