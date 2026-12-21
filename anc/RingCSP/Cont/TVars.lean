module

public import RingCSP.Cont.TDefs

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

private lemma TV_choose_mul (E r x : ℕ) : E.choose r * x ^ E ≤ x ^ r * (x + 1) ^ E := by
  rcases le_or_gt r E with h | h
  · rw [add_pow]
    have hk : E - r ∈ range (E + 1) := mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun k => x ^ k * 1 ^ (E - k) * E.choose k)
      (fun _ _ => Nat.zero_le _) hk
    simp only [one_pow, mul_one] at this
    rw [Nat.choose_symm h] at this
    calc E.choose r * x ^ E = x ^ r * (x ^ (E - r) * E.choose r) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]; ring
      _ ≤ x ^ r * ∑ k ∈ range (E + 1), x ^ k * E.choose k := Nat.mul_le_mul_left _ this
      _ = _ := by simp
  · simp [Nat.choose_eq_zero_of_lt h]

private lemma TV_exp_le (t : ℝ) : Real.exp t ≤ (2 : ℝ) ^ (2 * t) ∨ t < 0 := by
  rcases lt_or_ge t 0 with h | h
  · exact Or.inr h
  left
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have : (1 : ℝ) ≤ Real.log 2 * 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-- The per-block bound. -/
private lemma TV_blk (E r j : ℕ) :
    (blkBits E r : ℝ) ≤ r * (1 + j) + 2 * E / 2 ^ j := by
  unfold blkBits
  have hR : (0 : ℝ) ≤ r * (1 + j) + 2 * E / 2 ^ j := by positivity
  set C := E.choose r with hC
  rcases lt_or_ge C 2 with hC2 | hC2
  · have : Nat.clog 2 C = 0 := Nat.clog_of_right_le_one (by omega) 2
    rw [this]; simpa using hR
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [hC, h] at hC2
    · exact h
  have hlt : 2 ^ (Nat.clog 2 C).pred < C := Nat.pow_pred_clog_lt_self 2 hC2
  have hmul := TV_choose_mul E r (2 ^ j)
  set b := Nat.clog 2 C
  -- real form
  have h1 : ((2 : ℝ) ^ b.pred) < C := by exact_mod_cast hlt
  have hpj : (0 : ℝ) < 2 ^ j := by positivity
  have h2 : (C : ℝ) ≤ (2 : ℝ) ^ (j * r) * (1 + 1 / 2 ^ j) ^ E := by
    have : (C : ℝ) * ((2 : ℝ) ^ j) ^ E ≤ ((2 : ℝ) ^ j) ^ r * ((2 : ℝ) ^ j + 1) ^ E := by
      exact_mod_cast hmul
    have e : ((2 : ℝ) ^ j + 1) ^ E = ((2 : ℝ) ^ j) ^ E * (1 + 1 / 2 ^ j) ^ E := by
      rw [← mul_pow]; congr 1; field_simp
    rw [e] at this
    have hX : (0 : ℝ) < ((2 : ℝ) ^ j) ^ E := by positivity
    have h' : (C : ℝ) * ((2 : ℝ) ^ j) ^ E ≤ (((2 : ℝ) ^ j) ^ r * (1 + 1 / 2 ^ j) ^ E) * ((2 : ℝ) ^ j) ^ E := by
      linarith
    have := le_of_mul_le_mul_right h' hX
    rwa [← pow_mul] at this
  have h3 : (1 + 1 / (2 : ℝ) ^ j) ^ E ≤ Real.exp (E / 2 ^ j) := by
    have := Real.add_one_le_exp (1 / (2 : ℝ) ^ j)
    calc (1 + 1 / (2 : ℝ) ^ j) ^ E ≤ (Real.exp (1 / 2 ^ j)) ^ E := by
          gcongr; linarith
      _ = Real.exp (E / 2 ^ j) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : Real.exp (E / 2 ^ j) ≤ (2 : ℝ) ^ ((2 : ℝ) * ((E : ℝ) / 2 ^ j)) := by
    rcases TV_exp_le (E / 2 ^ j) with h | h
    · exact h
    · exfalso; have : (0 : ℝ) ≤ E / 2 ^ j := by positivity
      linarith
  have h5 : (2 : ℝ) ^ (b.pred : ℝ) < (2 : ℝ) ^ ((j * r : ℕ) + 2 * (E / 2 ^ j) : ℝ) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    calc (2 : ℝ) ^ b.pred < C := h1
      _ ≤ _ := h2.trans (by gcongr; exact h3.trans h4)
  rw [Real.rpow_lt_rpow_left_iff (by norm_num)] at h5
  have hb : (b : ℝ) ≤ b.pred + 1 := by
    have : b ≤ b.pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
    exact_mod_cast this
  push_cast at h5
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have : (2 * (E / 2 ^ j) : ℝ) = 2 * E / 2 ^ j := by ring
  nlinarith

/-- The level bound. -/
private lemma TV_level {ι : Type*} (s : Finset ι) (E r : ι → ℕ) (ℓ X : ℕ) (hX : ℓ ≤ X + 1)
    (hr : ∑ i ∈ s, r i = 2 ^ ℓ) (hE : ∑ i ∈ s, E i ≤ 2 ^ X) :
    ∑ i ∈ s, blkBits (E i) (r i) ≤ 2 ^ ℓ * (X + 3 - ℓ) := by
  set j := X + 1 - ℓ
  have hreal : ((∑ i ∈ s, blkBits (E i) (r i) : ℕ) : ℝ) ≤ 2 ^ ℓ * (2 + j) := by
    push_cast
    calc ∑ i ∈ s, (blkBits (E i) (r i) : ℝ) ≤ ∑ i ∈ s, ((r i : ℝ) * (1 + j) + 2 * E i / 2 ^ j) :=
          Finset.sum_le_sum fun i _ => TV_blk _ _ _
      _ = ((∑ i ∈ s, r i : ℕ) : ℝ) * (1 + j) + 2 * ((∑ i ∈ s, E i : ℕ) : ℝ) / 2 ^ j := by
          push_cast; rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      _ ≤ (2 : ℝ) ^ ℓ * (1 + j) + 2 * (2 : ℝ) ^ X / 2 ^ j := by
          rw [hr]; push_cast; gcongr; exact_mod_cast hE
      _ = 2 ^ ℓ * (2 + j) := by
          have : (2 : ℝ) * 2 ^ X = 2 ^ ℓ * 2 ^ j := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          rw [this]; field_simp; ring
  have : 2 ^ ℓ * (2 + j) = 2 ^ ℓ * (X + 3 - ℓ) := by congr 1; omega
  rw [← this]; exact_mod_cast hreal

private lemma TV_filter_mem (S : Finset ℕ) (l : List (ℕ × ℕ × ℕ)) :
    (l.filter fun a => decide (a.1 ∈ S)).length =
      ∑ v ∈ S, (l.filter fun a => decide (a.1 = v)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases h : a.1 ∈ S
    · simp only [h, decide_true, ite_true, List.length_cons, ih]
      rw [← Finset.sum_erase_add _ _ h]
      rw [← Finset.sum_erase_add _ _ h]
      simp only [decide_true, ite_true, List.length_cons]
      have : ∀ v ∈ S.erase a.1, (if decide (a.1 = v) = true then a :: l.filter (fun a => decide (a.1 = v))
          else l.filter (fun a => decide (a.1 = v))).length = (l.filter (fun a => decide (a.1 = v))).length := by
        intro v hv
        have : a.1 ≠ v := fun e => by simp [e] at hv
        simp [this]
      rw [Finset.sum_congr rfl this]; ring
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, ih]
      apply Finset.sum_congr rfl
      intro v hv
      have : a.1 ≠ v := fun e => h (e ▸ hv)
      simp [this]

private lemma TV_map_getD (l : List (ℕ × ℕ × ℕ)) (d : ℕ × ℕ × ℕ) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

private lemma TV_outIdx (G : Digraph) (v : ℕ) :
    (outIdx G v).length = (G.arcs.filter fun a => decide (a.1 = v)).length := by
  conv_rhs => rw [← TV_map_getD G.arcs (0, 0, 0)]
  rw [List.filter_map, List.length_map]
  rfl

private lemma TV_outNbrs (G : Digraph) (D : ℕ) (hD : ∀ v, (outIdx G v).length ≤ D)
    (S : Finset ℕ) : (outNbrs G S).card ≤ S.card * D := by
  unfold outNbrs
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, TV_filter_mem]
  calc ∑ v ∈ S, (G.arcs.filter fun a => decide (a.1 = v)).length ≤ ∑ v ∈ S, D :=
        Finset.sum_le_sum fun v _ => (TV_outIdx G v) ▸ hD v
    _ = S.card * D := by simp

private lemma TV_reach (G : Digraph) (D : ℕ) (hD : ∀ v, (outIdx G v).length ≤ D) (k u : ℕ) :
    (reachLe G k u).card ≤ (D + 1) ^ k := by
  induction k with
  | zero => simp [reachLe]
  | succ k ih =>
    unfold reachLe at ih ⊢
    rw [Function.iterate_succ_apply']
    set S := (fun S => S ∪ outNbrs G S)^[k] {u}
    calc (S ∪ outNbrs G S).card ≤ S.card + S.card * D :=
          (card_union_le _ _).trans (by gcongr; exact TV_outNbrs G D hD S)
      _ = S.card * (D + 1) := by ring
      _ ≤ (D + 1) ^ k * (D + 1) := by gcongr
      _ = (D + 1) ^ (k + 1) := by ring

private lemma TV_list_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma TV_len_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((List.range n).filter fun w => decide (P w)).length = ∑ w ∈ range n, if P w then 1 else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : P k <;> simp [h]

private lemma TV_dom_len (G : Digraph) (ℓ p q : ℕ) :
    (tDom G ℓ p q).length = ∑ u ∈ range G.n, ∑ v ∈ range G.n, ∑ w ∈ range G.n,
      if (v % tZ G.n = p ∧ w % tZ G.n = q ∧ u ≠ v ∧ v ≠ w ∧
        v ∈ reachLe G (2 ^ (tDelta G.n - ℓ - 1)) u ∧ w ∈ reachLe G (2 ^ (tDelta G.n - ℓ - 1)) v ∧
        (ℓ = 0 → u = 0 ∧ (w, 0) ∈ G.arcs.map fun a => (a.1, a.2.1))) then 1 else 0 := by
  unfold tDom
  rw [List.length_flatMap, TV_list_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [List.length_flatMap, TV_list_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [List.length_map, TV_len_filter]

private lemma TV_sum_ite (s t : Finset ℕ) (a b : ℕ) (c : Prop) [Decidable c] :
    (∑ p ∈ s, ∑ q ∈ t, if a = p ∧ b = q ∧ c then 1 else 0) ≤ if c then 1 else 0 := by
  by_cases hc : c
  · simp only [hc, and_true, ite_true, ite_and, Finset.sum_ite_eq, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    split_ifs <;> simp
  · simp [hc]

private lemma TV_comm5 (A B : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ p ∈ A, ∑ q ∈ A, ∑ u ∈ B, ∑ v ∈ B, ∑ w ∈ B, f p q u v w =
      ∑ u ∈ B, ∑ v ∈ B, ∑ w ∈ B, ∑ p ∈ A, ∑ q ∈ A, f p q u v w := by
  have h1 : ∀ p, ∑ q ∈ A, ∑ u ∈ B, ∑ v ∈ B, ∑ w ∈ B, f p q u v w =
      ∑ u ∈ B, ∑ v ∈ B, ∑ w ∈ B, ∑ q ∈ A, f p q u v w := by
    intro p
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]

private lemma TV_dsum (G : Digraph) (ℓ : ℕ) :
    ∑ p ∈ range (tZ G.n), ∑ q ∈ range (tZ G.n), (tDom G ℓ p q).length ≤
      ∑ u ∈ range G.n, ∑ v ∈ range G.n, ∑ w ∈ range G.n,
        if v ∈ reachLe G (2 ^ (tDelta G.n - ℓ - 1)) u ∧
          w ∈ reachLe G (2 ^ (tDelta G.n - ℓ - 1)) v then 1 else 0 := by
  simp_rw [TV_dom_len]
  rw [TV_comm5]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
  set K := 2 ^ (tDelta G.n - ℓ - 1)
  set c := v ∈ reachLe G K u ∧ w ∈ reachLe G K v
  calc _ ≤ ∑ p ∈ range (tZ G.n), ∑ q ∈ range (tZ G.n),
        if v % tZ G.n = p ∧ w % tZ G.n = q ∧ c then 1 else 0 := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; exact h2 ⟨h1.1, h1.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1⟩) | simp
    _ ≤ _ := TV_sum_ite _ _ _ _ _

private lemma TV_dsum_cube (G : Digraph) (ℓ : ℕ) :
    ∑ p ∈ range (tZ G.n), ∑ q ∈ range (tZ G.n), (tDom G ℓ p q).length ≤ G.n ^ 3 := by
  refine (TV_dsum G ℓ).trans ?_
  calc _ ≤ ∑ u ∈ range G.n, ∑ v ∈ range G.n, ∑ w ∈ range G.n, 1 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
        split_ifs <;> simp
    _ = G.n ^ 3 := by simp; ring

private lemma TV_dsum_reach (G : Digraph) (ℓ R : ℕ)
    (hR : ∀ u, (reachLe G (2 ^ (tDelta G.n - ℓ - 1)) u).card ≤ R) :
    ∑ p ∈ range (tZ G.n), ∑ q ∈ range (tZ G.n), (tDom G ℓ p q).length ≤ G.n * R ^ 2 := by
  refine (TV_dsum G ℓ).trans ?_
  set K := 2 ^ (tDelta G.n - ℓ - 1)
  have hw : ∀ u v, ∑ w ∈ range G.n, (if v ∈ reachLe G K u ∧ w ∈ reachLe G K v then 1 else 0)
      ≤ if v ∈ reachLe G K u then R else 0 := by
    intro u v
    by_cases h : v ∈ reachLe G K u
    · simp only [h, true_and, ite_true]
      rw [← Finset.card_filter]
      exact (card_le_card (fun x hx => (mem_filter.1 hx).2)).trans (hR v)
    · simp [h]
  calc _ ≤ ∑ u ∈ range G.n, ∑ v ∈ range G.n, (if v ∈ reachLe G K u then R else 0) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hw u v
    _ ≤ ∑ u ∈ range G.n, R ^ 2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have : ((range G.n).filter fun v => v ∈ reachLe G K u).card ≤ R :=
          (card_le_card (fun x hx => (mem_filter.1 hx).2)).trans (hR u)
        nlinarith
    _ = G.n * R ^ 2 := by simp

private lemma TV_geo (δ : ℕ) : ∑ ℓ ∈ range δ, 2 ^ ℓ * (δ - ℓ) + δ + 2 = 2 ^ (δ + 1) := by
  induction δ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ ℓ ∈ range k, 2 ^ ℓ * (k + 1 - ℓ) = ∑ ℓ ∈ range k, 2 ^ ℓ * (k - ℓ) + ∑ ℓ ∈ range k, 2 ^ ℓ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have := mem_range.1 hℓ
      rw [show k + 1 - ℓ = (k - ℓ) + 1 by omega]; ring
    have hg : ∑ ℓ ∈ range k, 2 ^ ℓ + 1 = 2 ^ k := by
      have := Nat.geomSum_eq (le_refl 2) k
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rw [h, show k + 1 - k = 1 by omega, pow_succ, pow_succ]
    rw [pow_succ] at ih
    omega

private lemma TV_S1 (δ : ℕ) : ∑ ℓ ∈ range δ, 2 ^ ℓ * (δ + 4 - ℓ) ≤ 6 * 2 ^ δ := by
  have h : ∑ ℓ ∈ range δ, 2 ^ ℓ * (δ + 4 - ℓ) = ∑ ℓ ∈ range δ, 2 ^ ℓ * (δ - ℓ) + 4 * ∑ ℓ ∈ range δ, 2 ^ ℓ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have := mem_range.1 hℓ
    rw [show δ + 4 - ℓ = (δ - ℓ) + 4 by omega]; ring
  have hg : ∑ ℓ ∈ range δ, 2 ^ ℓ + 1 = 2 ^ δ := by
    have := Nat.geomSum_eq (le_refl 2) δ
    have h1 : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
    omega
  have := TV_geo δ
  rw [pow_succ] at this
  omega

private lemma TV_S2 (δ μ : ℕ) (hμ : δ + 1 ≤ 2 ^ μ) :
    ∑ ℓ ∈ range δ, (if ℓ + μ < δ then 2 ^ ℓ * (3 * δ + 6) else 0) ≤ 6 * 2 ^ δ := by
  rcases le_or_gt δ μ with h | h
  · rw [Finset.sum_eq_zero]; · positivity
    intro ℓ _; split_ifs <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + μ := ⟨δ - μ, by omega⟩
  calc ∑ ℓ ∈ range (k + μ), (if ℓ + μ < k + μ then 2 ^ ℓ * (3 * (k + μ) + 6) else 0)
      = ∑ ℓ ∈ range k, 2 ^ ℓ * (3 * (k + μ) + 6) := by
        rw [← Finset.sum_filter]; congr 1; ext ℓ; simp; omega
    _ = (∑ ℓ ∈ range k, 2 ^ ℓ) * (3 * (k + μ) + 6) := by rw [Finset.sum_mul]
    _ ≤ 2 ^ k * (6 * 2 ^ μ) := by
        have hg : ∑ ℓ ∈ range k, 2 ^ ℓ + 1 = 2 ^ k := by
          have := Nat.geomSum_eq (le_refl 2) k
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        gcongr
        · omega
        · omega
    _ = 6 * 2 ^ (k + μ) := by ring

private lemma TV_S3 (δ μ B : ℕ) :
    ∑ ℓ ∈ range δ, (if ℓ + μ < δ then 0 else B) ≤ μ * B := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  gcongr
  calc ((range δ).filter fun ℓ => ¬ ℓ + μ < δ).card ≤ (Ico (δ - μ) δ).card := by
        apply card_le_card; intro ℓ; simp; omega
    _ ≤ μ := by simp; omega

private lemma TV_level2 (z ℓ X : ℕ) (E r : ℕ → ℕ → ℕ) (hX : ℓ ≤ X + 1)
    (hr : ∑ p ∈ range z, ∑ q ∈ range z, r p q = 2 ^ ℓ)
    (hE : ∑ p ∈ range z, ∑ q ∈ range z, E p q ≤ 2 ^ X) :
    ∑ p ∈ range z, ∑ q ∈ range z, blkBits (E p q) (r p q) ≤ 2 ^ ℓ * (X + 3 - ℓ) := by
  rw [← Finset.sum_product'] at hr hE ⊢
  exact TV_level _ (fun x : ℕ × ℕ => E x.1 x.2) (fun x : ℕ × ℕ => r x.1 x.2) ℓ X hX hr hE

private lemma TV_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma TV_tNv (G : Digraph) (r : List ℕ) :
    tNv G r = ∑ ℓ ∈ range (tDelta G.n), ∑ p ∈ range (tZ G.n), ∑ q ∈ range (tZ G.n),
      bBits G r (ℓ, p, q) := by
  unfold tNv bList
  rw [List.map_flatMap, TV_sum_flatMap, TV_list_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [List.map_flatMap, TV_sum_flatMap, TV_list_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [List.map_map, TV_list_sum]
  rfl

theorem tNv_le : ∃ a₁ : ℝ, ∀ G : Digraph, G.WellFormed → padN G.n = G.n →
    (∀ v, (outIdx G v).length ≤ tDeg G.n) → ∀ r ∈ tGuesses G,
      (tNv G r : ℝ) ≤ a₁ * G.n * Real.logb 2 (Real.logb 2 (G.n + 4)) ^ 2 := by
  refine ⟨153, fun G _ hP hdeg r hr => ?_⟩
  set n := G.n with hn
  set δ := tDelta n with hδ
  set z := tZ n with hz
  have hn' : n = 2 ^ δ + 1 := by rw [← hP]; rfl
  have hδ1 : 1 ≤ δ := le_max_left _ _
  have hok : GuessOK n δ z r := by
    unfold tGuesses at hr; simpa using (List.mem_filter.1 hr).2
  -- parameters
  set lam := Nat.log 2 n + 1 with hlam
  set μ := Nat.clog 2 lam with hμ
  set β := 4 * μ + 1 with hβ
  have hlogn : δ ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hlam2 : 2 ≤ lam := by omega
  have hlamμ : lam ≤ 2 ^ μ := Nat.le_pow_clog one_lt_two _
  have hμ1 : 1 ≤ μ := Nat.clog_pos one_lt_two (by omega)
  have hδμ : δ + 1 ≤ 2 ^ μ := by omega
  have hDeg : tDeg n + 1 ≤ 2 ^ β := by
    have : tDeg n ≤ 2 ^ (4 * μ) := by
      unfold tDeg; rw [pow_mul']; exact Nat.pow_le_pow_left hlamμ 4
    rw [hβ, pow_succ]; have : 1 ≤ 2 ^ (4 * μ) := Nat.one_le_two_pow
    omega
  have hn2 : n ≤ 2 ^ (δ + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := δ); omega
  -- level bound
  have hF : ∀ ℓ < δ, ∑ p ∈ range z, ∑ q ∈ range z, bBits G r (ℓ, p, q) ≤
      2 ^ ℓ * (δ + 4 - ℓ) + if ℓ + μ < δ then 2 ^ ℓ * (3 * δ + 6) else β * 2 ^ δ := by
    intro ℓ hℓ
    have hrs := (hok ℓ hℓ).1
    show ∑ p ∈ range z, ∑ q ∈ range z,
      blkBits (tDom G ℓ p q).length (rAt z r ℓ p q) ≤ _
    split_ifs with hA
    · have hE : ∑ p ∈ range z, ∑ q ∈ range z, (tDom G ℓ p q).length ≤ 2 ^ (3 * δ + 3) := by
        refine (TV_dsum_cube G ℓ).trans ?_
        calc n ^ 3 ≤ (2 ^ (δ + 1)) ^ 3 := Nat.pow_le_pow_left hn2 3
          _ = 2 ^ (3 * δ + 3) := by ring
      have := TV_level2 z ℓ (3 * δ + 3) (fun p q => (tDom G ℓ p q).length) (fun p q => rAt z r ℓ p q)
        (by omega) hrs hE
      refine this.trans ?_
      have : 2 ^ ℓ * (3 * δ + 3 + 3 - ℓ) ≤ 2 ^ ℓ * (3 * δ + 6) := Nat.mul_le_mul_left _ (by omega)
      omega
    · set K := 2 ^ (δ - ℓ - 1) with hK
      have hR : ∀ u, (reachLe G K u).card ≤ 2 ^ (β * K) := by
        intro u
        refine (TV_reach G (tDeg n) hdeg K u).trans ?_
        rw [pow_mul]; exact Nat.pow_le_pow_left hDeg K
      have hE : ∑ p ∈ range z, ∑ q ∈ range z, (tDom G ℓ p q).length ≤ 2 ^ (δ + 1 + 2 * β * K) := by
        refine (TV_dsum_reach G ℓ _ hR).trans ?_
        calc n * (2 ^ (β * K)) ^ 2 ≤ 2 ^ (δ + 1) * (2 ^ (β * K)) ^ 2 := Nat.mul_le_mul_right _ hn2
          _ = 2 ^ (δ + 1 + 2 * β * K) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      have := TV_level2 z ℓ (δ + 1 + 2 * β * K) (fun p q => (tDom G ℓ p q).length)
        (fun p q => rAt z r ℓ p q) (by omega) hrs hE
      refine this.trans (le_of_eq ?_)
      have hK2 : 2 ^ ℓ * (2 * K) = 2 ^ δ := by
        rw [hK, ← pow_succ', ← pow_add]; congr 1; omega
      have : δ + 1 + 2 * β * K + 3 - ℓ = (δ + 4 - ℓ) + β * (2 * K) := by
        have : ℓ ≤ δ := hℓ.le
        rw [show 2 * β * K = β * (2 * K) by ring]; omega
      rw [this, mul_add, mul_left_comm, hK2]
  have hsum : tNv G r ≤ (12 + μ * β) * 2 ^ δ := by
    rw [TV_tNv]
    calc ∑ ℓ ∈ range δ, ∑ p ∈ range z, ∑ q ∈ range z, bBits G r (ℓ, p, q)
        ≤ ∑ ℓ ∈ range δ, (2 ^ ℓ * (δ + 4 - ℓ) + ((if ℓ + μ < δ then 2 ^ ℓ * (3 * δ + 6) else 0) +
            (if ℓ + μ < δ then 0 else β * 2 ^ δ))) := by
          refine Finset.sum_le_sum fun ℓ hℓ => (hF ℓ (mem_range.1 hℓ)).trans (le_of_eq ?_)
          split_ifs <;> simp
      _ = ∑ ℓ ∈ range δ, 2 ^ ℓ * (δ + 4 - ℓ) +
            (∑ ℓ ∈ range δ, (if ℓ + μ < δ then 2 ^ ℓ * (3 * δ + 6) else 0) +
              ∑ ℓ ∈ range δ, (if ℓ + μ < δ then 0 else β * 2 ^ δ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 6 * 2 ^ δ + (6 * 2 ^ δ + μ * (β * 2 ^ δ)) := by
          gcongr
          · exact TV_S1 δ
          · exact TV_S2 δ μ hδμ
          · exact TV_S3 δ μ _
      _ = (12 + μ * β) * 2 ^ δ := by ring
  have hsum2 : tNv G r ≤ 17 * μ ^ 2 * n := by
    refine hsum.trans ?_
    have : 2 ^ δ ≤ n := by omega
    calc (12 + μ * β) * 2 ^ δ ≤ (17 * μ ^ 2) * n := by
          gcongr
          rw [hβ]; nlinarith
      _ = 17 * μ ^ 2 * n := rfl
  -- real part
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set y := Real.logb 2 (n + 4)
  have hy2 : (2 : ℝ) ≤ y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
  have hLL : 1 ≤ Real.logb 2 y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hy2
  have hμr : (μ : ℝ) ≤ 3 * Real.logb 2 y := by
    have h1 : 2 ^ μ.pred < lam := Nat.pow_pred_clog_lt_self 2 (by omega)
    have h1r : (2 : ℝ) ^ (μ.pred : ℝ) < lam := by rw [Real.rpow_natCast]; exact_mod_cast h1
    have hlr : (lam : ℝ) ≤ Real.logb 2 n + 1 := by
      have := Real.natLog_le_logb n 2
      push_cast at this
      rw [hlam]; push_cast; linarith
    have hyn : Real.logb 2 n ≤ y := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have h2 : (lam : ℝ) ≤ 2 ^ ((1 : ℝ) + Real.logb 2 y) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      norm_num; linarith
    have h3 : (μ.pred : ℝ) < 1 + Real.logb 2 y :=
      (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (h1r.trans_le h2)
    have h4 : (μ : ℝ) ≤ μ.pred + 1 := by
      have : μ ≤ μ.pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
      exact_mod_cast this
    linarith
  have hc : (tNv G r : ℝ) ≤ 17 * (μ : ℝ) ^ 2 * n := by exact_mod_cast hsum2
  refine hc.trans ?_
  have hμ0 : (0 : ℝ) ≤ μ := by positivity
  have : (μ : ℝ) ^ 2 ≤ 9 * Real.logb 2 y ^ 2 := by nlinarith
  nlinarith

end RingCSP.Cont
