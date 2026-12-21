module

public import RingCSP.Zamir.ZSolveRuns
public import RingCSP.Zamir.ZInstWF
public import RingCSP.Zamir.ZInstSize
public import RingCSP.Zamir.ZRateN
public import RingCSP.SpaceLogW.SCWTop
public import RingCSP.Cont.SCRate
public import RingCSP.Cont.SCAnswer
public import RingCSP.Zamir.ZStateSize
public import RingCSP.Zamir.ZSBounds

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC RingCSP.SpaceLogW RingCSP.Unif

/-- Real arithmetic of the time bound: from `Λ ≤ A 2^{bR} Q^F`, `P ≤ K Q^E` and `T ≤ c((Λ+1)²P)^e`,
the time `T + 2` is at most `(c((A+1)²K)^e + 2) ⌈2^{2eb R}⌉ Q^{(2F+E)e}`. -/
private theorem ZTimeInst_arith (c e K E F : ℕ) (A b R : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (Λ P T Q : ℕ) (hQ : 1 ≤ Q)
    (hΛ : (Λ : ℝ) ≤ A * (2 : ℝ) ^ (b * R) * (Q : ℝ) ^ F)
    (hP : P ≤ K * Q ^ E)
    (hT : T ≤ c * ((Λ + 1) ^ 2 * P) ^ e) :
    ((T + 2 : ℕ) : ℝ) ≤ (c * ((A + 1) ^ 2 * K) ^ e + 2) *
      ⌈(2 : ℝ) ^ ((2 * e * b) * R)⌉₊ * (Q : ℝ) ^ ((2 * F + E) * e) := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hY1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b * R) := Real.one_le_rpow (by norm_num) (mul_nonneg hb hR)
  have hQF : (1 : ℝ) ≤ (Q : ℝ) ^ F := one_le_pow₀ hQ1
  have hQE : (1 : ℝ) ≤ (Q : ℝ) ^ E := one_le_pow₀ hQ1
  have hX1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b * R) * (Q : ℝ) ^ F := one_le_mul_of_one_le_of_one_le hY1 hQF
  have hL : ((Λ : ℝ) + 1) ≤ (A + 1) * ((2 : ℝ) ^ (b * R) * (Q : ℝ) ^ F) := by
    have h1 : (Λ : ℝ) ≤ A * ((2 : ℝ) ^ (b * R) * (Q : ℝ) ^ F) := by
      simpa [mul_assoc] using hΛ
    nlinarith
  have hPK : (P : ℝ) ≤ K * (Q : ℝ) ^ E := by exact_mod_cast hP
  have hL0 : (0 : ℝ) ≤ (Λ : ℝ) + 1 := by positivity
  have hsq : ((Λ : ℝ) + 1) ^ 2 * P ≤ ((A + 1) ^ 2 * K) *
      (((2 : ℝ) ^ (b * R)) ^ 2 * (Q : ℝ) ^ (2 * F) * (Q : ℝ) ^ E) := by
    have h1 : ((Λ : ℝ) + 1) ^ 2 ≤ ((A + 1) * ((2 : ℝ) ^ (b * R) * (Q : ℝ) ^ F)) ^ 2 :=
      pow_le_pow_left₀ hL0 hL 2
    calc ((Λ : ℝ) + 1) ^ 2 * P ≤ ((A + 1) * ((2 : ℝ) ^ (b * R) * (Q : ℝ) ^ F)) ^ 2 *
          (K * (Q : ℝ) ^ E) := mul_le_mul h1 hPK (by positivity) (by positivity)
      _ = ((A + 1) ^ 2 * K) *
          (((2 : ℝ) ^ (b * R)) ^ 2 * (Q : ℝ) ^ (2 * F) * (Q : ℝ) ^ E) := by ring
  have hT' : (T : ℝ) ≤ c * (((A + 1) ^ 2 * K) *
      (((2 : ℝ) ^ (b * R)) ^ 2 * (Q : ℝ) ^ (2 * F) * (Q : ℝ) ^ E)) ^ e := by
    have h : (T : ℝ) ≤ (c : ℝ) * (((Λ : ℝ) + 1) ^ 2 * (P : ℝ)) ^ e := by exact_mod_cast hT
    calc (T : ℝ) ≤ c * (((Λ : ℝ) + 1) ^ 2 * P) ^ e := h
      _ ≤ c * (((A + 1) ^ 2 * K) *
          (((2 : ℝ) ^ (b * R)) ^ 2 * (Q : ℝ) ^ (2 * F) * (Q : ℝ) ^ E)) ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq e) (by positivity)
  have hXp : (((A + 1) ^ 2 * K) *
      (((2 : ℝ) ^ (b * R)) ^ 2 * (Q : ℝ) ^ (2 * F) * (Q : ℝ) ^ E)) ^ e
      = ((A + 1) ^ 2 * K) ^ e * (2 : ℝ) ^ ((2 * e * b) * R) * (Q : ℝ) ^ ((2 * F + E) * e) := by
    have hY : ((2 : ℝ) ^ (b * R)) ^ (2 * e) = (2 : ℝ) ^ ((2 * e * b) * R) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [mul_pow]
    have h2 : (((2 : ℝ) ^ (b * R)) ^ 2 * (Q : ℝ) ^ (2 * F) * (Q : ℝ) ^ E) ^ e
        = ((2 : ℝ) ^ (b * R)) ^ (2 * e) * (Q : ℝ) ^ ((2 * F + E) * e) := by
      ring
    rw [h2, hY]; ring
  have hG1 : (1 : ℝ) ≤ (⌈(2 : ℝ) ^ ((2 * e * b) * R)⌉₊ : ℝ) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * e * b) * R) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (mul_nonneg (by positivity) hb) hR)
    exact this.trans (Nat.le_ceil _)
  have hZ1 : (1 : ℝ) ≤ (Q : ℝ) ^ ((2 * F + E) * e) := one_le_pow₀ hQ1
  have hGZ : (1 : ℝ) ≤ (⌈(2 : ℝ) ^ ((2 * e * b) * R)⌉₊ : ℝ) * (Q : ℝ) ^ ((2 * F + E) * e) :=
    one_le_mul_of_one_le_of_one_le hG1 hZ1
  have hTT : (T : ℝ) ≤ c * ((A + 1) ^ 2 * K) ^ e *
      (⌈(2 : ℝ) ^ ((2 * e * b) * R)⌉₊ : ℝ) * (Q : ℝ) ^ ((2 * F + E) * e) := by
    have hY2 : (2 : ℝ) ^ ((2 * e * b) * R) ≤ (⌈(2 : ℝ) ^ ((2 * e * b) * R)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hBc : (0 : ℝ) ≤ c * ((A + 1) ^ 2 * K) ^ e := by positivity
    calc (T : ℝ) ≤ c * (((A + 1) ^ 2 * K) ^ e * (2 : ℝ) ^ ((2 * e * b) * R) *
          (Q : ℝ) ^ ((2 * F + E) * e)) := by rw [← hXp]; exact hT'
      _ ≤ c * ((A + 1) ^ 2 * K) ^ e * (⌈(2 : ℝ) ^ ((2 * e * b) * R)⌉₊ : ℝ) *
          (Q : ℝ) ^ ((2 * F + E) * e) := by
        have h3 : (c : ℝ) * ((((A + 1) ^ 2 * K) ^ e) * (2 : ℝ) ^ ((2 * e * b) * R)) ≤
            (c : ℝ) * ((((A + 1) ^ 2 * K) ^ e) * (⌈(2 : ℝ) ^ ((2 * e * b) * R)⌉₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY2 (by positivity)) (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (Q : ℝ) ^ ((2 * F + E) * e))
        calc _ = (c : ℝ) * ((((A + 1) ^ 2 * K) ^ e) * (2 : ℝ) ^ ((2 * e * b) * R)) *
            (Q : ℝ) ^ ((2 * F + E) * e) := by ring
          _ ≤ _ := h4
          _ = _ := by ring
  push_cast
  have hGZ2 := hGZ
  nlinarith [hTT, hGZ2]

/-- Copy of `ThmSetCoverLogW_rate_nonneg`. -/
private theorem ZTimeInst_rate_nonneg (k n : ℕ) (hκ : (k : ℝ) / Real.sqrt (Real.logb 2 n) ≤ 1 / 3) :
    0 ≤ scRate k n := by
  unfold scRate
  have hκ0 : 0 ≤ (k : ℝ) / Real.sqrt (Real.logb 2 n) := by positivity
  apply mul_nonneg (mul_nonneg hκ0 ?_) (Nat.cast_nonneg n)
  rcases hκ0.eq_or_lt with h | h
  · rw [← h]; simp
  · apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ h]
    linarith

/-- The ceiling of a product of two numbers `≥ 1`. -/
private theorem ZTimeInst_ceil_mul (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⌈a * b⌉₊ ≤ ⌈a⌉₊ * ⌈b⌉₊ := by
  apply Nat.ceil_le.2
  push_cast
  exact mul_le_mul (Nat.le_ceil a) (Nat.le_ceil b) (by linarith) (by positivity)

/-- `zSm m ≤ m + 5`. -/
private theorem ZTimeInst_zSm_le (m : ℕ) : zSm m ≤ m + 5 := by
  unfold zSm
  have h1 := List.length_filter_le (fun k => decide (k ^ 4 ≤ zLg m)) (List.range (zLg m + 1))
  rw [List.length_range] at h1
  have h2 := (zLg_spec m).2.1
  have h3 : zLg m < 2 ^ zLg m := Nat.lt_two_pow_self
  omega

/-- `zBm m ≤ 2m + 1`. -/
private theorem ZTimeInst_zBm_le (m : ℕ) : zBm m ≤ 2 * m + 1 := by
  unfold zBm
  have := Nat.div_le_self (2 * m) (zSm m)
  omega

/-- `zLamm m ≤ 16 m² + 90 m + 1`. -/
private theorem ZTimeInst_zLamm_le (m : ℕ) : zLamm m ≤ 16 * m * m + 90 * m + 1 := by
  unfold zLamm
  have h1 := ZTimeInst_zBm_le m
  have h2 := ZTimeInst_zSm_le m
  have h3 : 16 * zSm m * m ≤ 16 * (m + 5) * m := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- The length of `zAll`: entries (each edge list at most `K`), pairs, padding. -/
private theorem ZTimeInst_zAll_len (t : LECT) (r r' : List ℕ) (K : ℕ)
    (hK : ∀ i < zm t, (zEdge t i).2.2.length ≤ K) :
    (zAll t r r').length ≤ zm t * K + zR t (zEs r) * zS4 t (zEs r) + zPad := by
  unfold zAll
  rw [List.length_append, List.length_append]
  have hE : (zEntrySets t r r').length ≤ zm t * K := by
    unfold zEntrySets
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ K ?_).trans ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact (List.length_filterMap_le _ _).trans (hK i (List.mem_range.1 hi))
    · simp [List.length_range]
  have hP : (zPairSets t r).length ≤ zR t (zEs r) * zS4 t (zEs r) := by
    unfold zPairSets
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (zS4 t (zEs r)) ?_).trans ?_
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      simp
    · simp [List.length_range]
  have hZ : (zPadSets t r).length = zPad := by
    unfold zPadSets
    simp
  omega

/-- Copy of `ZStateSize_len_le_enc`: a list of numbers is no longer than its encoding. -/
private theorem ZTimeInst_len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : 1 ≤ (encNat x).length := by simp [encNat]
    omega

/-- Copy of `ZStateSize_len_mem_flatten`. -/
private theorem ZTimeInst_len_mem_flatten {α : Type} (f : α → List ℕ) (es : List α) (a : α)
    (ha : a ∈ es) : (f a).length ≤ (es.map f).flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨f a, List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩)

/-- An edge list is no longer than the encoding of the instance. -/
private theorem ZTimeInst_edge_len (I : LECInst) (e : ℕ × ℕ × List (ℕ × ℕ)) (he : e ∈ I.edges) :
    e.2.2.length ≤ (encNats I.nats).length := by
  have h1 := ZTimeInst_len_mem_flatten
    (fun e : ℕ × ℕ × List (ℕ × ℕ) =>
      [e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap (fun p => [p.1, p.2])) I.edges e he
  have h2 : (e.2.2.flatMap (fun p => [p.1, p.2])).length = 2 * e.2.2.length := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate] <;> omega
  simp only [List.length_append, List.length_cons, List.length_nil, h2] at h1
  have h3 : I.nats.length ≤ (encNats I.nats).length := ZTimeInst_len_le_enc I.nats
  have h4 : I.nats.length = 3 + ((I.edges.map fun e : ℕ × ℕ × List (ℕ × ℕ) =>
      [e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap (fun p => [p.1, p.2])).flatten).length := by
    unfold LECInst.nats
    simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The edge lists of `ofLEC I` are no longer than the encoding. -/
private theorem ZTimeInst_zEdge_len (I : LECInst) (i : ℕ) (hi : i < I.m) :
    (zEdge (ofLEC I) i).2.2.length ≤ (encNats I.nats).length := by
  have hi' : i < I.edges.length := hi
  have hmem : I.edges.getD i (0, 0, []) ∈ I.edges := by
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  exact ZTimeInst_edge_len I _ hmem

/-- The number of sets of `zInst`, when the profile is kept. -/
private theorem ZTimeInst_m_le (I : LECInst) (r r' : List ℕ) (hg : zGood (ofLEC I) r = true) :
    (zInst (ofLEC I) r r').m ≤ I.m * (encNats I.nats).length +
      (2 * I.m + zLamm I.m) * zLamm I.m + 2 ^ 81 := by
  rw [zInst_m]
  have hK := ZTimeInst_zAll_len (ofLEC I) r r' (encNats I.nats).length
    (fun i hi => ZTimeInst_zEdge_len I i hi)
  have hS : zS4 (ofLEC I) (zEs r) ≤ zLamm I.m := by
    unfold zGood at hg
    have := of_decide_eq_true hg
    exact this
  have hR : zR (ofLEC I) (zEs r) ≤ 2 * I.m + zLamm I.m := by
    unfold zR
    have : zm (ofLEC I) = I.m := rfl
    omega
  have hRS : zR (ofLEC I) (zEs r) * zS4 (ofLEC I) (zEs r) ≤
      (2 * I.m + zLamm I.m) * zLamm I.m := Nat.mul_le_mul hR hS
  have hm : zm (ofLEC I) = I.m := rfl
  have hp : zPad = 2 ^ 81 := rfl
  rw [hm, hp] at hK
  omega

/-- The weight of a cover is at most `m W` (every set weighs at most `W`). -/
private theorem ZTimeInst_weight_le (J : SCInst) (hwf : J.WellFormed) (S : Finset ℕ)
    (hS : J.IsCover S) : J.weight S ≤ J.m * J.W := by
  obtain ⟨hSm, -⟩ := hS
  have h1 : J.weight S ≤ S.card • J.W := by
    unfold SCInst.weight
    apply Finset.sum_le_card_nsmul
    intro i _
    unfold SCInst.wtOf
    by_cases hi' : i < J.wt.length
    · rw [List.getD_eq_getElem _ _ hi']
      exact hwf.2.2 _ (List.getElem_mem hi')
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _
  have h2 : S.card ≤ J.m := by
    have hsub : S ⊆ Finset.range J.m := fun i hi => Finset.mem_range.2 (hSm i hi)
    simpa using Finset.card_le_card hsub
  rw [smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-- The optimum of `scAnswer` is at most `m W`. -/
private theorem ZTimeInst_opt_le (J : SCInst) (n0 : ℕ) (hwf : J.WellFormed)
    (hpar : n0 ≤ J.n → 1 ≤ scL J.n ∧ 2 * scK J * scL J.n ≤ J.n) (v : ℕ)
    (hv : scAnswer J n0 = some v) : v ≤ J.m * J.W := by
  obtain ⟨-, h2⟩ := scAnswer_correct J n0 hwf hpar
  obtain ⟨⟨S, hS, hw⟩, -⟩ := h2 v hv
  rw [← hw]
  exact ZTimeInst_weight_le J hwf S hS

/-- The size of a word of a list of bits. -/
private theorem ZTimeInst_size_bools (l : List Bool) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : size b = 1 := rfl
    show (List.map (fun x => size x + 1) (b :: l)).sum + 1 = _
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : (List.map (fun x => size x + 1) l).sum + 1 = size l := rfl
    rw [hb]
    omega

/-- The size of the optional word of `some v`. -/
private theorem ZTimeInst_size_optWord (v : ℕ) :
    size (optWord (some v)) = 2 * Nat.size v + 3 := by
  rw [ZTimeInst_size_bools]
  have : (optWord (some v)).length = 1 + Nat.size v := by
    simp [optWord, natWord, Nat.size_eq_bits_len]
    omega
  rw [this]
  ring

/-- The bound `V(x) = x² + (2x + Λ(x)) Λ(x)` with `Λ(x) = 16x² + 90x + 1`. -/
private def ZTimeInst_V (x : ℕ) : ℕ :=
  x * x + (2 * x + (16 * x * x + 90 * x + 1)) * (16 * x * x + 90 * x + 1)

/-- `V(x) ≤ 11664 x⁴` for `x ≥ 1`. -/
private theorem ZTimeInst_V_le (x : ℕ) (hx : 1 ≤ x) : ZTimeInst_V x ≤ 11664 * x ^ 4 := by
  unfold ZTimeInst_V
  have h1 : 16 * x * x + 90 * x + 1 ≤ 107 * x ^ 2 := by nlinarith
  have h2 : 2 * x + (16 * x * x + 90 * x + 1) ≤ 109 * x ^ 2 := by nlinarith
  have h3 : x * x ≤ x ^ 4 := by nlinarith
  calc x * x + (2 * x + (16 * x * x + 90 * x + 1)) * (16 * x * x + 90 * x + 1)
      ≤ x ^ 4 + (109 * x ^ 2) * (107 * x ^ 2) := Nat.add_le_add h3 (Nat.mul_le_mul h2 h1)
    _ = 11664 * x ^ 4 := by ring

/-- `V + 2^81 < 2^(82 + V)`. -/
private theorem ZTimeInst_pad_lt (V : ℕ) : V + 2 ^ 81 < 2 ^ (82 + V) := by
  have h1 : V < 2 ^ V := Nat.lt_two_pow_self
  have h2 : 2 ^ (82 + V) = 2 ^ 81 * 2 * 2 ^ V := by
    rw [pow_add]; ring
  rw [h2]
  have hp : 1 ≤ 2 ^ 81 := Nat.one_le_two_pow
  nlinarith

/-- The number of sets of `zInst` is below `2^(82 + V(x))`, with `x = m + |input| + 1`. -/
private theorem ZTimeInst_m_lt (I : LECInst) (r r' : List ℕ) (hg : zGood (ofLEC I) r = true) :
    (zInst (ofLEC I) r r').m < 2 ^ (82 + ZTimeInst_V (I.m + (encNats I.nats).length + 1)) := by
  have h := ZTimeInst_m_le I r r' hg
  have hm : I.m ≤ I.m + (encNats I.nats).length + 1 := by omega
  have he : (encNats I.nats).length ≤ I.m + (encNats I.nats).length + 1 := by omega
  have hΛ : zLamm I.m ≤ 16 * (I.m + (encNats I.nats).length + 1) * (I.m + (encNats I.nats).length + 1)
      + 90 * (I.m + (encNats I.nats).length + 1) + 1 := by
    have := ZTimeInst_zLamm_le I.m
    nlinarith
  have hV : I.m * (encNats I.nats).length + (2 * I.m + zLamm I.m) * zLamm I.m ≤
      ZTimeInst_V (I.m + (encNats I.nats).length + 1) := by
    unfold ZTimeInst_V
    apply Nat.add_le_add (Nat.mul_le_mul hm he)
    exact Nat.mul_le_mul (Nat.add_le_add (by omega) hΛ) hΛ
  have := ZTimeInst_pad_lt (ZTimeInst_V (I.m + (encNats I.nats).length + 1))
  omega

/-- The weight bound `W' < 2^(2|input| + 3)`. -/
private theorem ZTimeInst_W_lt (I : LECInst) (r r' : List ℕ) :
    (zInst (ofLEC I) r r').W < 2 ^ (2 * (encNats I.nats).length + 3) := by
  rw [zInst_W]
  have h1 : zMw (ofLEC I) < 2 ^ (2 * (encNats I.nats).length + 2) :=
    Nat.size_le.1 (size_zMw_le I)
  have h2 : I.W < 2 ^ (encNats I.nats).length := Nat.size_le.1 (size_W_le_enc I)
  have h3 : 2 ^ (encNats I.nats).length ≤ 2 ^ (2 * (encNats I.nats).length + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (2 * (encNats I.nats).length + 3) = 2 * 2 ^ (2 * (encNats I.nats).length + 2) := by
    rw [pow_succ]; ring
  have hzW : zW (ofLEC I) = I.W := rfl
  rw [hzW, h4]
  omega

/-- The optimum of a kept instance has size at most `(82 + V(x)) + (2|input| + 3)`. -/
private theorem ZTimeInst_v_size (I : LECInst) (r r' : List ℕ) (hg : zGood (ofLEC I) r = true)
    (n0 : ℕ) (hJ : (zInst (ofLEC I) r r').WellFormed)
    (hpar : n0 ≤ (zInst (ofLEC I) r r').n →
      1 ≤ scL (zInst (ofLEC I) r r').n ∧ 2 * scK (zInst (ofLEC I) r r') * scL (zInst (ofLEC I) r r').n
        ≤ (zInst (ofLEC I) r r').n)
    (v : ℕ) (hv : scAnswer (zInst (ofLEC I) r r') n0 = some v) :
    Nat.size v ≤ (82 + ZTimeInst_V (I.m + (encNats I.nats).length + 1)) +
      (2 * (encNats I.nats).length + 3) := by
  have h1 := ZTimeInst_opt_le (zInst (ofLEC I) r r') n0 hJ hpar v hv
  have h2 := ZTimeInst_m_lt I r r' hg
  have h3 := ZTimeInst_W_lt I r r'
  have h4 : (zInst (ofLEC I) r r').m * (zInst (ofLEC I) r r').W <
      2 ^ (82 + ZTimeInst_V (I.m + (encNats I.nats).length + 1)) *
        2 ^ (2 * (encNats I.nats).length + 3) := Nat.mul_lt_mul'' h2 h3
  rw [← pow_add] at h4
  apply Nat.size_le.2
  omega

/-- The candidate of an output is at most `2|input| + 4` in size. -/
private theorem ZTimeInst_cand_size (I : LECInst) (r : List ℕ) (o : Option ℕ) :
    size (zCand (ofLEC I) r o) ≤ 2 * (encNats I.nats).length + 4 := by
  cases hc : zCand (ofLEC I) r o with
  | none => simp [size]
  | some w =>
    have hw := zCand_lt (ofLEC I) r o w hc
    have hs : Nat.size w ≤ Nat.size (zMw (ofLEC I)) := Nat.size_le_size hw.le
    have h2 := size_zMw_le I
    have hsz : size (some w) = Nat.size w + 2 := rfl
    rw [hsz]
    omega

/-- The number of vertices-bound: `N ≤ 2^82 (m+1) S + 2^82` with `S ≤ m + 5` gives `N ≤ 6·2^82 z²`. -/
private theorem ZTimeInst_n_le (m N S : ℕ) (hN : N ≤ 2 ^ 82 * (m + 1) * S + 2 ^ 82)
    (hS : S ≤ m + 5) (z : ℕ) (hz : m + 1 ≤ z) : N ≤ 2 ^ 82 * 6 * (z * z) := by
  have hA : (m + 1) * S ≤ 5 * (z * z) := by
    calc (m + 1) * S ≤ (m + 1) * (m + 5) := Nat.mul_le_mul_left _ hS
      _ ≤ z * (5 * z) := Nat.mul_le_mul (by omega) (by omega)
      _ = 5 * (z * z) := by ring
  have hyy : 1 ≤ z * z := by nlinarith
  calc N ≤ 2 ^ 82 * (m + 1) * S + 2 ^ 82 := hN
    _ = 2 ^ 82 * ((m + 1) * S) + 2 ^ 82 := by ring
    _ ≤ 2 ^ 82 * (5 * (z * z)) + 2 ^ 82 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) _
    _ ≤ 2 ^ 82 * 6 * (z * z) := by nlinarith

/-- `a + b + c + 1 ≤ (2^82·6 + C + 4) z^{C+2}` for `b ≤ 3z²`, `a ≤ 6·2^82 z²`, `c ≤ C z^C`. -/
private theorem ZTimeInst_Qt_le (a b c Cz z : ℕ) (hz : 1 ≤ z) (ha : a ≤ 2 ^ 82 * 6 * (z * z))
    (hb : b ≤ 3 * (z * z)) (hc : c ≤ Cz * z ^ Cz) :
    a + b + c + 1 ≤ (2 ^ 82 * 6 + Cz + 4) * z ^ (Cz + 2) := by
  have hp1 : 1 ≤ z ^ Cz := Nat.one_le_pow _ _ hz
  have hyy : 1 ≤ z * z := by nlinarith
  have hpe : z ^ (Cz + 2) = z ^ Cz * (z * z) := by ring
  rw [hpe]
  have hq : z ^ Cz ≤ z ^ Cz * (z * z) := by nlinarith
  have hq2 : z * z ≤ z ^ Cz * (z * z) := by nlinarith
  have hq3 : 1 ≤ z ^ Cz * (z * z) := by nlinarith
  have hc' : Cz * z ^ Cz ≤ Cz * (z ^ Cz * (z * z)) := Nat.mul_le_mul_left _ hq
  have ha' : 2 ^ 82 * 6 * (z * z) ≤ 2 ^ 82 * 6 * (z ^ Cz * (z * z)) := Nat.mul_le_mul_left _ hq2
  have hb' : 3 * (z * z) ≤ 3 * (z ^ Cz * (z * z)) := Nat.mul_le_mul_left _ hq2
  nlinarith

/-- `x ≤ x⁴` for `x ≥ 1`. -/
private theorem ZTimeInst_le_pow4 (x : ℕ) (hx : 1 ≤ x) : x ≤ x ^ 4 := by
  have h2 : x ≤ x * x := Nat.le_mul_self x
  have h3 : x * x ≤ x * x * (x * x) := Nat.le_mul_self _
  have h4 : x ^ 4 = x * x * (x * x) := by ring
  rw [h4]
  exact h2.trans h3

/-- The weight bound `m W + 1 + W ≤ 3 y²` for `m, W ≤ y`, `1 ≤ y`. -/
private theorem ZTimeInst_JW_le (m W y : ℕ) (hm : m ≤ y) (hW : W ≤ y) (hy : 1 ≤ y) :
    m * W + 1 + W ≤ 3 * (y * y) := by
  have h1 : m * W ≤ y * y := Nat.mul_le_mul hm hW
  have h2 : W ≤ y * y := hW.trans (Nat.le_mul_self y)
  have h3 : 1 ≤ y * y := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- `1 ≤ 3 x²` for `x ≥ 1`. -/
private theorem ZTimeInst_one_le3 (x : ℕ) (hx : 1 ≤ x) : 1 ≤ 3 * (x * x) := by
  have h : 1 ≤ x * x := Nat.mul_le_mul hx hx
  omega

/-- The bound on the maximum in the space of the solver. -/
private theorem ZTimeInst_max_bound (a b c d K : ℕ) (h : 2 * a + b + c + d + 2 ≤ K) :
    max (a + b) (max (a + c) d + 1) + 1 ≤ K := by
  have hM : max (a + c) d ≤ (a + c) + d := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hM2 : max (a + b) (max (a + c) d + 1) ≤ (a + b) + ((a + c) + d + 1) :=
    max_le (Nat.le_add_right _ _) ((Nat.add_le_add_right hM 1).trans (Nat.le_add_left _ _))
  omega

/-- `ZTimeInst_max_bound` with the pair size given by an equation. -/
private theorem ZTimeInst_max_bound' (a b c c' d K : ℕ) (hc : c' = a + c)
    (h : 2 * a + b + c + d + 2 ≤ K) : max (a + b) (max c' d + 1) + 1 ≤ K := by
  subst hc
  exact ZTimeInst_max_bound a b c d K h

/-- The candidate size for a tuple equal to `ofLEC I` (generic in the first argument). -/
private theorem ZTimeInst_cand_size' (t : LECT) (I : LECInst) (ht : t = ofLEC I) (r : List ℕ)
    (o : Option ℕ) : size (zCand t r o) ≤ 2 * (encNats I.nats).length + 4 := by
  subst ht
  exact ZTimeInst_cand_size I r o

/-- The linear part of the space bound, with the sizes as plain variables. -/
private theorem ZTimeInst_key (sz S opt cand Cs q X cs : ℕ) (hcs : cs = 2 * Cs + q + 23514)
    (hX : 1 ≤ X) (h1 : sz ≤ Cs * X) (h2 : S ≤ q * X) (h3 : opt ≤ 23505 * X)
    (h4 : cand ≤ 6 * X) : 2 * sz + S + opt + cand + 2 ≤ cs * X := by
  subst hcs
  nlinarith

/-- Space bound for the solver's maximum, with the candidate size bounded through the generic lemma. -/
private theorem ZTimeInst_space_glue3 (I : LECInst) (z : ZI) (o : Option ℕ) (S K sz opt : ℕ)
    (ht : z.1.1 = ofLEC I) (hsz : size z ≤ sz) (hopt : size (optWord o) ≤ opt)
    (h : 2 * sz + S + opt + (2 * (encNats I.nats).length + 4) + 2 ≤ K) :
    max (size z + S) (max (size (z, optWord o)) (size (zCand z.1.1 z.1.2 o)) + 1) + 1 ≤ K := by
  have hcand := ZTimeInst_cand_size' z.1.1 I ht z.1.2 o
  have hp : size (z, optWord o) = size z + size (optWord o) := rfl
  rw [hp]
  exact ZTimeInst_max_bound' _ _ _ _ _ K rfl (by omega)

/-- **The solver over the family**: uniform bounds `c ⌈2^{c₀ r(m)}⌉ (m + W + |input| + 1)^e` steps
and `c (m + |input| + 1)^e` cells for every member with a kept profile. -/
theorem zSolve_bound (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ n0 : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c e : ℕ, ∀ I : LECInst, I.WellFormed →
      ∀ r ∈ boundedLists (outB (ofLEC I)), zGood (ofLEC I) r = true →
      ∀ r' ∈ boundedLists (inB (ofLEC I) r),
        ∃ T S : ℕ, (zSolveM c1 cp x0 n0).Runs ((ofLEC I, r), r') T S (zCandV (ofLEC I) r r' n0) ∧
          T ≤ c * ⌈(2 : ℝ) ^ (c₀ * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ e ∧
          S ≤ c * (I.m + (encNats I.nats).length + 1) ^ e := by
  obtain ⟨x0, hx0, c', hc', cT, eT, hrun⟩ := scTopW_runs c1 hc1 cp
  obtain ⟨c₀', hc₀', n0, C0, hlam⟩ := scLam_le c' hc'
  obtain ⟨D, hD, hDb⟩ := scRate_three_le (2 ^ 82)
  obtain ⟨Cs, hCs⟩ := zState_size
  obtain ⟨Cz, hCz⟩ := zInst_size
  obtain ⟨c₀s, hc₀s⟩ : ∃ c : ℝ, c = 2 * ((eT : ℝ) + 1) * c₀' * D := ⟨_, rfl⟩
  have hc₀s_pos : (0 : ℝ) < c₀s := by
    rw [hc₀s]
    have h0 : (0 : ℝ) ≤ (eT : ℝ) := Nat.cast_nonneg eT
    have h1 : (0 : ℝ) < 2 * ((eT : ℝ) + 1) := by linarith
    exact mul_pos (mul_pos h1 hc₀') hD
  obtain ⟨G1, hG1⟩ : ∃ G : ℕ, G = ⌈(2 : ℝ) ^ ((2 * (eT : ℝ) * c₀') * D)⌉₊ := ⟨_, rfl⟩
  set Kq : ℕ := 2 ^ 82 * 6 + Cz + 4 with hKq
  set N : ℕ := (2 * C0 + 1) * eT with hN
  obtain ⟨ct, hct⟩ : ∃ c : ℕ, c = (cT * ((C0 + 1) ^ 2 * 2) ^ eT + 2) * G1 * Kq ^ N := ⟨_, rfl⟩
  set cs : ℕ := 2 * Cs + cT * 2 ^ n0 * Kq ^ eT + 23514 with hcs
  set Ef : ℕ := Cs + (Cz + 2) * eT + 4 with hEf
  set e : ℕ := (Cz + 2) * N + Ef with he
  have hEf1 : Cs ≤ Ef := by
    rw [hEf]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hEf2 : (Cz + 2) * eT ≤ Ef := by
    rw [hEf]; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hEf4 : 4 ≤ Ef := by
    rw [hEf]; exact Nat.le_add_left _ _
  have hEe : Ef ≤ e := by
    rw [he]; exact Nat.le_add_left _ _
  refine ⟨x0, hx0, n0, c₀s, hc₀s_pos, ct + cs, e, ?_⟩
  intro I hwf r hr hg r' hr'
  have hlen : (zEs r).length = zBm (zm (ofLEC I)) := (outB_mem (ofLEC I) r hr).2.1
  obtain ⟨hJwf, h81, hmn, hcard, hκ, hsc1, hsc2⟩ := zInst_wf (ofLEC I) hwf r hlen r'
  obtain ⟨hnUp, hencUp⟩ := hCz I hwf r hr hg r'
  set J := zInst (ofLEC I) r r' with hJ
  have hpar : n0 ≤ J.n → 1 ≤ scL J.n ∧ 2 * scK J * scL J.n ≤ J.n := fun _ => ⟨hsc1, hsc2⟩
  obtain ⟨T, S, hR, hT, hS⟩ := hrun n0 J hJwf hpar
  have hsolve := zSolveM_runs c1 cp x0 n0 ((ofLEC I, r), r') T S (scAnswer J n0) hR
  refine ⟨T + 2, _, hsolve, ?_, ?_⟩
  · -- time
    have hR0 : 0 ≤ scRate 3 J.n := ZTimeInst_rate_nonneg 3 J.n hκ
    have hRD : scRate 3 J.n ≤ D * zRate I.m + D := hDb I.m J.n h81 hmn hnUp
    have hL := hlam J 3 hJwf (le_trans (by norm_num) h81) (by norm_num) hκ hcard
    have hQ1 : 1 ≤ J.n + J.W + (encNats J.nats).length + 1 := by omega
    have hΛ : ((scLam c' n0 J : ℕ) : ℝ) ≤ (C0 : ℝ) * (2 : ℝ) ^ (c₀' * scRate 3 J.n) *
        ((J.n + J.W + (encNats J.nats).length + 1 : ℕ) : ℝ) ^ C0 := by
      push_cast; exact hL
    have hP : J.n + J.W + (encNats J.nats).length + 2 ≤ 2 * (J.n + J.W + (encNats J.nats).length + 1) ^ 1 := by
      rw [pow_one]; omega
    have hT0 := ZTimeInst_arith cT eT 2 1 C0 (C0 : ℝ) c₀' (scRate 3 J.n) (Nat.cast_nonneg _) hc₀'.le hR0
      (scLam c' n0 J) (J.n + J.W + (encNats J.nats).length + 2) T
      (J.n + J.W + (encNats J.nats).length + 1) hQ1 hΛ hP hT
    have hAD : (0 : ℝ) ≤ 2 * (eT : ℝ) * c₀' * D :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hc₀'.le) hD.le
    have hpow : (2 : ℝ) ^ (2 * (eT : ℝ) * c₀' * scRate 3 J.n) ≤
        (2 : ℝ) ^ (2 * (eT : ℝ) * c₀' * D) * (2 : ℝ) ^ (c₀s * zRate I.m) := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h1 : 2 * (eT : ℝ) * c₀' * scRate 3 J.n ≤ 2 * (eT : ℝ) * c₀' * (D * zRate I.m + D) :=
        mul_le_mul_of_nonneg_left hRD (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hc₀'.le)
      have h2 : 2 * (eT : ℝ) * c₀' * D * zRate I.m ≤ c₀s * zRate I.m := by
        apply mul_le_mul_of_nonneg_right _ (zRate_nonneg _)
        rw [hc₀s]
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc₀'.le) hD.le]
      linarith
    have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (eT : ℝ) * c₀' * D) := Real.one_le_rpow (by norm_num) hAD
    have hB1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c₀s * zRate I.m) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hc₀s_pos.le (zRate_nonneg _))
    have hceil : ⌈(2 : ℝ) ^ (2 * (eT : ℝ) * c₀' * scRate 3 J.n)⌉₊ ≤
        G1 * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊ := by
      rw [hG1]
      calc _ ≤ ⌈(2 : ℝ) ^ (2 * (eT : ℝ) * c₀' * D) * (2 : ℝ) ^ (c₀s * zRate I.m)⌉₊ :=
            Nat.ceil_mono hpow
        _ ≤ ⌈(2 : ℝ) ^ (2 * (eT : ℝ) * c₀' * D)⌉₊ * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊ :=
            ZTimeInst_ceil_mul _ _ hA1 hB1
    have hceilR : ((⌈(2 : ℝ) ^ (2 * (eT : ℝ) * c₀' * scRate 3 J.n)⌉₊ : ℕ) : ℝ) ≤
        ((G1 * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast hceil
    have hTn : T + 2 ≤ (cT * ((C0 + 1) ^ 2 * 2) ^ eT + 2) * (G1 * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊) *
        (J.n + J.W + (encNats J.nats).length + 1) ^ N := by
      have h1 : ((T + 2 : ℕ) : ℝ) ≤ (((cT * ((C0 + 1) ^ 2 * 2) ^ eT + 2) *
          (G1 * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊) *
          (J.n + J.W + (encNats J.nats).length + 1) ^ N : ℕ) : ℝ) := by
        refine hT0.trans ?_
        push_cast at hceilR ⊢
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceilR (by positivity))
          (by positivity)
      exact Nat.cast_le.1 h1
    set y : ℕ := I.m + I.W + (encNats I.nats).length + 1 with hy
    have hyI : I.m + 1 ≤ y := by omega
    have hyW : I.W ≤ y := by omega
    have hy1 : 1 ≤ y := by omega
    have hJn : J.n ≤ 2 ^ 82 * 6 * (y * y) := ZTimeInst_n_le I.m J.n (zSm I.m) hnUp
      (ZTimeInst_zSm_le I.m) y hyI
    have hJW : J.W ≤ 3 * (y * y) := by
      have hWe : J.W = I.m * I.W + 1 + I.W := by
        rw [hJ, zInst_W]; rfl
      rw [hWe]
      exact ZTimeInst_JW_le I.m I.W y (by omega) hyW hy1
    have hencJ : (encNats J.nats).length ≤ Cz * y ^ Cz :=
      hencUp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hQt := ZTimeInst_Qt_le J.n J.W (encNats J.nats).length Cz y hy1 hJn hJW hencJ
    rw [← hKq] at hQt
    have hQN : (J.n + J.W + (encNats J.nats).length + 1) ^ N ≤ Kq ^ N * y ^ ((Cz + 2) * N) := by
      calc (J.n + J.W + (encNats J.nats).length + 1) ^ N ≤ (Kq * y ^ (Cz + 2)) ^ N :=
            Nat.pow_le_pow_left hQt N
        _ = Kq ^ N * y ^ ((Cz + 2) * N) := by rw [mul_pow, ← pow_mul]
    have hye : y ^ ((Cz + 2) * N) ≤ y ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    calc T + 2 ≤ (cT * ((C0 + 1) ^ 2 * 2) ^ eT + 2) * (G1 * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊) *
          (J.n + J.W + (encNats J.nats).length + 1) ^ N := hTn
      _ ≤ (cT * ((C0 + 1) ^ 2 * 2) ^ eT + 2) * (G1 * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊) *
          (Kq ^ N * y ^ ((Cz + 2) * N)) := Nat.mul_le_mul_left _ hQN
      _ = ct * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊ * y ^ ((Cz + 2) * N) := by rw [hct]; ring
      _ ≤ (ct + cs) * ⌈(2 : ℝ) ^ (c₀s * zRate I.m)⌉₊ * y ^ e :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hye
  · -- space
    generalize hsa : scAnswer J n0 = sa
    have hsz := (hCs I hwf).2 r hr r' hr'

    have hopt : size (optWord (sa)) ≤
        2 * ((82 + ZTimeInst_V (I.m + (encNats I.nats).length + 1)) +
          (2 * (encNats I.nats).length + 3)) + 3 := by
      subst hsa
      cases hv : scAnswer J n0 with
      | none =>
        have h0 : optWord (none : Option ℕ) = [] := rfl
        rw [h0, ZTimeInst_size_bools]
        simp only [List.length_nil]
        omega
      | some v =>
        have hv' := ZTimeInst_v_size I r r' hg n0 hJwf hpar v hv
        rw [ZTimeInst_size_optWord]
        omega
    set x : ℕ := I.m + (encNats I.nats).length + 1 with hx
    clear_value x
    have hx1 : 1 ≤ x := by omega
    have hxI : I.m + 1 ≤ x := by omega
    have hxE : (encNats I.nats).length ≤ x := by omega
    have hV := ZTimeInst_V_le x hx1
    have hx4 : x ≤ x ^ 4 := ZTimeInst_le_pow4 x hx1
    have h1x4 : 1 ≤ x ^ 4 := Nat.one_le_pow _ _ hx1
    have h6 : x ^ 4 ≤ x ^ Ef := Nat.pow_le_pow_right hx1 hEf4
    have h5 : 2 * ((82 + ZTimeInst_V x) + (2 * (encNats I.nats).length + 3)) + 3 ≤
        23505 * x ^ 4 := by
      linarith only [hV, hxE, hx4, h1x4]
    have hoptE : size (optWord (sa)) ≤ 23505 * x ^ Ef :=
      hopt.trans (h5.trans (Nat.mul_le_mul_left _ h6))
    have h5' : 2 * (encNats I.nats).length + 4 ≤ 6 * x ^ 4 := by
      linarith only [hxE, hx4, h1x4]
    have hszE : size (((ofLEC I, r), r') : ZI) ≤ Cs * x ^ Ef :=
      le_trans hsz (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx1 hEf1))
    have hQ2 : J.n + (encNats J.nats).length + 2 ≤ Kq * x ^ (Cz + 2) := by
      have hJn : J.n ≤ 2 ^ 82 * 6 * (x * x) :=
        ZTimeInst_n_le I.m J.n (zSm I.m) hnUp (ZTimeInst_zSm_le I.m) x hxI
      have hQ := ZTimeInst_Qt_le J.n 1 (encNats J.nats).length Cz x hx1 hJn
        (ZTimeInst_one_le3 x hx1) hencUp
      rw [← hKq] at hQ
      exact (by ring : J.n + (encNats J.nats).length + 2 =
        J.n + 1 + (encNats J.nats).length + 1).trans_le hQ
    have hSE : S ≤ cT * 2 ^ n0 * (Kq ^ eT * x ^ Ef) := by
      have hQ2e : (J.n + (encNats J.nats).length + 2) ^ eT ≤ (Kq * x ^ (Cz + 2)) ^ eT :=
        Nat.pow_le_pow_left hQ2 eT
      have hQ2e' : (Kq * x ^ (Cz + 2)) ^ eT = Kq ^ eT * x ^ ((Cz + 2) * eT) := by
        rw [mul_pow, ← pow_mul]
      have hxE' : x ^ ((Cz + 2) * eT) ≤ x ^ Ef := Nat.pow_le_pow_right hx1 hEf2
      calc S ≤ cT * 2 ^ n0 * (J.n + (encNats J.nats).length + 2) ^ eT := hS
        _ ≤ cT * 2 ^ n0 * (Kq ^ eT * x ^ ((Cz + 2) * eT)) :=
            Nat.mul_le_mul_left _ (hQ2e.trans (le_of_eq hQ2e'))
        _ ≤ cT * 2 ^ n0 * (Kq ^ eT * x ^ Ef) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hxE')
    have h1x : 1 ≤ x ^ Ef := Nat.one_le_pow _ _ hx1
    have hSE' : S ≤ (cT * 2 ^ n0 * Kq ^ eT) * x ^ Ef := by
      have hq : cT * 2 ^ n0 * (Kq ^ eT * x ^ Ef) = (cT * 2 ^ n0 * Kq ^ eT) * x ^ Ef := by ring
      exact hSE.trans (le_of_eq hq)
    have hL : 2 * (encNats I.nats).length + 4 ≤ 6 * x ^ Ef := h5'.trans (Nat.mul_le_mul_left _ h6)
    have key := ZTimeInst_key (Cs * x ^ Ef) S (23505 * x ^ Ef) (2 * (encNats I.nats).length + 4)
      Cs (cT * 2 ^ n0 * Kq ^ eT) (x ^ Ef) cs hcs h1x (le_refl _) hSE' (le_refl _) hL
    have hcs_le : cs * x ^ Ef ≤ (ct + cs) * x ^ e :=
      Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right hx1 hEe)
    refine le_trans (ZTimeInst_space_glue3 I _ _ _ _ _ _ ?_ ?_ ?_ key) hcs_le
    · rfl
    · exact hszE
    · exact hoptE
end RingCSP.Zamir
