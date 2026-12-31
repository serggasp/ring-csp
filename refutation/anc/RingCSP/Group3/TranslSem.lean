module

public import RingCSP.Group3.G3Defs

@[expose] public section

namespace RingCSP.Group3

open RingCSPSpecGroup3 RingCSP.Front

private theorem TranslSem_sum_lt (f : ℕ → Bool) (m : ℕ) :
    (∑ i ∈ Finset.range m, if f i then 2 ^ i else 0) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split <;> omega

private theorem TranslSem_testBit_sum (f : ℕ → Bool) (m i : ℕ) :
    (∑ j ∈ Finset.range m, if f j then 2 ^ j else 0).testBit i = (decide (i < m) && f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt := TranslSem_sum_lt f m
    rw [Finset.sum_range_succ]
    rcases Nat.lt_trichotomy i m with h | h | h
    · have : decide (i < m + 1) = true := by simp; omega
      split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, ih]; simp [h, h.le]
      · rw [Nat.add_zero, ih]; simp [h, h.le]
    · subst h
      split
      · rename_i hf
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; simp [hf]
      · rename_i hf
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]; simp [hf]
    · have h2 : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
      rw [Nat.testBit_lt_two_pow]
      · simp; omega
      · rw [pow_succ] at h2; split <;> omega

/-- **Group3-04.** Block values have `b` bits. -/
theorem blkVal_lt (b : ℕ) (a : ℕ → Bool) (x : ℕ) : blkVal b a x < 2 ^ b :=
  TranslSem_sum_lt (fun i => a (b * x + i)) b

/-- **Group3-04.** The bits of a block value. -/
theorem testBit_blkVal (b : ℕ) (a : ℕ → Bool) (x i : ℕ) :
    (blkVal b a x).testBit i = (decide (i < b) && a (b * x + i)) :=
  TranslSem_testBit_sum (fun i => a (b * x + i)) b i

private theorem TranslSem_blkVal_eq_iff (b : ℕ) (a : ℕ → Bool) (x v : ℕ) (hv : v < 2 ^ b) :
    blkVal b a x = v ↔ ∀ i < b, a (b * x + i) = v.testBit i := by
  constructor
  · rintro rfl i hi
    rw [testBit_blkVal]; simp [hi]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_blkVal]
    by_cases hi : i < b
    · simp [hi, h i hi]
    · have : v.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, this]

private theorem TranslSem_clauseEval_blockLits (b : ℕ) (a : ℕ → Bool) (x v : ℕ)
    (hv : v < 2 ^ b) :
    RCNF.clauseEval (blockLits b x v) a = true ↔ blkVal b a x ≠ v := by
  rw [ne_eq, TranslSem_blkVal_eq_iff b a x v hv]
  simp only [RCNF.clauseEval, blockLits, List.any_map, List.any_eq_true, List.mem_range,
    Function.comp_apply, beq_iff_eq, not_forall]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [h]; cases v.testBit i <;> simp
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    revert h; cases a (b * x + i) <;> cases v.testBit i <;> simp

private theorem TranslSem_clauseEval_forbidCl (b : ℕ) (a : ℕ → Bool) :
    ∀ (sc t : List ℕ), t.length = sc.length → (∀ v ∈ t, v < 2 ^ b) →
    (RCNF.clauseEval (forbidCl b sc t) a = true ↔ sc.map (blkVal b a) ≠ t)
  | [], [], _, _ => by simp [RCNF.clauseEval, forbidCl]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: sc, v :: t, h, hv => by
    have ih := TranslSem_clauseEval_forbidCl b a sc t (by simpa using h)
      (fun w hw => hv w (by simp [hw]))
    have h1 := TranslSem_clauseEval_blockLits b a x v (hv v (by simp))
    have e : RCNF.clauseEval (forbidCl b (x :: sc) (v :: t)) a =
        (RCNF.clauseEval (blockLits b x v) a || RCNF.clauseEval (forbidCl b sc t) a) := by
      simp [RCNF.clauseEval, forbidCl, List.any_append]
    rw [e, Bool.or_eq_true, h1, ih]
    simp only [List.map_cons, ne_eq, List.cons.injEq, not_and_or]

private theorem TranslSem_mem_tuples (b : ℕ) :
    ∀ (ℓ : ℕ) (t : List ℕ), t ∈ tuples b ℓ ↔ t.length = ℓ ∧ ∀ v ∈ t, v < 2 ^ b
  | 0, t => by cases t <;> simp [tuples]
  | ℓ + 1, [] => by simp [tuples]
  | ℓ + 1, v :: t => by
    have ih := TranslSem_mem_tuples b ℓ t
    simp [tuples, ih]
    tauto

private theorem TranslSem_tupsOf (b r ℓ : ℕ) (h : ℓ ≤ r) : tupsOf b r ℓ = tuples b ℓ := by
  have : ℓ < r + 1 := by omega
  simp [tupsOf, List.getD_eq_getElem?_getD, this]

private theorem TranslSem_len_le (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ A : List (List ℕ), (∀ u ∈ A, u.length = ℓ) → A.length ≤ A.flatten.length
  | [], _ => by simp
  | u :: A, h => by
    have := TranslSem_len_le ℓ hℓ A (fun w hw => h w (by simp [hw]))
    have hu := h u (by simp)
    simp [List.flatten_cons, List.length_flatten] at this ⊢; omega

private theorem TranslSem_blocks (ℓ : ℕ) :
    ∀ A : List (List ℕ), (∀ u ∈ A, u.length = ℓ) →
      (List.range A.length).map (fun i => (A.flatten.drop (i * ℓ)).take ℓ) = A
  | [], _ => by simp
  | u :: A, h => by
    have ih := TranslSem_blocks ℓ A (fun w hw => h w (by simp [hw]))
    have hu := h u (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · subst hu; simp
    · conv_rhs => rw [← ih]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, List.flatten_cons]
      rw [show (i + 1) * ℓ = u.length + i * ℓ by rw [hu]; ring, List.drop_length_add_append]

private theorem TranslSem_memA (ℓ : ℕ) (A : List (List ℕ)) (hA : ∀ u ∈ A, u.length = ℓ)
    (t : List ℕ) (ht : t.length = ℓ) :
    memA ℓ A.length A.flatten t = true ↔ t ∈ A := by
  unfold memA
  split
  · rename_i h0
    subst h0
    rw [List.length_eq_zero_iff] at ht
    subst ht
    simp only [decide_eq_true_eq]
    constructor
    · intro hpos
      obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos hpos
      have := hA u hu
      rw [List.length_eq_zero_iff] at this
      exact this ▸ hu
    · intro hm; exact List.length_pos_of_mem hm
  · rename_i h0
    rw [Nat.min_eq_left (TranslSem_len_le ℓ (by omega) A hA), TranslSem_blocks ℓ A hA]
    simp

private theorem TranslSem_domCls (b : ℕ) (dom : List ℕ) (a : ℕ → Bool) :
    RCNF.eval (domCls b dom) a = true ↔ ∀ x < dom.length, blkVal b a x < dom.getD x 0 := by
  simp only [RCNF.eval, domCls, List.all_flatMap, List.all_map, List.all_filter,
    List.all_eq_true, List.mem_range, Function.comp_apply, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le]
  apply forall_congr'; intro x; apply imp_congr_right; intro _
  constructor
  · intro h
    by_contra hc
    rcases h (blkVal b a x) (blkVal_lt b a x) with h1 | h1
    · omega
    · exact (TranslSem_clauseEval_blockLits b a x _ (blkVal_lt b a x)).1 h1 rfl
  · intro h v hv
    by_cases hd : v < dom.getD x 0
    · exact Or.inl hd
    · right
      rw [TranslSem_clauseEval_blockLits b a x v hv]
      omega

private theorem TranslSem_conCls (b r : ℕ) (a : ℕ → Bool) (c : CConstr)
    (hlen : ∀ t ∈ c.allowed, t.length = c.scope.length) (hr : c.scope.length ≤ r) :
    RCNF.eval (conCls b r (c.scope, c.allowed.length, c.allowed.flatten)) a = true ↔
      c.scope.map (blkVal b a) ∈ c.allowed := by
  simp only [RCNF.eval, conCls, List.all_map, List.all_filter, List.all_eq_true,
    Function.comp_apply, Bool.or_eq_true, Bool.not_eq_true', TranslSem_tupsOf b r _ hr]
  have hu : c.scope.map (blkVal b a) ∈ tuples b c.scope.length := by
    rw [TranslSem_mem_tuples]
    refine ⟨by simp, ?_⟩
    intro v hv
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
    exact blkVal_lt b a x
  constructor
  · intro h
    rcases h _ hu with h1 | h1
    · exact (TranslSem_memA _ c.allowed hlen (c.scope.map (blkVal b a)) (by simp)).1
        (by simpa using h1)
    · exact absurd rfl ((TranslSem_clauseEval_forbidCl b a c.scope _ (by simp)
        (fun v hv => ((TranslSem_mem_tuples b _ _).1 hu).2 v hv)).1 h1)
  · intro hm t ht
    have ht' := (TranslSem_mem_tuples b _ _).1 ht
    by_cases he : c.scope.map (blkVal b a) = t
    · left
      subst he
      simpa using (TranslSem_memA _ c.allowed hlen (c.scope.map (blkVal b a)) (by simp)).2 hm
    · right
      exact (TranslSem_clauseEval_forbidCl b a c.scope t ht'.1 ht'.2).2 he

/-- **Group3-04.** The translated CNF holds iff every block value is in its domain and every
constraint allows the tuple of block values of its scope. -/
theorem eval_transl (b r : ℕ) (hb : 1 ≤ b) (I : CSPInst) (hI : I.WellFormed)
    (hdom : ∀ x ∈ I.dom, x ≤ 2 ^ b) (hr : ∀ c ∈ I.C, c.scope.length ≤ r) (a : ℕ → Bool) :
    (psiOf b r I).eval a = true ↔
      (∀ x < I.n, blkVal b a x < I.dom.getD x 0) ∧
        ∀ c ∈ I.C, c.scope.map (blkVal b a) ∈ c.allowed := by
  have e : RCNF.eval (psiOf b r I) a =
      (RCNF.eval (domCls b I.dom) a &&
        (I.C.map fun c => (c.scope, c.allowed.length, c.allowed.flatten)).all
          fun p => RCNF.eval (conCls b r p) a) := by
    simp [psiOf, transl, toCT, RCNF.eval, List.all_append, List.all_flatMap]
  rw [e, Bool.and_eq_true, TranslSem_domCls, hI.1, List.all_map, List.all_eq_true]
  apply and_congr_right; intro _
  apply forall_congr'; intro c; apply imp_congr_right; intro hc
  exact TranslSem_conCls b r a c ((hI.2.2 c hc).2.2) (hr c hc)

end RingCSP.Group3
