module

public import RingCSP.SpaceLogW.RFourier
public import RingCSP.SpaceLogW.GalCoef
public import RingCSP.SpaceLogW.Kron
public import RingCSP.Space4.LinSparseSpace
public import RingCSP.Space.SpaceSqrt

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecCosts RingCSP.Space RingCSP.Space2 RingCSP.Space4
  RingCSP.Group2.Mps RingCSP.Costs.Lin

/-! ### Semantics of `rPowInto` (copied from `RFourier`, where they are private) -/

section Sem

variable {Q : Type}

private def LinSparseLogW_bval (a : ℕ) (L : List Bool) : ℕ :=
  L.foldl (fun a b => 2 * a + b.toNat) a

private theorem LinSparseLogW_bval_bits (k : ℕ) :
    LinSparseLogW_bval 0 (Nat.bits k).reverse = k := by
  induction k using Nat.binaryRec' with
  | zero => simp [LinSparseLogW_bval]
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.reverse_cons]
    unfold LinSparseLogW_bval at ih ⊢
    rw [List.foldl_append, ih, Nat.bit_val]
    simp

private theorem LinSparseLogW_powLoop {G : Type} [CommRing G] (env : Q → G) (d i : ℕ)
    (hdi : d ≠ i) (L : List Bool) : ∀ (a : ℕ) (regs : ℕ → G), regs d = regs i ^ a →
      (L.flatMap fun b => if b then [RInstr.mul d d d, .mul d d i] else [.mul d d d]).foldl
        (rstep env) regs = Function.update regs d (regs i ^ LinSparseLogW_bval a L) := by
  induction L with
  | nil =>
    intro a regs h
    simp [LinSparseLogW_bval, ← h]
  | cons b L ih =>
    intro a regs h
    rw [List.flatMap_cons, List.foldl_append]
    have hi : ∀ v : G, Function.update regs d v i = regs i := fun v => by
      rw [Function.update_of_ne (Ne.symm hdi)]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, rstep]
      rw [ih (2 * a) _ (by rw [Function.update_self, hi, h, ← pow_add]; ring_nf)]
      rw [hi, Function.update_idem]
      simp [LinSparseLogW_bval]
    | true =>
      simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, rstep]
      rw [Function.update_self, hi, Function.update_idem]
      rw [ih (2 * a + 1) _ (by rw [Function.update_self, hi, h, ← pow_add, ← pow_succ]; ring_nf)]
      rw [hi, Function.update_idem]
      simp [LinSparseLogW_bval]

private theorem LinSparseLogW_pow {G : Type} [CommRing G] (env : Q → G) (d i k : ℕ)
    (hdi : d ≠ i) (regs : ℕ → G) :
    (rPowInto d i k : List (RInstr Q)).foldl (rstep env) regs =
      Function.update regs d (regs i ^ k) := by
  unfold rPowInto
  rw [List.foldl_cons]
  simp only [rstep]
  have hi : Function.update regs d (1 : G) i = regs i := by
    rw [Function.update_of_ne (Ne.symm hdi)]
  rw [LinSparseLogW_powLoop env d i hdi _ 0 _ (by rw [Function.update_self, hi, pow_zero]), hi,
    Function.update_idem, LinSparseLogW_bval_bits]

private theorem LinSparseLogW_powRegs (d i k : ℕ) (ins : RInstr Q) (h : ins ∈ rPowInto d i k) :
    ∀ j ∈ ins.regs, j = d ∨ j = i := by
  intro j hj
  simp only [rPowInto, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨b, _, hb⟩
  · simp [RInstr.regs] at hj; omega
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    · subst hb; simp [RInstr.regs] at hj; omega
    · rcases hb with rfl | rfl <;> simp [RInstr.regs] at hj <;> omega

private theorem LinSparseLogW_bitsLen (x y z : RInstr Q) (L : List Bool) :
    (L.flatMap fun b => if b then [x, y] else [z]).length ≤ 2 * L.length := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] <;> omega

private theorem LinSparseLogW_powLen (d i k : ℕ) :
    (rPowInto (Q := Q) d i k).length ≤ 1 + 2 * k := by
  unfold rPowInto
  rw [List.length_cons]
  have := LinSparseLogW_bitsLen (RInstr.mul (Q := Q) d d d) (.mul d d i) (.mul d d d)
    (Nat.bits k).reverse
  rw [List.length_reverse, Nat.size_eq_bits_len] at this
  have hs : Nat.size k ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
  omega

private theorem LinSparseLogW_cost_le (cm co : ℕ) (L : List (RInstr Q)) :
    rBitCost cm co L ≤ L.length * (cm + co) := by
  induction L with
  | nil => simp [rBitCost]
  | cons ins L ih =>
    rw [← List.singleton_append, rBitCost_append, List.length_append, List.length_singleton]
    have : rBitCost cm co [ins] ≤ cm + co := by
      cases ins <;> simp [rBitCost]
    nlinarith

private theorem LinSparseLogW_foldr_max_le (l : List ℕ) (N : ℕ) :
    l.foldr max 0 ≤ N ↔ ∀ x ∈ l, x ≤ N := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem LinSparseLogW_numRegs_le (P : List (RInstr Q)) (N : ℕ) :
    rNumRegs P ≤ N ↔ ∀ ins ∈ P, ∀ i ∈ ins.regs, i < N := by
  unfold rNumRegs
  rw [LinSparseLogW_foldr_max_le]
  simp only [List.mem_map, List.mem_flatMap]
  constructor
  · intro h ins hins i hi
    exact h (i + 1) ⟨i, ⟨ins, hins, hi⟩, rfl⟩
  · rintro h _ ⟨i, ⟨ins, hins, hi⟩, rfl⟩
    exact h ins hins i hi

end Sem

/-! ### The constraint values at a point -/

/-- The box `{0, …, W}^s` as a list. -/
private noncomputable def LinSparseLogW_box (s W : ℕ) : List (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s => Finset.range (W + 1)).toList

/-- One term `y^{kron e} · [a_{·,c} = e]` added to register `r` (scratch `r+1`, `r+2`). -/
private def LinSparseLogW_blk (n s D p : ℕ) (c : Fin n) (r : ℕ) (e : Fin s → ℕ) :
    List (RInstr (LQG n s)) :=
  [.query (r + 1) (.inr p)] ++ rPowInto (r + 2) (r + 1) (kronIdx s D e) ++
    [.query (r + 1) (.inl (.inr (c, e))), .mul (r + 2) (r + 2) (r + 1), .add r r (r + 2)]

/-- The column factor `y_p^{kron(a_{·,c})}` into register `r`. -/
private noncomputable def LinSparseLogW_col (n s W p : ℕ) (c : Fin n) (r : ℕ) :
    List (RInstr (LQG n s)) :=
  .zero r :: (LinSparseLogW_box s W).flatMap (LinSparseLogW_blk n s (n * W) p c r)

/-- The subprogram for a constraint query of `lP n sh` at the point `p`. -/
private noncomputable def LinSparseLogW_sub (n s W p : ℕ) (sh : List (List ℕ))
    (q : SQuery (lP n sh)) : RP (LQG n s) := fun r => by
  classical
  exact match toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2 with
    | ⟨c, i, ℓ, y, ℓ'⟩ =>
      if hc : (c : ℕ) < n then
        (if (y : ℕ) = 1 then LinSparseLogW_col n s W p ⟨c, hc⟩ r else [.one r])
      else if (ℓ : ℕ) = 1 then
        (if ((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1) then [.one r] else [.zero r])
      else if (((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1) ↔ (y : ℕ) = 1) then
        [.query r (.inl (.inl ((c : ℕ) - n, (i : ℕ))))]
      else [.one (r + 1), .query r (.inl (.inl ((c : ℕ) - n, (i : ℕ)))), .neg r r,
        .add r r (r + 1)]

section Col

variable {G : Type} [CommRing G] {n s : ℕ}

private theorem LinSparseLogW_blk_run (env : LQG n s → G) (D p : ℕ) (c : Fin n) (r : ℕ)
    (e : Fin s → ℕ) (regs : ℕ → G) :
    (LinSparseLogW_blk n s D p c r e).foldl (rstep env) regs r =
      regs r + env (.inr p) ^ kronIdx s D e * env (.inl (.inr (c, e))) := by
  unfold LinSparseLogW_blk
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [LinSparseLogW_pow env _ _ _ (by omega)]
  simp only [rstep, Function.update_apply]
  simp

private theorem LinSparseLogW_blks_run (env : LQG n s → G) (D p : ℕ) (c : Fin n) (r : ℕ)
    (L : List (Fin s → ℕ)) : ∀ regs : ℕ → G,
    (L.flatMap (LinSparseLogW_blk n s D p c r)).foldl (rstep env) regs r =
      regs r + (L.map fun e => env (.inr p) ^ kronIdx s D e * env (.inl (.inr (c, e)))).sum := by
  induction L with
  | nil => intro regs; simp
  | cons e L ih =>
    intro regs
    rw [List.flatMap_cons, List.foldl_append, ih, LinSparseLogW_blk_run, List.map_cons,
      List.sum_cons, add_assoc]

private theorem LinSparseLogW_col_run (env : LQG n s → G) (W p : ℕ) (c : Fin n) (r : ℕ)
    (regs : ℕ → G) :
    rrunFrom env regs (LinSparseLogW_col n s W p c r) r =
      ∑ e ∈ Fintype.piFinset (fun _ : Fin s => Finset.range (W + 1)),
        env (.inr p) ^ kronIdx s (n * W) e * env (.inl (.inr (c, e))) := by
  unfold rrunFrom LinSparseLogW_col
  rw [List.foldl_cons, LinSparseLogW_blks_run]
  simp only [rstep, Function.update_self, zero_add, LinSparseLogW_box]
  rw [Finset.sum_map_toList]

end Col

private theorem LinSparseLogW_aeval_mono {G : Type} [CommRing G] (n s D : ℕ) (y : G)
    (a : Fin s → Fin n → ℕ) (c : Fin n) :
    MvPolynomial.aeval (fun j : Fin s => y ^ ((D + 1) ^ (j : ℕ)))
        (MvPolynomial.monomial (colE a c) (1 : ℤ)) = y ^ kronIdx s D (fun j => a j c) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, colE, Finsupp.prod_fintype _ _
    (fun j => by simp)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, kronIdx]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem LinSparseLogW_sub_run (n s W p : ℕ) (F : List (List (ℕ × Bool)))
    (a : Fin s → Fin n → ℕ) (ha : ∀ j i, a j i ≤ W) {G : Type} [CommRing G]
    (env : LQG n s → G) (henvL : ∀ q, env (.inl q) = lOracle G n s F a q)
    (q : SQuery (lP n (occ F))) (r : ℕ) (regs : ℕ → G) :
    rrunFrom env regs (LinSparseLogW_sub n s W p (occ F) q r) r =
      MvPolynomial.aeval (fun j : Fin s => env (.inr p) ^ ((n * W + 1) ^ (j : ℕ)))
        (lH n s (occ F) (polOf F) a (toQuery (lM n (occ F)) (lM_p_pos n (occ F)) q.1 q.2)) := by
  unfold LinSparseLogW_sub
  generalize toQuery (lM n (occ F)) (lM_p_pos n (occ F)) q.1 q.2 = tq
  obtain ⟨c, i, ℓ, y, ℓ'⟩ := tq
  simp only [lH]
  by_cases hc : (c : ℕ) < n
  · rw [dif_pos hc, dif_pos hc]
    by_cases hy : (y : ℕ) = 1
    · rw [if_pos hy, if_pos hy, LinSparseLogW_col_run, LinSparseLogW_aeval_mono]
      simp only [henvL, lOracle]
      have hmem : (fun j => a j ⟨c, hc⟩) ∈
          Fintype.piFinset (fun _ : Fin s => Finset.range (W + 1)) := by
        simp only [Fintype.mem_piFinset, Finset.mem_range]
        exact fun j => Nat.lt_succ_of_le (ha j _)
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [hmem]
    · rw [if_neg hy, if_neg hy]
      simp [rrunFrom, rstep]
  · rw [dif_neg hc, dif_neg hc]
    have hp : env (.inl (.inl ((c : ℕ) - n, (i : ℕ)))) =
        if polOf F ((c : ℕ) - n) i = true then 1 else 0 := by
      rw [henvL]; rfl
    by_cases hl : (ℓ : ℕ) = 1
    · simp only [hl, if_true, true_or, iff_true]
      split_ifs <;> simp [rrunFrom, rstep]
    · simp only [hl, if_false, false_or]
      by_cases h2 : (((i : ℕ) + 1 = (lM n (occ F)).arity c ∨ (ℓ' : ℕ) = 1) ↔ (y : ℕ) = 1)
      · rw [if_pos h2]
        simp only [rrunFrom, List.foldl_cons, List.foldl_nil, rstep, Function.update_self, hp]
        split_ifs <;> simp_all
      · rw [if_neg h2]
        simp only [rrunFrom, List.foldl_cons, List.foldl_nil, rstep, Function.update_apply,
          if_true, show r ≠ r + 1 by omega, show r + 1 ≠ r by omega, if_false, hp]
        split_ifs <;> simp_all <;> tauto

private theorem LinSparseLogW_sub_regs (n s W p : ℕ) (sh : List (List ℕ)) (q : SQuery (lP n sh)) :
    RRegsIn (LinSparseLogW_sub n s W p sh q) 3 := by
  intro r ins hins i hi
  unfold LinSparseLogW_sub at hins
  generalize toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2 = tq at hins
  obtain ⟨c, i', ℓ, y, ℓ'⟩ := tq
  dsimp only at hins
  split_ifs at hins
  · simp only [LinSparseLogW_col, List.mem_cons, List.mem_flatMap] at hins
    rcases hins with rfl | ⟨e, _, he⟩
    · simp [RInstr.regs] at hi; omega
    · simp only [LinSparseLogW_blk, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with ((rfl | h) | rfl | rfl | rfl)
      · simp [RInstr.regs] at hi; omega
      · have := LinSparseLogW_powRegs _ _ _ _ h i hi; omega
      all_goals simp [RInstr.regs] at hi; omega
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
  all_goals rcases hins with rfl | rfl | rfl | rfl <;> simp [RInstr.regs] at hi <;> omega

private theorem LinSparseLogW_box_length (s W : ℕ) :
    (LinSparseLogW_box s W).length = (W + 1) ^ s := by
  simp [LinSparseLogW_box, Finset.length_toList, Fintype.card_piFinset]

private theorem LinSparseLogW_sub_length (n s W p : ℕ) (hn : 1 ≤ n) (sh : List (List ℕ))
    (q : SQuery (lP n sh)) (r : ℕ) :
    (LinSparseLogW_sub n s W p sh q r).length ≤ 1 + (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s) := by
  have hcol : ∀ c : Fin n, (LinSparseLogW_col n s W p c r).length ≤
      1 + (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s) := by
    intro c
    unfold LinSparseLogW_col
    rw [List.length_cons, List.length_flatMap]
    have hb : ∀ x ∈ (LinSparseLogW_box s W).map
        (fun e => (LinSparseLogW_blk n s (n * W) p c r e).length),
        x ≤ 5 + 2 * (n * W + 1) ^ s := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have he' : ∀ j, e j ≤ n * W := by
        intro j
        have := (Fintype.mem_piFinset.1 ((Finset.mem_toList).1 he)) j
        rw [Finset.mem_range] at this
        have : W ≤ n * W := Nat.le_mul_of_pos_left W hn
        omega
      have hk := ((kronSubst s (n * W) 0 (fun i => by simp)).2 e he').1
      have hp := LinSparseLogW_powLen (Q := LQG n s) (n * W + 2) (n * W + 1) 0
      simp only [LinSparseLogW_blk, List.length_append, List.length_cons, List.length_nil]
      have := LinSparseLogW_powLen (Q := LQG n s) (r + 2) (r + 1) (kronIdx s (n * W) e)
      omega
    have := List.sum_le_card_nsmul _ _ hb
    rw [List.length_map, LinSparseLogW_box_length, smul_eq_mul] at this
    omega
  unfold LinSparseLogW_sub
  generalize toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2 = tq
  obtain ⟨c, i', ℓ, y, ℓ'⟩ := tq
  dsimp only
  have h1 : 1 ≤ (W + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ 1 + (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s) := by
    have : 5 + 2 * (n * W + 1) ^ s ≤ (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s) :=
      Nat.le_mul_of_pos_left _ h1
    omega
  split_ifs
  · exact hcol _
  all_goals simp only [List.length_cons, List.length_nil]; omega

open Classical in
private theorem LinSparseLogW_deg (n s W : ℕ) (F : List (List (ℕ × Bool)))
    (a : Fin s → Fin n → ℕ) (ha : ∀ j i, a j i ≤ W) (j : Fin s) :
    (∑ φ : Fin n → Bool, if SatF F (asgnN n φ) then
        MvPolynomial.monomial (∑ i, if φ i then colE a i else 0) (1 : ℤ) else 0).degreeOf j ≤
      n * W := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hm' := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hm'
  obtain ⟨φ, -, hφ⟩ := hm'
  split_ifs at hφ
  · have := MvPolynomial.support_monomial_subset hφ
    rw [Finset.mem_singleton] at this
    subst this
    rw [Finsupp.finsetSum_apply]
    calc ∑ i, (if φ i then colE a i else 0) j ≤ ∑ _i : Fin n, W := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · simp [colE, ha]
          · simp
      _ = n * W := by simp
  · simp at hφ

/-- The program for the point `p`: the program of `spaceRcspSqrt` with substituted queries. -/
private noncomputable def LinSparseLogW_pt (A0 : RAlg) (n s W : ℕ) (sh : List (List ℕ))
    (p : ℕ) : List (RInstr (LQG n s)) :=
  rSubstAt (LinSparseLogW_sub n s W p sh) (A0 (lP n sh)) 0

/-- The program for the target `v` (main case). -/
private noncomputable def LinSparseLogW_main (A0 : RAlg) (n s W : ℕ) (sh : List (List ℕ))
    (v : Fin s → ℕ) : List (RInstr (LQG n s)) :=
  rFourier (rNumRegs (A0 (lP n sh)) + 4) (2 ^ betaFor s (n * W) - 1) (kronIdx s (n * W) v)
    (invOdd (n + 1) (2 ^ betaFor s (n * W) - 1)) (LinSparseLogW_pt A0 n s W sh)
    (fun p => .inr p)

private theorem LinSparseLogW_pt_regs (A0 : RAlg) (n s W : ℕ) (sh : List (List ℕ)) (p : ℕ) :
    rNumRegs (LinSparseLogW_pt A0 n s W sh p) ≤ rNumRegs (A0 (lP n sh)) + 4 :=
  rNumRegs_rSubstAt_le _ _ 3 (LinSparseLogW_sub_regs n s W p sh) (by norm_num)

open Classical in
private theorem LinSparseLogW_main_run (A0 : RAlg) (n s W : ℕ) (F : List (List (ℕ × Bool)))
    (hA0 : ∀ (R : Type) [CommRing R] (env : SQuery (lP n (occ F)) → R),
      rrun env (A0 (lP n (occ F))) 0 = partitionFn (lP n (occ F)) R (fun c y => env ⟨c, y⟩))
    (hv : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) (hnd : ∀ cl ∈ F, (cl.map Prod.fst).Nodup)
    (hne : ∀ cl ∈ F, cl ≠ [])
    (a : Fin s → Fin n → ℕ) (ha : ∀ j i, a j i ≤ W) (f : Polynomial ℤ)
    (hf : IsGaloisModulus 2 (betaFor s (n * W)) f) (v : Fin s → ℕ) (hvD : ∀ j, v j ≤ n * W) :
    rrun (lOracleG (n + 1) (betaFor s (n * W)) f n s F a) (LinSparseLogW_main A0 n s W (occ F) v)
      0 = (numV n s F a v : GalRing 2 (n + 1) f) := by
  set env := lOracleG (n + 1) (betaFor s (n * W)) f n s F a with henv
  set Z : MvPolynomial (Fin s) ℤ := ∑ φ : Fin n → Bool, if SatF F (asgnN n φ) then
    MvPolynomial.monomial (∑ i, if φ i then colE a i else 0) 1 else 0 with hZ
  have hpt : ∀ p, rrun env (LinSparseLogW_pt A0 n s W (occ F) p) 0 =
      MvPolynomial.aeval (fun j : Fin s =>
        teichPt 2 (n + 1) (betaFor s (n * W)) f p ^ ((n * W + 1) ^ (j : ℕ))) Z := by
    intro p
    set φ := MvPolynomial.aeval (R := ℤ) (fun j : Fin s =>
        teichPt 2 (n + 1) (betaFor s (n * W)) f p ^ ((n * W + 1) ^ (j : ℕ))) with hφ
    set env0 : SQuery (lP n (occ F)) → MvPolynomial (Fin s) ℤ := fun q =>
      lH n s (occ F) (polOf F) a (toQuery (lM n (occ F)) (lM_p_pos n (occ F)) q.1 q.2)
      with henv0
    have h1 := rSubstAt_run (LinSparseLogW_sub n s W p (occ F)) (A0 (lP n (occ F))) 3
      (LinSparseLogW_sub_regs n s W p (occ F)) env (fun q => φ.toRingHom (env0 q))
      (fun q r regs => LinSparseLogW_sub_run n s W p F a ha env (fun _ => rfl) q r regs) 0
      (Nat.zero_le _)
    rw [LinSparseLogW_pt, h1, rrun_map, hA0]
    show φ (partitionFn (lP n (occ F)) _ (fP (lM n (occ F)) (lM_p_pos n (occ F)) _
      (lH n s (occ F) (polOf F) a))) = φ Z
    rw [partitionFn_plusShape_eq_sum, sum_qOf_eq, lM_partitionFn n s F a hv hnd hne]
  rw [LinSparseLogW_main, rFourier_run _ _ _ _ _ _ _ (by omega)
    (fun p _ => LinSparseLogW_pt_regs A0 n s W (occ F) p)]
  simp only [hpt]
  have := galCoef_kron s (n * W) (n + 1) f (by omega) hf Z
    (LinSparseLogW_deg n s W F a ha) v hvD
  refine this.trans ?_
  rw [hZ, coeff_lsum, Int.cast_natCast]

/-- The cost of the main program, in terms of a common bound `M` of the small quantities. -/
private theorem LinSparseLogW_main_cost (A0 : RAlg) (n s W : ℕ) (hn : 1 ≤ n)
    (sh : List (List ℕ)) (v : Fin s → ℕ) (M : ℕ)
    (h1 : (n + 1) * betaFor s (n * W) + 1 + 1 ≤ M)
    (h2 : ((n + 1) * betaFor s (n * W) + 1) ^ 2 + ((n + 1) * betaFor s (n * W) + 1) ≤ M)
    (h3 : 2 ^ betaFor s (n * W) - 1 + 1 ≤ M)
    (h4 : (1 + (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s)) *
      ((n + 1) * betaFor s (n * W) + 1 + 1) + 2 ≤ M)
    (h5 : rNumRegs (A0 (lP n sh)) + 1 ≤ M)
    (h6 : rNumRegs (A0 (lP n sh)) + 4 + 2 * Nat.size (2 ^ betaFor s (n * W) - 1) +
      2 * Nat.size (invOdd (n + 1) (2 ^ betaFor s (n * W) - 1)) + 10 ≤ M) :
    gCost (n + 1) (betaFor s (n * W)) (LinSparseLogW_main A0 n s W sh v) ≤
      M ^ 3 * ((A0 (lP n sh)).length + 2) := by
  set β := betaFor s (n * W)
  set co := (n + 1) * β + 1 with hco
  set cm := co ^ 2
  set r := 2 ^ β - 1
  set T0 := (A0 (lP n sh)).length
  set R0 := rNumRegs (A0 (lP n sh))
  set Lσ := 1 + (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s)
  have hgc : ∀ P : List (RInstr (LQG n s)), gCost (n + 1) β P = rBitCost cm co P := fun P => rfl
  rw [hgc, LinSparseLogW_main]
  have hF := rFourier_cost cm co (R0 + 4) r (kronIdx s (n * W) v) (invOdd (n + 1) r)
    (LinSparseLogW_pt A0 n s W sh) (fun p => .inr p)
  have hA : rBitCost cm co (A0 (lP n sh)) ≤ T0 * (cm + co) := LinSparseLogW_cost_le _ _ _
  have hσ : ∀ p q r', rBitCost cm co (LinSparseLogW_sub n s W p sh q r') ≤
      (Lσ * (co + 1)) * co := by
    intro p q r'
    refine (LinSparseLogW_cost_le _ _ _).trans ?_
    have := LinSparseLogW_sub_length n s W p hn sh q r'
    calc (LinSparseLogW_sub n s W p sh q r').length * (cm + co) ≤ Lσ * (cm + co) :=
          Nat.mul_le_mul_right _ this
      _ = Lσ * (co + 1) * co := by ring
  have hcoM : co ≤ M := by omega
  have hcmM : cm + co ≤ M := h2
  have hpt : ∀ p, rBitCost cm co (LinSparseLogW_pt A0 n s W sh p) ≤ M * M + M * (T0 * M) := by
    intro p
    have := rBitCost_rSubstAt_le (LinSparseLogW_sub n s W p sh) (A0 (lP n sh)) cm co
      (Lσ * (co + 1)) (hσ p)
    refine this.trans (Nat.add_le_add (Nat.mul_le_mul h5 hcoM) (Nat.mul_le_mul h4 ?_))
    exact hA.trans (Nat.mul_le_mul_left _ hcmM)
  have hsum : ∑ p ∈ Finset.range r, rBitCost cm co (LinSparseLogW_pt A0 n s W sh p) ≤
      M * (M * M + M * (T0 * M)) := by
    have := Finset.sum_le_card_nsmul (Finset.range r) _ _ (fun p _ => hpt p)
    rw [Finset.card_range, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ (by omega))
  have hov : (r + 1) * (R0 + 4 + 2 * Nat.size r + 2 * Nat.size (invOdd (n + 1) r) + 10) *
      (cm + co) ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul h3 h6) hcmM
  calc _ ≤ _ := hF
    _ ≤ M * (M * M + M * (T0 * M)) + M * M * M := Nat.add_le_add hsum hov
    _ = M ^ 3 * (T0 + 2) := by ring

/-- `co = (n+1)β + 1` and `co + 1 ≤ (nW+2)^{s+3}` (any `n`, `W ≥ 1`). -/
private theorem LinSparseLogW_co_le (n s W : ℕ) (hW : 1 ≤ W) :
    (n + 1) * betaFor s (n * W) + 1 + 1 ≤ (n * W + 2) ^ (s + 3) := by
  set P := n * W + 2 with hP
  have hP2 : 2 ≤ P := by omega
  have hnP : n + 1 ≤ P := by
    have : n ≤ n * W := Nat.le_mul_of_pos_right n hW
    omega
  have hβ : betaFor s (n * W) ≤ s * P + 1 := by
    have h := betaFor_le s (n * W)
    have hc : Nat.clog 2 (n * W + 2) ≤ P :=
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
    have : s * Nat.clog 2 (n * W + 2) ≤ s * P := Nat.mul_le_mul_left _ hc
    omega
  have hs : s + 1 ≤ P ^ s :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hP2 s)
  have h1 : s * P + 1 ≤ P ^ (s + 1) := by
    rw [pow_succ]
    have : (s + 1) * P ≤ P ^ s * P := Nat.mul_le_mul_right _ hs
    nlinarith
  have h2 : (n + 1) * betaFor s (n * W) ≤ P ^ (s + 2) := by
    calc (n + 1) * betaFor s (n * W) ≤ P * (s * P + 1) := Nat.mul_le_mul hnP hβ
      _ ≤ P * P ^ (s + 1) := Nat.mul_le_mul_left _ h1
      _ = P ^ (s + 2) := by ring
  have h3 : P ^ (s + 3) = P * P ^ (s + 2) := by ring
  have h4 : 2 ≤ P ^ (s + 2) := le_trans hP2 (Nat.le_self_pow (by omega) P)
  rw [h3]
  have : 2 * P ^ (s + 2) ≤ P * P ^ (s + 2) := Nat.mul_le_mul_right _ hP2
  omega

/-- The small quantities of the main program are at most `(nW+2)^{(C0+d+14)s}`. -/
private theorem LinSparseLogW_small (n s W C0 d R0 : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) (hW : 1 ≤ W)
    (hR0 : R0 ≤ C0 * (n * W + 2) ^ d) :
    let M := (n * W + 2) ^ ((C0 + d + 14) * s)
    (n + 1) * betaFor s (n * W) + 1 + 1 ≤ M ∧
    ((n + 1) * betaFor s (n * W) + 1) ^ 2 + ((n + 1) * betaFor s (n * W) + 1) ≤ M ∧
    2 ^ betaFor s (n * W) - 1 + 1 ≤ M ∧
    (1 + (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s)) *
      ((n + 1) * betaFor s (n * W) + 1 + 1) + 2 ≤ M ∧
    R0 + 1 ≤ M ∧
    R0 + 4 + 2 * Nat.size (2 ^ betaFor s (n * W) - 1) +
      2 * Nat.size (invOdd (n + 1) (2 ^ betaFor s (n * W) - 1)) + 10 ≤ M ∧
    (n * W + 1) ^ s ≤ M := by
  intro M
  set P := n * W + 2 with hP
  set E := (C0 + d + 14) * s with hE
  have hP3 : 3 ≤ P := by
    have : 1 ≤ n * W := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hmono : ∀ a b, a ≤ b → P ^ a ≤ P ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have hMle : ∀ a, a ≤ E → P ^ a ≤ M := fun a h => hmono a E h
  have hco : (n + 1) * betaFor s (n * W) + 1 + 1 ≤ P ^ (s + 3) := LinSparseLogW_co_le n s W hW
  have hEs : E = (C0 + d) * s + 14 * s := by rw [hE]; ring
  have hEs' : C0 + d ≤ (C0 + d) * s := Nat.le_mul_of_pos_right _ hs
  have hlt := betaFor_lt s (n * W)
  set β := betaFor s (n * W)
  set co := (n + 1) * β + 1 with hcodef
  have hPs : 1 ≤ P ^ s := Nat.one_le_pow _ _ (by omega)
  have hDs : (n * W + 1) ^ s ≤ P ^ s := Nat.pow_le_pow_left (by omega) s
  have hWs : (W + 1) ^ s ≤ P ^ s := by
    have : W ≤ n * W := Nat.le_mul_of_pos_left W hn
    exact Nat.pow_le_pow_left (by omega) s
  have hr : 2 ^ β - 1 + 1 ≤ P ^ (s + 1) := by
    have h2 : 2 * (n * W + 1) ^ s ≤ P ^ (s + 1) := by
      rw [pow_succ]
      nlinarith
    omega
  have hr' : 2 ^ β - 1 < 2 * P ^ s := by
    nlinarith
  have hcm : co ^ 2 + co ≤ P ^ (2 * s + 6) := by
    have : co ^ 2 + co = co * (co + 1) := by ring
    rw [this]
    calc co * (co + 1) ≤ P ^ (s + 3) * P ^ (s + 3) := Nat.mul_le_mul (by omega) hco
      _ = P ^ (2 * s + 6) := by ring
  have hLσ : 1 + (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s) ≤ P ^ (2 * s + 2) := by
    have h1 : (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s) ≤ P ^ s * (5 + 2 * P ^ s) :=
      Nat.mul_le_mul hWs (by omega)
    have h2 : P ^ (2 * s + 2) = P ^ s * P ^ s * (P * P) := by ring
    have h9 : 9 ≤ P * P := by nlinarith
    rw [h2]
    nlinarith
  have hC0 : C0 * P ^ d ≤ P ^ (C0 + d) := by
    have : C0 ≤ P ^ C0 := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) C0)
    calc C0 * P ^ d ≤ P ^ C0 * P ^ d := Nat.mul_le_mul_right _ this
      _ = P ^ (C0 + d) := by ring
  have hsr : Nat.size (2 ^ β - 1) ≤ 2 ^ β - 1 := Nat.size_le.2 Nat.lt_two_pow_self
  have hsu : Nat.size (invOdd (n + 1) (2 ^ β - 1)) ≤ n + 1 := by
    rw [Nat.size_le]
    exact ZMod.val_lt _
  have hn1 : n + 1 ≤ P := by
    have : n ≤ n * W := Nat.le_mul_of_pos_right n hW
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hco.trans (hMle _ (by omega))
  · exact hcm.trans (hMle _ (by omega))
  · exact hr.trans (hMle _ (by omega))
  · have : (1 + (W + 1) ^ s * (5 + 2 * (n * W + 1) ^ s)) * (co + 1) + 2 ≤ P ^ (3 * s + 6) := by
      have h1 := Nat.mul_le_mul hLσ hco
      have h2 : P ^ (3 * s + 6) = P ^ (2 * s + 2) * P ^ (s + 3) * P := by ring
      have h3 : 1 ≤ P ^ (2 * s + 2) * P ^ (s + 3) := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [h2]
      nlinarith
    exact this.trans (hMle _ (by omega))
  · have : R0 + 1 ≤ P ^ (C0 + d + 1) := by
      have h1 : 1 ≤ P ^ (C0 + d) := Nat.one_le_pow _ _ (by omega)
      have h2 : P ^ (C0 + d + 1) = P ^ (C0 + d) * P := by ring
      have h3 : P ^ (C0 + d) * 2 ≤ P ^ (C0 + d) * P := Nat.mul_le_mul_left _ (by omega)
      rw [h2]; omega
    exact this.trans (hMle _ (by omega))
  · have : R0 + 4 + 2 * Nat.size (2 ^ β - 1) + 2 * Nat.size (invOdd (n + 1) (2 ^ β - 1)) + 10 ≤
        P ^ (C0 + d + s + 3) := by
      have h1 : 1 ≤ P ^ (C0 + d) := Nat.one_le_pow _ _ (by omega)
      have h2 : P ^ (C0 + d + s + 3) = P ^ (C0 + d) * P ^ s * (P * P * P) := by ring
      have h27 : 27 ≤ P * P * P := by
        have h9 : 3 * 3 ≤ P * P := Nat.mul_le_mul hP3 hP3
        have := Nat.mul_le_mul h9 hP3
        omega
      have h3 : P ≤ P ^ s := by
        calc P = P ^ 1 := (pow_one P).symm
          _ ≤ P ^ s := hmono 1 s hs
      have h4 : P ^ (C0 + d) * P ^ s * 21 ≤ P ^ (C0 + d) * P ^ s * (P * P * P) :=
        Nat.mul_le_mul_left _ (by omega)
      have h5 : 1 ≤ P ^ (C0 + d) * P ^ s := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h6a : P ^ (C0 + d) ≤ P ^ (C0 + d) * P ^ s := Nat.le_mul_of_pos_right _ (by omega)
      have h6b : P ^ s ≤ P ^ (C0 + d) * P ^ s := Nat.le_mul_of_pos_left _ (by omega)
      rw [h2]
      omega
    exact this.trans (hMle _ (by omega))
  · exact hDs.trans (hMle _ (by omega))

/-- `N ≤ 2^n` is recovered from its image in `ℤ/2^{n+1}`. -/
private theorem LinSparseLogW_exact (n N : ℕ) (hN : N ≤ 2 ^ n) {G : Type} [CommRing G]
    [Algebra (ZMod (2 ^ (n + 1))) G] (x : G) (hx : x = (N : G)) :
    ∃ u : ZMod (2 ^ (n + 1)), algebraMap (ZMod (2 ^ (n + 1))) G u = x ∧ u.val = N := by
  refine ⟨(N : ZMod (2 ^ (n + 1))), by rw [map_natCast, hx], ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

private theorem LinSparseLogW_numV_le (n s : ℕ) (F : List (List (ℕ × Bool)))
    (a : Fin s → Fin n → ℕ) (v : Fin s → ℕ) : numV n s F a v ≤ 2 ^ n := by
  classical
  unfold numV
  refine (Finset.card_filter_le _ _).trans ?_
  simp

/-- `co ≤ 3 X^2` with `X = n + s log₂(nW+2) + 2`. -/
private theorem LinSparseLogW_co_real (n s W : ℕ) :
    (((n + 1) * betaFor s (n * W) + 1 : ℕ) : ℝ) ≤
      3 * ((n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ 2 := by
  have hb := betaFor_le_real s (n * W)
  push_cast at hb ⊢
  set lg : ℝ := Real.logb 2 ((n : ℝ) * W + 2) with hlg
  have hl : 1 ≤ lg := by
    rw [hlg, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp only [Real.rpow_one]
    have : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
    linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have h1 : (betaFor s (n * W) : ℝ) ≤ 2 * s * lg + 1 := by nlinarith
  have h2 : ((n : ℝ) + 1) * betaFor s (n * W) ≤ ((n : ℝ) + 1) * (2 * s * lg + 1) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hsl : (0 : ℝ) ≤ s * lg := by positivity
  nlinarith

/-- The final real arithmetic of the time bound. -/
private theorem LinSparseLogW_fin (n s P k : ℕ) (hP2 : 2 ≤ P) (c1 c : ℝ) (hc1 : 0 ≤ c1)
    (hc : c1 + k ≤ c) (T Y : ℝ)
    (hT : T ≤ (2 : ℝ) ^ (c1 * n / Real.sqrt (Real.logb 2 (2 + n))) * (P : ℝ) ^ (c1 * s))
    (hY : Y ≤ (P : ℝ) ^ ((k * s : ℕ) : ℝ) * T) :
    Y ≤ (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * (P : ℝ) ^ (c * s) := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
  have hP0 : (0 : ℝ) < P := by linarith
  have hk : (0 : ℝ) ≤ k := by positivity
  have hsq : 0 ≤ Real.sqrt (Real.logb 2 (2 + n)) := Real.sqrt_nonneg _
  have hx1 : (2 : ℝ) ^ (c1 * n / Real.sqrt (Real.logb 2 (2 + n))) ≤
      (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ hsq
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hx2 : (P : ℝ) ^ ((k * s : ℕ) : ℝ) * (P : ℝ) ^ (c1 * s) ≤ (P : ℝ) ^ (c * s) := by
    rw [← Real.rpow_add hP0]
    apply Real.rpow_le_rpow_of_exponent_le hP1
    push_cast
    have : (0 : ℝ) ≤ s := by positivity
    nlinarith
  have hPk : 0 ≤ (P : ℝ) ^ ((k * s : ℕ) : ℝ) := by positivity
  calc Y ≤ (P : ℝ) ^ ((k * s : ℕ) : ℝ) * T := hY
    _ ≤ (P : ℝ) ^ ((k * s : ℕ) : ℝ) *
        ((2 : ℝ) ^ (c1 * n / Real.sqrt (Real.logb 2 (2 + n))) * (P : ℝ) ^ (c1 * s)) :=
      mul_le_mul_of_nonneg_left hT hPk
    _ = (2 : ℝ) ^ (c1 * n / Real.sqrt (Real.logb 2 (2 + n))) *
        ((P : ℝ) ^ ((k * s : ℕ) : ℝ) * (P : ℝ) ^ (c1 * s)) := by ring
    _ ≤ _ := mul_le_mul hx1 hx2 (by positivity) (by positivity)

set_option maxHeartbeats 2000000 in
/-- **R4.** `cor:linear-constraints`(`it:linear-sparse`) in space `poly(n, s, log W)`. -/
theorem corLinearSparseLogW : CorLinearSparseLogW := by
  intro c₀ hc₀
  obtain ⟨cA, hcA, a0, d, A0, hA0⟩ := spaceRcspSqrt
  obtain ⟨c1, hc1, H1⟩ := lin_arith c₀ hc₀ cA hcA
  set K : ℕ := c₀ + 1 with hK
  set C0 : ℕ := a0 * (3 * K + 1) ^ d with hC0
  set E : ℕ := C0 + d + 14 with hE
  set c : ℝ := c1 + 4 * E + 3 * (C0 + 8) + d + 10 with hc
  have hc0 : 0 < c := by positivity
  classical
  refine ⟨c, hc0, fun n s W sh v => if Good n sh then LinSparseLogW_main A0 n s W sh v
      else if ∃ cl ∈ sh, cl = [] then [.zero 0] else [.one 0], ?_⟩
  intro n s W hs hW F hv hnd hlen
  set β := betaFor s (n * W) with hβ
  set co := (n + 1) * β + 1 with hco
  set P : ℕ := n * W + 2 with hP
  set X : ℝ := (n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2 with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ Real.logb 2 ((n : ℝ) * W + 2) :=
      Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ n * W := by positivity
                                         linarith)
    have : (0 : ℝ) ≤ s * Real.logb 2 ((n : ℝ) * W + 2) := by positivity
    have : (0 : ℝ) ≤ n := by positivity
    linarith
  have hcoX : (co : ℝ) ≤ 3 * X ^ 2 := LinSparseLogW_co_real n s W
  -- the space bound, from a bound on the registers
  have hspace : ∀ prog : List (RInstr (LQG n s)), (rNumRegs prog : ℝ) ≤ C0 * X ^ d + 8 →
      ((gSpace (n + 1) β prog : ℕ) : ℝ) ≤ logSpace c n s W := by
    intro prog hR
    have hXd : 1 ≤ X ^ d := one_le_pow₀ hX1
    have h1 : ((gSpace (n + 1) β prog : ℕ) : ℝ) = (co : ℝ) * rNumRegs prog := by
      simp [gSpace, gBits, hco]
    rw [h1, logSpace]
    have h2 : (co : ℝ) * rNumRegs prog ≤ 3 * X ^ 2 * ((C0 + 8) * X ^ d) := by
      have : (C0 : ℝ) * X ^ d + 8 ≤ (C0 + 8) * X ^ d := by nlinarith
      exact mul_le_mul hcoX (hR.trans this) (by positivity) (by positivity)
    have h3 : X ^ 2 * X ^ d = X ^ ((d + 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; ring
    have h4 : X ^ ((d + 2 : ℕ) : ℝ) ≤ X ^ c :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; rw [hc]; linarith)
    have h5 : (3 * (C0 + 8) : ℝ) ≤ c := by rw [hc]; push_cast; linarith
    have h6 : 0 ≤ X ^ c := by positivity
    calc (co : ℝ) * rNumRegs prog ≤ 3 * X ^ 2 * ((C0 + 8) * X ^ d) := h2
      _ = 3 * (C0 + 8) * (X ^ 2 * X ^ d) := by ring
      _ ≤ c * X ^ c := by rw [h3]; exact mul_le_mul h5 h4 (by positivity) hc0.le
  have hP2 : (2 : ℝ) ≤ (P : ℝ) := by rw [hP]; push_cast; nlinarith [Nat.zero_le (n * W)]
  have hP0 : (0 : ℝ) < (P : ℝ) := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hcard : (Fintype.piFinset fun _ : Fin s => Finset.range (n * W + 1)).card =
      (n * W + 1) ^ s := by simp [Fintype.card_piFinset]
  have hDs : (n * W + 1) ^ s ≤ P ^ s := Nat.pow_le_pow_left (by omega) s
  have hexp1 : ∀ x : ℝ, 0 ≤ x → (1 : ℝ) ≤ (2 : ℝ) ^ (c * x / Real.sqrt (Real.logb 2 (2 + n))) :=
    fun x hx => Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hgood : Good n (occ F)
  · -- the main case
    have hn : 0 < n := hgood.1
    have hne : ∀ cl ∈ F, cl ≠ [] := by
      intro cl hcl h0
      exact hgood.2 (cl.map Prod.fst) (List.mem_map_of_mem hcl) (by simp [h0])
    simp only [hgood, if_true]
    set S := lP n (occ F) with hS
    obtain ⟨hlenA, hregA, hvalA⟩ := hA0 S (lP_reduced n F hn hv hnd hne)
    have hL1 := lP_totalWidth_ge n F hn hv hnd hne
    have hL2 := lP_totalWidth_le n F hn hv hnd hne
    have hB := lP_maxWidth n F hn hv hnd hne
    have hL2' : S.totalWidth ≤ 3 * (c₀ + 1) * n := by
      have h3 : (n : ℝ) + (((F.map List.length).sum : ℕ) : ℝ) ≤ (c₀ + 1) * n := by
        have : n + (F.map List.length).sum ≤ (c₀ + 1) * n := by nlinarith
        exact_mod_cast this
      linarith
    set Rb : ℕ := a0 * (3 * K * n + 1) ^ d with hRb
    have hR0 : rNumRegs (A0 S) ≤ Rb := by
      rw [LinSparseLogW_numRegs_le]
      intro ins hins i hi
      have h := hregA ins hins i hi
      have h2 : (a0 : ℝ) * (S.totalWidth + 1) ^ d ≤ ((Rb : ℕ) : ℝ) := by
        rw [hRb]; push_cast
        have hKr : (K : ℝ) = c₀ + 1 := by rw [hK]; push_cast; ring
        gcongr
        all_goals (try rw [hKr])
        all_goals linarith
      exact_mod_cast h.trans_le h2
    have hRbP : Rb ≤ C0 * P ^ d := by
      have h1 : 3 * K * n + 1 ≤ (3 * K + 1) * P := by
        have : n ≤ n * W := Nat.le_mul_of_pos_right n hW
        rw [hP]; nlinarith
      calc Rb = a0 * (3 * K * n + 1) ^ d := hRb
        _ ≤ a0 * ((3 * K + 1) * P) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 d)
        _ = C0 * P ^ d := by rw [hC0, mul_pow]; ring
    have hRbX : (Rb : ℝ) ≤ C0 * X ^ d := by
      have hnX : (n : ℝ) + 2 ≤ X := by
        have : 0 ≤ Real.logb 2 ((n : ℝ) * W + 2) :=
          Real.logb_nonneg (by norm_num) (by have : (0:ℝ) ≤ n * W := by positivity
                                             linarith)
        have : (0 : ℝ) ≤ s * Real.logb 2 ((n : ℝ) * W + 2) := by positivity
        rw [hX]; linarith
      have hK1 : (0 : ℝ) ≤ (K : ℝ) := by positivity
      have h1 : 3 * (K : ℝ) * n + 1 ≤ (3 * K + 1) * X := by nlinarith
      calc (Rb : ℝ) = a0 * (3 * (K : ℝ) * n + 1) ^ d := by rw [hRb]; push_cast; ring
        _ ≤ a0 * ((3 * K + 1) * X) ^ d := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) h1 d
        _ = C0 * X ^ d := by rw [hC0, mul_pow]; push_cast; ring
    refine ⟨fun a ha f hf v hv' => ?_, ?_, fun v hv' => ?_⟩
    · exact LinSparseLogW_exact n _ (LinSparseLogW_numV_le n s F a v) _
        (LinSparseLogW_main_run A0 n s W F hvalA hv hnd hne a ha f hf v hv')
    · -- time
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        LinSparseLogW_small n s W C0 d (rNumRegs (A0 S)) hn hs hW (hR0.trans hRbP)
      set M := (n * W + 2) ^ ((C0 + d + 14) * s) with hM
      set T0 := (A0 S).length with hT0
      have hterm : ∀ v, gCost (n + 1) β (LinSparseLogW_main A0 n s W (occ F) v) ≤
          M ^ 3 * (T0 + 2) := fun v =>
        LinSparseLogW_main_cost A0 n s W hn (occ F) v M h1 h2 h3 h4 h5 h6
      have hsum : (∑ v ∈ Fintype.piFinset fun _ : Fin s => Finset.range (n * W + 1),
          ((gCost (n + 1) β (LinSparseLogW_main A0 n s W (occ F) v) : ℕ) : ℝ)) ≤
          ((M ^ 4 * (T0 + 2) : ℕ) : ℝ) := by
        have := Finset.sum_le_card_nsmul (Fintype.piFinset fun _ : Fin s =>
          Finset.range (n * W + 1)) (fun v => ((gCost (n + 1) β
            (LinSparseLogW_main A0 n s W (occ F) v) : ℕ) : ℝ)) ((M ^ 3 * (T0 + 2) : ℕ) : ℝ)
          (fun v _ => by exact_mod_cast hterm v)
        rw [hcard, nsmul_eq_mul] at this
        refine this.trans ?_
        have : (n * W + 1) ^ s * (M ^ 3 * (T0 + 2)) ≤ M ^ 4 * (T0 + 2) := by
          calc (n * W + 1) ^ s * (M ^ 3 * (T0 + 2)) ≤ M * (M ^ 3 * (T0 + 2)) :=
                Nat.mul_le_mul_right _ h7
            _ = M ^ 4 * (T0 + 2) := by ring
        exact_mod_cast this
      refine hsum.trans ?_
      -- `T0 + 2` by `lin_arith`
      have hT : (T0 : ℝ) ≤ (2 : ℝ) ^ (cA * S.totalWidth / Real.sqrt (Real.logb 2
          (2 + S.totalWidth / S.maxWidth))) * (S.totalWidth + W + 2) ^ (cA * s) := by
        have h1' : (1 : ℝ) ≤ (S.totalWidth + W + 2) ^ (cA * s) :=
          Real.one_le_rpow (by have : (0 : ℝ) ≤ W := by positivity
                               linarith) (by positivity)
        have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (cA * S.totalWidth / Real.sqrt (Real.logb 2
            (2 + S.totalWidth / S.maxWidth))) := by positivity
        calc (T0 : ℝ) ≤ _ := hlenA
          _ = _ * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h1' h0
      have hlin := H1 n s W 0 S.totalWidth S.maxWidth T0 hn hs hW hL1 hL2' hB.1 hB.2
        (by simp) hT
      have hN1 : (3 : ℝ) ≤ ((⌊S.totalWidth⌋₊ + 0 * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ)
        := by exact_mod_cast (by omega)
      have hcE : c1 + ((4 * E : ℕ) : ℝ) ≤ c := by
        rw [hc]; push_cast
        have : (0 : ℝ) ≤ C0 := by positivity
        have : (0 : ℝ) ≤ d := by positivity
        linarith
      have hTQ : (T0 : ℝ) + 2 ≤ (2 : ℝ) ^ (c1 * n / Real.sqrt (Real.logb 2 (2 + n))) *
          ((n * W + 2 : ℕ) : ℝ) ^ (c1 * s) := by
        have : (0 : ℝ) ≤ T0 := by positivity
        linarith
      refine LinSparseLogW_fin n s (n * W + 2) (4 * E) (by omega) c1 c (by linarith) hcE
        ((T0 : ℝ) + 2) _ hTQ ?_
      rw [Real.rpow_natCast]
      have : M ^ 4 * (T0 + 2) = (n * W + 2) ^ (4 * E * s) * (T0 + 2) := by
        rw [hM, hE, ← pow_mul]; ring_nf
      rw [this]; push_cast; exact le_rfl
    · -- space
      apply hspace
      have h := rFourier_regs (rNumRegs (A0 S) + 4) (2 ^ β - 1) (kronIdx s (n * W) v)
        (invOdd (n + 1) (2 ^ β - 1)) (LinSparseLogW_pt A0 n s W (occ F)) (fun p => .inr p)
        (fun p _ => LinSparseLogW_pt_regs A0 n s W (occ F) p)
      have h' : rNumRegs (LinSparseLogW_main A0 n s W (occ F) v) ≤ Rb + 8 :=
        le_trans h (by omega)
      have : (rNumRegs (LinSparseLogW_main A0 n s W (occ F) v) : ℝ) ≤ (Rb : ℝ) + 8 := by
        exact_mod_cast h'
      linarith
  · -- the trivial cases
    simp only [hgood, if_false]
    have htime : ∀ prog : List (RInstr (LQG n s)), gCost (n + 1) β prog ≤ co →
        (∑ v ∈ Fintype.piFinset fun _ : Fin s => Finset.range (n * W + 1),
          ((gCost (n + 1) β prog : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) := by
      intro prog hprog
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have hco' : co + 1 ≤ P ^ (s + 3) := LinSparseLogW_co_le n s W hW
      have hnat : (n * W + 1) ^ s * gCost (n + 1) β prog ≤ P ^ (5 * s) := by
        calc (n * W + 1) ^ s * gCost (n + 1) β prog ≤ P ^ s * P ^ (s + 3) :=
              Nat.mul_le_mul hDs (by omega)
          _ = P ^ (2 * s + 3) := by ring
          _ ≤ P ^ (5 * s) := Nat.pow_le_pow_right (by omega) (by omega)
      have hc5 : c1 + ((5 : ℕ) : ℝ) ≤ c := by
        rw [hc]; push_cast
        have : (0 : ℝ) ≤ C0 := by positivity
        have : (0 : ℝ) ≤ d := by positivity
        have : (0 : ℝ) ≤ E := by positivity
        linarith
      have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c1 * n / Real.sqrt (Real.logb 2 (2 + n))) *
          ((n * W + 2 : ℕ) : ℝ) ^ (c1 * s) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c1 * n / Real.sqrt (Real.logb 2 (2 + n))) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have h2 : (1 : ℝ) ≤ ((n * W + 2 : ℕ) : ℝ) ^ (c1 * s) :=
          Real.one_le_rpow (by rw [← hP]; linarith) (by positivity)
        nlinarith
      refine LinSparseLogW_fin n s (n * W + 2) 5 (by omega) c1 c (by linarith) hc5 1 _ hT1 ?_
      rw [Real.rpow_natCast, mul_one]
      exact_mod_cast hnat
    by_cases hemp : ∃ cl ∈ occ F, cl = []
    · simp only [hemp, if_true]
      obtain ⟨cl', hcl', h0⟩ := hemp
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hcl'
      have hcl0 : cl = [] := List.map_eq_nil_iff.1 h0
      refine ⟨fun a _ f _ v _ => ?_, htime _ (by simp [gCost, rBitCost, hco, gBits]),
        fun v _ => hspace _ ?_⟩
      · refine LinSparseLogW_exact n _ (LinSparseLogW_numV_le n s F a v) _ ?_
        have hz : numV n s F a v = 0 := by
          unfold numV
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro φ - ⟨hsat, -⟩
          obtain ⟨l, hl, -⟩ := hsat cl hcl
          simp [hcl0] at hl
        rw [hz]
        simp [rrun, rstep]
      · have : (0 : ℝ) ≤ C0 * X ^ d := by positivity
        simp [rNumRegs, RInstr.regs]
        linarith
    · simp only [hemp, if_false]
      have hn0 : n = 0 := by
        by_contra h
        exact hgood ⟨Nat.pos_of_ne_zero h, fun cl hcl h0 => hemp ⟨cl, hcl, h0⟩⟩
      subst hn0
      have hF : F = [] := by
        rcases F with _ | ⟨cl, F⟩
        · rfl
        · exfalso
          rcases cl with _ | ⟨l, cl⟩
          · exact hemp ⟨[], by simp [occ], rfl⟩
          · exact absurd (hv _ (List.mem_cons_self ..) l (List.mem_cons_self ..))
              (Nat.not_lt_zero _)
      subst hF
      refine ⟨fun a _ f _ v hv' => ?_, htime _ (by simp [gCost, rBitCost, hco, gBits]),
        fun v _ => hspace _ ?_⟩
      · refine LinSparseLogW_exact 0 _ (LinSparseLogW_numV_le 0 s [] a v) _ ?_
        have hone : numV 0 s [] a v = 1 := by
          unfold numV
          rw [Finset.card_eq_one]
          refine ⟨fun i => i.elim0, ?_⟩
          ext φ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; funext i; exact i.elim0
          · intro _
            refine ⟨fun cl hcl => by simp at hcl, fun j => ?_⟩
            have := hv' j
            simp at this
            simp [this]
        rw [hone]
        simp [rrun, rstep]
      · have : (0 : ℝ) ≤ C0 * X ^ d := by positivity
        simp [rNumRegs, RInstr.regs]
        linarith

end RingCSP.SpaceLogW
