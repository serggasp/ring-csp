module

public import RingCSP.Space2.RLinCompile
public import RingCSP.Space2.ThmWRSpace
public import RingCSP.WR.CorLinearRate

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecSpace RingCSP.Space
  RingCSP.Prog.Bit RingCSP.WR.Lin

/-! ### Helpers -/

private theorem L2_KK (s D : ℕ) : KK s D = (D + 1) ^ s := by
  simp [KK, Exps, Fintype.card_fun, Fintype.card_fin]

private theorem L2_foldr_le (l : List ℕ) (N : ℕ) (hl : ∀ x ∈ l, x ≤ N) : l.foldr max 0 ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

private theorem L2_rNumRegs_le {Q : Type} (P : List (RInstr Q)) (N : ℕ)
    (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < N) : rNumRegs P ≤ N := by
  unfold rNumRegs
  apply L2_foldr_le
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ins, hins, hi⟩ := List.mem_flatMap.mp hy
  have := h ins hins y hi
  omega

private theorem L2_regs_toRIns {n : ℕ} {F : Clauses n} (ins : RInstr (linI n F).Query) :
    (toRIns ins).regs = ins.regs := by
  cases ins <;> rfl

private theorem L2_regs_postQ {n s W : ℕ} (ins : RInstr (CoefIdx (linShape n) s (n * W))) :
    (rpostQ n s W ins).regs = ins.regs := by
  cases ins with
  | zero d => rfl
  | one d => rfl
  | neg d i => rfl
  | add d i j => rfl
  | mul d i j => rfl
  | query d q =>
    simp only [rpostQ]
    split_ifs <;> rfl

private theorem L2_cost_postQ {n s W : ℕ} (cm co : ℕ)
    (Q : List (RInstr (CoefIdx (linShape n) s (n * W)))) :
    rBitCost cm co (Q.map (rpostQ n s W)) = rBitCost cm co Q := by
  unfold rBitCost
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  cases x with
  | zero d => rfl
  | one d => rfl
  | neg d i => rfl
  | add d i j => rfl
  | mul d i j => rfl
  | query d q =>
    simp only [Function.comp_apply, rpostQ]
    split_ifs <;> rfl

private theorem L2_tcoef_tPow {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1)) (c : Fin (linShape n).m)
    (e : Exps s (n * W)) :
    tcoef (truncMap s (n + 1) (n * W) (tPow a c)) e =
      if ∀ j, (e j : ℕ) = (a j c : ℕ) then 1 else 0 := by
  have hiff : (Finsupp.equivFunOnFinite.symm fun j => (a j c : ℕ)) = expOf e ↔
      ∀ j, (e j : ℕ) = (a j c : ℕ) := by
    simp [expOf, funext_iff, eq_comm]
  rw [tcoef_truncMap]
  simp only [tPow, MvPolynomial.coeff_monomial]
  by_cases h : ∀ j, (e j : ℕ) = (a j c : ℕ)
  · rw [if_pos (hiff.mpr h), if_pos h]
    simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    simp

/-- One instruction of the coefficient program, after `postQ`, against `linOracle`. -/
private theorem L2_step_postQ {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1))
    (regs : ℕ → ZMod (2 ^ (n + 1))) (ins : RInstr (CoefIdx (linShape n) s (n * W))) :
    rstep (linOracle a (n + 1)) regs (rpostQ n s W ins) =
      rstep (fun q : CoefIdx (linShape n) s (n * W) => tcoef (linG a q.1 q.2.1) q.2.2) regs ins := by
  cases ins with
  | zero d => rfl
  | one d => rfl
  | neg d i => rfl
  | add d i j => rfl
  | mul d i j => rfl
  | query d q =>
    obtain ⟨c, y, e⟩ := q
    have hA' : ∀ j, (a j c : ℕ) ≤ W := fun j => Nat.lt_succ_iff.mp (a j c).isLt
    unfold rpostQ
    simp only [linG, rstep]
    generalize hyv : (y ⟨c, Finset.mem_singleton_self c⟩ : Fin 2) = yv
    split_ifs with h1 he he0
    all_goals dsimp only
    all_goals congr 1
    · rw [L2_tcoef_tPow]
      simp only [linOracle, Fin.val_mk]
    · rw [L2_tcoef_tPow]
      split_ifs with h2
      · exact absurd (fun j => by have := h2 j; have := hA' j; omega) (by assumption)
      · rfl
    · rw [tcoef_one, if_pos he0]
    · rw [tcoef_one, if_neg he0]

private theorem L2_run_postQ {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1))
    (regs : ℕ → ZMod (2 ^ (n + 1))) (Q : List (RInstr (CoefIdx (linShape n) s (n * W)))) :
    rrunFrom (linOracle a (n + 1)) regs (Q.map (rpostQ n s W)) =
      rrunFrom (fun q : CoefIdx (linShape n) s (n * W) => tcoef (linG a q.1 q.2.1) q.2.2) regs Q := by
  unfold rrunFrom
  rw [List.foldl_map]
  congr 1
  funext regs' ins
  exact L2_step_postQ a regs' ins

private theorem L2_run_toRIns {R : Type} [CommRing R] {n : ℕ} {F : Clauses n}
    (g : Fns (linShape n) R) (regs : ℕ → R) (P : List (RInstr (linI n F).Query)) :
    rrunFrom (fun q : SQuery (linShape n) => g q.1 q.2) regs (P.map toRIns) =
      rrunFrom ((linI n F).oracle fun c x => g c fun y => (if x y then (1 : Fin 2) else 0 : Fin 2))
        regs P := by
  unfold rrunFrom
  rw [List.foldl_map]
  congr 1
  funext regs' ins
  cases ins <;> rfl

/-- Arithmetic of the register count: `(n+2)(2K(R+1)+2) ≤ (n+2)^{C0+d+1} (nW+2)^s`. -/
private theorem L2_count (n s W a d R : ℕ) (hR : R ≤ a * (3 * n + 2) ^ d) :
    (n + 2) * (2 * (n * W + 1) ^ s * (R + 1) + 2) ≤
      (n + 2) ^ (2 * (a * 3 ^ d + 1) + 2 + d + 1) * (n * W + 2) ^ s := by
  have hK : (n * W + 1) ^ s ≤ (n * W + 2) ^ s := Nat.pow_le_pow_left (by omega) s
  have hP1 : 1 ≤ (n + 2) ^ d := Nat.one_le_pow _ _ (by omega)
  have hQ1 : 1 ≤ (n * W + 2) ^ s := Nat.one_le_pow _ _ (by omega)
  have hQP : 1 ≤ (n * W + 2) ^ s * (n + 2) ^ d := by
    have := Nat.mul_le_mul hQ1 hP1
    omega
  have h3 : (3 * n + 2) ^ d ≤ 3 ^ d * (n + 2) ^ d := by
    calc (3 * n + 2) ^ d ≤ (3 * (n + 2)) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 3 ^ d * (n + 2) ^ d := by rw [mul_pow]
  have hR1 : R + 1 ≤ (a * 3 ^ d + 1) * (n + 2) ^ d := by
    calc R + 1 ≤ a * (3 * n + 2) ^ d + 1 := Nat.add_le_add_right hR 1
      _ ≤ a * (3 ^ d * (n + 2) ^ d) + (n + 2) ^ d :=
          Nat.add_le_add (Nat.mul_le_mul_left a h3) hP1
      _ = (a * 3 ^ d + 1) * (n + 2) ^ d := by ring
  have hC : 2 * (n * W + 1) ^ s * (R + 1) + 2 ≤
      (2 * (a * 3 ^ d + 1) + 2) * ((n * W + 2) ^ s * (n + 2) ^ d) := by
    have h1 : 2 * (n * W + 1) ^ s * (R + 1) ≤
        2 * (n * W + 2) ^ s * ((a * 3 ^ d + 1) * (n + 2) ^ d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) hR1
    nlinarith
  have hCx : 2 * (a * 3 ^ d + 1) + 2 ≤ (n + 2) ^ (2 * (a * 3 ^ d + 1) + 2) :=
    le_trans (le_of_lt (Nat.lt_two_pow_self)) (Nat.pow_le_pow_left (by omega) _)
  calc (n + 2) * (2 * (n * W + 1) ^ s * (R + 1) + 2)
      ≤ (n + 2) * ((2 * (a * 3 ^ d + 1) + 2) * ((n * W + 2) ^ s * (n + 2) ^ d)) :=
        Nat.mul_le_mul_left _ hC
    _ = (2 * (a * 3 ^ d + 1) + 2) * ((n + 2) * ((n * W + 2) ^ s * (n + 2) ^ d)) := by ring
    _ ≤ (n + 2) ^ (2 * (a * 3 ^ d + 1) + 2) * ((n + 2) * ((n * W + 2) ^ s * (n + 2) ^ d)) :=
        Nat.mul_le_mul_right _ hCx
    _ = (n + 2) ^ (2 * (a * 3 ^ d + 1) + 2 + d + 1) * (n * W + 2) ^ s := by ring

/-! ### Correctness of the value -/

private theorem L2_value (A : WRRAlg) {n s W : ℕ} (F : Clauses n) (a : Fin s → Fin n → Fin (W + 1))
    (hA : ∀ (R : Type) [CommRing R], (2 : R) ^ (n + 1) = 0 → ∀ f : (linI n F).Vals R,
      rrun ((linI n F).oracle f) (A (linI n F) (n + 1)) 0 = (linI n F).Z R f)
    (v : Exps s (n * W)) :
    rrun (linOracle a (n + 1)) (rlinProg A n s W F) (rlinOut n s W v) =
      (numV F a v : ZMod (2 ^ (n + 1))) := by
  set T := TruncRing s (n + 1) (n * W) with hT
  have h2 : (2 : T) ^ (n + 1) = 0 := by
    have e1 : (2 : T) ^ (n + 1) = ((2 ^ (n + 1) : ℕ) : T) := by push_cast; ring
    rw [e1, ← map_natCast (algebraMap (ZMod (2 ^ (n + 1))) T), ZMod.natCast_self, map_zero]
  set f : (linI n F).Vals T := fun c x => linG a c fun y => (if x y then (1 : Fin 2) else 0 : Fin 2)
    with hf
  have hA' := hA T h2 f
  have hK : KK s (n * W) * rNumRegs ((A (linI n F) (n + 1)).map toRIns) ≤
      KK s (n * W) * (rNumRegs ((A (linI n F) (n + 1)).map toRIns) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hc := rcompile_run (linG a) ((A (linI n F) (n + 1)).map toRIns)
    (fun q => tcoef (linG a q.1 q.2.1) q.2.2) (fun _ _ _ => rfl)
    (KK s (n * W) * (rNumRegs ((A (linI n F) (n + 1)).map toRIns) + 1)) hK 0
    (by rw [zero_add, mul_one]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) v
  have hrun : rrun (fun q : SQuery (linShape n) => linG a q.1 q.2)
      ((A (linI n F) (n + 1)).map toRIns) 0 = (linI n F).Z T f := by
    rw [rrun_eq_rrunFrom, L2_run_toRIns, ← rrun_eq_rrunFrom]
    exact hA'
  have hZ : (linI n F).Z T f = truncMap s (n + 1) (n * W)
      (∑ φ : Fin n → Bool, if (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) then
        MvPolynomial.monomial (∑ c, if φ c then
          Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) (1 : ℤ) else 0) := by
    rw [WRInst.Z, map_sum]
    refine Finset.sum_congr rfl fun (φ : Fin n → Bool) _ => ?_
    split_ifs with h1 h2 h2
    · rw [MvPolynomial.monomial_sum_one, map_prod]
      refine Finset.prod_congr rfl fun c _ => ?_
      simp only [hf, linG, tPow]
      rcases Bool.eq_false_or_eq_true (φ c) with h | h <;> simp [h]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [map_zero]
  have hiff : ∀ φ : Fin n → Bool, ((∑ c, if φ c then
      Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) = expOf v ↔
      ∀ j, (∑ i, if φ i then (a j i : ℕ) else 0) = (v j : ℕ)) := by
    intro φ
    rw [Finsupp.ext_iff]
    refine forall_congr' fun j => ?_
    rw [Finsupp.finsetSum_apply]
    simp only [expOf]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> simp
  have hcoef : (∑ φ : Fin n → Bool,
      if (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) then
        MvPolynomial.monomial (∑ c, if φ c then
          Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) (1 : ℤ) else 0).coeff (expOf v) =
      (numV F a v : ℤ) := by
    rw [MvPolynomial.coeff_sum, numV, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp only [← hiff φ]
    split_ifs with h1 h2 h2 <;> simp_all [MvPolynomial.coeff_monomial]
  have hb : rlinOut n s W v = rb s (n * W) 0 v := by
    simp [rb, rlinOut]
  unfold rlinProg
  rw [rrun_eq_rrunFrom, L2_run_postQ, ← rrun_eq_rrunFrom, hb, hc, hrun, hZ, tcoef_truncMap,
    hcoef, Int.cast_natCast]

/-! ### Real arithmetic -/

private theorem L2_linBound_mul (cL cf : ℝ) (hcL : 0 < cL) (hcf : cL + 3 ≤ cf) (n s W : ℕ)
    (hs : 1 ≤ s) (hW : 1 ≤ W) : 8 * linBound cL n s W ≤ linBound cf n s W := by
  unfold linBound
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hL4 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
    nlinarith
  have hg : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  set E0 : ℝ := ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
    Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) with hE0
  have hE0nn : 0 ≤ E0 := by
    rw [hE0]; apply div_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg (by linarith) hg
  have hexpF : cf * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) = cf * E0 := by
    rw [hE0]; ring
  have hexpL : cL * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) = cL * E0 := by
    rw [hE0]; ring
  rw [hexpF, hexpL]
  set y : ℝ := (n : ℝ) * W + 2 with hy
  have hy2 : (2 : ℝ) ≤ y := by rw [hy]; nlinarith
  have hy0 : 0 < y := by linarith
  have hpowsplit : y ^ (cf * s) = y ^ (cL * s) * y ^ ((cf - cL) * s) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  have h3 : y ^ ((3 : ℕ) : ℝ) ≤ y ^ ((cf - cL) * s) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by push_cast; nlinarith)
  rw [Real.rpow_natCast] at h3
  have h8 : (8 : ℝ) ≤ y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hy2 3
    norm_num at this ⊢
    linarith
  have h2le : (2 : ℝ) ^ (cL * E0) ≤ (2 : ℝ) ^ (cf * E0) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith) hE0nn)
  have hpos1 : 0 < (2 : ℝ) ^ (cL * E0) := by positivity
  have hpos2 : 0 < y ^ (cL * s) := by positivity
  have hpos3 : 0 ≤ y ^ ((cf - cL) * s) := by positivity
  rw [hpowsplit]
  have hA : 8 * (y ^ (cL * s)) ≤ y ^ (cL * s) * y ^ ((cf - cL) * s) := by
    have : 8 ≤ y ^ ((cf - cL) * s) := le_trans h8 h3
    nlinarith
  calc 8 * ((2 : ℝ) ^ (cL * E0) * y ^ (cL * s))
      = (2 : ℝ) ^ (cL * E0) * (8 * y ^ (cL * s)) := by ring
    _ ≤ (2 : ℝ) ^ (cf * E0) * (y ^ (cL * s) * y ^ ((cf - cL) * s)) :=
        mul_le_mul h2le hA (by positivity) (by positivity)

/-! ### The theorem -/

theorem corLinearRateSpace : CorLinearRateSpace := by
  intro k hk
  obtain ⟨c₁, hc₁, a₀, d₀, A₀, hA⟩ := thmWeightedRateSpace k hk
  obtain ⟨cL, hcL, hlin⟩ := RingCSP.WR.lin_arith c₁ hc₁
  obtain ⟨cf, hcf⟩ : ∃ cf : ℝ, cf = cL + 3 +
      ((2 * (a₀ * 3 ^ d₀ + 1) + 2 + d₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hcf3 : cL + 3 ≤ cf := by
    rw [hcf]
    have : (0 : ℝ) ≤ ((2 * (a₀ * 3 ^ d₀ + 1) + 2 + d₀ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨cf, by linarith, fun n s W F => rlinProg A₀ n s W F,
    fun n s W _ v => rlinOut n s W v, ?_⟩
  intro n s W F a hs hW hF
  have hW' : (linI n F).WidthLE k := fun i =>
    le_trans (le_of_eq (Finset.card_singleton (α := Fin n) i)) (by omega)
  obtain ⟨hlen, hreg, hval⟩ := hA (linI n F) (n + 1) (by omega) hF hW'
  have hsz : (linI n F).size = n + n := by
    show n + ∑ i : Fin n, ({i} : Finset (Fin n)).card = n + n
    simp
  have hm : (linI n F).m = n := rfl
  have hlenR : ((A₀ (linI n F) (n + 1)).length : ℝ) ≤ wrBound c₁ (n + n) (n + 1) + 2 * n := by
    have h := hlen
    rw [hsz, hm] at h
    exact h
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨fun v => L2_value A₀ F a hval v, ?_, ?_⟩
  · -- bit cost
    show ((rBitCost ((n + 2) ^ 2) (n + 2) (rlinProg A₀ n s W F) : ℕ) : ℝ) ≤ linBound cf n s W
    have hcN : rBitCost ((n + 2) ^ 2) (n + 2) (rlinProg A₀ n s W F) ≤
        (A₀ (linI n F) (n + 1)).length *
          (KK s (n * W) * (KK s (n * W) + 5) * ((n + 2) ^ 2 + (n + 2))) := by
      unfold rlinProg
      rw [L2_cost_postQ]
      refine le_trans (rcompile_cost _ _ _ _) ?_
      rw [List.length_map]
    rw [L2_KK] at hcN
    have hcR : ((rBitCost ((n + 2) ^ 2) (n + 2) (rlinProg A₀ n s W F) : ℕ) : ℝ) ≤
        ((A₀ (linI n F) (n + 1)).length : ℝ) *
          (((n : ℝ) * W + 1) ^ s * (((n : ℝ) * W + 1) ^ s + 5) *
            (((n : ℝ) + 2) ^ 2 + ((n : ℝ) + 2))) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcN
      push_cast at this
      exact this
    have hK1 : (1 : ℝ) ≤ ((n : ℝ) * W + 1) ^ s :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
                      linarith)
    have hlinR := hlin n s W hs hW
    push_cast at hlinR
    set K := ((n : ℝ) * W + 1) ^ s with hKdef
    set X := ((n : ℝ) + 2) ^ 2 with hXdef
    set Bd := wrBound c₁ (n + n) (n + 1) with hBd
    have hX0 : 0 ≤ X := by positivity
    have hMle : K * (K + 5) * (X + ((n : ℝ) + 2)) ≤ 6 * (K * (2 * K + 1) * X) := by
      have hY : (n : ℝ) + 2 ≤ X := by rw [hXdef]; nlinarith
      have h1 : K + 5 ≤ 3 * (2 * K + 1) := by linarith
      have h2 : X + ((n : ℝ) + 2) ≤ 2 * X := by linarith
      have h3 : (K + 5) * (X + ((n : ℝ) + 2)) ≤ (3 * (2 * K + 1)) * (2 * X) :=
        mul_le_mul h1 h2 (by linarith) (by linarith)
      have h4 : K * ((K + 5) * (X + ((n : ℝ) + 2))) ≤ K * ((3 * (2 * K + 1)) * (2 * X)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      nlinarith
    have hLpos : (0 : ℝ) ≤ Bd + 2 * n :=
      le_trans (Nat.cast_nonneg ((A₀ (linI n F) (n + 1)).length)) hlenR
    have hM0 : 0 ≤ K * (K + 5) * (X + ((n : ℝ) + 2)) := by
      have : 0 ≤ K * (K + 5) := by nlinarith
      exact mul_nonneg this (by linarith)
    have hstep1 : ((A₀ (linI n F) (n + 1)).length : ℝ) *
          (K * (K + 5) * (X + ((n : ℝ) + 2))) ≤
        (Bd + 2 * n) * (6 * (K * (2 * K + 1) * X)) :=
      mul_le_mul hlenR hMle hM0 hLpos
    have hstep2 : (Bd + 2 * n) * (6 * (K * (2 * K + 1) * X)) ≤
        6 * linBound cL n s W := by
      have h := hlinR
      nlinarith [h, hX0]
    have hfin := L2_linBound_mul cL cf hcL hcf3 n s W hs hW
    have hLB0 : 0 ≤ linBound cL n s W := by unfold linBound; positivity
    calc ((rBitCost ((n + 2) ^ 2) (n + 2) (rlinProg A₀ n s W F) : ℕ) : ℝ)
        ≤ ((A₀ (linI n F) (n + 1)).length : ℝ) *
          (K * (K + 5) * (X + ((n : ℝ) + 2))) := hcR
      _ ≤ (Bd + 2 * n) * (6 * (K * (2 * K + 1) * X)) := hstep1
      _ ≤ 6 * linBound cL n s W := hstep2
      _ ≤ 8 * linBound cL n s W := by linarith
      _ ≤ linBound cf n s W := hfin
  · -- registers
    show (((n + 2) * rNumRegs (rlinProg A₀ n s W F) : ℕ) : ℝ) ≤
      ((n : ℝ) + 2) ^ cf * ((n : ℝ) * W + 2) ^ (cf * s)
    have hN : ∀ ins ∈ (A₀ (linI n F) (n + 1)).map toRIns, ∀ i ∈ ins.regs,
        i < a₀ * (3 * n + 2) ^ d₀ := by
      intro ins' hins' i hi
      obtain ⟨ins, hins, rfl⟩ := List.mem_map.mp hins'
      rw [L2_regs_toRIns] at hi
      have h1 := hreg ins hins i hi
      rw [hsz] at h1
      have h1' : (i : ℝ) < (a₀ : ℝ) * (3 * (n : ℝ) + 2) ^ d₀ := by
        have e : (a₀ : ℝ) * (3 * (n : ℝ) + 2) ^ d₀ =
            (a₀ : ℝ) * (((n + n : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) + 1) ^ d₀ := by
          push_cast; ring
        rw [e]; exact h1
      have h2 : (i : ℝ) < ((a₀ * (3 * n + 2) ^ d₀ : ℕ) : ℝ) := by
        push_cast; exact h1'
      exact_mod_cast h2
    have hRb : rNumRegs ((A₀ (linI n F) (n + 1)).map toRIns) ≤ a₀ * (3 * n + 2) ^ d₀ :=
      L2_rNumRegs_le _ _ hN
    have hRN : rNumRegs (rlinProg A₀ n s W F) ≤
        2 * KK s (n * W) * (rNumRegs ((A₀ (linI n F) (n + 1)).map toRIns) + 1) + 2 := by
      apply L2_rNumRegs_le
      intro ins hins i hi
      unfold rlinProg at hins
      obtain ⟨ins0, hins0, rfl⟩ := List.mem_map.mp hins
      rw [L2_regs_postQ] at hi
      have h := rcompile_regs ((A₀ (linI n F) (n + 1)).map toRIns)
        (KK s (n * W) * (rNumRegs ((A₀ (linI n F) (n + 1)).map toRIns) + 1)) ins0 hins0 i hi
      nlinarith [h]
    have hcount := L2_count n s W a₀ d₀ _ hRb
    rw [L2_KK] at hRN
    have h1 : (n + 2) * rNumRegs (rlinProg A₀ n s W F) ≤
        (n + 2) ^ (2 * (a₀ * 3 ^ d₀ + 1) + 2 + d₀ + 1) * (n * W + 2) ^ s :=
      le_trans (Nat.mul_le_mul_left _ hRN) hcount
    have h1R : (((n + 2) * rNumRegs (rlinProg A₀ n s W F) : ℕ) : ℝ) ≤
        ((n : ℝ) + 2) ^ (2 * (a₀ * 3 ^ d₀ + 1) + 2 + d₀ + 1) * ((n : ℝ) * W + 2) ^ s := by
      exact_mod_cast h1
    have hE : ((n : ℝ) + 2) ^ (2 * (a₀ * 3 ^ d₀ + 1) + 2 + d₀ + 1) ≤ ((n : ℝ) + 2) ^ cf := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      rw [hcf]; linarith
    have hS : ((n : ℝ) * W + 2) ^ s ≤ ((n : ℝ) * W + 2) ^ (cf * s) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by
        have : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
        linarith)
      have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      nlinarith
    calc (((n + 2) * rNumRegs (rlinProg A₀ n s W F) : ℕ) : ℝ)
        ≤ ((n : ℝ) + 2) ^ (2 * (a₀ * 3 ^ d₀ + 1) + 2 + d₀ + 1) * ((n : ℝ) * W + 2) ^ s := h1R
      _ ≤ ((n : ℝ) + 2) ^ cf * ((n : ℝ) * W + 2) ^ (cf * s) :=
        mul_le_mul hE hS (by positivity) (by positivity)

end RingCSP.Space2
