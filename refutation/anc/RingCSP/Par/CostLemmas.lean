module

public import RingCSP.Par.ParDefs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

/-- A straight-line program with `co ≤ cm` costs at most `cm` per instruction. -/
private theorem sum_iCost_le {Q : Type} (cm co : ℕ) (h : co ≤ cm) (P : List (OInstr Q)) :
    (P.map (RingCSP.Prog.iCost cm co)).sum ≤ P.length * cm := by
  induction P with
  | nil => simp
  | cons ins P ih =>
    have hi : RingCSP.Prog.iCost cm co ins ≤ cm := by
      cases ins <;> simp [RingCSP.Prog.iCost, h]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    exact (Nat.add_le_add hi ih).trans_eq (Nat.add_comm _ _)

/-- The `t`-adic coefficients of `mk p` below `t^{D+1}` depend only on the class. -/
private theorem coeff_zero_of_mem {D : ℕ}
    {r : MvPolynomial (Fin 1) (ZMod (2 ^ 1))}
    (hr : r ∈ Ideal.span (Set.range fun i : Fin 1 =>
      (MvPolynomial.X i : MvPolynomial (Fin 1) (ZMod (2 ^ 1))) ^ (D + 1))) :
    ∀ e : Fin 1 →₀ ℕ, e 0 ≤ D → r.coeff e = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    intro e he
    dsimp only
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have h0 := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
      simp at h0
      omega
    · rfl
  | zero => intro e _; simp
  | add x y _ _ hx hy => intro e he; rw [MvPolynomial.coeff_add, hx e he, hy e he, add_zero]
  | smul a x _ hx =>
    intro e he
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨k1, k2⟩ hk
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hk
    dsimp only
    have h2 : (k1 + k2) 0 = e 0 := by rw [hk]
    rw [Finsupp.add_apply] at h2
    rw [hx k2 (by omega), mul_zero]

/-- A polynomial `p` with `mk p = z` gives `coefT z i = p.coeff (single 0 i)` for `i ≤ D`. -/
private theorem coefT_of_mk {D : ℕ} (p : MvPolynomial (Fin 1) (ZMod (2 ^ 1))) (z : PRing D)
    (hz : (Ideal.Quotient.mk _ p : PRing D) = z) {i : ℕ} (hi : i ≤ D) :
    coefT z i = p.coeff (Finsupp.single 0 i) := by
  have hq := Classical.choose_spec (Ideal.Quotient.mk_surjective z)
  have hd : (Ideal.Quotient.mk _ (Classical.choose (Ideal.Quotient.mk_surjective z) - p) : PRing D) = 0 := by
    rw [map_sub, hq, hz, sub_self]
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hd
  have hc := coeff_zero_of_mem hmem (Finsupp.single 0 i) (by simp; omega)
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at hc
  unfold coefT
  exact hc

private theorem foldr_min_append (xs ys : List (WithTop ℕ)) :
    (xs ++ ys).foldr min ⊤ = min (xs.foldr min ⊤) (ys.foldr min ⊤) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, min_assoc]

private theorem PAlg_output_append {n : ℕ} (A B : PAlg n) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) :
    PAlg.output (A ++ B) w ω = min (PAlg.output A w ω) (PAlg.output B w ω) := by
  unfold PAlg.output
  rw [List.map_append, foldr_min_append]

private theorem PAlg_cost_append {n : ℕ} (A B : PAlg n) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) :
    PAlg.cost (A ++ B) w ω = PAlg.cost A w ω + PAlg.cost B w ω := by
  unfold PAlg.cost
  rw [List.map_append, List.sum_append]

theorem PProg.cost_le {n : ℕ} (p : PProg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    (p.cost w ω : ℝ) ≤ ((p.D : ℝ) + 1) ^ 2 * ((p.prog.length : ℝ) + 1) := by
  have hco : p.D + 1 ≤ (p.D + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hnat : p.cost w ω ≤ (p.prog.length + 1) * (p.D + 1) ^ 2 := by
    unfold PProg.cost
    rw [RingCSP.Prog.toProg_time, add_one_mul]
    have h1 := sum_iCost_le ((p.D + 1) ^ 2) (p.D + 1) hco p.prog
    omega
  have h2 : ((p.cost w ω : ℕ) : ℝ) ≤ (((p.prog.length + 1) * (p.D + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at h2
  linarith [mul_comm (((p.D : ℝ) + 1) ^ 2) ((p.prog.length : ℝ) + 1)]

theorem PProg.cost_eq {n : ℕ} (p : PProg n) (w w' : Fin n → ℕ) (ω ω' : Fin n → Fin (2 * n)) :
    p.cost w ω = p.cost w' ω' := by
  simp only [PProg.cost, RingCSP.Prog.toProg_time]

theorem Dp_succ_le (n W : ℕ) : (Dp n W : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) ^ 3 * ((W : ℝ) + 1) := by
  unfold Dp Bp
  push_cast
  have hn : (0 : ℝ) ≤ n := by positivity
  have hW : (0 : ℝ) ≤ W := by positivity
  nlinarith [mul_nonneg (pow_nonneg hn 3) hW, mul_nonneg (pow_nonneg hn 2) hW,
    mul_nonneg hn hW, pow_nonneg hn 3, pow_nonneg hn 2]

theorem PAlg.output_singleton {n : ℕ} (p : PProg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    PAlg.output [p] w ω = p.result w ω := by
  simp [PAlg.output]

theorem PAlg.cost_singleton {n : ℕ} (p : PProg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    PAlg.cost [p] w ω = p.cost w ω := by
  simp [PAlg.cost]

theorem PAlg.output_flatMap {n : ℕ} {α : Type} (l : List α) (f : α → PAlg n) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) :
    PAlg.output (l.flatMap f) w ω = (l.map fun a => (f a).output w ω).foldr min ⊤ := by
  induction l with
  | nil => simp [PAlg.output]
  | cons a l ih =>
    rw [List.flatMap_cons, PAlg_output_append, ih]
    simp only [List.map_cons, List.foldr_cons]

theorem PAlg.cost_flatMap {n : ℕ} {α : Type} (l : List α) (f : α → PAlg n) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) :
    PAlg.cost (l.flatMap f) w ω = (l.map fun a => (f a).cost w ω).sum := by
  induction l with
  | nil => simp [PAlg.cost]
  | cons a l ih =>
    rw [List.flatMap_cons, PAlg_cost_append, ih]
    simp only [List.map_cons, List.sum_cons]

theorem prob_mono {n : ℕ} {E E' : (Fin n → Fin (2 * n)) → Prop} (h : ∀ ω, E ω → E' ω) :
    prob E ≤ prob E' := by
  classical
  have hc : (Finset.univ.filter E).card ≤ (Finset.univ.filter E').card := by
    apply Finset.card_le_card
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω
  unfold prob
  gcongr

theorem prob_of_forall {n : ℕ} {E : (Fin n → Fin (2 * n)) → Prop} (h : ∀ ω, E ω) :
    prob E = 1 := by
  classical
  have hf : Finset.univ.filter E = Finset.univ :=
    Finset.filter_true_of_mem (fun ω _ => h ω)
  have hcard : Fintype.card (Fin n → Fin (2 * n)) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (pow_pos (by omega) _).ne'
  unfold prob
  rw [hf, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr hcard)]

theorem result_zero_prog {n : ℕ} (D B : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    PProg.result ⟨D, B, [.zero]⟩ w ω = ⊤ := by
  have hz : ordT (0 : PRing D) = ⊤ := by
    unfold ordT
    rw [Finset.min_eq_top, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    apply hi.2
    rw [coefT_of_mk 0 0 (map_zero _) (Nat.lt_succ_iff.mp hi.1)]
    simp
  simp [PProg.result, runO, hz]

theorem result_one_prog {n : ℕ} (D B : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    PProg.result ⟨D, B, [.one]⟩ w ω = 0 := by
  have hc : coefT (1 : PRing D) 0 = 1 := by
    rw [coefT_of_mk 1 1 (map_one _) (Nat.zero_le _), MvPolynomial.coeff_one]
    simp
  have hz : ordT (1 : PRing D) = 0 := by
    unfold ordT
    apply le_antisymm
    · apply Finset.min_le
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [hc]; exact one_ne_zero⟩
    · exact zero_le
  simp [PProg.result, runO, hz]

end RingCSP.Par
