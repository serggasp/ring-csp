module

public import RingCSP.SpaceLogW.RFourier
public import RingCSP.SpaceLogW.GalCoef
public import RingCSP.Space2.CorLinSpace
public import RingCSP.Space2.ThmWRSpace

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecWRate RingCSPSpecProg RingCSP.WR.Lin

/-! ### The binary power (copied from `RFourier`, where it is private) -/

private def LinRateLogW_bval (a : ℕ) (L : List Bool) : ℕ :=
  L.foldl (fun a b => 2 * a + b.toNat) a

private theorem LinRateLogW_bval_bits (k : ℕ) : LinRateLogW_bval 0 (Nat.bits k).reverse = k := by
  induction k using Nat.binaryRec' with
  | zero => simp [LinRateLogW_bval]
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.reverse_cons]
    unfold LinRateLogW_bval at ih ⊢
    rw [List.foldl_append, ih, Nat.bit_val]
    simp

private theorem LinRateLogW_powLoop {Q G : Type} [CommRing G] (env : Q → G) (d i : ℕ)
    (hdi : d ≠ i) (L : List Bool) : ∀ (a : ℕ) (regs : ℕ → G), regs d = regs i ^ a →
      (L.flatMap fun b => if b then [RInstr.mul d d d, .mul d d i] else [.mul d d d]).foldl
        (rstep env) regs = Function.update regs d (regs i ^ LinRateLogW_bval a L) := by
  induction L with
  | nil =>
    intro a regs h
    simp [LinRateLogW_bval, ← h]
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
      simp [LinRateLogW_bval]
    | true =>
      simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, rstep]
      rw [Function.update_self, hi, Function.update_idem]
      rw [ih (2 * a + 1) _ (by rw [Function.update_self, hi, h, ← pow_add, ← pow_succ]; ring_nf)]
      rw [hi, Function.update_idem]
      simp [LinRateLogW_bval]

private theorem LinRateLogW_pow {Q G : Type} [CommRing G] (env : Q → G) (d i k : ℕ) (hdi : d ≠ i)
    (regs : ℕ → G) :
    (rPowInto d i k : List (RInstr Q)).foldl (rstep env) regs =
      Function.update regs d (regs i ^ k) := by
  unfold rPowInto
  rw [List.foldl_cons]
  simp only [rstep]
  have hi : Function.update regs d (1 : G) i = regs i := by
    rw [Function.update_of_ne (Ne.symm hdi)]
  rw [LinRateLogW_powLoop env d i hdi _ 0 _ (by rw [Function.update_self, hi, pow_zero]), hi,
    Function.update_idem, LinRateLogW_bval_bits]

/-! ### The programs -/

/-- The exponent list `Exps s W`. -/
private noncomputable def LinRateLogW_elist (s W : ℕ) : List (Exps s W) :=
  (Finset.univ : Finset (Exps s W)).toList

/-- One term `[a_c = e] · y^{kron e}` added to register `d` (scratch `T+1`, `T+2`; point in `T`). -/
private def LinRateLogW_inner (n s W T d : ℕ) (c : Fin n) (e : Exps s W) :
    List (RInstr (LinQG n s W)) :=
  .query (T + 1) (.inl (c, e)) :: (rPowInto (T + 2) T (kronIdx s (n * W) fun j => (e j : ℕ)) ++
    [.mul (T + 2) (T + 2) (T + 1), .add d d (T + 2)])

/-- Register `d := y_p^{kron a_c}`. -/
private noncomputable def LinRateLogW_qblock (n s W T p d : ℕ) (c : Fin n) :
    List (RInstr (LinQG n s W)) :=
  .zero d :: .query T (.inr p) :: (LinRateLogW_elist s W).flatMap (LinRateLogW_inner n s W T d c)

/-- One instruction of the WR program, with its queries answered at the point `p`. -/
private noncomputable def LinRateLogW_tr (n s W T p : ℕ) (F : Clauses n) :
    RInstr (linI n F).Query → List (RInstr (LinQG n s W))
  | .zero d => [.zero d]
  | .one d => [.one d]
  | .neg d i => [.neg d i]
  | .add d i j => [.add d i j]
  | .mul d i j => [.mul d i j]
  | .query d q => if q.2 ⟨q.1, Finset.mem_singleton_self _⟩ then LinRateLogW_qblock n s W T p d q.1
      else [.one d]

/-- The value program at the point `p`. -/
private noncomputable def LinRateLogW_P (A₀ : WRRAlg) (n s W : ℕ) (F : Clauses n) (p : ℕ) :
    List (RInstr (LinQG n s W)) :=
  (A₀ (linI n F) (n + 1)).flatMap
    (LinRateLogW_tr n s W (rNumRegs (A₀ (linI n F) (n + 1)) + 1) p F)

/-- The program for the target `v`. -/
private noncomputable def LinRateLogW_A (A₀ : WRRAlg) (n s W : ℕ) (F : Clauses n)
    (v : Exps s (n * W)) : List (RInstr (LinQG n s W)) :=
  rFourier (rNumRegs (A₀ (linI n F) (n + 1)) + 4) (2 ^ betaFor s (n * W) - 1)
    (kronIdx s (n * W) fun j => (v j : ℕ)) (invOdd (n + 1) (2 ^ betaFor s (n * W) - 1))
    (LinRateLogW_P A₀ n s W F) (fun p => .inr p)

/-! ### Semantics -/

private theorem LinRateLogW_inner_run {n s W : ℕ} {G : Type} [CommRing G]
    (env : LinQG n s W → G) (T d : ℕ) (hd : d < T) (c : Fin n) (e : Exps s W) (S : ℕ → G) :
    ((LinRateLogW_inner n s W T d c e).foldl (rstep env) S) d =
        S d + S T ^ (kronIdx s (n * W) fun j => (e j : ℕ)) * env (.inl (c, e)) ∧
      ∀ j, j ≠ d → j ≠ T + 1 → j ≠ T + 2 →
        ((LinRateLogW_inner n s W T d c e).foldl (rstep env) S) j = S j := by
  unfold LinRateLogW_inner
  rw [List.foldl_cons, List.foldl_append, LinRateLogW_pow env _ _ _ (by omega)]
  simp only [rstep, List.foldl_cons, List.foldl_nil]
  refine ⟨?_, fun j h1 h2 h3 => ?_⟩
  · simp only [Function.update_apply]
    simp [show d ≠ T + 2 by omega, show d ≠ T + 1 by omega]
  · simp only [Function.update_apply]
    simp [h1, h2, h3]

private theorem LinRateLogW_loop_run {n s W : ℕ} {G : Type} [CommRing G]
    (env : LinQG n s W → G) (T d : ℕ) (hd : d < T) (c : Fin n) (L : List (Exps s W)) :
    ∀ S : ℕ → G,
      ((L.flatMap (LinRateLogW_inner n s W T d c)).foldl (rstep env) S) d =
          S d + (L.map fun e => S T ^ (kronIdx s (n * W) fun j => (e j : ℕ)) *
            env (.inl (c, e))).sum ∧
        ∀ j, j ≠ d → j ≠ T + 1 → j ≠ T + 2 →
          ((L.flatMap (LinRateLogW_inner n s W T d c)).foldl (rstep env) S) j = S j := by
  induction L with
  | nil => intro S; simp
  | cons e L ih =>
    intro S
    rw [List.flatMap_cons, List.foldl_append]
    obtain ⟨h1, h2⟩ := LinRateLogW_inner_run env T d hd c e S
    set S1 := (LinRateLogW_inner n s W T d c e).foldl (rstep env) S
    obtain ⟨i1, i2⟩ := ih S1
    have hT : S1 T = S T := h2 T (by omega) (by omega) (by omega)
    refine ⟨?_, fun j j1 j2 j3 => by rw [i2 j j1 j2 j3, h2 j j1 j2 j3]⟩
    rw [i1, h1, hT, List.map_cons, List.sum_cons]
    ring

private theorem LinRateLogW_qblock_run {n s W : ℕ} {G : Type} [CommRing G]
    (env : LinQG n s W → G) (T p d : ℕ) (hd : d < T) (c : Fin n) (S : ℕ → G) :
    ((LinRateLogW_qblock n s W T p d c).foldl (rstep env) S) d =
        ∑ e : Exps s W, env (.inr p) ^ (kronIdx s (n * W) fun j => (e j : ℕ)) *
          env (.inl (c, e)) ∧
      ∀ j < T, j ≠ d → ((LinRateLogW_qblock n s W T p d c).foldl (rstep env) S) j = S j := by
  unfold LinRateLogW_qblock
  rw [List.foldl_cons, List.foldl_cons]
  set S1 := rstep env (rstep env S (.zero d)) (.query T (.inr p))
  obtain ⟨h1, h2⟩ := LinRateLogW_loop_run env T d hd c (LinRateLogW_elist s W) S1
  have hS1d : S1 d = 0 := by
    simp [S1, rstep, show d ≠ T by omega]
  have hS1T : S1 T = env (.inr p) := by simp [S1, rstep]
  refine ⟨?_, fun j hj hjd => ?_⟩
  · rw [h1, hS1d, hS1T, zero_add, LinRateLogW_elist, Finset.sum_map_toList]
  · rw [h2 j hjd (by omega) (by omega)]
    simp [S1, rstep, show j ≠ T by omega, hjd]

/-- The simulation of the WR program: queries `(c, x)` answered by `U c` or `1`. -/
private theorem LinRateLogW_sim {n s W : ℕ} {G : Type} [CommRing G] (F : Clauses n)
    (env : LinQG n s W → G) (T p : ℕ) (U : Fin n → G)
    (hU : ∀ c : Fin n, ∑ e : Exps s W, env (.inr p) ^ (kronIdx s (n * W) fun j => (e j : ℕ)) *
      env (.inl (c, e)) = U c)
    (B : List (RInstr (linI n F).Query)) (hB : ∀ ins ∈ B, ∀ i ∈ ins.regs, i < T) :
    ∀ S S' : ℕ → G, (∀ j < T, S' j = S j) →
      ∀ j < T, (B.flatMap (LinRateLogW_tr n s W T p F)).foldl (rstep env) S' j =
        B.foldl (rstep ((linI n F).oracle
          (fun c x => if x ⟨c, Finset.mem_singleton_self _⟩ then U c else 1))) S j := by
  induction B with
  | nil => intro S S' h; simpa using h
  | cons ins B ih =>
    intro S S' h
    rw [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    apply ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    have hins : ∀ i ∈ ins.regs, i < T := hB ins List.mem_cons_self
    intro j hj
    cases ins with
    | zero d =>
      simp only [LinRateLogW_tr, List.foldl_cons, List.foldl_nil, rstep, Function.update_apply]
      split_ifs <;> simp_all
    | one d =>
      simp only [LinRateLogW_tr, List.foldl_cons, List.foldl_nil, rstep, Function.update_apply]
      split_ifs <;> simp_all
    | neg d i =>
      simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hins
      simp only [LinRateLogW_tr, List.foldl_cons, List.foldl_nil, rstep, Function.update_apply]
      split_ifs <;> simp_all
    | add d i k =>
      simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hins
      simp only [LinRateLogW_tr, List.foldl_cons, List.foldl_nil, rstep, Function.update_apply]
      split_ifs <;> simp_all
    | mul d i k =>
      simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hins
      simp only [LinRateLogW_tr, List.foldl_cons, List.foldl_nil, rstep, Function.update_apply]
      split_ifs <;> simp_all
    | query d q =>
      obtain ⟨c, x⟩ := q
      simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hins
      simp only [LinRateLogW_tr]
      by_cases hx : x ⟨c, Finset.mem_singleton_self _⟩ = true
      · rw [if_pos hx]
        obtain ⟨q1, q2⟩ := LinRateLogW_qblock_run env T p d hins c S'
        simp only [rstep, Function.update_apply, WRInst.oracle]
        by_cases hjd : j = d
        · subst hjd; rw [q1, if_pos rfl, if_pos hx]; exact hU c
        · rw [q2 j hj hjd, if_neg hjd, h j hj]
      · rw [if_neg hx]
        simp only [List.foldl_cons, List.foldl_nil, rstep, Function.update_apply, WRInst.oracle]
        split_ifs <;> simp_all

/-! ### Registers -/

private theorem LinRateLogW_foldr_max_le (l : List ℕ) (N : ℕ) :
    l.foldr max 0 ≤ N ↔ ∀ x ∈ l, x ≤ N := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem LinRateLogW_numRegs_le {Q : Type} (P : List (RInstr Q)) (N : ℕ) :
    rNumRegs P ≤ N ↔ ∀ ins ∈ P, ∀ i ∈ ins.regs, i < N := by
  unfold rNumRegs
  rw [LinRateLogW_foldr_max_le]
  simp only [List.mem_map, List.mem_flatMap]
  constructor
  · intro h ins hins i hi
    exact h (i + 1) ⟨i, ⟨ins, hins, hi⟩, rfl⟩
  · rintro h _ ⟨i, ⟨ins, hins, hi⟩, rfl⟩
    exact h ins hins i hi

private theorem LinRateLogW_powRegs {Q : Type} (d i k : ℕ) (ins : RInstr Q)
    (h : ins ∈ rPowInto d i k) : ∀ j ∈ ins.regs, j ≤ max d i := by
  intro j hj
  simp only [rPowInto, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨b, _, hb⟩
  · simp [RInstr.regs] at hj; omega
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    · subst hb; simp [RInstr.regs] at hj; omega
    · rcases hb with rfl | rfl <;> simp [RInstr.regs] at hj <;> omega

private theorem LinRateLogW_tr_regs {n s W : ℕ} (F : Clauses n) (T p : ℕ)
    (ins0 : RInstr (linI n F).Query) (h0 : ∀ i ∈ ins0.regs, i < T) :
    ∀ ins ∈ LinRateLogW_tr n s W T p F ins0, ∀ i ∈ ins.regs, i < T + 3 := by
  intro ins hins i hi
  cases ins0 with
  | zero d | one d =>
    simp only [LinRateLogW_tr, List.mem_singleton] at hins
    subst hins; have := h0 i hi; omega
  | neg d j | add d j _ | mul d j _ =>
    simp only [LinRateLogW_tr, List.mem_singleton] at hins
    subst hins; have := h0 i hi; omega
  | query d q =>
    have hd : d < T := h0 d (by simp [RInstr.regs])
    simp only [LinRateLogW_tr] at hins
    split_ifs at hins
    · simp only [LinRateLogW_qblock, LinRateLogW_inner, List.mem_cons, List.mem_flatMap,
        List.mem_append, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | ⟨e, _, rfl | h | rfl | rfl⟩
      · simp [RInstr.regs] at hi; omega
      · simp [RInstr.regs] at hi; omega
      · simp [RInstr.regs] at hi; omega
      · have := LinRateLogW_powRegs _ _ _ _ h i hi; omega
      · simp [RInstr.regs] at hi; omega
      · simp [RInstr.regs] at hi; omega
    · simp only [List.mem_singleton] at hins
      subst hins; simp [RInstr.regs] at hi; omega

private theorem LinRateLogW_P_regs (A₀ : WRRAlg) (n s W : ℕ) (F : Clauses n) (p : ℕ) :
    rNumRegs (LinRateLogW_P A₀ n s W F p) ≤ rNumRegs (A₀ (linI n F) (n + 1)) + 4 := by
  rw [LinRateLogW_numRegs_le]
  intro ins hins i hi
  simp only [LinRateLogW_P, List.mem_flatMap] at hins
  obtain ⟨ins0, h0, h1⟩ := hins
  have hB := (LinRateLogW_numRegs_le (A₀ (linI n F) (n + 1)) _).1 le_rfl ins0 h0
  have := LinRateLogW_tr_regs F _ p ins0 (fun i hi => by have := hB i hi; omega) ins h1 i hi
  omega

/-! ### The value -/

private theorem LinRateLogW_U {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1)) (ν β : ℕ)
    (f : Polynomial ℤ) (p : ℕ) (c : Fin n) :
    ∑ e : Exps s W, linOracleG a ν β f (.inr p) ^ (kronIdx s (n * W) fun j => (e j : ℕ)) *
        linOracleG a ν β f (.inl (c, e)) =
      teichPt 2 ν β f p ^ (kronIdx s (n * W) fun j => (a j c : ℕ)) := by
  simp only [linOracleG]
  rw [Finset.sum_eq_single (fun j => a j c)]
  · simp
  · intro e _ he
    rw [if_neg, mul_zero]
    intro h
    exact he (funext fun j => Fin.ext (h j))
  · simp

/-- The generating polynomial `Σ_{φ ⊨ F} Π_{c : φ c} t^{a_{·,c}}`. -/
private noncomputable def LinRateLogW_pol {n s W : ℕ} (F : Clauses n)
    (a : Fin s → Fin n → Fin (W + 1)) : MvPolynomial (Fin s) ℤ :=
  ∑ φ : Fin n → Bool, if (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) then
    ∏ c, (if φ c then tPow a c else 1) else 0

private theorem LinRateLogW_aeval_tPow {n s W : ℕ} (ν : ℕ) (f : Polynomial ℤ)
    (a : Fin s → Fin n → Fin (W + 1)) (D : ℕ) (y : GalRing 2 ν f) (c : Fin n) :
    MvPolynomial.aeval (fun i : Fin s => y ^ ((D + 1) ^ (i : ℕ))) (tPow a c) =
      y ^ (kronIdx s D fun j => (a j c : ℕ)) := by
  rw [tPow, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, kronIdx]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem LinRateLogW_Z {n s W : ℕ} (ν : ℕ) (f : Polynomial ℤ) (F : Clauses n)
    (a : Fin s → Fin n → Fin (W + 1)) (D : ℕ) (y : GalRing 2 ν f) :
    (linI n F).Z (GalRing 2 ν f) (fun c x => if x ⟨c, Finset.mem_singleton_self _⟩ then
        y ^ (kronIdx s D fun j => (a j c : ℕ)) else 1) =
      MvPolynomial.aeval (fun i : Fin s => y ^ ((D + 1) ^ (i : ℕ))) (LinRateLogW_pol F a) := by
  rw [WRInst.Z, LinRateLogW_pol, map_sum]
  refine Finset.sum_congr rfl fun (φ : Fin n → Bool) _ => ?_
  by_cases hsat : ∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2
  · have h1 : (linI n F).Sat φ := hsat
    rw [if_pos h1, if_pos hsat, map_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hc : φ c = true
    · simp only [hc, ite_true]
      exact (LinRateLogW_aeval_tPow ν f a D y c).symm
    · simp only [hc, Bool.false_eq_true, ite_false, map_one]
  · have h1 : ¬ (linI n F).Sat φ := hsat
    rw [if_neg h1, if_neg hsat, map_zero]

private theorem LinRateLogW_pol_mono {n s W : ℕ} (F : Clauses n)
    (a : Fin s → Fin n → Fin (W + 1)) :
    LinRateLogW_pol F a = ∑ φ : Fin n → Bool, if (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) then
      MvPolynomial.monomial (∑ c, if φ c then
        Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) (1 : ℤ) else 0 := by
  rw [LinRateLogW_pol]
  refine Finset.sum_congr rfl fun φ _ => ?_
  split_ifs with h1
  · rw [MvPolynomial.monomial_sum_one]
    refine Finset.prod_congr rfl fun c _ => ?_
    rcases Bool.eq_false_or_eq_true (φ c) with h | h <;> simp [h, tPow]
  · rfl

private theorem LinRateLogW_coeff {n s W : ℕ} (F : Clauses n) (a : Fin s → Fin n → Fin (W + 1))
    (v : Exps s (n * W)) :
    (LinRateLogW_pol F a).coeff (Finsupp.equivFunOnFinite.symm fun j => (v j : ℕ)) =
      (numV F a v : ℤ) := by
  have hiff : ∀ φ : Fin n → Bool, ((∑ c, if φ c then
      Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) =
        Finsupp.equivFunOnFinite.symm (fun j => (v j : ℕ)) ↔
      ∀ j, (∑ i, if φ i then (a j i : ℕ) else 0) = (v j : ℕ)) := by
    intro φ
    rw [Finsupp.ext_iff]
    refine forall_congr' fun j => ?_
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> simp
  rw [LinRateLogW_pol_mono, MvPolynomial.coeff_sum, numV, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [← hiff φ]
  split_ifs with h1 h2 h2 <;> simp_all [MvPolynomial.coeff_monomial]

private theorem LinRateLogW_deg {n s W : ℕ} (F : Clauses n) (a : Fin s → Fin n → Fin (W + 1))
    (i : Fin s) : (LinRateLogW_pol F a).degreeOf i ≤ n * W := by
  rw [MvPolynomial.degreeOf_le_iff, LinRateLogW_pol_mono]
  intro m hm
  have hm' := MvPolynomial.support_sum hm
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hm'
  obtain ⟨φ, hφ⟩ := hm'
  split_ifs at hφ with h1
  · have := MvPolynomial.support_monomial_subset hφ
    rw [Finset.mem_singleton] at this
    subst this
    rw [Finsupp.finsetSum_apply]
    calc (∑ c, (if φ c then Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) i)
        ≤ ∑ _c : Fin n, W := Finset.sum_le_sum fun c _ => by
          split_ifs
          · simp only [Finsupp.coe_equivFunOnFinite_symm]
            exact Nat.lt_succ_iff.mp (a i c).isLt
          · simp
      _ = n * W := by simp
  · simp at hφ

private theorem LinRateLogW_value (A₀ : WRRAlg) {n s W : ℕ} (F : Clauses n)
    (hval : ∀ (R : Type) [CommRing R], (2 : R) ^ (n + 1) = 0 → ∀ f : (linI n F).Vals R,
      rrun ((linI n F).oracle f) (A₀ (linI n F) (n + 1)) 0 = (linI n F).Z R f)
    (a : Fin s → Fin n → Fin (W + 1)) (f : Polynomial ℤ)
    (hf : IsGaloisModulus 2 (betaFor s (n * W)) f) (v : Exps s (n * W)) :
    rrun (linOracleG a (n + 1) (betaFor s (n * W)) f) (LinRateLogW_A A₀ n s W F v) 0 =
      ((numV F a v : ℕ) : GalRing 2 (n + 1) f) := by
  set G := GalRing 2 (n + 1) f
  set env := linOracleG a (n + 1) (betaFor s (n * W)) f
  set B := A₀ (linI n F) (n + 1)
  have h2 : (2 : G) ^ (n + 1) = 0 := by
    have := galRing_pow_eq_zero 2 (n + 1) f
    simpa using this
  have hB := (LinRateLogW_numRegs_le B _).1 le_rfl
  have hP : ∀ p, rrun env (LinRateLogW_P A₀ n s W F p) 0 =
      MvPolynomial.aeval (fun i : Fin s => teichPt 2 (n + 1) (betaFor s (n * W)) f p ^
        ((n * W + 1) ^ (i : ℕ))) (LinRateLogW_pol F a) := by
    intro p
    rw [← LinRateLogW_Z (n + 1) f F a (n * W)
      (teichPt 2 (n + 1) (betaFor s (n * W)) f p), ← hval G h2]
    have := LinRateLogW_sim F env (rNumRegs B + 1) p
      (fun c => teichPt 2 (n + 1) (betaFor s (n * W)) f p ^ (kronIdx s (n * W) fun j => (a j c : ℕ)))
      (fun c => LinRateLogW_U a _ _ f p c) B (fun ins h i hi => by have := hB ins h i hi; omega)
      (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) 0 (by omega)
    exact this
  rw [LinRateLogW_A, rFourier_run env _ _ _ _ _ _ (by omega)
    (fun p _ => LinRateLogW_P_regs A₀ n s W F p)]
  simp only [hP]
  have hk := galCoef_kron s (n * W) (n + 1) f (by omega) hf (LinRateLogW_pol F a)
    (LinRateLogW_deg F a) (fun j => (v j : ℕ)) (fun i => Nat.lt_succ_iff.mp (v i).isLt)
  rw [LinRateLogW_coeff] at hk
  rw [Int.cast_natCast] at hk
  exact hk

/-! ### Lengths and costs -/

private theorem LinRateLogW_bitsLen {Q : Type} (x y z : RInstr Q) (L : List Bool) :
    (L.flatMap fun b => if b then [x, y] else [z]).length ≤ 2 * L.length := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] <;> omega

private theorem LinRateLogW_powLen {Q : Type} (d i k : ℕ) :
    (rPowInto (Q := Q) d i k).length ≤ 1 + 2 * Nat.size k := by
  unfold rPowInto
  rw [List.length_cons]
  have := LinRateLogW_bitsLen (RInstr.mul (Q := Q) d d d) (.mul d d i) (.mul d d d)
    (Nat.bits k).reverse
  rw [List.length_reverse, Nat.size_eq_bits_len] at this
  omega

private theorem LinRateLogW_cost_le {Q : Type} (cm co : ℕ) (L : List (RInstr Q)) :
    rBitCost cm co L ≤ L.length * (cm + co) := by
  induction L with
  | nil => simp [rBitCost]
  | cons ins L ih =>
    rw [← List.singleton_append, rBitCost_append, List.length_append, List.length_singleton]
    have : rBitCost cm co [ins] ≤ cm + co := by
      cases ins <;> simp [rBitCost]
    nlinarith

private theorem LinRateLogW_flatMap_len {α β : Type} (L : List α) (g : α → List β) (M : ℕ)
    (h : ∀ x ∈ L, (g x).length ≤ M) : (L.flatMap g).length ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    nlinarith

private theorem LinRateLogW_elist_len (s W : ℕ) : (LinRateLogW_elist s W).length = (W + 1) ^ s := by
  simp [LinRateLogW_elist, Finset.length_toList, Fintype.card_fin]

private theorem LinRateLogW_tr_len {n s W : ℕ} (F : Clauses n) (T p : ℕ)
    (ins0 : RInstr (linI n F).Query) :
    (LinRateLogW_tr n s W T p F ins0).length ≤ 8 * ((n * W + 1) ^ s) ^ 2 := by
  have hK1 : 1 ≤ (n * W + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have h1 : 1 ≤ 8 * ((n * W + 1) ^ s) ^ 2 := by nlinarith
  cases ins0 with
  | zero d | one d | neg d i | add d i j | mul d i j =>
    simp only [LinRateLogW_tr, List.length_singleton]
    exact h1
  | query d q =>
    obtain ⟨c, x⟩ := q
    simp only [LinRateLogW_tr]
    split_ifs
    · have hn : 1 ≤ n := by
        have := c.isLt
        change (c : ℕ) < n at this
        omega
      set K := (n * W + 1) ^ s
      have hWK : (W + 1) ^ s ≤ K := Nat.pow_le_pow_left (by nlinarith) s
      have hin : ∀ e ∈ LinRateLogW_elist s W, (LinRateLogW_inner n s W T d c e).length ≤
          4 + 2 * K := by
        intro e _
        have hk := ((kronSubst s (n * W) 0 (by simp)).2 (fun j => (e j : ℕ))
          (fun j => by have := (e j).isLt; nlinarith)).1
        have hsz : Nat.size (kronIdx s (n * W) fun j => (e j : ℕ)) ≤ K := by
          refine le_trans ?_ hk.le
          exact Nat.size_le.mpr Nat.lt_two_pow_self
        have := LinRateLogW_powLen (Q := LinQG n s W) (T + 2) T
          (kronIdx s (n * W) fun j => (e j : ℕ))
        simp only [LinRateLogW_inner, List.length_cons, List.length_append, List.length_nil]
        omega
      have hfm := LinRateLogW_flatMap_len _ _ _ hin
      rw [LinRateLogW_elist_len] at hfm
      simp only [LinRateLogW_qblock, List.length_cons]
      have : (W + 1) ^ s * (4 + 2 * K) ≤ K * (4 + 2 * K) := Nat.mul_le_mul_right _ hWK
      nlinarith
    · simp only [List.length_singleton]; exact h1

private theorem LinRateLogW_P_len (A₀ : WRRAlg) (n s W : ℕ) (F : Clauses n) (p : ℕ) :
    (LinRateLogW_P A₀ n s W F p).length ≤
      (A₀ (linI n F) (n + 1)).length * (8 * ((n * W + 1) ^ s) ^ 2) :=
  LinRateLogW_flatMap_len _ _ _ fun ins0 _ => LinRateLogW_tr_len F _ p ins0

/-- The natural-number arithmetic of the time bound for one target, times the number of
targets. -/
private theorem LinRateLogW_nat (L K X r R su sr gb a₀ d₀ : ℕ) (hK : K ≤ X) (hX : 1 ≤ X)
    (hr : r ≤ 2 * X) (hsr : sr ≤ 2 * X) (hsu : su ≤ X) (hgb : gb + 1 ≤ 3 * X ^ 2)
    (hR : R ≤ (a₀ * 3 ^ d₀ + 4) * X ^ d₀) :
    K * (r * (L * (8 * K ^ 2) * ((gb + 1) ^ 2 + (gb + 1))) +
        (r + 1) * (R + 2 * sr + 2 * su + 10) * ((gb + 1) ^ 2 + (gb + 1))) ≤
      (L + 1) * (192 + 36 * (a₀ * 3 ^ d₀ + 20)) * X ^ (d₀ + 8) := by
  set C := a₀ * 3 ^ d₀
  have hX2 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have hCm : (gb + 1) ^ 2 + (gb + 1) ≤ 12 * X ^ 4 := by
    have h1 : (gb + 1) ^ 2 ≤ (3 * X ^ 2) ^ 2 := Nat.pow_le_pow_left hgb 2
    have h2 : (3 * X ^ 2) ^ 2 = 9 * X ^ 4 := by ring
    omega
  have hd1 : 1 ≤ X ^ d₀ := Nat.one_le_pow _ _ hX
  have hXd : X ^ d₀ ≤ X ^ (d₀ + 1) := Nat.pow_le_pow_right hX (by omega)
  have hXd' : X ≤ X ^ (d₀ + 1) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (d₀ + 1) := Nat.pow_le_pow_right hX (by omega)
  have hRs : R + 2 * sr + 2 * su + 10 ≤ (C + 20) * X ^ (d₀ + 1) := by
    have : (C + 4) * X ^ d₀ ≤ (C + 4) * X ^ (d₀ + 1) := Nat.mul_le_mul_left _ hXd
    nlinarith
  have hT1 : r * (L * (8 * K ^ 2) * ((gb + 1) ^ 2 + (gb + 1))) ≤
      (2 * X) * (L * (8 * X ^ 2) * (12 * X ^ 4)) := by
    gcongr
  have hT2 : (r + 1) * (R + 2 * sr + 2 * su + 10) * ((gb + 1) ^ 2 + (gb + 1)) ≤
      (3 * X) * ((C + 20) * X ^ (d₀ + 1)) * (12 * X ^ 4) := by
    gcongr
    omega
  have hsum := Nat.add_le_add hT1 hT2
  have hK' := Nat.mul_le_mul hK hsum
  have e1 : X * ((2 * X) * (L * (8 * X ^ 2) * (12 * X ^ 4)) +
      (3 * X) * ((C + 20) * X ^ (d₀ + 1)) * (12 * X ^ 4)) =
      192 * L * X ^ 8 + 36 * (C + 20) * X ^ (d₀ + 7) := by ring
  rw [e1] at hK'
  have h8 : X ^ 8 ≤ X ^ (d₀ + 8) := Nat.pow_le_pow_right hX (by omega)
  have h7 : X ^ (d₀ + 7) ≤ X ^ (d₀ + 8) := Nat.pow_le_pow_right hX (by omega)
  have h8' : 192 * L * X ^ 8 ≤ 192 * L * X ^ (d₀ + 8) := Nat.mul_le_mul_left _ h8
  have h7' : 36 * (C + 20) * X ^ (d₀ + 7) ≤ 36 * (C + 20) * X ^ (d₀ + 8) :=
    Nat.mul_le_mul_left _ h7
  have e2 : (L + 1) * (192 + 36 * (C + 20)) * X ^ (d₀ + 8) =
      192 * L * X ^ (d₀ + 8) + 36 * (C + 20) * X ^ (d₀ + 8) +
        (192 + 36 * (C + 20) * L) * X ^ (d₀ + 8) := by ring
  rw [e2]
  omega

/-! ### Real arithmetic -/

/-- Absorbing the factor `C X^e`, `X = (nW+2)^s`, into `linBound` by enlarging `c`. -/
private theorem LinRateLogW_lb (cL c : ℝ) (e C : ℕ) (hc : cL + e + C ≤ c) (n s W : ℕ)
    (hs : 1 ≤ s) (hW : 1 ≤ W) :
    (C : ℝ) * (((n * W + 2) ^ s : ℕ) : ℝ) ^ e * linBound cL n s W ≤ linBound c n s W := by
  unfold linBound
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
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
  have hexpF : c * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) = c * E0 := by
    rw [hE0]; ring
  have hexpL : cL * ((n : ℝ) + 1) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) = cL * E0 := by
    rw [hE0]; ring
  rw [hexpF, hexpL]
  set y : ℝ := (n : ℝ) * W + 2 with hy
  have hy2 : (2 : ℝ) ≤ y := by rw [hy]; nlinarith
  have hy0 : 0 < y := by linarith
  have hX : (((n * W + 2) ^ s : ℕ) : ℝ) = y ^ s := by rw [hy]; push_cast; ring
  rw [hX]
  have hpowsplit : y ^ (c * s) = y ^ (cL * s) * y ^ ((c - cL) * s) := by
    rw [← Real.rpow_add hy0]; congr 1; ring
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h3 : y ^ ((((e + C) * s : ℕ)) : ℝ) ≤ y ^ ((c - cL) * s) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by push_cast; nlinarith)
  rw [Real.rpow_natCast] at h3
  have hys : (2 : ℝ) ≤ y ^ s := le_trans hy2 (le_self_pow₀ (by linarith) (by omega))
  have hC : (C : ℝ) ≤ (y ^ s) ^ C := by
    have h1 : (C : ℝ) ≤ (2 : ℝ) ^ C := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hys C)
  have hCX : (C : ℝ) * (y ^ s) ^ e ≤ y ^ ((e + C) * s) := by
    have : y ^ ((e + C) * s) = (y ^ s) ^ C * (y ^ s) ^ e := by
      rw [← pow_add, ← pow_mul]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  have h2le : (2 : ℝ) ^ (cL * E0) ≤ (2 : ℝ) ^ (c * E0) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
                                      have : (0 : ℝ) ≤ C := Nat.cast_nonneg C
                                      linarith) hE0nn)
  rw [hpowsplit]
  have hA : (C : ℝ) * (y ^ s) ^ e * y ^ (cL * s) ≤ y ^ (cL * s) * y ^ ((c - cL) * s) := by
    have hp : 0 ≤ y ^ (cL * s) := by positivity
    nlinarith [hCX, h3]
  calc (C : ℝ) * (y ^ s) ^ e * ((2 : ℝ) ^ (cL * E0) * y ^ (cL * s))
      = (2 : ℝ) ^ (cL * E0) * ((C : ℝ) * (y ^ s) ^ e * y ^ (cL * s)) := by ring
    _ ≤ (2 : ℝ) ^ (c * E0) * (y ^ (cL * s) * y ^ ((c - cL) * s)) :=
        mul_le_mul h2le hA (by positivity) (by positivity)

/-- The space arithmetic. -/
private theorem LinRateLogW_space (a₀ d₀ n s W β : ℕ) (c : ℝ)
    (hc : ((3 * (a₀ * 3 ^ d₀ + 8) : ℕ) : ℝ) + ((d₀ + 2 : ℕ) : ℝ) ≤ c) (hs : 1 ≤ s) (hW : 1 ≤ W)
    (hβ : (β : ℝ) ≤ s * (Real.logb 2 (((n * W : ℕ) : ℝ) + 2) + 1) + 1) :
    ((((n + 1) * β + 1) * (a₀ * (3 * n + 2) ^ d₀ + 8) : ℕ) : ℝ) ≤ logSpace c n s W := by
  unfold logSpace
  push_cast at hβ ⊢
  set Lg := Real.logb 2 ((n : ℝ) * W + 2) with hLg
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    nlinarith
  set Y := (n : ℝ) + s * Lg + 2 with hY
  have hsL : (s : ℝ) ≤ s * Lg := by nlinarith
  have hY1 : 1 ≤ Y := by nlinarith
  have hβY : (β : ℝ) ≤ 2 * Y := by nlinarith
  have hn1 : (n : ℝ) + 1 ≤ Y := by nlinarith
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg β
  have hg : ((n : ℝ) + 1) * β + 1 ≤ 3 * Y ^ 2 := by nlinarith
  have h3 : (3 * (n : ℝ) + 2) ^ d₀ ≤ 3 ^ d₀ * Y ^ d₀ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) d₀
  have hYd : (1 : ℝ) ≤ Y ^ d₀ := one_le_pow₀ hY1
  have ha0 : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg a₀
  have hR : (a₀ : ℝ) * (3 * n + 2) ^ d₀ + 8 ≤ ((a₀ : ℝ) * 3 ^ d₀ + 8) * Y ^ d₀ := by
    have := mul_le_mul_of_nonneg_left h3 ha0
    nlinarith
  have hprod : (((n : ℝ) + 1) * β + 1) * ((a₀ : ℝ) * (3 * n + 2) ^ d₀ + 8) ≤
      (3 * ((a₀ : ℝ) * 3 ^ d₀ + 8)) * Y ^ (d₀ + 2) := by
    have := mul_le_mul hg hR (by positivity) (by positivity)
    calc _ ≤ 3 * Y ^ 2 * (((a₀ : ℝ) * 3 ^ d₀ + 8) * Y ^ d₀) := this
      _ = _ := by ring
  have hcY : Y ^ (d₀ + 2) ≤ Y ^ c := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hY1
    have : (0 : ℝ) ≤ (3 * ((a₀ : ℝ) * 3 ^ d₀ + 8)) := by positivity
    push_cast at hc ⊢
    linarith
  have hcc : 3 * ((a₀ : ℝ) * 3 ^ d₀ + 8) ≤ c := by
    push_cast at hc
    linarith
  calc _ ≤ (3 * ((a₀ : ℝ) * 3 ^ d₀ + 8)) * Y ^ (d₀ + 2) := hprod
    _ ≤ c * Y ^ c := mul_le_mul hcc hcY (by positivity) (by linarith)

private theorem LinRateLogW_hL (L Bd Q n2 lb : ℝ) (hL : L ≤ Bd) (hL0 : 0 ≤ L) (hQ : 1 ≤ Q)
    (hn2 : 1 ≤ n2) (h : (1 + Bd * Q) * n2 ≤ lb) : L + 1 ≤ lb := by
  have h1 : L + 1 ≤ 1 + Bd * Q := by nlinarith
  have h2 : 0 ≤ 1 + Bd * Q := by nlinarith
  nlinarith

/-- **R3.** `cor:linear-constraints`(`it:linear-rate`) in space `poly(n, s, log W)`. -/
theorem corLinearRateLogW : CorLinearRateLogW := by
  intro k hk
  obtain ⟨c₁, hc₁, a₀, d₀, A₀, hA⟩ := RingCSP.Space2.thmWeightedRateSpace k hk
  obtain ⟨cL, hcL, hlin⟩ := RingCSP.WR.lin_arith c₁ hc₁
  set C₁ : ℕ := 192 + 36 * (a₀ * 3 ^ d₀ + 20) with hC₁
  set cT : ℝ := cL + ((d₀ + 8 : ℕ) : ℝ) + (C₁ : ℝ) with hcT
  set cS : ℝ := ((3 * (a₀ * 3 ^ d₀ + 8) : ℕ) : ℝ) + ((d₀ + 2 : ℕ) : ℝ) with hcS
  have hcT0 : cL + ((d₀ + 8 : ℕ) : ℝ) + (C₁ : ℝ) ≤ cT + cS := by
    have : (0 : ℝ) ≤ cS := by positivity
    linarith
  have hcS0 : cS ≤ cT + cS := by
    have : (0 : ℝ) ≤ ((d₀ + 8 : ℕ) : ℝ) + (C₁ : ℝ) := by positivity
    linarith
  refine ⟨cT + cS, by
    have : (0 : ℝ) ≤ ((d₀ + 8 : ℕ) : ℝ) + (C₁ : ℝ) + cS := by positivity
    linarith, fun n s W F v => LinRateLogW_A A₀ n s W F v, ?_⟩
  intro n s W F hs hW hF
  have hW' : (linI n F).WidthLE k := fun i =>
    le_trans (le_of_eq (Finset.card_singleton (α := Fin n) i)) (by omega)
  obtain ⟨hlen, hreg, hval⟩ := hA (linI n F) (n + 1) (by omega) hF hW'
  have hsz : (linI n F).size = n + n := by
    show n + ∑ i : Fin n, ({i} : Finset (Fin n)).card = n + n
    simp
  have hm : (linI n F).m = n := rfl
  set B := A₀ (linI n F) (n + 1) with hBdef
  have hlenR : (B.length : ℝ) ≤ wrBound c₁ (n + n) (n + 1) + 2 * n := by
    have h := hlen
    rw [hsz, hm] at h
    exact h
  have hL : (B.length : ℝ) + 1 ≤ linBound cL n s W := by
    have h := hlin n s W hs hW
    have hQ : (1 : ℝ) ≤ (((n * W + 1) ^ s * (2 * (n * W + 1) ^ s + 1) : ℕ) : ℝ) := by
      have : 1 ≤ (n * W + 1) ^ s * (2 * (n * W + 1) ^ s + 1) := by
        have := Nat.one_le_pow s (n * W + 1) (by omega)
        have h2 : 1 ≤ 2 * (n * W + 1) ^ s + 1 := by omega
        simpa using Nat.mul_le_mul this h2
      exact_mod_cast this
    have hn2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 :=
      one_le_pow₀ (le_add_of_nonneg_of_le (Nat.cast_nonneg n) one_le_two)
    exact LinRateLogW_hL _ _ _ _ _ hlenR (Nat.cast_nonneg _) hQ hn2 h
  -- the register bound of the WR program
  have hRb : rNumRegs B ≤ a₀ * (3 * n + 2) ^ d₀ := by
    rw [LinRateLogW_numRegs_le]
    intro ins hins i hi
    have h1 := hreg ins hins i hi
    rw [hsz] at h1
    have h2 : (i : ℝ) < ((a₀ * (3 * n + 2) ^ d₀ : ℕ) : ℝ) := by
      push_cast at h1 ⊢
      have e : ((n : ℝ) + n + (n + 1) + 1) = 3 * (n : ℝ) + 2 := by ring
      rw [e] at h1
      exact h1
    exact_mod_cast h2
  set β := betaFor s (n * W) with hβdef
  set r := 2 ^ β - 1 with hrdef
  set K := (n * W + 1) ^ s with hKdef
  set X := (n * W + 2) ^ s with hXdef
  have hs0 : s ≠ 0 := by omega
  have hK : K ≤ X := Nat.pow_le_pow_left (by omega) s
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hnX : n + 2 ≤ X := by
    have h1 : n * W + 2 ≤ X := Nat.le_self_pow hs0 _
    have h2 : n ≤ n * W := Nat.le_mul_of_pos_right n (by omega)
    omega
  have hrK : r < 2 * K := betaFor_lt s (n * W)
  have hβr : β ≤ r := by
    have := Nat.lt_two_pow_self (n := β)
    omega
  refine ⟨fun a f hf v => ⟨(numV F a v : ZMod (2 ^ (n + 1))), ?_, ?_⟩, ?_, ?_⟩
  · -- the value
    rw [map_natCast, LinRateLogW_value A₀ F hval a f hf v]
  · -- exactness
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 : numV F a v ≤ 2 ^ n := by
      unfold numV
      refine le_trans (Finset.card_filter_le _ _) ?_
      simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    have h2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · -- time
    set gb := gBits (n + 1) β with hgbdef
    have hgb : gb + 1 ≤ 3 * X ^ 2 := by
      have e : gb = (n + 1) * β := rfl
      have h1 : (n + 1) * β ≤ X * (2 * X) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc gb + 1 = (n + 1) * β + 1 := by rw [e]
        _ ≤ X * (2 * X) + X ^ 2 := Nat.add_le_add h1 h2
        _ = 3 * X ^ 2 := by ring
    have hu : Nat.size (invOdd (n + 1) r) ≤ X := by
      have : invOdd (n + 1) r < 2 ^ (n + 1) := ZMod.val_lt _
      have := Nat.size_le.mpr this
      omega
    have hsr : Nat.size r ≤ 2 * X := by
      have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := r))
      omega
    have hR : rNumRegs B + 4 ≤ (a₀ * 3 ^ d₀ + 4) * X ^ d₀ := by
      have h3 : (3 * n + 2) ^ d₀ ≤ 3 ^ d₀ * X ^ d₀ := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d₀
      have h4 : 1 ≤ X ^ d₀ := Nat.one_le_pow _ _ (by omega)
      have h5 := Nat.mul_le_mul_left a₀ h3
      calc rNumRegs B + 4 ≤ a₀ * (3 ^ d₀ * X ^ d₀) + 4 * X ^ d₀ :=
            Nat.add_le_add (hRb.trans h5) (by omega)
        _ = (a₀ * 3 ^ d₀ + 4) * X ^ d₀ := by ring
    have hv : ∀ v : Exps s (n * W), gCost (n + 1) β (LinRateLogW_A A₀ n s W F v) ≤
        r * (B.length * (8 * K ^ 2) * ((gb + 1) ^ 2 + (gb + 1))) +
          (r + 1) * (rNumRegs B + 4 + 2 * Nat.size r + 2 * Nat.size (invOdd (n + 1) r) + 10) *
            ((gb + 1) ^ 2 + (gb + 1)) := by
      intro v
      unfold gCost
      refine le_trans (rFourier_cost _ _ _ _ _ _ _ _) ?_
      apply Nat.add_le_add_right
      refine le_trans (Finset.sum_le_card_nsmul _ _ (B.length * (8 * K ^ 2) *
        ((gb + 1) ^ 2 + (gb + 1))) fun p _ => ?_) ?_
      · refine le_trans (LinRateLogW_cost_le _ _ _) ?_
        exact Nat.mul_le_mul_right _ (LinRateLogW_P_len A₀ n s W F p)
      · simp only [Finset.card_range, smul_eq_mul]
        exact le_rfl
    have hsum : (∑ v : Exps s (n * W), gCost (n + 1) β (LinRateLogW_A A₀ n s W F v)) ≤
        (B.length + 1) * C₁ * X ^ (d₀ + 8) := by
      refine le_trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => hv v) ?_
      have hcard : (Finset.univ : Finset (Exps s (n * W))).card = K := by
        simp [Finset.card_univ, Fintype.card_fin, hKdef]
      rw [hcard, smul_eq_mul]
      exact LinRateLogW_nat B.length K X r (rNumRegs B + 4) _ _ gb a₀ d₀ hK hX1 (by omega)
        hsr (by omega) hgb hR
    have hsumR : (∑ v : Exps s (n * W),
        ((gCost (n + 1) β (LinRateLogW_A A₀ n s W F v) : ℕ) : ℝ)) ≤
        ((B.length : ℝ) + 1) * (C₁ : ℝ) * ((X : ℕ) : ℝ) ^ (d₀ + 8) := by
      rw [← Nat.cast_sum]
      have := (Nat.cast_le (α := ℝ)).mpr hsum
      push_cast at this ⊢
      exact this
    have hfin := LinRateLogW_lb cL (cT + cS) (d₀ + 8) C₁ hcT0 n s W hs hW
    have hX0 : (0 : ℝ) ≤ ((X : ℕ) : ℝ) ^ (d₀ + 8) := by positivity
    have hC0 : (0 : ℝ) ≤ (C₁ : ℝ) := Nat.cast_nonneg _
    calc (∑ v : Exps s (n * W), ((gCost (n + 1) β (LinRateLogW_A A₀ n s W F v) : ℕ) : ℝ))
        ≤ ((B.length : ℝ) + 1) * (C₁ : ℝ) * ((X : ℕ) : ℝ) ^ (d₀ + 8) := hsumR
      _ ≤ linBound cL n s W * (C₁ : ℝ) * ((X : ℕ) : ℝ) ^ (d₀ + 8) := by gcongr
      _ = (C₁ : ℝ) * ((X : ℕ) : ℝ) ^ (d₀ + 8) * linBound cL n s W := by ring
      _ ≤ linBound (cT + cS) n s W := hfin
  · -- space
    intro v
    have hreg' : rNumRegs (LinRateLogW_A A₀ n s W F v) ≤ rNumRegs B + 4 + 4 :=
      rFourier_regs _ _ _ _ _ _ fun p _ => LinRateLogW_P_regs A₀ n s W F p
    have hnat : gSpace (n + 1) β (LinRateLogW_A A₀ n s W F v) ≤
        ((n + 1) * β + 1) * (a₀ * (3 * n + 2) ^ d₀ + 8) := by
      unfold gSpace gBits
      exact Nat.mul_le_mul_left _ (by omega)
    refine le_trans (Nat.cast_le.mpr hnat) ?_
    exact LinRateLogW_space a₀ d₀ n s W β (cT + cS) hcS0 hs hW
      (betaFor_le_real s (n * W))

end RingCSP.SpaceLogW
