/-
Paper II, batch 1 proofs: `lem:polynomial-values`, reduction form (`LemPolynomialValuesR`).
Does not depend on `TandonHyp`.

* `interp_eq`: `Z(𝓘)` has degree at most `r n0^C` (`natDegree_Z_le`) and its value at `t` is
  `Z(𝓘_t)` (`point_Z`, from `Z_map` for any ring homomorphism), so it is the Lagrange
  interpolation of these values.
* `ratBits_eval_le`: `bits(p(t)) ≤ 2 bits(p) + deg p · size t + 3`; with `2r ≤ encLen`
  (`two_r_le`) this gives `encLen(𝓘_t) ≤ n0^{2c+2C+3}` (instances with `n0 ≤ 1` have `r = 0`).
* `logb_le_tau`, `tau_le_tauHat`: `log₂(S+1) ≤ 20(τ(S)+1) ≤ 20(τ̂(S)+1)`, giving `K₀ = 20(C+1)`.
-/
import PaperII.Spec.Batch1

namespace PaperII.Batch1.Proofs.PolyAux

open Polynomial PaperII

lemma abs_num_eq (q : ℚ) : ((q.num.natAbs : ℕ) : ℚ) = |q| * q.den := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]

lemma abs_le_num (q : ℚ) : |q| ≤ ((q.num.natAbs : ℕ) : ℚ) := by
  rw [abs_num_eq]
  have : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  nlinarith [abs_nonneg q]

lemma den_sum_dvd {ι : Type} (s : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ s, f i).den ∣ ∏ i ∈ s, (f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (Rat.add_den_dvd _ _).trans (mul_dvd_mul_left _ ih)

lemma den_mul_natPow (q : ℚ) (t i : ℕ) : (q * (t : ℚ) ^ i).den ∣ q.den := by
  have := Rat.mul_den_dvd q ((t ^ i : ℕ) : ℚ)
  rw [Rat.den_natCast, mul_one] at this
  simpa using this

/-- Bit length of a value of a rational polynomial at a natural number. -/
lemma ratBits_eval_le (p : ℚ[X]) (t : ℕ) :
    ratBits (p.eval (t : ℚ)) ≤ 2 * polyBits p + p.natDegree * Nat.size t + 3 := by
  set D := p.natDegree
  set s := Finset.range (D + 1)
  set Sd := ∑ i ∈ s, Nat.size (p.coeff i).den
  set Sn := ∑ i ∈ s, Nat.size (p.coeff i).num.natAbs
  have hP : polyBits p = Sn + (D + 1) + Sd := by
    unfold polyBits ratBits intBits
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rfl
  set v := p.eval (t : ℚ)
  have hv : v = ∑ i ∈ s, p.coeff i * (t : ℚ) ^ i := eval_eq_sum_range _
  -- denominator
  have hden : v.den ≤ 2 ^ Sd := by
    have h1 : v.den ∣ ∏ i ∈ s, (p.coeff i).den := by
      rw [hv]
      refine (den_sum_dvd _ _).trans (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => den_mul_natPow _ _ _)
    have h2 : ∏ i ∈ s, (p.coeff i).den ≤ 2 ^ Sd := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ => (Nat.lt_size_self _).le
    exact (Nat.le_of_dvd (Finset.prod_pos fun i _ => (p.coeff i).den_pos) h1).trans h2
  -- absolute value
  have hst : (t : ℚ) ≤ 2 ^ Nat.size t := by exact_mod_cast (Nat.lt_size_self t).le
  have habs : |v| ≤ (D + 1 : ℚ) * (2 ^ Sn * 2 ^ (D * Nat.size t)) := by
    rw [hv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ s, |p.coeff i * (t : ℚ) ^ i| ≤ 2 ^ Sn * 2 ^ (D * Nat.size t) := by
      intro i hi
      have hiD : i ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [abs_mul, abs_pow, Nat.abs_cast]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · refine (abs_le_num _).trans ?_
        have h1 : ((p.coeff i).num.natAbs : ℚ) ≤ 2 ^ Nat.size (p.coeff i).num.natAbs := by
          exact_mod_cast (Nat.lt_size_self _).le
        have h2 : Nat.size (p.coeff i).num.natAbs ≤ Sn :=
          Finset.single_le_sum (f := fun i => Nat.size (p.coeff i).num.natAbs)
            (fun _ _ => Nat.zero_le _) hi
        exact h1.trans (pow_le_pow_right₀ (by norm_num) h2)
      · calc (t : ℚ) ^ i ≤ (2 ^ Nat.size t) ^ i := pow_le_pow_left₀ (Nat.cast_nonneg _) hst _
          _ ≤ (2 ^ Nat.size t) ^ D := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hiD
          _ = 2 ^ (D * Nat.size t) := by rw [← pow_mul, mul_comm]
    refine (Finset.sum_le_sum this).trans ?_
    simp [s]
  have hD1 : (D + 1 : ℚ) ≤ 2 ^ D := by exact_mod_cast Nat.lt_two_pow_self
  have hnum : (v.num.natAbs : ℚ) ≤ 2 ^ (D + Sn + D * Nat.size t + Sd) := by
    rw [abs_num_eq]
    have hden' : (v.den : ℚ) ≤ 2 ^ Sd := by exact_mod_cast hden
    calc |v| * v.den ≤ ((D + 1 : ℚ) * (2 ^ Sn * 2 ^ (D * Nat.size t))) * 2 ^ Sd :=
          mul_le_mul habs hden' (by positivity) (by positivity)
      _ ≤ (2 ^ D * (2 ^ Sn * 2 ^ (D * Nat.size t))) * 2 ^ Sd := by gcongr
      _ = 2 ^ (D + Sn + D * Nat.size t + Sd) := by rw [pow_add, pow_add, pow_add]; ring
  have hnum' : v.num.natAbs < 2 ^ (D + Sn + D * Nat.size t + Sd + 1) := by
    have : v.num.natAbs ≤ 2 ^ (D + Sn + D * Nat.size t + Sd) := by exact_mod_cast hnum
    exact this.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hs1 := Nat.size_le.2 hnum'
  have hs2 : Nat.size v.den ≤ Sd + 1 := Nat.size_le.2
    (hden.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  unfold ratBits intBits
  rw [hP]
  nlinarith


lemma size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

/-- Mapping the values by a ring homomorphism maps the partition function. -/
lemma Z_map {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (I : OrderInst R) :
    (OrderInst.map g I).Z = g I.Z := by
  unfold OrderInst.Z
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold OrderInst.weight
  rw [map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 2
  · refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp
  · simp only [OrderInst.map, List.map_map]
    rfl

lemma point_Z (I : OrderInst ℚ[X]) (t : ℕ) : (PolyValues.point I t).Z = I.Z.eval (t : ℚ) :=
  Z_map (Polynomial.evalRingHom (t : ℚ)) I

lemma mem_box {R : Type} (I : OrderInst R) (a : Fin I.n0 → ℤ) (ha : a ∈ I.assignments)
    (c : OrderConstraint I.n0 R) :
    (fun x : ↥c.scope => a x) ∈
      Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)) := by
  rw [Fintype.mem_piFinset]
  intro x
  exact (Fintype.mem_piFinset.1 ha) x

lemma natDegree_Z_le (I : OrderInst ℚ[X]) (D : ℕ) (hD : OrderInst.DegBound D I) :
    I.Z.natDegree ≤ I.r * D := by
  unfold OrderInst.Z
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  unfold OrderInst.weight
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (I.cmp.map fun (c : Comparison I.n0) => if c.holds a then (1 : ℚ[X]) else 0).prod.natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_list_prod_le _).trans ?_)
    refine le_of_eq (List.sum_eq_zero fun x hx => ?_)
    simp only [List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨c, _, rfl⟩ := hx
    split_ifs <;> simp
  rw [h1, zero_add]
  refine (Polynomial.natDegree_list_prod_le _).trans ?_
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ D fun x hx => ?_).trans ?_
  · simp only [List.mem_map, Function.comp] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact hD c hc _ (mem_box I a ha c)
  · simp [OrderInst.r]

lemma interp_eq (C : ℕ) (I : OrderInst ℚ[X]) (hD : OrderInst.DegBound (I.n0 ^ C) I) :
    I.Z = PolyValues.interp C I := by
  unfold PolyValues.interp
  refine Lagrange.eq_interpolate_of_eval_eq _ ?_ ?_ fun t _ => (point_Z I t).symm
  · intro x _ y _ h; simpa using h
  · rw [Finset.card_range]
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    have := natDegree_Z_le I _ hD
    unfold PolyValues.deg
    exact_mod_cast Nat.lt_succ_of_le this


lemma encLen_point (I : OrderInst ℚ[X]) (t : ℕ) :
    (PolyValues.point I t).encLen =
      OrderInst.encLenBy (fun p => ratBits (p.eval (t : ℚ))) I := by
  simp only [OrderInst.encLen, OrderInst.encLenBy, PolyValues.point, OrderInst.map, List.map_map,
    OrderInst.m0]
  rfl

lemma encLenBy_le_mul {R : Type} (b b' : R → ℕ) (K : ℕ) (hK : 1 ≤ K) (I : OrderInst R)
    (h : ∀ c ∈ I.further, ∀ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)),
      b' (c.f a) ≤ K * b (c.f a)) :
    OrderInst.encLenBy b' I ≤ K * OrderInst.encLenBy b I := by
  unfold OrderInst.encLenBy
  have hl : (I.further.map fun (c : OrderConstraint I.n0 R) => c.scope.card * (Nat.size I.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)), b' (c.f a)).sum ≤
      K * (I.further.map fun (c : OrderConstraint I.n0 R) => c.scope.card * (Nat.size I.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)), b (c.f a)).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun c hc => ?_
    rw [Nat.mul_add K, Finset.mul_sum]
    exact add_le_add (Nat.le_mul_of_pos_left _ hK) (Finset.sum_le_sum fun a ha => h c hc a ha)
  have h3 : ∀ x : ℕ, x ≤ K * x := fun x => Nat.le_mul_of_pos_left _ hK
  have := h3 (I.n0 + (∑ x, (Nat.size (I.lo x) + Nat.size (I.hi x))) + I.m0 * (Nat.size I.n0 + 2))
  nlinarith

lemma encLenBy_nil {R : Type} (b b' : R → ℕ) (I : OrderInst R) (h : I.further = []) :
    OrderInst.encLenBy b I = OrderInst.encLenBy b' I := by
  unfold OrderInst.encLenBy
  simp [h]

lemma encLenBy_n0_zero {R : Type} (b : R → ℕ) (I : OrderInst R) (h : I.further = [])
    (h0 : I.n0 = 0) : OrderInst.encLenBy b I = 2 * I.m0 := by
  unfold OrderInst.encLenBy
  have : IsEmpty (Fin I.n0) := by rw [h0]; infer_instance
  simp [h, h0, mul_comm]

lemma two_le_ratBits (q : ℚ) : 1 ≤ ratBits q := by
  unfold ratBits intBits; omega

lemma two_le_polyBits (p : ℚ[X]) : 2 ≤ polyBits p := by
  unfold polyBits
  have h0 : ratBits (p.coeff 0) ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ratBits (p.coeff i) :=
    Finset.single_le_sum (f := fun i => ratBits (p.coeff i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.succ_pos _))
  have : 1 ≤ Nat.size (p.coeff 0).den := Nat.size_pos.2 (p.coeff 0).den_pos
  have h1 : 2 ≤ ratBits (p.coeff 0) := by unfold ratBits intBits; omega
  omega

lemma two_r_le (I : OrderInst ℚ[X]) : 2 * I.r ≤ OrderInst.encLenBy polyBits I := by
  unfold OrderInst.encLenBy OrderInst.r
  have : 2 * I.further.length ≤ (I.further.map fun (c : OrderConstraint I.n0 ℚ[X]) =>
      c.scope.card * (Nat.size I.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)),
        polyBits (c.f a)).sum := by
    have := List.length_nsmul_le_sum (I.further.map fun (c : OrderConstraint I.n0 ℚ[X]) =>
      c.scope.card * (Nat.size I.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)),
        polyBits (c.f a)) 2 (by
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨c, _, rfl⟩ := hy
      rcases c.scope.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · have : IsEmpty ↥c.scope := by rw [he]; infer_instance
        have hne : (Fintype.piFinset (fun x : ↥c.scope =>
            Finset.Icc (I.lo x : ℤ) (I.hi x))).Nonempty :=
          Fintype.piFinset_nonempty.2 fun x => isEmptyElim x
        obtain ⟨a, ha⟩ := hne
        have := Finset.single_le_sum (f := fun a => polyBits (c.f a)) (fun _ _ => Nat.zero_le _) ha
        have := two_le_polyBits (c.f a)
        omega
      · have h1 : 1 ≤ c.scope.card := Finset.card_pos.2 ⟨x, hx⟩
        have h2 : 1 ≤ Nat.size I.n0 := Nat.size_pos.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)
        have : 2 ≤ c.scope.card * (Nat.size I.n0 + 1) := by nlinarith
        omega)
    simpa [mul_comm] using this
  omega


lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [this, pow_succ 2 n]
    have : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    omega

lemma sq_le_two_pow_add (n : ℕ) : n ^ 2 ≤ 2 ^ n + 16 := by
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num
  · have := sq_le_two_pow n h; omega

lemma logb_le_nat {x : ℝ} {k : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ k) : Real.logb 2 x ≤ k := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast]; exact h

lemma tau_le_tauHat (S : ℕ) : tau S ≤ tauHat S := by
  have hl : 1 ≤ lam S := Nat.clog_pos (by norm_num)
    (by have : 1 ≤ ell S := Nat.clog_pos (by norm_num) (by omega); omega)
  have hA : 1 ≤ Real.logb 2 (2 * (lam S : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ lam S := by exact_mod_cast hl
    simp; linarith
  have h0 : 0 ≤ tauHat S := by unfold tauHat; positivity
  exact div_le_self h0 hA

lemma logb_le_tau (S : ℕ) : Real.logb 2 ((S : ℝ) + 1) ≤ 20 * (tau S + 1) := by
  have hl1 : 1 ≤ ell S := Nat.clog_pos (by norm_num) (by omega)
  have hm1 : 1 ≤ lam S := Nat.clog_pos (by norm_num) (by omega)
  have h2l : 2 ^ ell S < 2 * S + 4 := by
    have := Nat.pow_pred_clog_lt_self 2 (show 1 < S + 2 by omega)
    have e : 2 ^ ell S = 2 * 2 ^ (ell S).pred := by
      rw [← pow_succ']; congr 1
    unfold ell at e ⊢; omega
  have hsq : ((ell S : ℝ)) ^ 2 ≤ 20 * ((S : ℝ) + ell S) := by
    have := sq_le_two_pow_add (ell S)
    have : (ell S) ^ 2 ≤ 20 * (S + ell S) := by omega
    exact_mod_cast this
  have hlog : Real.logb 2 ((S : ℝ) + 1) ≤ ell S :=
    logb_le_nat (by positivity) (by
      have := Nat.le_pow_clog (show 1 < 2 by norm_num) (S + 2)
      have : (S : ℝ) + 2 ≤ 2 ^ ell S := by unfold ell; exact_mod_cast this
      linarith)
  have hA : Real.logb 2 (2 * (lam S : ℝ)) ≤ lam S :=
    logb_le_nat (by have : (1:ℝ) ≤ lam S := by exact_mod_cast hm1
                    positivity) (by
      have h : 2 * lam S ≤ 2 ^ lam S := by
        have := @Nat.lt_two_pow_self (lam S - 1)
        have e : 2 ^ lam S = 2 * 2 ^ (lam S - 1) := by rw [← pow_succ']; congr 1
        omega
      exact_mod_cast h)
  have hA1 : 1 ≤ Real.logb 2 (2 * (lam S : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ lam S := by exact_mod_cast hm1
    simp; linarith
  have hm1r : (1 : ℝ) ≤ lam S := by exact_mod_cast hm1
  have hl1r : (1 : ℝ) ≤ ell S := by exact_mod_cast hl1
  have hsqrt : Real.sqrt (ell S) ≤ ell S := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsqpos : 0 < Real.sqrt (ell S) := Real.sqrt_pos.2 (by linarith)
  have htau : (S : ℝ) / ell S ≤ tau S := by
    unfold tau tauHat
    rw [div_div, le_div_iff₀ (by positivity)]
    have h1 : (S : ℝ) / ell S * (Real.sqrt (ell S) * Real.logb 2 (2 * (lam S : ℝ))) ≤
        (S : ℝ) / Real.sqrt (ell S) * (Real.sqrt (ell S) * (lam S : ℝ) ^ 2) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact div_le_div_of_nonneg_left (by positivity) hsqpos hsqrt
      · apply mul_le_mul_of_nonneg_left _ hsqpos.le; nlinarith
    refine h1.trans (le_of_eq ?_)
    field_simp
  have hl : (ell S : ℝ) ≤ 20 * ((S : ℝ) / ell S + 1) := by
    rw [show 20 * ((S : ℝ) / ell S + 1) = (20 * S + 20 * ell S) / ell S by field_simp]
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith


lemma deg_succ_le (C : ℕ) (I : OrderInst ℚ[X]) (S : ℕ) (hS : I.n0 + I.r ≤ S) :
    PolyValues.deg C I + 1 ≤ (S + 1) ^ (C + 1) := by
  unfold PolyValues.deg
  have h1 : I.n0 ^ C ≤ (S + 1) ^ C := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ (S + 1) ^ C := Nat.one_le_pow _ _ (by omega)
  have h3 : I.r ≤ S := by omega
  rw [pow_succ]
  nlinarith

lemma logb_deg_le (C : ℕ) (I : OrderInst ℚ[X]) (S : ℕ) (hS : I.n0 + I.r ≤ S) :
    Real.logb 2 ((PolyValues.deg C I : ℝ) + 1) ≤ (C + 1) * Real.logb 2 ((S : ℝ) + 1) := by
  have h := deg_succ_le C I S hS
  have h' : (PolyValues.deg C I : ℝ) + 1 ≤ ((S : ℝ) + 1) ^ (C + 1) := by exact_mod_cast h
  calc Real.logb 2 ((PolyValues.deg C I : ℝ) + 1)
      ≤ Real.logb 2 (((S : ℝ) + 1) ^ (C + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) h'
    _ = (C + 1) * Real.logb 2 ((S : ℝ) + 1) := by
        rw [Real.logb_pow]; push_cast; ring

end PaperII.Batch1.Proofs.PolyAux

namespace PaperII.Batch1.Proofs

open Polynomial PolyAux

/-- **lem:polynomial-values**, reduction (Tier R). Does not depend on `TandonHyp`. -/
theorem lemPolynomialValuesR : LemPolynomialValuesR := by
  intro B C c hB hC
  refine ⟨2 * c + 2 * C + 3, 20 * (C + 1), by positivity, fun I hcls hdeg henc => ?_⟩
  set E := OrderInst.encLenBy polyBits I with hE
  have hr := two_r_le I
  have hC0 : (0 : ℕ) ^ C = 0 := zero_pow (by omega)
  -- the degree bound
  have hdegle : PolyValues.deg C I ≤ I.n0 ^ (2 * c + 2 * C + 3) := by
    unfold PolyValues.deg
    rcases Nat.eq_zero_or_pos I.n0 with h0 | h0
    · rw [h0, hC0]; simp
    · have : I.r ≤ I.n0 ^ c := by omega
      calc I.r * I.n0 ^ C ≤ I.n0 ^ c * I.n0 ^ C := Nat.mul_le_mul_right _ this
        _ = I.n0 ^ (c + C) := by rw [pow_add]
        _ ≤ _ := Nat.pow_le_pow_right h0 (by omega)
  refine ⟨interp_eq C I hdeg, fun t ht => ⟨⟨hcls.1, fun c' hc' => ?_⟩, ?_, rfl, ?_, ?_,
    point_Z I t⟩, hdegle, ?_, ?_⟩
  · -- class membership of `𝓘_t`
    obtain ⟨c0, hc0, he⟩ := List.mem_map.1 hc'
    rw [← he]
    exact hcls.2 c0 hc0
  · -- encoding length of `𝓘_t`
    rw [encLen_point]
    rcases le_or_gt 2 I.n0 with hn | hn
    · set Kn := 5 + I.n0 ^ C * PolyValues.deg C I
      have hstep : OrderInst.encLenBy (fun p => ratBits (p.eval (t : ℚ))) I ≤ Kn * E := by
        refine encLenBy_le_mul _ _ Kn (by omega) I fun c' hc' a ha => ?_
        have h1 := ratBits_eval_le (c'.f a) t
        have h2 := hdeg c' hc' a ha
        have h3 : Nat.size t ≤ PolyValues.deg C I := (size_le_self t).trans ht
        have h4 := two_le_polyBits (c'.f a)
        have h5 : (c'.f a).natDegree * Nat.size t ≤ I.n0 ^ C * PolyValues.deg C I :=
          Nat.mul_le_mul h2 h3
        have h6 : I.n0 ^ C * PolyValues.deg C I ≤ I.n0 ^ C * PolyValues.deg C I * polyBits (c'.f a) :=
          Nat.le_mul_of_pos_right _ (by omega)
        calc ratBits ((c'.f a).eval (t : ℚ)) ≤ 2 * polyBits (c'.f a) + I.n0 ^ C * PolyValues.deg C I + 3 := by omega
          _ ≤ Kn * polyBits (c'.f a) := by
            simp only [Kn, add_mul]; nlinarith
      have hdeg' : PolyValues.deg C I ≤ I.n0 ^ (c + C) := by
        unfold PolyValues.deg
        have : I.r ≤ I.n0 ^ c := by omega
        calc I.r * I.n0 ^ C ≤ I.n0 ^ c * I.n0 ^ C := Nat.mul_le_mul_right _ this
          _ = I.n0 ^ (c + C) := by rw [pow_add]
      have hK : Kn ≤ 5 + I.n0 ^ (c + 2 * C) := by
        have := Nat.mul_le_mul_left (I.n0 ^ C) hdeg'
        rw [← pow_add] at this
        simp only [Kn]; rw [show c + 2 * C = C + (c + C) by ring]; omega
      have hx : 1 ≤ I.n0 ^ (c + 2 * C) := Nat.one_le_pow _ _ (by omega)
      have h8 : 8 ≤ I.n0 ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ I.n0 ^ 3 := Nat.pow_le_pow_left hn 3
      calc OrderInst.encLenBy (fun p => ratBits (p.eval (t : ℚ))) I ≤ Kn * E := hstep
        _ ≤ (5 + I.n0 ^ (c + 2 * C)) * I.n0 ^ c := Nat.mul_le_mul hK henc
        _ ≤ (I.n0 ^ 3 * I.n0 ^ (c + 2 * C)) * I.n0 ^ c := by
            apply Nat.mul_le_mul_right; nlinarith
        _ = I.n0 ^ (2 * c + 2 * C + 3) := by rw [← pow_add, ← pow_add]; ring_nf
    · have h01 : I.n0 = 0 ∨ I.n0 = 1 := by omega
      have hp1 : (0 : ℕ) ^ c ≤ 1 := by cases c <;> simp
      have hE1 : E ≤ 1 := by
        refine henc.trans ?_
        rcases h01 with h | h <;> rw [h]
        · exact hp1
        · simp
      have hr0 : I.further = [] := by
        have : I.r = 0 := by omega
        exact List.length_eq_zero_iff.1 this
      rw [encLenBy_nil _ polyBits I hr0]
      rcases h01 with h | h
      · have := encLenBy_n0_zero polyBits I hr0 h
        rw [← hE] at this ⊢
        have : E = 0 := by omega
        rw [this]; exact Nat.zero_le _
      · rw [h, one_pow]; exact hE1
  · simp [PolyValues.point, OrderInst.map, OrderInst.m0]
  · simp [PolyValues.point, OrderInst.map, OrderInst.r]
  · -- log bound, first exponent
    refine (logb_deg_le C I (I.n0 + I.r) le_rfl).trans ?_
    have h1 := logb_le_tau (I.n0 + I.r)
    have h2 := tau_le_tauHat (I.n0 + I.r)
    push_cast at h1 h2 ⊢
    have hC1 : (0 : ℝ) ≤ C + 1 := by positivity
    nlinarith
  · -- log bound, second exponent
    refine (logb_deg_le C I (I.n0 + I.m0 + I.r) (by omega)).trans ?_
    have h1 := logb_le_tau (I.n0 + I.m0 + I.r)
    push_cast at h1 ⊢
    have hC1 : (0 : ℝ) ≤ C + 1 := by positivity
    nlinarith

end PaperII.Batch1.Proofs

#print axioms PaperII.Batch1.Proofs.lemPolynomialValuesR
