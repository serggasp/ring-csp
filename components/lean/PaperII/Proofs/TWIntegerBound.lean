/-
Proof of `TWIntegerBoundR` (thm:tandon-width, the bound (enc:integer)): under the normal form `NF`,
`|Z| ≤ #assignments · Π_y |Dom_y| · M^m` with `M = 2^{(n0+L+1)^c}`, `m ≤ L` wide constraints,
`#assignments ≤ (n0^C + 1)^{n0}` and `Π_y |Dom_y| ≤ 2^L`. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch5

namespace PaperII.Batch5
namespace TWIntegerBoundProof

open TW Real

lemma list_sum_eq {α : Type} (l : List α) (g : α → ℝ) :
    (l.map g).sum = ∑ k : Fin l.length, g (l.get k) := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn, List.sum_ofFn]; rfl

lemma abs_list_prod_le (l : List ℝ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ x ∈ l, |x| ≤ M) :
    |l.prod| ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy])) (abs_nonneg _) hM

lemma list_prod_01 (l : List ℚ) (h : ∀ x ∈ l, x = 0 ∨ x = 1) : l.prod = 0 ∨ l.prod = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    rcases h x (by simp) with hx | hx <;>
      rcases ih (fun y hy => h y (by simp [hy])) with hl | hl <;> simp [hx, hl]

variable (I : WideInst)

lemma weight_01 (hF : ∀ c ∈ I.ord.further, ∀ a, c.f a = 0 ∨ c.f a = 1) (a : Fin I.ord.n0 → ℤ) :
    I.ord.weight a = 0 ∨ I.ord.weight a = 1 := by
  unfold OrderInst.weight
  have h1 := list_prod_01 (I.ord.cmp.map fun c => if c.holds a then (1 : ℚ) else 0) (by
    intro x hx; obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx; split_ifs <;> simp)
  have h2 := list_prod_01 (I.ord.further.map fun c => c.f fun x => a x) (by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact hF c hc _)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

lemma logb_adom_ge (hA : ∀ y, 2 ≤ I.adom y) (y : Fin I.na) : 1 ≤ logb 2 (I.adom y) := by
  rw [← logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
  exact logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hA y)

lemma cwidth_ge (hA : ∀ y, 2 ≤ I.adom y) (c : WideConstraint I.ord.n0 I.na I.adom)
    (hc : c.iscope.Nonempty ∨ c.ascope.Nonempty) : 1 ≤ I.cwidth c := by
  unfold WideInst.cwidth
  have hs : 0 ≤ ∑ y ∈ c.ascope, logb 2 (I.adom y) :=
    Finset.sum_nonneg fun y _ => le_trans zero_le_one (logb_adom_ge I hA y)
  rcases hc with hc | ⟨y, hy⟩
  · have : (1 : ℝ) ≤ c.iscope.card := by exact_mod_cast hc.card_pos
    linarith
  · have h1 := Finset.single_le_sum (f := fun y => logb 2 (I.adom y))
      (fun y _ => le_trans zero_le_one (logb_adom_ge I hA y)) hy
    have h2 : (0 : ℝ) ≤ c.iscope.card := by positivity
    have h3 := logb_adom_ge I hA y
    linarith

lemma length_le (hA : ∀ y, 2 ≤ I.adom y)
    (hS : ∀ c ∈ I.wide, c.iscope.Nonempty ∨ c.ascope.Nonempty) :
    (I.wide.length : ℝ) ≤ I.totalWidth := by
  unfold WideInst.totalWidth
  rw [list_sum_eq]
  calc (I.wide.length : ℝ) = ∑ _k : Fin I.wide.length, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => cwidth_ge I hA _ (hS _ (List.get_mem _ _))

lemma sum_logb_le (hA : ∀ y, 2 ≤ I.adom y) (hY : ∀ y, ∃ c ∈ I.wide, y ∈ c.ascope) :
    ∑ y, logb 2 (I.adom y) ≤ I.totalWidth := by
  set g : Fin I.na → ℝ := fun y => logb 2 (I.adom y)
  have hg : ∀ y, 0 ≤ g y := fun y => le_trans zero_le_one (logb_adom_ge I hA y)
  unfold WideInst.totalWidth
  rw [list_sum_eq]
  calc ∑ y, g y ≤ ∑ y, ∑ k : Fin I.wide.length, if y ∈ (I.wide.get k).ascope then g y else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        obtain ⟨c, hc, hyc⟩ := hY y
        obtain ⟨k, rfl⟩ := List.get_of_mem hc
        have := Finset.single_le_sum (s := Finset.univ)
          (f := fun k : Fin I.wide.length => if y ∈ (I.wide.get k).ascope then g y else 0)
          (fun k _ => by split_ifs <;> simp [hg]) (Finset.mem_univ k)
        exact (le_of_eq (if_pos hyc).symm).trans this
    _ = ∑ k : Fin I.wide.length, ∑ y ∈ (I.wide.get k).ascope, g y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ k : Fin I.wide.length, I.cwidth (I.wide.get k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold WideInst.cwidth
        have : (0 : ℝ) ≤ (I.wide.get k).iscope.card := by positivity
        linarith

lemma card_B_le (hA : ∀ y, 2 ≤ I.adom y) (hY : ∀ y, ∃ c ∈ I.wide, y ∈ c.ascope) :
    (Fintype.card ((y : Fin I.na) → Fin (I.adom y)) : ℝ) ≤ (2 : ℝ) ^ I.totalWidth := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  push_cast
  have hpos : ∀ y, (0 : ℝ) < I.adom y := fun y => by
    have := hA y; exact_mod_cast (by omega : 0 < I.adom y)
  calc ∏ y, (I.adom y : ℝ) = ∏ y, (2 : ℝ) ^ logb 2 (I.adom y) :=
        Finset.prod_congr rfl fun y _ => (Real.rpow_logb (by norm_num) (by norm_num) (hpos y)).symm
    _ = (2 : ℝ) ^ ∑ y, logb 2 (I.adom y) := (Real.rpow_sum_of_pos (by norm_num) _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (sum_logb_le I hA hY)

lemma card_asg_le (C : ℕ) (hC : ∀ u, I.ord.hi u ≤ I.ord.n0 ^ C) :
    I.ord.assignments.card ≤ (I.ord.n0 ^ C + 1) ^ I.ord.n0 := by
  unfold OrderInst.assignments
  rw [Fintype.card_piFinset]
  calc ∏ x, (Finset.Icc (I.ord.lo x : ℤ) (I.ord.hi x)).card ≤ ∏ _x : Fin I.ord.n0, (I.ord.n0 ^ C + 1) := by
        refine Finset.prod_le_prod' fun x _ => ?_
        rw [Int.card_Icc]
        have := hC x
        omega
    _ = _ := by simp

lemma pow_bound (n0 C : ℕ) : (n0 ^ C + 1) ^ n0 ≤ 2 ^ (n0 * (C * n0 + 1)) := by
  have h1 : n0 ^ C ≤ 2 ^ (C * n0) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le C
  have h2 : n0 ^ C + 1 ≤ 2 ^ (C * n0 + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := C * n0); omega
  calc (n0 ^ C + 1) ^ n0 ≤ (2 ^ (C * n0 + 1)) ^ n0 := Nat.pow_le_pow_left h2 _
    _ = _ := by rw [← pow_mul, mul_comm]

/-- The final arithmetic. -/
lemma exponent_bound (C c : ℕ) (n0 : ℕ) (L : ℝ) (hL : L = 0 ∨ 1 ≤ L) :
    (n0 * (C * n0 + 1) : ℝ) + L + L * ((n0 : ℝ) + L + 1) ^ c ≤
      ((n0 : ℝ) + L + 1) ^ (c + C + 5) := by
  set T : ℝ := (n0 : ℝ) + L + 1 with hT
  have hL0 : 0 ≤ L := by rcases hL with h | h <;> linarith
  rcases Nat.eq_zero_or_pos n0 with hn | hn
  · rcases hL with hL | hL
    · subst hn; rw [hL]; simp only [CharP.cast_eq_zero, mul_zero, zero_mul, add_zero, zero_add]
      positivity
    · have hT2 : 2 ≤ T := by rw [hT]; subst hn; simp; linarith
      have hT1 : 1 ≤ T := by linarith
      subst hn
      simp only [CharP.cast_eq_zero, zero_mul, zero_add]
      have hLT : L ≤ T := by rw [hT]; simp
      have e1 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ hT1
      have a1 : L ≤ T * T ^ c := by nlinarith
      have a2 : L * T ^ c ≤ T * T ^ c := mul_le_mul_of_nonneg_right hLT (by positivity)
      have a3 : 2 * (T * T ^ c) ≤ T * (T * T ^ c) :=
        mul_le_mul_of_nonneg_right hT2 (by positivity)
      have a4 : T * (T * T ^ c) = T ^ (c + 2) := by ring
      have a5 : T ^ (c + 2) ≤ T ^ (c + C + 5) := pow_le_pow_right₀ hT1 (by omega)
      linarith
  · have hn1 : (1 : ℝ) ≤ n0 := by exact_mod_cast hn
    have hT2 : 2 ≤ T := by rw [hT]; linarith
    have hT1 : 1 ≤ T := by linarith
    have hnT : (n0 : ℝ) ≤ T := by rw [hT]; linarith
    have hLT : L ≤ T := by rw [hT]; linarith
    -- each term is at most `2^{C+1} T^{c+2}` and `3 · 2^{C+1} ≤ 2^{C+3} ≤ T^{C+3}`
    have hC2 : (C + 1 : ℝ) ≤ 2 ^ (C + 1) := by
      have := Nat.lt_two_pow_self (n := C + 1); exact_mod_cast this.le
    have hTC : (2 : ℝ) ^ (C + 3) ≤ T ^ (C + 3) := pow_le_pow_left₀ (by norm_num) hT2 _
    have e2 : T ^ 2 ≤ T ^ (c + 2) := pow_le_pow_right₀ hT1 (by omega)
    have e1 : T ≤ T ^ (c + 2) := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ _ := pow_le_pow_right₀ hT1 (by omega)
    have ec : T * T ^ c = T ^ (c + 1) := by ring
    have ec2 : T ^ (c + 1) ≤ T ^ (c + 2) := pow_le_pow_right₀ hT1 (by omega)
    have t1 : (n0 * (C * n0 + 1) : ℝ) ≤ (C + 1) * T ^ 2 := by
      have : (n0 * (C * n0 + 1) : ℝ) = C * n0 ^ 2 + n0 := by ring
      rw [this]
      have h0 : (C : ℝ) * n0 ^ 2 ≤ C * T ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hnT 2) (by positivity)
      nlinarith
    have t3 : L * T ^ c ≤ T ^ (c + 2) := by
      have := mul_le_mul_of_nonneg_right hLT (by positivity : (0:ℝ) ≤ T ^ c)
      linarith
    have hP : 0 ≤ T ^ (c + 2) := by positivity
    calc (n0 * (C * n0 + 1) : ℝ) + L + L * T ^ c
        ≤ (C + 1) * T ^ (c + 2) + T ^ (c + 2) + T ^ (c + 2) := by nlinarith
      _ ≤ (2 : ℝ) ^ (C + 3) * T ^ (c + 2) := by
          have : (C + 3 : ℝ) ≤ 2 ^ (C + 3) := by
            have := Nat.lt_two_pow_self (n := C + 3); exact_mod_cast this.le
          nlinarith
      _ ≤ T ^ (C + 3) * T ^ (c + 2) := mul_le_mul_of_nonneg_right hTC hP
      _ = T ^ (c + C + 5) := by rw [← pow_add]; ring_nf

theorem twIntegerBound : TWIntegerBoundR := by
  intro C c
  refine ⟨c + C + 5, fun I hNF hC hval => ?_⟩
  obtain ⟨hW, -, hA, hY, hS, -, hF, -⟩ := hNF
  set m := I.wide.length
  have hmL := length_le I hA hS
  have hL : I.totalWidth = 0 ∨ 1 ≤ I.totalWidth := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · left; unfold WideInst.totalWidth
      have : I.wide = [] := List.eq_nil_of_length_eq_zero h0
      simp [this]
    · right; have : (1 : ℝ) ≤ m := by exact_mod_cast h0
      linarith
  have hL0 : 0 ≤ I.totalWidth := by rcases hL with h | h <;> linarith
  set T : ℝ := (I.ord.n0 : ℝ) + I.totalWidth + 1 with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  set X : ℝ := T ^ (c : ℝ) with hX
  have hX0 : 0 ≤ X := Real.rpow_nonneg hT0 _
  set M : ℝ := (2 : ℝ) ^ X with hM
  have hM0 : 0 ≤ M := by positivity
  -- each term
  have hterm : ∀ a ∈ I.ord.assignments, ∀ b : (y : Fin I.na) → Fin (I.adom y),
      |((I.ord.weight a * I.wideWeight a b : ℚ) : ℝ)| ≤ M ^ m := by
    intro a ha b
    have hw : |((I.ord.weight a : ℚ) : ℝ)| ≤ 1 := by
      rcases weight_01 I hF a with h | h <;> simp [h]
    have hww : |((I.wideWeight a b : ℚ) : ℝ)| ≤ M ^ m := by
      unfold WideInst.wideWeight
      rw [Rat.cast_list_prod, List.map_map]
      have := abs_list_prod_le (I.wide.map ((Rat.cast : ℚ → ℝ) ∘
        fun c : WideConstraint I.ord.n0 I.na I.adom => c.f (fun x => a x) (fun y => b y))) M hM0 (by
          intro x hx
          obtain ⟨cc, hcc, rfl⟩ := List.mem_map.mp hx
          refine hval cc hcc _ _ fun u => ?_
          have hu := Fintype.mem_piFinset.mp ha u.1
          rw [Finset.mem_Icc] at hu
          have := hW cc hcc u.1 u.2
          rw [this.1, this.2] at hu
          push_cast at hu
          omega)
      simpa using this
    rw [Rat.cast_mul, abs_mul]
    calc |((I.ord.weight a : ℚ) : ℝ)| * |((I.wideWeight a b : ℚ) : ℝ)| ≤ 1 * M ^ m :=
          mul_le_mul hw hww (abs_nonneg _) zero_le_one
      _ = M ^ m := one_mul _
  have hZ : |(I.Z : ℝ)| ≤ (I.ord.assignments.card : ℝ) *
      (Fintype.card ((y : Fin I.na) → Fin (I.adom y)) : ℝ) * M ^ m := by
    unfold WideInst.Z
    push_cast
    calc |∑ a ∈ I.ord.assignments, ∑ b : (y : Fin I.na) → Fin (I.adom y),
          ((I.ord.weight a : ℚ) : ℝ) * ((I.wideWeight a b : ℚ) : ℝ)|
        ≤ ∑ a ∈ I.ord.assignments, ∑ b : (y : Fin I.na) → Fin (I.adom y),
          |((I.ord.weight a : ℚ) : ℝ) * ((I.wideWeight a b : ℚ) : ℝ)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a ∈ I.ord.assignments, ∑ _b : (y : Fin I.na) → Fin (I.adom y), M ^ m :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b _ => by
            have := hterm a ha b; push_cast at this; exact this
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- the three factors
  have h1 : (I.ord.assignments.card : ℝ) ≤
      (2 : ℝ) ^ ((I.ord.n0 * (C * I.ord.n0 + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (card_asg_le I C hC).trans (pow_bound _ _)
  have h2 := card_B_le I hA hY
  have h3 : M ^ m ≤ (2 : ℝ) ^ (I.totalWidth * X) := by
    rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmL hX0
  have hprod : (I.ord.assignments.card : ℝ) *
      (Fintype.card ((y : Fin I.na) → Fin (I.adom y)) : ℝ) * M ^ m ≤
      (2 : ℝ) ^ (((I.ord.n0 * (C * I.ord.n0 + 1) : ℕ) : ℝ) + I.totalWidth +
        I.totalWidth * X) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
      (by positivity)
  refine hZ.trans (hprod.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
  have := exponent_bound C c I.ord.n0 I.totalWidth hL
  rw [hX, Real.rpow_natCast, Real.rpow_natCast]
  push_cast
  push_cast at this
  linarith

end TWIntegerBoundProof

theorem twIntegerBoundR : TWIntegerBoundR := TWIntegerBoundProof.twIntegerBound

end PaperII.Batch5

#print axioms PaperII.Batch5.twIntegerBoundR
