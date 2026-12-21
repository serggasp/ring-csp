module

public import RingCSP.Group3W.WMachDefs

@[expose] public section

namespace RingCSP.Group3W

open RingCSPSpecGroup3

private def FinalVal_g (a : ℕ) : ℕ := (RingCSPSpecUniform.encNat a).length

private theorem FinalVal_g_eq (a : ℕ) : FinalVal_g a = 2 * a.size + 1 := by
  simp [FinalVal_g, RingCSPSpecUniform.encNat, List.length_flatMap, Nat.size_eq_bits_len]
  ring

private theorem FinalVal_succ_le (a : ℕ) : a + 1 ≤ 2 ^ FinalVal_g a := by
  have h1 := Nat.lt_size_self a
  have h2 : 2 ^ a.size ≤ 2 ^ FinalVal_g a :=
    Nat.pow_le_pow_right (by norm_num) (by rw [FinalVal_g_eq]; omega)
  omega

private theorem FinalVal_len_append (l₁ l₂ : List ℕ) :
    (RingCSPSpecUniform.encNats (l₁ ++ l₂)).length =
      (RingCSPSpecUniform.encNats l₁).length + (RingCSPSpecUniform.encNats l₂).length := by
  simp [RingCSPSpecUniform.encNats]

private theorem FinalVal_len_cons (a : ℕ) (l : List ℕ) :
    (RingCSPSpecUniform.encNats (a :: l)).length = FinalVal_g a + (RingCSPSpecUniform.encNats l).length := by
  simp [RingCSPSpecUniform.encNats, FinalVal_g]

private theorem FinalVal_len_flatten (L : List (List ℕ)) :
    (RingCSPSpecUniform.encNats L.flatten).length =
      (L.map fun l => (RingCSPSpecUniform.encNats l).length).sum := by
  induction L with
  | nil => simp [RingCSPSpecUniform.encNats]
  | cons l L ih => simp [List.flatten_cons, FinalVal_len_append, ih]

private theorem FinalVal_len_replicate (n a : ℕ) :
    (RingCSPSpecUniform.encNats (List.replicate n a)).length = n * FinalVal_g a := by
  induction n with
  | zero => simp [RingCSPSpecUniform.encNats]
  | succ n ih => rw [List.replicate_succ, FinalVal_len_cons, ih]; ring

/-- `T_c := Σ_z g |z|`. -/
private def FinalVal_T (c : WConstr) : ℕ := (c.table.map fun z => FinalVal_g z.natAbs).sum

private theorem FinalVal_tab_bound (t : List ℤ) :
    (t.map fun z => z.natAbs).sum + 1 ≤ 2 ^ (t.map fun z => FinalVal_g z.natAbs).sum := by
  induction t with
  | nil => simp
  | cons z t ih =>
    simp only [List.map_cons, List.sum_cons, pow_add]
    have h := FinalVal_succ_le z.natAbs
    calc z.natAbs + (t.map fun z => z.natAbs).sum + 1
        ≤ (z.natAbs + 1) * ((t.map fun z => z.natAbs).sum + 1) := by
          generalize (t.map fun z => z.natAbs).sum = s
          nlinarith [Nat.zero_le (z.natAbs * s)]
      _ ≤ _ := Nat.mul_le_mul h ih

private theorem FinalVal_val_bound (c : WConstr) (φ : ℕ → Bool) :
    |c.val φ| ≤ 2 ^ FinalVal_T c := by
  have hT := FinalVal_tab_bound c.table
  have key : (c.val φ).natAbs ≤ (c.table.map fun z => z.natAbs).sum := by
    unfold WConstr.val
    rw [List.getD_eq_getElem?_getD]
    cases h : c.table[Nat.ofDigits 2 (c.scope.map fun x => if φ x then 1 else 0)]? with
    | none => simp
    | some z =>
      simp only [Option.getD_some]
      have hm : z ∈ c.table := List.mem_of_getElem? h
      exact List.le_sum_of_mem (List.mem_map_of_mem hm)
  rw [Int.abs_eq_natAbs]
  unfold FinalVal_T
  exact_mod_cast (show (c.val φ).natAbs ≤ 2 ^ (c.table.map fun z => FinalVal_g z.natAbs).sum by omega)

private theorem FinalVal_prod_bound (C : List WConstr) (φ : ℕ → Bool) :
    |(C.map fun c => c.val φ).prod| ≤ 2 ^ (C.map FinalVal_T).sum := by
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, abs_mul]
    exact mul_le_mul (FinalVal_val_bound c φ) ih (abs_nonneg _) (by positivity)

private theorem FinalVal_len_ge (I : WInst) :
    I.n + (I.C.map FinalVal_T).sum ≤ (RingCSPSpecUniform.encNats I.nats).length := by
  have hE : (I.C.map FinalVal_T).sum ≤ (RingCSPSpecUniform.encNats
      (I.C.map fun c => c.scope.length :: c.scope ++
        (c.table.map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten).flatten).length := by
    rw [FinalVal_len_flatten, List.map_map]
    apply List.sum_le_sum
    intro c _
    simp only [Function.comp, List.cons_append, FinalVal_len_cons, FinalVal_len_append,
      FinalVal_len_flatten, List.map_map]
    unfold FinalVal_T
    have : (c.table.map fun z => FinalVal_g z.natAbs).sum ≤
        (c.table.map ((fun l => (RingCSPSpecUniform.encNats l).length) ∘
          fun z => [if z < 0 then 1 else 0, z.natAbs])).sum := by
      apply List.sum_le_sum
      intro z _
      simp [RingCSPSpecUniform.encNats, FinalVal_g]
    omega
  have hA : I.n ≤ (RingCSPSpecUniform.encNats (List.replicate I.n 1)).length := by
    rw [FinalVal_len_replicate, FinalVal_g_eq]; nlinarith
  unfold WInst.nats
  simp only [FinalVal_len_append]
  omega

theorem Z_bound (I : WInst) : 2 * |I.Z| < 2 ^ (2 * (RingCSPSpecUniform.encNats I.nats).length + 2) := by
  classical
  set N := (RingCSPSpecUniform.encNats I.nats).length
  set T := (I.C.map FinalVal_T).sum
  have hlen := FinalVal_len_ge I
  have hZ : |I.Z| ≤ 2 ^ I.n * 2 ^ T := by
    unfold WInst.Z
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _φ : Fin I.n → Bool, (2 : ℤ) ^ T := by
          apply Finset.sum_le_sum
          intro φ _
          split_ifs
          · exact FinalVal_prod_bound _ _
          · simp
      _ = _ := by simp
  have h1 : (2 : ℤ) ^ I.n * 2 ^ T ≤ 2 ^ N := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hlen
  have h2 : (2 : ℤ) * 2 ^ N < 2 ^ (2 * N + 2) := by
    rw [← pow_succ']; exact pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

theorem liftZ_eq (M v : ℕ) (Z : ℤ) (hM : 0 < M) (hZ : 2 * |Z| < M)
    (hv : ((v : ℕ) : ZMod M) = ((Z : ℤ) : ZMod M)) : liftZ M v = Z := by
  have hv' : ((v : ℤ) : ZMod M) = ((Z : ℤ) : ZMod M) := by simpa using hv
  rw [ZMod.intCast_eq_intCast_iff'] at hv'
  have hr : (((v % M : ℕ)) : ℤ) = Z % M := by push_cast; exact hv'
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  unfold liftZ
  rcases le_or_gt 0 Z with h | h
  · rw [abs_of_nonneg h] at hZ
    have : Z % M = Z := Int.emod_eq_of_lt h (by omega)
    rw [this] at hr
    have : 2 * (v % M) < M := by omega
    simp only [this, ↓reduceIte, hr]
  · rw [abs_of_neg h] at hZ
    have : Z % M = Z + M := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this] at hr
    have : ¬ 2 * (v % M) < M := by omega
    simp only [this, ↓reduceIte, hr]; ring

end RingCSP.Group3W
