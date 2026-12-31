/-
Proof of `lem:size-cost` (i) and (ii) (`PaperII.Batch1.LemSizeCostI`, `LemSizeCostII`), following
the paper. (i): at `φ` the further constraints multiply to `j^{|W_φ|} j'^{κ(W_φ)}`
(`psi_inst`), and `Σ_{j,j'} γ^{s,h}_{j,j'} j^{s'} j'^{h'} = 1[s' = s, h' = h]` for `s' ≤ N`,
`h' ≤ N^{C+1}` by `(ν)(j^s) = 1` for the inverse Vandermonde matrix (`nu_sum`, `gamma_sum`).
(ii): structural facts about `SizeCost.inst`; the new values `j j'^{κ}` have fewer than
`(N+1) + (N^{C+1}+1) N^C` bits, which gives the encoding bound with `d = 2C + 6`.
The time clause `LemSizeCostGammaTime` (tier T) is not proved here. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch1

namespace PaperII.Batch1.SizeCostProof

open RingCSPSpec SizeCost

variable (I : Inst ℚ) {k : ℕ} (w : Fin k → Fin I.S.n) (θ : Fin k → Fin 2) (κ : Fin k → ℕ)

lemma inst_f_old (j j' : ℤ) (φ : I.S.FullAssign) (i : Fin I.S.m) :
    (inst I w θ κ j j').f (Fin.castAdd k i) (fun x => φ x.1) = I.f i (fun x => φ x.1) := by
  simp [inst, Fin.castAdd]

lemma inst_f_new' (j j' : ℤ) (φ : I.S.FullAssign) (c : Fin (I.S.m + k)) (hc : ¬ (c : ℕ) < I.S.m) :
    (inst I w θ κ j j').f c (fun x => φ x.1) =
      if ((φ (w (idx I c hc)) : Fin _) : ℕ) = (θ (idx I c hc) : ℕ) then
        (j : ℚ) * (j' : ℚ) ^ κ (idx I c hc) else 1 := by
  simp [inst, hc]

lemma inst_f_new (j j' : ℤ) (φ : I.S.FullAssign) (i : Fin k) :
    (inst I w θ κ j j').f (Fin.natAdd I.S.m i) (fun x => φ x.1) =
      if ((φ (w i) : Fin _) : ℕ) = (θ i : ℕ) then (j : ℚ) * (j' : ℚ) ^ κ i else 1 := by
  have hc : ¬ ((Fin.natAdd I.S.m i : Fin (I.S.m + k)) : ℕ) < I.S.m := by simp [Fin.natAdd]
  have h : idx I (Fin.natAdd I.S.m i) hc = i := Fin.ext (by simp [idx])
  rw [inst_f_new' I w θ κ j j' φ _ hc, h]

/-- At `φ`, the further constraints have the product `j^{|W_φ|} j'^{κ(W_φ)}`. -/
lemma psi_inst {R : Type} [CommRing R] [Algebra ℚ R] (μ : I.S.FullAssign → R) (j j' : ℤ) :
    Psi (inst I w θ κ j j') μ = ∑ φ : I.S.FullAssign, μ φ * algebraMap ℚ R
      ((∏ c : Fin I.S.m, I.f c (fun x => φ x.1)) *
        ((j : ℚ) ^ (Wset I w θ φ).card * (j' : ℚ) ^ (∑ i ∈ Wset I w θ φ, κ i))) := by
  show ∑ φ : I.S.FullAssign, μ φ * ∏ c : Fin (I.S.m + k),
    algebraMap ℚ R ((inst I w θ κ j j').f c (fun x => φ x.1)) = _
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← map_prod]
  congr 2
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => inst_f_old I w θ κ j j' φ i
  refine (Finset.prod_congr rfl fun i _ => inst_f_new I w θ κ j j' φ i).trans ?_
  unfold Wset
  rw [← Finset.prod_const, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    Finset.prod_filter]

/-- `Σ_{j ∈ [D+1]} ν_{s,j} j^{s'} = 1[s = s']` for `s, s' ≤ D` (`(ν) (j^s) = 1`). -/
lemma nu_sum (D s s' : ℕ) (hs : s ≤ D) (hs' : s' ≤ D) :
    ∑ j ∈ Finset.Icc 1 (D + 1), nu D s j * (j : ℚ) ^ s' = if s = s' then 1 else 0 := by
  set V := Matrix.vandermonde (fun i : Fin (D + 1) => (i : ℚ) + 1)
  have hinj : Function.Injective (fun i : Fin (D + 1) => (i : ℚ) + 1) := by
    intro a b h; simp only [add_left_inj, Nat.cast_inj] at h; exact Fin.ext h
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have hVV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet
  have e := congrFun (congrFun hVV ⟨s, by omega⟩) ⟨s', by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [V, Matrix.vandermonde_apply, Fin.mk.injEq] at e
  rw [← e, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show D + 1 + 1 - 1 = D + 1 by omega, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have h1 : s ≤ D ∧ 1 ≤ 1 + (i : ℕ) ∧ 1 + (i : ℕ) ≤ D + 1 := ⟨hs, by omega, by omega⟩
  simp only [nu, h1, and_self, ↓reduceDIte]
  have hidx : (⟨1 + (i : ℕ) - 1, by omega⟩ : Fin (D + 1)) = i := Fin.ext (by simp)
  rw [hidx]
  push_cast; ring_nf

/-- Interpolation on the grid: `Σ_{j,j'} γ^{s₀,h₀}_{j,j'} j^s j'^h = 1[s = s₀, h = h₀]` for
`s ≤ N`, `h ≤ N^{C+1}`. -/
lemma gamma_sum (N C : ℕ) (s0 h0 : ℤ) (s h : ℕ) (hs : s ≤ N) (hh : h ≤ N ^ (C + 1)) :
    ∑ j ∈ Finset.Icc 1 (N + 1), ∑ j' ∈ Finset.Icc 1 (N ^ (C + 1) + 1),
      gamma N C s0 h0 j j' * ((j : ℚ) ^ s * (j' : ℚ) ^ h) =
      if (s : ℤ) = s0 ∧ (h : ℤ) = h0 then 1 else 0 := by
  unfold gamma
  have hh' : (h : ℤ) ≤ (N : ℤ) ^ (C + 1) := by exact_mod_cast hh
  split_ifs with hr hc hc
  · have e : ∀ j j' : ℕ, nu N s0.toNat j * nu (N ^ (C + 1)) h0.toNat j' * ((j : ℚ) ^ s * (j' : ℚ) ^ h)
        = (nu N s0.toNat j * (j : ℚ) ^ s) * (nu (N ^ (C + 1)) h0.toNat j' * (j' : ℚ) ^ h) :=
      fun _ _ => by ring
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : s0.toNat ≤ N := by omega
    have h2 : h0.toNat ≤ N ^ (C + 1) := by
      have : (h0.toNat : ℤ) ≤ ((N ^ (C + 1) : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    rw [nu_sum N _ s h1 hs, nu_sum _ _ h h2 hh]
    have e1 : s0.toNat = s := by omega
    have e2 : h0.toNat = h := by omega
    simp [e1, e2]
  · have h1 : s0.toNat ≤ N := by omega
    have h2 : h0.toNat ≤ N ^ (C + 1) := by
      have : (h0.toNat : ℤ) ≤ ((N ^ (C + 1) : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    have e : ∀ j j' : ℕ, nu N s0.toNat j * nu (N ^ (C + 1)) h0.toNat j' * ((j : ℚ) ^ s * (j' : ℚ) ^ h)
        = (nu N s0.toNat j * (j : ℚ) ^ s) * (nu (N ^ (C + 1)) h0.toNat j' * (j' : ℚ) ^ h) :=
      fun _ _ => by ring
    simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [nu_sum N _ s h1 hs, nu_sum _ _ h h2 hh]
    by_cases ha : s0.toNat = s
    · have e2 : h0.toNat ≠ h := by omega
      simp [ha, e2]
    · simp [ha]
  · exfalso; apply hr; omega
  · simp

lemma card_Wset_le (φ : I.S.FullAssign) : (Wset I w θ φ).card ≤ k :=
  (Finset.card_le_univ _).trans (by simp)

lemma cost_Wset_le (N C : ℕ) (hk : k ≤ N) (hκ : ∀ i, κ i ≤ N ^ C) (φ : I.S.FullAssign) :
    ∑ i ∈ Wset I w θ φ, κ i ≤ N ^ (C + 1) := by
  calc ∑ i ∈ Wset I w θ φ, κ i ≤ ∑ _i ∈ Wset I w θ φ, N ^ C := Finset.sum_le_sum fun i _ => hκ i
    _ = (Wset I w θ φ).card * N ^ C := by simp
    _ ≤ N * N ^ C := Nat.mul_le_mul_right _ ((card_Wset_le I w θ φ).trans hk)
    _ = N ^ (C + 1) := by ring

/-! ### Part (ii) -/

lemma scope_old (i : Fin I.S.m) : (shape I w).scope (Fin.castAdd k i) = I.S.scope i := by
  simp [shape, Fin.castAdd]

lemma scope_new (c : Fin (I.S.m + k)) (hc : ¬ (c : ℕ) < I.S.m) :
    (shape I w).scope c = {w (idx I c hc)} := by
  simp only [shape, hc, ↓reduceDIte]
  rfl

lemma scope_natAdd (i : Fin k) : (shape I w).scope (Fin.natAdd I.S.m i) = {w i} := by
  have hc : ¬ ((Fin.natAdd I.S.m i : Fin (I.S.m + k)) : ℕ) < I.S.m := by simp [Fin.natAdd]
  have h : idx I (Fin.natAdd I.S.m i) hc = i := Fin.ext (by simp [idx])
  rw [scope_new I w _ hc, h]

lemma inst_f_old_gen (j j' : ℤ) (i : Fin I.S.m)
    (y : (shape I w).Assign ((shape I w).scope (Fin.castAdd k i))) :
    (inst I w θ κ j j').f (Fin.castAdd k i) y =
      I.f i (fun x => y ⟨x.1, by rw [scope_old]; exact x.2⟩) := by
  simp [inst, Fin.castAdd]

/-- The table of an old constraint is unchanged. -/
lemma sum_ratBits_old (j j' : ℤ) (i : Fin I.S.m) :
    ∑ y : (shape I w).Assign ((shape I w).scope (Fin.castAdd k i)),
        ratBits ((inst I w θ κ j j').f (Fin.castAdd k i) y) =
      ∑ z : I.S.Assign (I.S.scope i), ratBits (I.f i z) := by
  have hs := scope_old I w (k := k) i
  refine Fintype.sum_bijective
    (fun (y : (shape I w).Assign ((shape I w).scope (Fin.castAdd k i))) (x : ↥(I.S.scope i)) =>
      y ⟨x.1, by rw [hs]; exact x.2⟩) ⟨?_, ?_⟩ _ _ ?_
  · intro y1 y2 h
    funext x
    exact congrFun h ⟨x.1, by rw [← hs]; exact x.2⟩
  · intro z
    exact ⟨fun x => z ⟨x.1, by rw [← hs]; exact x.2⟩, rfl⟩
  · intro y
    rw [inst_f_old_gen]

lemma ratBits_natCast (z : ℕ) : ratBits (z : ℚ) = Nat.size z + 2 := by
  simp [ratBits, intBits, Rat.num_natCast, Rat.den_natCast]

/-- The values of a further constraint have few bits. -/
lemma ratBits_new_le (N C : ℕ) (hκ : ∀ i, κ i ≤ N ^ C) (j j' : ℕ) (hj : j ≤ N + 1)
    (hj' : j' ≤ N ^ (C + 1) + 1) (c : Fin (I.S.m + k)) (hc : ¬ (c : ℕ) < I.S.m)
    (y : (shape I w).Assign ((shape I w).scope c)) :
    ratBits ((inst I w θ κ (j : ℤ) (j' : ℤ)).f c y) ≤ (N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3 := by
  have hval : (inst I w θ κ (j : ℤ) (j' : ℤ)).f c y = (j * j' ^ κ (idx I c hc) : ℕ) ∨
      (inst I w θ κ (j : ℤ) (j' : ℤ)).f c y = 1 := by
    simp only [inst, hc, ↓reduceDIte]
    split_ifs
    · left; push_cast; ring
    · right; rfl
  rcases hval with h | h
  · rw [h, ratBits_natCast]
    have h1 : j < 2 ^ (N + 1) := lt_of_le_of_lt hj Nat.lt_two_pow_self
    have h2 : j' ^ κ (idx I c hc) ≤ 2 ^ ((N ^ (C + 1) + 1) * N ^ C) := by
      calc j' ^ κ (idx I c hc) ≤ (2 ^ j') ^ κ (idx I c hc) :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (j' * κ (idx I c hc)) := by rw [← pow_mul]
        _ ≤ 2 ^ ((N ^ (C + 1) + 1) * N ^ C) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hj' (hκ _))
    have h3 : j * j' ^ κ (idx I c hc) < 2 ^ ((N + 1) + (N ^ (C + 1) + 1) * N ^ C) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
    have := Nat.size_le.2 h3
    omega
  · rw [h]
    simp [ratBits, intBits]

/-- The encoding of `𝓘[j, j']` is that of `𝓘` plus the further constraints. -/
lemma encLen_inst (j j' : ℤ) : Inst.encLen (inst I w θ κ j j') = Inst.encLen I +
    ∑ i : Fin k, (((shape I w).scope (Fin.natAdd I.S.m i)).card * (Nat.size I.S.n + 1) +
      ∑ y : (shape I w).Assign ((shape I w).scope (Fin.natAdd I.S.m i)),
        ratBits ((inst I w θ κ j j').f (Fin.natAdd I.S.m i) y)) := by
  let T : Fin (I.S.m + k) → ℕ := fun c => ((shape I w).scope c).card * (Nat.size I.S.n + 1) +
      ∑ y : (shape I w).Assign ((shape I w).scope c), ratBits ((inst I w θ κ j j').f c y)
  have hT : ∀ i : Fin I.S.m, T (Fin.castAdd k i) = (I.S.scope i).card * (Nat.size I.S.n + 1) +
      ∑ z : I.S.Assign (I.S.scope i), ratBits (I.f i z) := by
    intro i
    simp only [T]
    rw [sum_ratBits_old, scope_old]
    rfl
  calc Inst.encLen (inst I w θ κ j j')
      = I.S.n + (∑ x, Nat.size (I.S.dom x)) + ∑ c : Fin (I.S.m + k), T c := rfl
    _ = I.S.n + (∑ x, Nat.size (I.S.dom x)) +
        ((∑ i : Fin I.S.m, T (Fin.castAdd k i)) + ∑ i : Fin k, T (Fin.natAdd I.S.m i)) := by
      rw [Fin.sum_univ_add]
    _ = _ := by
      simp only [hT]
      unfold Inst.encLen
      ring

lemma card_assign_new (hdom : ∀ i, I.S.dom (w i) = 2) (i : Fin k) :
    Fintype.card ((shape I w).Assign ((shape I w).scope (Fin.natAdd I.S.m i))) = 2 := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort ((shape I w).scope (Fin.natAdd I.S.m i)) (fun x => (shape I w).dom x),
    scope_natAdd]
  exact (Finset.prod_singleton (fun x : Fin I.S.n => I.S.dom x) (w i)).trans (hdom i)

lemma totalWidth_inst (hdom : ∀ i, I.S.dom (w i) = 2) (j j' : ℤ) :
    (inst I w θ κ j j').S.totalWidth = I.S.totalWidth + k := by
  refine (Fin.sum_univ_add (fun c : Fin (I.S.m + k) => (shape I w).cwidth c)).trans ?_
  unfold Shape.totalWidth
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold Shape.cwidth
    rw [scope_old]
    rfl
  · rw [show ((k : ℕ) : ℝ) = ∑ _i : Fin k, (1 : ℝ) by simp]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Shape.cwidth
    rw [scope_natAdd]
    refine (Finset.sum_singleton (fun x : Fin I.S.n => (shape I w).width x) (w i)).trans ?_
    unfold Shape.width
    simp [shape, hdom i]

/-- The arithmetic of the encoding bound: `k ((s+1) + 2(B+3)) ≤ (N+1)^{2C+6} (s+1)` for
`B = (N+1) + (N^{C+1}+1) N^C`, `k ≤ N`, `N ≥ 1`. -/
lemma enc_arith (C N k sn : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) :
    k * ((sn + 1) + 2 * ((N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3)) ≤
      (N + 1) ^ (2 * C + 6) * (sn + 1) := by
  set P := N + 1 with hP
  set X := P ^ (2 * C + 1) with hX
  have hP2 : 2 ≤ P := by omega
  have h1 : N ^ (C + 1) + 1 ≤ 2 * P ^ (C + 1) := by
    have a := Nat.pow_le_pow_left (show N ≤ P by omega) (C + 1)
    have b : 1 ≤ P ^ (C + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : N ^ C ≤ P ^ C := Nat.pow_le_pow_left (by omega) C
  have hB : (N ^ (C + 1) + 1) * N ^ C ≤ 2 * X := by
    calc (N ^ (C + 1) + 1) * N ^ C ≤ (2 * P ^ (C + 1)) * P ^ C := Nat.mul_le_mul h1 h2
      _ = 2 * X := by rw [hX]; ring
  have hPX : P ≤ X := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
  have hX1 : 1 ≤ X := by omega
  have hP4 : 16 ≤ P ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ P ^ 4 := Nat.pow_le_pow_left hP2 4
  have hin : (sn + 1) + 2 * (P + (N ^ (C + 1) + 1) * N ^ C + 3) ≤ (sn + 1) * (16 * X) := by
    have : (sn + 1) + 2 * (P + (N ^ (C + 1) + 1) * N ^ C + 3) ≤ (sn + 1) + (6 * X + 6) := by omega
    nlinarith
  calc k * ((sn + 1) + 2 * (P + (N ^ (C + 1) + 1) * N ^ C + 3))
      ≤ P * ((sn + 1) * (16 * X)) := Nat.mul_le_mul (by omega) hin
    _ ≤ P * ((sn + 1) * (P ^ 4 * X)) := by gcongr
    _ = P ^ (2 * C + 6) * (sn + 1) := by rw [hX]; ring

end PaperII.Batch1.SizeCostProof

open PaperII.Batch1.SizeCostProof PaperII.Batch1.SizeCost in
/-- **lem:size-cost (ii)**, with `d = 2C + 6`. Does not depend on `TandonHyp`. -/
theorem PaperII.Batch1.lemSizeCostII : PaperII.Batch1.LemSizeCostII := by
  intro C _
  refine ⟨2 * C + 6, ?_⟩
  intro N hN I k w θ κ hk _ hdom hκ j j' _ hj _ hj'
  refine ⟨rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show I.S.m + k ≤ I.S.m + N; omega
  · intro c hc
    show (shape I w).scope c = _
    simp only [shape, hc, ↓reduceDIte]
  · intro c hc
    have hc' : ¬ (c : ℕ) < I.S.m := by omega
    exact ⟨idx I c hc', scope_new I w c hc'⟩
  · rw [totalWidth_inst I w θ κ hdom]
    have : (k : ℝ) ≤ N := by exact_mod_cast hk
    linarith
  · rw [encLen_inst]
    refine Nat.add_le_add_left ?_ _
    have hterm : ∀ i : Fin k,
        ((shape I w).scope (Fin.natAdd I.S.m i)).card * (Nat.size I.S.n + 1) +
          ∑ y : (shape I w).Assign ((shape I w).scope (Fin.natAdd I.S.m i)),
            ratBits ((inst I w θ κ (j : ℤ) (j' : ℤ)).f (Fin.natAdd I.S.m i) y) ≤
        (Nat.size I.S.n + 1) + 2 * ((N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3) := by
      intro i
      have hc : ¬ ((Fin.natAdd I.S.m i : Fin (I.S.m + k)) : ℕ) < I.S.m := by simp [Fin.natAdd]
      have hcard : ((shape I w).scope (Fin.natAdd I.S.m i)).card = 1 := by
        rw [scope_natAdd]; rfl
      rw [hcard, one_mul]
      refine Nat.add_le_add_left ?_ _
      have := Finset.sum_le_card_nsmul Finset.univ
        (fun y : (shape I w).Assign ((shape I w).scope (Fin.natAdd I.S.m i)) =>
          ratBits ((inst I w θ κ (j : ℤ) (j' : ℤ)).f (Fin.natAdd I.S.m i) y))
        ((N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3)
        (fun y _ => ratBits_new_le I w θ κ N C hκ j j' hj hj' _ hc y)
      rw [Finset.card_univ, card_assign_new I w hdom i, smul_eq_mul] at this
      exact this
    calc _ ≤ ∑ _i : Fin k,
          ((Nat.size I.S.n + 1) + 2 * ((N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = k * ((Nat.size I.S.n + 1) + 2 * ((N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3)) := by simp
      _ ≤ _ := enc_arith C N k _ hN hk

#print axioms PaperII.Batch1.lemSizeCostII

open PaperII.Batch1.SizeCostProof in
/-- **lem:size-cost (i)**, with the paper's coefficients `γ = gamma`. Does not depend on
`TandonHyp`. -/
theorem PaperII.Batch1.lemSizeCostI : PaperII.Batch1.LemSizeCostI := by
  intro C N _ _ I k w θ κ hk _ _ hκ R _ _ μ s h
  simp_rw [psi_inst, Finset.mul_sum]
  conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  unfold SizeCost.PsiSH
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have key := gamma_sum N C s h _ _ ((card_Wset_le I w θ φ).trans hk)
    (cost_Wset_le I w θ κ N C hk hκ φ)
  have e : ∑ j ∈ Finset.Icc 1 (N + 1), ∑ j' ∈ Finset.Icc 1 (N ^ (C + 1) + 1),
      algebraMap ℚ R (gamma N C s h j j') * (μ φ * algebraMap ℚ R
        ((∏ c : Fin I.S.m, I.f c (fun x => φ x.1)) *
          ((((j : ℤ)) : ℚ) ^ (SizeCost.Wset I w θ φ).card *
            (((j' : ℤ)) : ℚ) ^ (∑ i ∈ SizeCost.Wset I w θ φ, κ i)))) =
      μ φ * algebraMap ℚ R ((∏ c : Fin I.S.m, I.f c (fun x => φ x.1)) *
        ∑ j ∈ Finset.Icc 1 (N + 1), ∑ j' ∈ Finset.Icc 1 (N ^ (C + 1) + 1),
          gamma N C s h j j' * ((j : ℚ) ^ (SizeCost.Wset I w θ φ).card *
            (j' : ℚ) ^ (∑ i ∈ SizeCost.Wset I w θ φ, κ i))) := by
    simp only [Finset.mul_sum, map_sum, map_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  rw [e, key]
  split_ifs <;> simp

#print axioms PaperII.Batch1.lemSizeCostI
