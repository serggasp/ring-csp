module

public import RingCSP.Group2.MpsCwidth
public import RingCSP.Group2.G2Width

@[expose] public section

namespace RingCSP.Group2.Mps

open RingCSPSpec RingCSPSpecGroup2

variable (M : MPSShape)

theorem sum_width_ord (c : Fin M.S.m) :
    ∑ i : Fin (M.arity c), M.S.width ((M.ord c).get i) = M.S.cwidth c := by
  have h1 : ∑ i : Fin (M.arity c), M.S.width ((M.ord c).get i)
      = ((M.ord c).map M.S.width).sum := by
    simp only [List.get_eq_getElem]
    exact Fin.sum_univ_fun_getElem (M.ord c) M.S.width
  rw [h1]
  unfold Shape.cwidth
  rw [← M.ord_scope c, List.sum_toFinset _ (M.ord_nodup c)]

/-- Each bond of `c` contributes at most one variable to `S⁺`. -/
private theorem card_bondVar_le (c : Fin M.S.m) (j : ℕ) :
    (bondVar M c j).toFinset.card ≤ 1 := by
  unfold bondVar
  split_ifs <;> simp

private theorem logb_p_nonneg (hp2 : 2 ≤ M.p) : 1 ≤ Real.logb 2 M.p := by
  have h2 : (2 : ℝ) ≤ (M.p : ℝ) := by exact_mod_cast hp2
  have := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by linarith)).2 h2
  rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this

/-- The width of a constraint of `S⁺` is at most the width of its variable plus `2 log₂ p`. -/
private theorem cwidth_plusShape_le (hp : 0 < M.p) (hlp : 0 ≤ Real.logb 2 M.p)
    (c : Fin M.S.m) (i : Fin (M.arity c)) :
    (plusShape M hp).cwidth (conEquiv M ⟨c, i⟩) ≤
      M.S.width ((M.ord c).get i) + 2 * Real.logb 2 M.p := by
  rw [cwidth_plusShape M hp ⟨c, i⟩]
  have hb1 := card_bondVar_le M c i.1
  have hb2 := card_bondVar_le M c (i.1 + 1)
  have hcast : ((((bondVar M c i.1).toFinset.card + (bondVar M c (i.1 + 1)).toFinset.card : ℕ)
      : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast (by omega : (bondVar M c i.1).toFinset.card
      + (bondVar M c (i.1 + 1)).toFinset.card ≤ 2)
  have := mul_le_mul_of_nonneg_right hcast hlp
  simp only at this ⊢
  linarith

/-- The arity of a constraint is at most its width (reduced shapes). -/
private theorem arity_le_cwidth (hS : M.S.Reduced) (c : Fin M.S.m) :
    (M.arity c : ℝ) ≤ M.S.cwidth c := by
  have h1 : (M.arity c) = (M.S.scope c).card := by
    rw [← M.ord_scope c, List.toFinset_card_of_nodup (M.ord_nodup c)]
  rw [h1]
  exact card_scope_le_cwidth M.S hS c

theorem totalWidth_plusShape_le (hp : 0 < M.p) (hp2 : 2 ≤ M.p) (hS : M.S.Reduced) :
    (plusShape M hp).totalWidth ≤ 3 * M.S.totalWidth * Real.logb 2 M.p := by
  have hlp1 := logb_p_nonneg M hp2
  have hL : 0 ≤ M.S.totalWidth := totalWidth_nonneg M.S
  set lp := Real.logb 2 M.p with hlp_def
  -- reindex the constraints of `S⁺` by the pairs `⟨c, i⟩`
  have hsum : (plusShape M hp).totalWidth
      = ∑ c : Fin M.S.m, ∑ i : Fin (M.arity c), (plusShape M hp).cwidth (conEquiv M ⟨c, i⟩) := by
    unfold Shape.totalWidth
    rw [← Fintype.sum_sigma (fun k : PCon M => (plusShape M hp).cwidth (conEquiv M k))]
    exact (Equiv.sum_comp (conEquiv M) (fun k => (plusShape M hp).cwidth k)).symm
  have hle : ∀ c : Fin M.S.m,
      ∑ i : Fin (M.arity c), (plusShape M hp).cwidth (conEquiv M ⟨c, i⟩)
        ≤ M.S.cwidth c + (M.arity c : ℝ) * (2 * lp) := by
    intro c
    calc ∑ i : Fin (M.arity c), (plusShape M hp).cwidth (conEquiv M ⟨c, i⟩)
        ≤ ∑ i : Fin (M.arity c), (M.S.width ((M.ord c).get i) + 2 * lp) :=
          Finset.sum_le_sum fun i _ =>
            cwidth_plusShape_le M hp (le_trans zero_le_one hlp1) c i
      _ = M.S.cwidth c + (M.arity c : ℝ) * (2 * lp) := by
          rw [Finset.sum_add_distrib, sum_width_ord, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have hcount : ∑ c : Fin M.S.m, (M.arity c : ℝ) ≤ M.S.totalWidth :=
    Finset.sum_le_sum fun c _ => arity_le_cwidth M hS c
  rw [hsum]
  calc ∑ c : Fin M.S.m, ∑ i : Fin (M.arity c), (plusShape M hp).cwidth (conEquiv M ⟨c, i⟩)
      ≤ ∑ c : Fin M.S.m, (M.S.cwidth c + (M.arity c : ℝ) * (2 * lp)) :=
        Finset.sum_le_sum fun c _ => hle c
    _ = M.S.totalWidth + (∑ c : Fin M.S.m, (M.arity c : ℝ)) * (2 * lp) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
        rfl
    _ ≤ M.S.totalWidth + M.S.totalWidth * (2 * lp) := by
        have h2 : 0 ≤ 2 * lp := by linarith
        nlinarith
    _ ≤ 3 * M.S.totalWidth * lp := by
        nlinarith [mul_nonneg hL (sub_nonneg.2 hlp1)]

theorem maxWidth_plusShape_le (hp : 0 < M.p) (hS : M.S.Reduced) {d : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ x, M.S.dom x ≤ d) :
    (plusShape M hp).maxWidth ≤ Real.logb 2 (d * M.p ^ 2) := by
  have hm : 0 < (plusShape M hp).m := by
    obtain ⟨hm0, hne, -, -⟩ := hS
    have h1 : 0 < M.arity ⟨0, hm0⟩ := by
      have hn := hne ⟨0, hm0⟩
      rw [← M.ord_scope ⟨0, hm0⟩] at hn
      obtain ⟨x, hx⟩ := hn
      exact List.length_pos_of_mem (List.mem_toFinset.mp hx)
    show 0 < pm M
    unfold pm
    exact lt_of_lt_of_le h1
      (Finset.single_le_sum (f := fun c => M.arity c) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ _))
  have hp1 : (1 : ℝ) ≤ (M.p : ℝ) := by exact_mod_cast hp
  have hlp : 0 ≤ Real.logb 2 M.p := Real.logb_nonneg (by norm_num) hp1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hp0 : (0 : ℝ) < M.p := by linarith
  have hsplit : Real.logb 2 ((d : ℝ) * (M.p : ℝ) ^ 2)
      = Real.logb 2 d + 2 * Real.logb 2 M.p := by
    rw [Real.logb_mul hd0.ne' (pow_pos hp0 2).ne', Real.logb_pow]
    push_cast
    ring
  apply maxWidth_le_of_cwidth_le _ hm
  intro k
  obtain ⟨⟨c, i⟩, rfl⟩ : ∃ q : PCon M, conEquiv M q = k :=
    ⟨(conEquiv M).symm k, (conEquiv M).apply_symm_apply k⟩
  have hw : M.S.width ((M.ord c).get i) ≤ Real.logb 2 d := by
    unfold Shape.width
    have hpos : (0 : ℝ) < (M.S.dom ((M.ord c).get i) : ℝ) := by
      exact_mod_cast M.S.dom_pos _
    have hle : (M.S.dom ((M.ord c).get i) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd _
    exact Real.logb_le_logb_of_le (by norm_num) hpos hle
  have hb := cwidth_plusShape_le M hp hlp c i
  linarith

end RingCSP.Group2.Mps
