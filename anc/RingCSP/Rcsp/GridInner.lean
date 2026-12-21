module

public import RingCSP.Rcsp.GridDefs
public import RingCSP.Rcsp.GIMergeCost
public import RingCSP.Rcsp.OracleInt

@[expose] public section

namespace RingCSP.Rcsp.Grid

variable {g : ℕ} {d : Sym2 (Cell g) → ℕ} (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)
  (o : Bool) (r : Rect g → ℕ) (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) {lam : ℕ}

private theorem natAbs_le_of_abs_le_nat {n : ℤ} {m : ℕ} (h : |n| ≤ (m : ℤ)) :
    n.natAbs ≤ m := by
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- The line index of a vertex with line `A`, together with its other line index and the two
columns (rows) of its rectangle. -/
private def lineTri (o : Bool) (A : Fin g) (v : {v : XV g // rowMap o v = A}) :
    Fin g ⊕ (Fin g × Fin g × Fin g) :=
  match v with
  | ⟨.inl a, _⟩ => .inl (if o then a.2 else a.1)
  | ⟨.inr (.inl q), _⟩ =>
      .inr (if o then q.i' else q.j', if o then q.j else q.i, if o then q.j' else q.i')
  | ⟨.inr (.inr q), _⟩ =>
      .inr (if o then q.i else q.j, if o then q.j else q.i, if o then q.j' else q.i')

private theorem rect_lt_nat (q : Rect g) : (q.i : ℕ) < q.i' ∧ (q.j : ℕ) < q.j' :=
  ⟨q.2.1, q.2.2⟩

private theorem rect_ext'{q q' : Rect g} (h1 : q.i = q'.i) (h2 : q.i' = q'.i')
    (h3 : q.j = q'.j) (h4 : q.j' = q'.j') : q = q' :=
  Subtype.ext (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4))

private theorem lineTri_inj (o : Bool) (A : Fin g) : Function.Injective (lineTri o A) := by
  rintro ⟨v1, h1⟩ ⟨v2, h2⟩ h
  rcases v1 with a | q | q <;> rcases v2 with b | q' | q' <;> cases o <;>
    simp only [lineTri, rowMap, lineOf, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Fin.ext_iff, reduceCtorEq, ite_true, ite_false, Bool.false_eq_true,
      Sum.inl.injEq] at h h1 h2 ⊢
  all_goals (apply Subtype.ext; dsimp only)
  all_goals first
    | (congr 1; apply Prod.ext <;> apply Fin.ext <;> omega)
    | (congr 2; apply rect_ext' <;> apply Fin.ext <;> omega)
    | (exfalso; have := rect_lt_nat q; have := rect_lt_nat q'
       simp only [Rect.i, Rect.i', Rect.j, Rect.j'] at *; omega)

private def cellAt (o : Bool) (A u : Fin g) : Cell g := if o then (A, u) else (u, A)

private theorem cellAt_fst_ne {o : Bool} {A k u w : Fin g} (h : k ≠ A ∧ u ≠ w) :
    (cellAt o A u).1 ≠ (cellAt o k w).1 := by
  cases o <;> simp [cellAt] <;> tauto

private theorem cellAt_snd_ne {o : Bool} {A k u w : Fin g} (h : k ≠ A ∧ u ≠ w) :
    (cellAt o A u).2 ≠ (cellAt o k w).2 := by
  cases o <;> simp [cellAt] <;> tauto

/-- A covering of the nontrivial inner edges of line `A` by triples. -/
private def phi (o : Bool) (A : Fin g) (t : Fin g × Fin g × Fin g) : Sym2 (XV g) :=
  if h : t.1 ≠ A ∧ t.2.1 ≠ t.2.2 then
    if A < t.1 then
      s(Sum.inl (cellAt o A t.2.1), Sum.inr (Sum.inl
        (rectOf (cellAt o A t.2.1) (cellAt o t.1 t.2.2) (cellAt_fst_ne h) (cellAt_snd_ne h))))
    else
      s(Sum.inl (cellAt o A t.2.1), Sum.inr (Sum.inr
        (rectOf (cellAt o A t.2.1) (cellAt o t.1 t.2.2) (cellAt_fst_ne h) (cellAt_snd_ne h))))
  else s(Sum.inl (cellAt o A t.2.1), Sum.inl (cellAt o A t.2.2))

private theorem rectOf_eq {a b : Cell g} (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) (q : Rect g)
    (hi : (a.1 = q.i ∧ b.1 = q.i') ∨ (a.1 = q.i' ∧ b.1 = q.i))
    (hj : (a.2 = q.j ∧ b.2 = q.j') ∨ (a.2 = q.j' ∧ b.2 = q.j)) : rectOf a b h1 h2 = q := by
  have hq := rect_lt_nat q
  apply rect_ext' <;> apply Fin.ext <;>
    simp only [rectOf, Rect.i, Rect.i', Rect.j, Rect.j', Fin.val_min, Fin.val_max] at * <;>
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;>
    simp only [Fin.ext_iff] at hi1 hi2 hj1 hj2 <;> omega

private theorem phi_cc {o : Bool} {A u w : Fin g} :
    phi o A (A, u, w) = s(Sum.inl (cellAt o A u), Sum.inl (cellAt o A w)) := by
  unfold phi; rw [dif_neg (by simp)]

private theorem phi_L {o : Bool} {A k u w : Fin g} (hk : A < k) (huw : u ≠ w) :
    phi o A (k, u, w) = s(Sum.inl (cellAt o A u), Sum.inr (Sum.inl
        (rectOf (cellAt o A u) (cellAt o k w) (cellAt_fst_ne ⟨hk.ne', huw⟩)
          (cellAt_snd_ne ⟨hk.ne', huw⟩)))) := by
  unfold phi; rw [dif_pos ⟨hk.ne', huw⟩, if_pos hk]

private theorem phi_R {o : Bool} {A k u w : Fin g} (hk : k < A) (huw : u ≠ w) :
    phi o A (k, u, w) = s(Sum.inl (cellAt o A u), Sum.inr (Sum.inr
        (rectOf (cellAt o A u) (cellAt o k w) (cellAt_fst_ne ⟨hk.ne, huw⟩)
          (cellAt_snd_ne ⟨hk.ne, huw⟩)))) := by
  unfold phi; rw [dif_pos ⟨hk.ne, huw⟩, if_neg (not_lt.2 hk.le)]

private theorem corner_ne (q : Rect g) {k l : Fin 4} (h : k ≠ l) : q.corner k ≠ q.corner l := by
  have hq := rect_lt_nat q
  fin_cases k <;> fin_cases l <;>
    simp_all [Rect.corner, Prod.ext_iff, Fin.ext_iff, Rect.i, Rect.i', Rect.j, Rect.j'] <;> omega

private theorem cover_cc (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (A : Fin g) (a b : Cell g)
    (ha : lineOf o a = A) (hb : lineOf o b = A) (hne : a ≠ b) :
    xsz d o r (Sum.inl a) (Sum.inl b) ≤ 2 ^ lam ∧
      ∃ t, phi o A t = s(Sum.inl a, Sum.inl b) := by
  refine ⟨?_, ⟨(A, if o then a.2 else a.1, if o then b.2 else b.1), ?_⟩⟩
  · simp only [xsz]
    split_ifs
    · exact hdle _ (mk_not_isDiag (Ne.symm hne))
    · exact Nat.one_le_two_pow
  · rw [phi_cc]
    subst ha
    cases o <;> simp_all [cellAt, lineOf, Prod.ext_iff]

private theorem cover_L (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (A : Fin g) (a : Cell g)
    (q : Rect g) (hq : rowMap o (Sum.inr (Sum.inl q) : XV g) = A)
    (hx : xsz d o r (Sum.inl a) (Sum.inr (Sum.inl q)) ≠ 1) :
    xsz d o r (Sum.inl a) (Sum.inr (Sum.inl q)) ≤ 2 ^ lam ∧
      ∃ t, phi o A t = s(Sum.inl a, Sum.inr (Sum.inl q)) := by
  have hl := rect_lt_nat q
  simp only [xsz, cellL] at hx ⊢
  simp only [rowMap] at hq
  split_ifs at hx ⊢ with h0 h1
  · refine ⟨hdle _ (mk_not_isDiag (corner_ne q (by decide))), ?_⟩
    subst h0
    cases o <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hq <;> subst hq
    · refine ⟨(q.j', q.i, q.i'), ?_⟩
      have hk : q.j < q.j' := by exact Fin.lt_def.2 hl.2
      have huw : q.i ≠ q.i' := Fin.ne_of_lt (Fin.lt_def.2 hl.1)
      rw [phi_L hk huw, rectOf_eq _ _ q (by simp [cellAt]) (by simp [cellAt])]
      simp [cellAt, Rect.corner]
    · refine ⟨(q.i', q.j, q.j'), ?_⟩
      have hk : q.i < q.i' := by exact Fin.lt_def.2 hl.1
      have huw : q.j ≠ q.j' := Fin.ne_of_lt (Fin.lt_def.2 hl.2)
      rw [phi_L hk huw, rectOf_eq _ _ q (by simp [cellAt]) (by simp [cellAt])]
      simp [cellAt, Rect.corner]
  · refine ⟨hdle _ (mk_not_isDiag (corner_ne q (by decide))), ?_⟩
    subst h1
    cases o <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hq <;> subst hq
    · refine ⟨(q.j', q.i', q.i), ?_⟩
      have hk : q.j < q.j' := by exact Fin.lt_def.2 hl.2
      have huw : q.i' ≠ q.i := Fin.ne_of_gt (Fin.lt_def.2 hl.1)
      rw [phi_L hk huw, rectOf_eq _ _ q (by simp [cellAt]) (by simp [cellAt])]
      simp [cellAt, Rect.corner, lk]
    · refine ⟨(q.i', q.j', q.j), ?_⟩
      have hk : q.i < q.i' := by exact Fin.lt_def.2 hl.1
      have huw : q.j' ≠ q.j := Fin.ne_of_gt (Fin.lt_def.2 hl.2)
      rw [phi_L hk huw, rectOf_eq _ _ q (by simp [cellAt]) (by simp [cellAt])]
      simp [cellAt, Rect.corner, lk]
  · exact absurd rfl hx

private theorem cover_R (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (A : Fin g) (a : Cell g)
    (q : Rect g) (hq : rowMap o (Sum.inr (Sum.inr q) : XV g) = A)
    (hx : xsz d o r (Sum.inl a) (Sum.inr (Sum.inr q)) ≠ 1) :
    xsz d o r (Sum.inl a) (Sum.inr (Sum.inr q)) ≤ 2 ^ lam ∧
      ∃ t, phi o A t = s(Sum.inl a, Sum.inr (Sum.inr q)) := by
  have hl := rect_lt_nat q
  simp only [xsz, cellR] at hx ⊢
  simp only [rowMap] at hq
  split_ifs at hx ⊢ with h0 h1
  · refine ⟨hdle _ (mk_not_isDiag (corner_ne q (by decide))), ?_⟩
    subst h0
    cases o <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hq <;> subst hq
    · refine ⟨(q.j, q.i', q.i), ?_⟩
      have hk : q.j < q.j' := by exact Fin.lt_def.2 hl.2
      have huw : q.i' ≠ q.i := Fin.ne_of_gt (Fin.lt_def.2 hl.1)
      rw [phi_R hk huw, rectOf_eq _ _ q (by simp [cellAt]) (by simp [cellAt])]
      simp [cellAt, Rect.corner]
    · refine ⟨(q.i, q.j', q.j), ?_⟩
      have hk : q.i < q.i' := by exact Fin.lt_def.2 hl.1
      have huw : q.j' ≠ q.j := Fin.ne_of_gt (Fin.lt_def.2 hl.2)
      rw [phi_R hk huw, rectOf_eq _ _ q (by simp [cellAt]) (by simp [cellAt])]
      simp [cellAt, Rect.corner]
  · refine ⟨hdle _ (mk_not_isDiag (corner_ne q (by decide))), ?_⟩
    subst h1
    cases o <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hq <;> subst hq
    · refine ⟨(q.j, q.i, q.i'), ?_⟩
      have hk : q.j < q.j' := by exact Fin.lt_def.2 hl.2
      have huw : q.i ≠ q.i' := Fin.ne_of_lt (Fin.lt_def.2 hl.1)
      rw [phi_R hk huw, rectOf_eq _ _ q (by simp [cellAt]) (by simp [cellAt])]
      simp [cellAt, Rect.corner, rk]
    · refine ⟨(q.i, q.j, q.j'), ?_⟩
      have hk : q.i < q.i' := by exact Fin.lt_def.2 hl.1
      have huw : q.j ≠ q.j' := Fin.ne_of_lt (Fin.lt_def.2 hl.2)
      rw [phi_R hk huw, rectOf_eq _ _ q (by simp [cellAt]) (by simp [cellAt])]
      simp [cellAt, Rect.corner, rk]
  · exact absurd rfl hx

private theorem cover (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (A : Fin g) (e : Sym2 (XV g))
    (hdiag : ¬ e.IsDiag) (hmap : e.map (rowMap o) = s(A, A)) (hx : xd d o r e ≠ 1) :
    xd d o r e ≤ 2 ^ lam ∧ ∃ t, phi o A t = e := by
  induction e using Sym2.ind with
  | h v1 v2 =>
  simp only [Sym2.map_mk, Sym2.eq_iff, or_self] at hmap
  obtain ⟨h1, h2⟩ := hmap
  have hne : v1 ≠ v2 := fun h => hdiag (by simp [h])
  simp only [xd, Sym2.lift_mk] at hx ⊢
  rcases v1 with a | q | q <;> rcases v2 with b | q' | q'
  · exact cover_cc o r hdle A a b h1 h2 (fun h => hne (by rw [h]))
  · exact cover_L o r hdle A a q' h2 hx
  · exact cover_R o r hdle A a q' h2 hx
  · rw [xsz_comm] at hx ⊢; rw [Sym2.eq_swap]; exact cover_L o r hdle A b q h1 hx
  · simp [xsz] at hx
  · exfalso
    have hl := rect_lt_nat q
    simp only [xsz] at hx
    split_ifs at hx with hqq
    · subst hqq; cases o <;> simp [rowMap, Rect.i, Rect.i', Rect.j, Rect.j', Fin.ext_iff] at h1 h2 <;> omega
    · exact hx rfl
  · rw [xsz_comm] at hx ⊢; rw [Sym2.eq_swap]; exact cover_R o r hdle A b q h1 hx
  · exfalso
    have hl := rect_lt_nat q
    simp only [xsz] at hx
    split_ifs at hx with hqq
    · subst hqq; cases o <;> simp [rowMap, Rect.i, Rect.i', Rect.j, Rect.j', Fin.ext_iff] at h1 h2 <;> omega
    · exact hx rfl
  · simp [xsz] at hx

theorem card_lineInner_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (A : Fin g) :
    Fintype.card ((expGI hd o r Lf Rf).InnerAsg (rowMap o) A) ≤ 2 ^ (g ^ 3 * lam) := by
  set G := expGI hd o r Lf Rf
  refine (GI.card_innerAsg G (rowMap o) A).le.trans ?_
  let f : G.inner (rowMap o) A → ℕ := fun e => Fintype.card (G.D e.1.1)
  have hf : ∀ e, f e = xd d o r e.1.1 := fun e => Fintype.card_fin _
  have hcov : ∀ e : G.inner (rowMap o) A, f e ≠ 1 →
      f e ≤ 2 ^ lam ∧ ∃ t, phi o A t = e.1.1 := by
    intro e he
    rw [hf] at he ⊢
    exact cover o r hdle A e.1.1 e.1.2 e.2 he
  let S := (Finset.univ : Finset (G.inner (rowMap o) A)).filter fun e => f e ≠ 1
  have h1 : ∏ e, f e = ∏ e ∈ S, f e :=
    (Finset.prod_subset (Finset.filter_subset _ _) (fun e _ he => by
      simpa [S] using he)).symm
  have h2 : ∏ e ∈ S, f e ≤ (2 ^ lam) ^ S.card :=
    Finset.prod_le_pow_card _ _ _ fun e he => (hcov e (Finset.mem_filter.1 he).2).1
  have h3 : S.card ≤ g ^ 3 := by
    calc S.card ≤ ((Finset.univ : Finset (Fin g × Fin g × Fin g)).image (phi o A)).card :=
          Finset.card_le_card_of_injOn (fun e => e.1.1)
            (fun e he => by
              obtain ⟨t, ht⟩ := (hcov e (Finset.mem_filter.1 he).2).2
              exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht⟩)
            (fun x _ y _ hxy => Subtype.ext (Subtype.ext hxy))
      _ ≤ (Finset.univ : Finset (Fin g × Fin g × Fin g)).card := Finset.card_image_le
      _ = g ^ 3 := by simp [Finset.card_univ, Fintype.card_prod, pow_succ, mul_assoc]
  show ∏ e, f e ≤ _
  rw [h1, mul_comm, pow_mul]
  exact h2.trans (Nat.pow_le_pow_right (Nat.one_le_two_pow) h3)

theorem card_lineClass_le (A : Fin g) :
    Fintype.card {v : XV g // rowMap o v = A} ≤ g + g ^ 3 := by
  have h := Fintype.card_le_of_injective (lineTri o A) (lineTri_inj o A)
  simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_comm, pow_succ, mul_assoc] using h

theorem FCost_expGI (hL : ∀ q a b ℓ, |Lf q a b ℓ| ≤ 2 ^ lam)
    (hR : ∀ q a b ℓ, |Rf q a b ℓ| ≤ 2 ^ lam) : (expGI hd o r Lf Rf).FCost (3 * lam + 7) := by
  intro v z
  rcases v with a | q | q
  · exact (cost_ev _).mono (by omega)
  · exact OCost.mono (cost_intC_le _ lam (natAbs_le_of_abs_le_nat (by exact_mod_cast hL _ _ _ _)))
      (by omega)
  · exact OCost.mono (cost_intC_le _ lam (natAbs_le_of_abs_le_nat (by exact_mod_cast hR _ _ _ _)))
      (by omega)

end RingCSP.Rcsp.Grid
