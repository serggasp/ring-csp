module

public import RingCSP.WFree.PtSel
public import RingCSP.WFree.PowMod

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

/-- Truncation of one constraint value. -/
private def P1_tr (e' : ℕ) (o : Option ℕ) : Option ℕ := o.bind fun a => if a ≤ e' then some a else none

private theorem P1_tr_some (e' : ℕ) (o : Option ℕ) (a : ℕ) :
    P1_tr e' o = some a ↔ o = some a ∧ a ≤ e' := by
  cases o with
  | none => simp [P1_tr]
  | some b =>
    by_cases h : b ≤ e'
    · simp [P1_tr, h]; rintro rfl; exact h
    · simp [P1_tr, h]; intro hb; subst hb; omega

private theorem P1_optSum_cons_some (o : Option ℕ) (l : List (Option ℕ)) (s : ℕ) :
    optSum (o :: l) = some s ↔ ∃ a t, o = some a ∧ optSum l = some t ∧ s = a + t := by
  cases o with
  | none => simp [optSum]
  | some a =>
    cases h : optSum l with
    | none => simp [optSum, h]
    | some t => simp [optSum, h]; omega

private theorem P1_trunc_iff (e' : ℕ) : ∀ (L : List (Option ℕ)) (s : ℕ), s ≤ e' →
    (optSum (L.map (P1_tr e')) = some s ↔ optSum L = some s)
  | [], s, _ => by simp [optSum]
  | o :: l, s, hs => by
    rw [List.map_cons, P1_optSum_cons_some, P1_optSum_cons_some]
    constructor
    · rintro ⟨a, t, ha, ht, rfl⟩
      rw [P1_tr_some] at ha
      exact ⟨a, t, ha.1, (P1_trunc_iff e' l t (by omega)).1 ht, rfl⟩
    · rintro ⟨a, t, ha, ht, rfl⟩
      exact ⟨a, t, (P1_tr_some e' o a).2 ⟨ha, by omega⟩,
        (P1_trunc_iff e' l t (by omega)).2 ht, rfl⟩

private theorem P1_trunc_le (e' : ℕ) : ∀ (L : List (Option ℕ)) (s : ℕ),
    optSum (L.map (P1_tr e')) = some s → s ≤ L.length * e'
  | [], s, h => by simp [optSum] at h; omega
  | o :: l, s, h => by
    rw [List.map_cons, P1_optSum_cons_some] at h
    obtain ⟨a, t, ha, ht, rfl⟩ := h
    have h1 := ((P1_tr_some e' o a).1 ha).2
    have h2 := P1_trunc_le e' l t ht
    simp only [List.length_cons]
    nlinarith

private theorem P1_truncCoef_eq (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (e' i : ℕ) :
    truncCoef ev p e' i = (Finset.univ.filter fun φ : (redShape p).FullAssign =>
      optSum (((List.finRange (redShape p).m).map fun c => redF ev p c (fun x => φ x)).map
        (P1_tr e')) = some i).card := by
  unfold truncCoef
  congr 1
  refine Finset.filter_congr fun φ _ => ?_
  rw [List.map_map]
  rfl

/-- `none ↦ 0`, `some a ↦ x^a`. -/
private def P1_g {R : Type} [CommRing R] (x : R) : Option ℕ → R
  | none => 0
  | some a => x ^ a

private theorem P1_prod_g {R : Type} [CommRing R] (x : R) : ∀ L : List (Option ℕ),
    (L.map (P1_g x)).prod = P1_g x (optSum L)
  | [] => by simp [optSum, P1_g]
  | o :: l => by
    have ih := P1_prod_g x l
    simp only [List.map_cons, List.prod_cons, ih]
    cases o with
    | none => simp [optSum, P1_g]
    | some a =>
      cases hs : optSum l with
      | none => simp [optSum, hs, P1_g]
      | some s => simp [optSum, hs, P1_g, pow_add]

/-- **P1.** The truncated coefficient of degree `e'` is the coefficient. -/
theorem truncCoef_self (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (e' : ℕ) :
    truncCoef ev p e' e' = redCoef ev p e' := by
  rw [P1_truncCoef_eq]
  unfold redCoef
  congr 1
  exact Finset.filter_congr fun φ _ => P1_trunc_iff e' _ e' le_rfl

/-- **P1.** The truncated polynomial has degree `≤ m' e'`. -/
theorem truncCoef_big (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (e' i : ℕ)
    (hi : (redShape p).m * e' < i) : truncCoef ev p e' i = 0 := by
  rw [P1_truncCoef_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro φ _ hφ
  have := P1_trunc_le e' _ i hφ
  simp only [List.length_map, List.length_finRange] at this
  omega

/-- The oracle of one evaluation agrees with the truncated power functions on valid queries. -/
private theorem P1_env (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (e' x M : ℕ) (q : UO)
    (hM : 0 < M) (hq : QueryOK (redShape p) q) :
    ((ptLf ev ((p, e', x, M) : PtEnv) q : ℤ) : ZMod M) =
      envS (redShape p) (fun c y => P1_g (x : ZMod M) (P1_tr e' (redF ev p c y))) q := by
  obtain ⟨h, hF⟩ := hq
  have hy := ysOf_assignOf (redShape p) q ⟨h, hF⟩
  unfold envS
  simp only [h, ↓reduceDIte]
  have hc : redF ev p ⟨q.1, h⟩ (assignOf (redShape p) ⟨q.1, h⟩ q.2) = redEv ev p q := by
    simp only [redF]
    rw [hy]
  rw [hc]
  unfold ptLf
  dsimp only
  rcases hr : redEv ev p q with _ | a
  · simp [P1_tr, P1_g]
  · by_cases ha : a ≤ e'
    · simp only [ha, ite_true, P1_tr, Option.bind_some, P1_g]
      rw [show max 1 M = M by omega, powMod_eq, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_pow]
    · simp [ha, P1_tr, P1_g]

/-- The partition function of the truncated power functions. -/
private theorem P1_sum (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (e' : ℕ) {R : Type}
    [CommRing R] (x : R) :
    partitionFn (redShape p) R (fun c y => P1_g x (P1_tr e' (redF ev p c y))) =
      ∑ i ∈ Finset.range ((redShape p).m * e' + 1), (truncCoef ev p e' i : R) * x ^ i := by
  classical
  set S := redShape p with hS
  let val : S.FullAssign → Option ℕ := fun φ =>
    optSum (((List.finRange S.m).map fun c => redF ev p c (fun x => φ x)).map (P1_tr e'))
  have hprod : ∀ φ : S.FullAssign,
      (∏ c : Fin S.m, P1_g x (P1_tr e' (redF ev p c (fun x => φ x)))) = P1_g x (val φ) := by
    intro φ
    have := P1_prod_g x (((List.finRange S.m).map fun c => redF ev p c (fun x => φ x)).map
      (P1_tr e'))
    rw [List.map_map, List.map_map] at this
    rw [Fin.prod_univ_def]
    exact this
  have hle : ∀ φ : S.FullAssign, ∀ a, val φ = some a → a < S.m * e' + 1 := by
    intro φ a ha
    have := P1_trunc_le e' _ a ha
    simp only [List.length_map, List.length_finRange] at this
    omega
  have hpt : ∀ φ : S.FullAssign, P1_g x (val φ) =
      ∑ i ∈ Finset.range (S.m * e' + 1), if val φ = some i then x ^ i else 0 := by
    intro φ
    rcases hφ : val φ with _ | a
    · simp [P1_g]
    · simp only [P1_g, Option.some.injEq]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range.2 (hle φ a hφ)]
  unfold partitionFn
  rw [Finset.sum_congr rfl fun φ _ => (hprod φ).trans (hpt φ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, P1_truncCoef_eq]

/-- **P1.** One evaluation: the value of the segment tree with the oracle `ptLf` at the point
`x` modulo `M` is the truncated generating polynomial at `x`. -/
theorem ptEval_value (c1 : ℕ) (hc1 : C1OK c1) (cp x0 : ℕ)
    (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (e : ℕ) (z : EPrep × ℕ)
    (hz : ptSel ev (b, e) = .inr z) (x M : ℕ) (hM : 0 < M) :
    (((toTS (uTreeS c1 cp) (ptLf ev)).valF
        ((toTS (uTreeS c1 cp) (ptLf ev)).height
          (((z.1, z.2, x, M) : PtEnv), segRoot x0 cp (ptWord (z.1, z.2, x, M))))
        (((z.1, z.2, x, M) : PtEnv), segRoot x0 cp (ptWord (z.1, z.2, x, M))) : ZMod M).val) =
      (∑ i ∈ Finset.range ((redShape z.1).m * z.2 + 1), truncCoef ev z.1 z.2 i * x ^ i) % M := by
  obtain ⟨-, hred, hdec, -⟩ := ptSel_inr ev b hb e z hz
  have hroot : segRoot x0 cp (ptWord (z.1, z.2, x, M)) = topS x0 cp (sdata (redShape z.1)) := by
    unfold segRoot
    rw [show ptWord (z.1, z.2, x, M) = eWord z.1 from rfl, hdec]
  rw [hroot]
  set n0 := topS x0 cp (sdata (redShape z.1)) with hn0
  set U := uTreeS c1 cp with hU
  have hh : (toTS U (ptLf ev)).height (((z.1, z.2, x, M) : PtEnv), n0) = U.height n0 := rfl
  rw [hh]
  have hv := toTS_valF (R := ZMod M) U (ptLf ev) ((z.1, z.2, x, M) : PtEnv) n0
    (fun n _ => uTreeS_heightOK c1 cp n) (U.height n0) n0 .refl le_rfl
  rw [hv]
  have hcong := valU_congr_reach U
    (fun o => ((ptLf ev ((z.1, z.2, x, M) : PtEnv) o : ℤ) : ZMod M))
    (envS (redShape z.1) (fun c y => P1_g (x : ZMod M) (P1_tr z.2 (redF ev z.1 c y)))) n0
    (fun n hn hk => P1_env ev z.1 z.2 x M _ hM (queryOKS_of_reach c1 cp x0 (redShape z.1) hred n hn hk))
    (fun n _ => uTreeS_heightOK c1 cp n)
    (U.height n0) n0 .refl
  have htop := valS_top (R := ZMod M) c1 cp x0 hc1 (redShape z.1) hred
    (fun c y => P1_g (x : ZMod M) (P1_tr z.2 (redF ev z.1 c y)))
  rw [hcong, htop, P1_sum]
  rw [← ZMod.val_natCast]
  push_cast
  rfl

end RingCSP.WFree
