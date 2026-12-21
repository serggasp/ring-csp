module

public import RingCSP.Zamir.ZOrbit
public import RingCSP.Zamir.ZSolveRuns

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- `optMin` keeps the bound "every value is below `M`". -/
private theorem ZCoreRuns_optMin_lt (M : ℕ) (a b : Option ℕ)
    (ha : ∀ w, a = some w → w < M) (hb : ∀ w, b = some w → w < M) :
    ∀ w, optMin a b = some w → w < M := by
  intro w h
  cases a with
  | none => exact hb w (by simpa [optMin] using h)
  | some x =>
    cases b with
    | none => exact ha w (by simpa [optMin] using h)
    | some y =>
      have hw : min x y = w := Option.some.inj h
      rw [← hw]
      exact lt_of_le_of_lt (min_le_left x y) (ha x rfl)

/-- A left fold of `optMin` over bounded values stays bounded. -/
private theorem ZCoreRuns_fold_lt {α : Type} (M : ℕ) (f : α → Option ℕ) (l : List α) :
    (∀ x ∈ l, ∀ w, f x = some w → w < M) → ∀ c : Option ℕ, (∀ w, c = some w → w < M) →
      ∀ w, (l.foldl (fun c x => optMin c (f x)) c) = some w → w < M := by
  induction l with
  | nil => intro _ c hc w h; exact hc w h
  | cons x l ih =>
    intro hf c hc w h
    exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _
      (ZCoreRuns_optMin_lt M c (f x) hc (hf x List.mem_cons_self)) w h

/-- A bounded option has size at most `Nat.size M + 2`. -/
private theorem ZCoreRuns_size_le (M : ℕ) (o : Option ℕ) (h : ∀ w, o = some w → w < M) :
    size o ≤ Nat.size M + 2 := by
  cases o with
  | none => rw [Groundwork.size_none]; omega
  | some w =>
    have hw : Nat.size w ≤ Nat.size M := Nat.size_le_size (le_of_lt (h w rfl))
    rw [Groundwork.size_some, Groundwork.size_nat]
    omega

/-- Sums of a constant bound over a list. -/
private theorem ZCoreRuns_sum_le {α : Type} (l : List α) (f : α → ℕ) (n : ℕ)
    (h : ∀ x ∈ l, f x ≤ n) : (l.map f).sum ≤ l.length * n := by
  have := List.sum_le_length_nsmul (l.map f) n (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx)
  simpa [smul_eq_mul] using this

/-- Candidates of an inner loop are below `Mw`. -/
private theorem ZCoreRuns_inner_lt (t : LECT) (r : List ℕ) (n0 : ℕ) :
    ∀ w, zInner t r n0 = some w → w < zMw t := by
  unfold zInner
  refine ZCoreRuns_fold_lt (zMw t) (fun r' => zCandV t r r' n0) (boundedLists (inB t r)) ?_ none
    (fun w h => by cases h)
  intro r' _ w h
  exact zCand_lt t r (scAnswer (zInst t r r') n0) w h

/-- Values of an outer list are below `Mw`. -/
private theorem ZCoreRuns_outer_lt (t : LECT) (r : List ℕ) (n0 : ℕ) :
    ∀ w, zOuter t r n0 = some w → w < zMw t := by
  unfold zOuter
  split_ifs with hg
  · exact ZCoreRuns_inner_lt t r n0
  · intro w h; cases h

/-- **The inner loop** at a kept profile `r`: the solver on every inner list. -/
private theorem ZCoreRuns_inner (c1 cp x0 n0 : ℕ) (t : LECT) (r : List ℕ) (Xt Xs Fi Sx : ℕ)
    (hsolve : ∀ r' ∈ boundedLists (inB t r), ∃ T S : ℕ,
      (zSolveM c1 cp x0 n0).Runs ((t, r), r') T S (zCandV t r r' n0) ∧ T ≤ Xt ∧ S ≤ Xs)
    (hFi : (boundedLists (inB t r)).length ≤ Fi)
    (hSi : ∀ r' ∈ boundedLists (inB t r), size (((t, r), r') : ZI) ≤ Sx) :
    (zInnerM c1 cp x0 n0).Runs (t, r) (Fi * (Xt + 1)) (Sx + (Nat.size (zMw t) + 2 + Xs) + 1)
      (zInner t r n0) := by
  have ho := orbit_boundedLists (fun x : ZO => inB x.1 x.2) (t, r)
  have hM : ∀ z ∈ ((boundedLists (inB t r)).map fun r' => ((t, r), r')),
      (zSolveM c1 cp x0 n0).Runs z Xt Xs (zCandV t r z.2 n0) := by
    intro z hz
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hz
    obtain ⟨T, S, hrun, hT, hS⟩ := hsolve r' hr'
    exact hrun.mono hT hS
  have hx : ∀ z ∈ ((boundedLists (inB t r)).map fun r' => ((t, r), r')), size z ≤ Sx := by
    intro z hz
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hz
    exact hSi r' hr'
  have hc : ∀ l, l <+: ((boundedLists (inB t r)).map fun r' => ((t, r), r')) →
      size (l.foldl (fun c x => optMin c (zCandV t r x.2 n0)) none) ≤ Nat.size (zMw t) + 2 := by
    intro l hl
    apply ZCoreRuns_size_le
    refine ZCoreRuns_fold_lt (zMw t) (fun z : ZI => zCandV t r z.2 n0) l ?_ none
      (fun w h => by cases h)
    intro x hx'
    obtain ⟨r', _, rfl⟩ := List.mem_map.1 (hl.subset hx')
    intro w h
    exact zCand_lt t r (scAnswer (zInst t r r') n0) w h
  have hR := Stepped.foldWhile_runs
    (start := fun o : ZO => some ((o, (inB o.1 o.2).map fun _ => 0) : ZI))
    (nxt := fun z : ZI => (nextBL (inB z.1.1 z.1.2) z.2).map fun r' => (z.1, r'))
    (M := zSolveM c1 cp x0 n0) (g := fun (acc : Option ℕ) (_ : ZI) (v : Option ℕ) => optMin acc v)
    (c₀ := fun _ : ZO => (none : Option ℕ)) (a := (t, r)) ho (fun _ => Xt)
    (fun z : ZI => zCandV t r z.2 n0) Sx (Nat.size (zMw t) + 2) Xs hM hx hc
  have hsum := ZCoreRuns_sum_le ((boundedLists (inB t r)).map fun r' => ((t, r), r'))
    (fun _ => Xt + 1) (Xt + 1) (fun _ _ => le_refl _)
  rw [List.length_map] at hsum
  have key : zInner t r n0 = ((boundedLists (inB t r)).map fun r' => ((t, r), r')).foldl
      (fun c x => optMin c (zCandV t r x.2 n0)) none := by
    unfold zInner; rw [List.foldl_map]
  unfold zInnerM
  rw [key]
  exact hR.mono (le_trans hsum (Nat.mul_le_mul hFi (le_refl _))) le_rfl

/-- **The body** of the outer loop at an outer list `r`: the inner loop for a kept profile, else
`none`. -/
private theorem ZCoreRuns_body (c1 cp x0 n0 : ℕ) (t : LECT) (r : List ℕ) (Xt Xs Fi Sx : ℕ)
    (hsolve : zGood t r = true → ∀ r' ∈ boundedLists (inB t r), ∃ T S : ℕ,
      (zSolveM c1 cp x0 n0).Runs ((t, r), r') T S (zCandV t r r' n0) ∧ T ≤ Xt ∧ S ≤ Xs)
    (hFi : zGood t r = true → (boundedLists (inB t r)).length ≤ Fi)
    (hSo : size ((t, r) : ZO) ≤ Sx)
    (hSi : ∀ r' ∈ boundedLists (inB t r), size (((t, r), r') : ZI) ≤ Sx) :
    (zBodyM c1 cp x0 n0).Runs (t, r) (Fi * (Xt + 1) + 1) (Sx + (Nat.size (zMw t) + 2) + Xs + 2)
      (zOuter t r n0) := by
  by_cases hg : zGood t r = true
  · have hI := ZCoreRuns_inner c1 cp x0 n0 t r Xt Xs Fi Sx (hsolve hg) (hFi hg) hSi
    have hb := Stepped.branch_runs_inl
      (sel := fun o : ZO => if zGood o.1 o.2 then Sum.inl o else Sum.inr o)
      (M₂ := Stepped.ofFun fun _ : ZO => (none : Option ℕ)) (a := (t, r)) (x := (t, r))
      (by simp [hg]) hI
    have hz : zOuter t r n0 = zInner t r n0 := by
      unfold zOuter; simp [hg]
    unfold zBodyM
    rw [hz]
    exact hb.mono (by omega) (by omega)
  · have hb := Stepped.branch_runs_inr
      (sel := fun o : ZO => if zGood o.1 o.2 then Sum.inl o else Sum.inr o)
      (M₁ := zInnerM c1 cp x0 n0) (a := (t, r)) (y := (t, r))
      (by simp [hg]) (Stepped.ofFun_runs (fun _ : ZO => (none : Option ℕ)) (t, r))
    have hz : zOuter t r n0 = none := by
      unfold zOuter; simp [hg]
    unfold zBodyM
    rw [hz]
    refine hb.mono (by omega) ?_
    show max (size ((t, r) : ZO)) (size (none : Option ℕ)) + 1 + 1 ≤ _
    rw [Groundwork.size_none]
    omega

/-- **The loops**: from uniform bounds `Xt`, `Xs` on the solver over the family, `Fi` on the
number of inner lists and `Sx` on the loop points, the run of `zCoreM`. -/
theorem zCoreM_runs (c1 cp x0 n0 : ℕ) (t : LECT) (Xt Xs Fi Sx : ℕ)
    (hsolve : ∀ r ∈ boundedLists (outB t), zGood t r = true → ∀ r' ∈ boundedLists (inB t r),
      ∃ T S : ℕ, (zSolveM c1 cp x0 n0).Runs ((t, r), r') T S (zCandV t r r' n0) ∧ T ≤ Xt ∧ S ≤ Xs)
    (hFi : ∀ r ∈ boundedLists (outB t), zGood t r = true → (boundedLists (inB t r)).length ≤ Fi)
    (hSo : ∀ r ∈ boundedLists (outB t), size ((t, r) : ZO) ≤ Sx)
    (hSi : ∀ r ∈ boundedLists (outB t), ∀ r' ∈ boundedLists (inB t r),
      size (((t, r), r') : ZI) ≤ Sx) :
    ∃ T S : ℕ, (zCoreM c1 cp x0 n0).Runs t T S (zAns t n0) ∧
      T ≤ (boundedLists (outB t)).length * (Fi * (Xt + 1) + 2) ∧
      S ≤ Xs + 2 * Sx + 2 * Nat.size (zMw t) + 12 := by
  have ho := orbit_boundedLists outB t
  have hM : ∀ x ∈ ((boundedLists (outB t)).map fun r => (t, r)),
      (zBodyM c1 cp x0 n0).Runs x (Fi * (Xt + 1) + 1) (Sx + (Nat.size (zMw t) + 2) + Xs + 2)
        (zOuter x.1 x.2 n0) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact ZCoreRuns_body c1 cp x0 n0 t r Xt Xs Fi Sx (hsolve r hr) (hFi r hr) (hSo r hr) (hSi r hr)
  have hx : ∀ x ∈ ((boundedLists (outB t)).map fun r => (t, r)), size x ≤ Sx := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact hSo r hr
  have hc : ∀ l, l <+: ((boundedLists (outB t)).map fun r => (t, r)) →
      size (l.foldl (fun c x => optMin c (zOuter x.1 x.2 n0)) none) ≤ Nat.size (zMw t) + 2 := by
    intro l hl
    apply ZCoreRuns_size_le
    refine ZCoreRuns_fold_lt (zMw t) (fun x : ZO => zOuter x.1 x.2 n0) l ?_ none
      (fun w h => by cases h)
    intro x hx'
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 (hl.subset hx')
    exact ZCoreRuns_outer_lt t r n0
  have hR := Stepped.foldWhile_runs
    (start := fun t : LECT => some ((t, (outB t).map fun _ => 0) : ZO))
    (nxt := fun o : ZO => (nextBL (outB o.1) o.2).map fun r => (o.1, r))
    (M := zBodyM c1 cp x0 n0) (g := fun (acc : Option ℕ) (_ : ZO) (v : Option ℕ) => optMin acc v)
    (c₀ := fun _ : LECT => (none : Option ℕ)) (a := t) ho (fun _ => Fi * (Xt + 1) + 1)
    (fun x : ZO => zOuter x.1 x.2 n0) Sx (Nat.size (zMw t) + 2) (Sx + (Nat.size (zMw t) + 2) + Xs + 2)
    hM hx hc
  have hzA : ((boundedLists (outB t)).map fun r => (t, r)).foldl
      (fun c x => optMin c (zOuter x.1 x.2 n0)) none = zAns t n0 := by
    unfold zAns; rw [List.foldl_map]
  have hsum := ZCoreRuns_sum_le ((boundedLists (outB t)).map fun r => (t, r))
    (fun _ => Fi * (Xt + 1) + 1 + 1) (Fi * (Xt + 1) + 2) (fun _ _ => le_refl _)
  rw [List.length_map] at hsum
  rw [← hzA]
  unfold zCoreM
  refine ⟨_, _, hR, le_trans (le_of_eq rfl) hsum, ?_⟩
  omega

end RingCSP.Zamir
