module

public import RingCSP.Sparse3.HMOrbit

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSP.Sparse2

/-- The invariant of the best pair found so far: its entries are bounded as the candidates. -/
def HMRule1Runs_Good (k c : ℕ) : Option (ℕ × List ℕ) → Prop
  | none => True
  | some (s, l) => s ≤ k ∧ l.length ≤ k ∧ ∀ y ∈ l, y ≤ c

theorem HMRule1Runs_sumLe (c : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ c) →
    (l.map fun x => size x + 1).sum ≤ l.length * (size c + 1)
  | [], _ => by simp
  | y :: ys, hl => by
    have hy : size y + 1 ≤ size c + 1 := by
      have h1 := Nat.size_le_size (hl y (by simp))
      rw [size_nat, size_nat]
      omega
    have ih := HMRule1Runs_sumLe c ys (fun x hx => hl x (by simp [hx]))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem HMRule1Runs_sizeList (k c : ℕ) (l : List ℕ) (hl : l.length ≤ k) (hc : ∀ x ∈ l, x ≤ c) :
    size l ≤ k * (size c + 1) + 1 := by
  have h1 := HMRule1Runs_sumLe c l hc
  have h2 : l.length * (size c + 1) ≤ k * (size c + 1) := Nat.mul_le_mul_right _ hl
  rw [size_list]
  omega

theorem HMRule1Runs_candLen (R : List ℕ) : (candOfR R).length = R.length := by
  simp [candOfR]

theorem HMRule1Runs_candMem (c : ℕ) (R : List ℕ) (hR : ∀ x ∈ R, 1 ≤ x ∧ x ≤ c) :
    ∀ y ∈ candOfR R, y ≤ c := by
  intro y hy
  unfold candOfR at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
  have := (hR x hx).2
  show x - 1 ≤ c
  omega

theorem HMRule1Runs_sOfL (hc : HCtx) (h : List (List ℕ)) (l : List ℕ) (s : ℕ)
    (hs : sOfL hc h l = some s) : s ≤ hcK hc := by
  unfold sOfL at hs
  have := List.find?_some hs
  simp [goodL] at this
  exact this.1.1.1.2

theorem HMRule1Runs_upd (hc : HCtx) (h : List (List ℕ)) (o : Option (ℕ × List ℕ)) (l : List ℕ)
    (ho : HMRule1Runs_Good (hcK hc) (hcC hc) o) (hl : l.length ≤ hcK hc ∧ ∀ y ∈ l, y ≤ hcC hc) :
    HMRule1Runs_Good (hcK hc) (hcC hc) (csUpd hc h o l) := by
  unfold csUpd
  cases hs : sOfL hc h l with
  | none => simpa [hs] using ho
  | some s =>
    have hgood : HMRule1Runs_Good (hcK hc) (hcC hc) (some (s, l)) :=
      ⟨HMRule1Runs_sOfL hc h l s hs, hl.1, hl.2⟩
    cases o with
    | none => simpa [hs] using hgood
    | some p =>
      obtain ⟨s0, l0⟩ := p
      by_cases hlt : s < s0 ∨ (s = s0 ∧ l0.length < l.length)
      · dsimp only
        rw [if_pos hlt]
        exact hgood
      · dsimp only
        rw [if_neg hlt]
        exact ho

theorem HMRule1Runs_foldGood : ∀ (P : List (R1In × List ℕ)) (acc : R1In × Option (ℕ × List ℕ)),
    HMRule1Runs_Good (hcK acc.1.1) (hcC acc.1.1) acc.2 →
    (∀ x ∈ P, x.2.length ≤ hcK acc.1.1 ∧ ∀ y ∈ x.2, 1 ≤ y ∧ y ≤ hcC acc.1.1) →
    (P.foldl (fun c x => (c.1, csUpd c.1.1 c.1.2 c.2 (candOfR x.2))) acc).1 = acc.1 ∧
    HMRule1Runs_Good (hcK acc.1.1) (hcC acc.1.1)
      (P.foldl (fun c x => (c.1, csUpd c.1.1 c.1.2 c.2 (candOfR x.2))) acc).2
  | [], _, ho, _ => ⟨rfl, ho⟩
  | x :: P, acc, ho, hP => by
    have hx := hP x (by simp)
    have hu := HMRule1Runs_upd acc.1.1 acc.1.2 acc.2 (candOfR x.2) ho
      ⟨by rw [HMRule1Runs_candLen]; exact hx.1,
       HMRule1Runs_candMem _ _ (fun y hy => hx.2 y hy)⟩
    simp only [List.foldl_cons]
    exact HMRule1Runs_foldGood P _ hu (fun y hy => hP y (by simp [hy]))

theorem HMRule1Runs_foldEq (hc : HCtx) (h : List (List ℕ)) :
    ∀ (ys : List (List ℕ)) (o : Option (ℕ × List ℕ)),
      (ys.map (fun R => (((hc, h) : R1In), R)) : List (R1In × List ℕ)).foldl
          (fun c x => (c.1, csUpd c.1.1 c.1.2 c.2 (candOfR x.2))) ((hc, h), o) =
        ((hc, h), (ys.map candOfR).foldl (csUpd hc h) o)
  | [], _ => rfl
  | R :: ys, o => by
    simp only [List.map_cons, List.foldl_cons]
    exact HMRule1Runs_foldEq hc h ys _

theorem HMRule1Runs_sizeOpt (k c : ℕ) (o : Option (ℕ × List ℕ)) (ho : HMRule1Runs_Good k c o) :
    size o ≤ k * (size c + 1) + k + 3 := by
  cases o with
  | none => simp
  | some p =>
    obtain ⟨s, l⟩ := p
    obtain ⟨h1, h2, h3⟩ := ho
    have hs : size s ≤ s + 1 := by
      rw [size_nat]
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := s))
      omega
    have hl := HMRule1Runs_sizeList k c l h2 h3
    have e : size ((s, l) : ℕ × List ℕ) = size s + size l := size_prod _
    rw [size_some, e]
    omega

theorem HMRule1Runs_sumMap {τ σ : Type} (f : σ → τ) (ys : List σ) :
    ((ys.map f).map (fun x => (fun _ : τ => 1) x + 1)).sum = 2 * ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem HMRule1Runs_main : ∃ C : ℕ, ∀ (hc : HCtx) (h : List (List ℕ)), 1 ≤ hcC hc → 1 ≤ hcK hc →
    ∃ T S : ℕ, rule1M.Runs (hc, h) T S (csRuleL hc h) ∧
      T ≤ C * ((combList (hcC hc) (min (hcK hc) (hcC hc))).length + 1) ∧
      S ≤ C * (size hc + size h + (hcK hc + 1) * (size (hcC hc) + 1) + 1) := by
  refine ⟨8, fun hc h h1 h2 => ?_⟩
  have hsa : size ((hc, h) : R1In) = size hc + size h := by simp [size_prod]
  by_cases hst : csStop hc h = true
  · -- the stop branch: one step, no query
    have hcs : csRuleL hc h = none := by simp [csRuleL, hst]
    have hsel : rule1Sel (hc, h) = .inl (hc, h) := by simp [rule1Sel, hst]
    have hr := Stepped.branch_runs_inl (M₂ := Stepped.mapOut
        (Stepped.foldWhile rule1Start rule1Next (Stepped.ofFun fun p : R1In × List ℕ => candOfR p.2)
          (fun acc _ l => (acc.1, csUpd acc.1.1 acc.1.2 acc.2 l)) fun a => (a, none)) rule1Fin)
      hsel (Stepped.ofFun_runs (fun _ : R1In => (none : RuleOut)) (hc, h))
    refine ⟨1, max (size ((hc, h) : R1In)) 1 + 2, ?_, ?_, ?_⟩
    · rw [hcs]
      exact Stepped.Runs.mono hr le_rfl (by simp)
    · omega
    · simp only [size_none] at *
      omega
  · -- the search branch
    have hst' : csStop hc h = false := by simpa using hst
    have hsel : rule1Sel (hc, h) = .inr (hc, h) := by simp [rule1Sel, hst']
    have hmem : ∀ R ∈ combList (hcC hc) (min (hcK hc) (hcC hc)),
        R.length ≤ hcK hc ∧ ∀ x ∈ R, 1 ≤ x ∧ x ≤ hcC hc := by
      intro R hR
      have hm1 : 1 ≤ min (hcK hc) (hcC hc) := Nat.le_min.mpr ⟨h2, h1⟩
      have hmc : min (hcK hc) (hcC hc) ≤ hcC hc := min_le_right _ _
      obtain ⟨hl, -, hx⟩ := (LComb_mem _ _ hm1 hmc R).1 hR
      exact ⟨le_trans hl (min_le_left _ _), hx⟩
    have hO := HMOrbit_rule1 (hc, h) h1 h2
    have hW : hcK hc ≤ hcK hc * (size (hcC hc) + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hQ : (hcK hc + 1) * (size (hcC hc) + 1)
        = hcK hc * (size (hcC hc) + 1) + (size (hcC hc) + 1) := Nat.succ_mul _ _
    -- sizes of the orbit states and of the first-stage candidates
    have hx : ∀ x ∈ (combList (hcC hc) (min (hcK hc) (hcC hc))).map (fun R => (((hc, h) : R1In), R)),
        size x ≤ size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + 1) := by
      intro x hxm
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hxm
      have := HMRule1Runs_sizeList (hcK hc) (hcC hc) R (hmem R hR).1 (fun x hx => (hmem R hR).2 x hx |>.2)
      have h3' : size (((hc, h) : R1In), R) = size ((hc, h) : R1In) + size R := size_prod _
      show size (((hc, h) : R1In), R) ≤ _
      rw [h3']
      omega
    have hM : ∀ x ∈ (combList (hcC hc) (min (hcK hc) (hcC hc))).map (fun R => (((hc, h) : R1In), R)),
        (Stepped.ofFun fun p : R1In × List ℕ => candOfR p.2).Runs x ((fun _ => 1) x)
          (size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + 2))
          ((fun p : R1In × List ℕ => candOfR p.2) x) := by
      intro x hxm
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hxm
      refine Stepped.Runs.mono (Stepped.ofFun_runs (fun p : R1In × List ℕ => candOfR p.2) _) le_rfl ?_
      have h1' := HMRule1Runs_sizeList (hcK hc) (hcC hc) R (hmem R hR).1 (fun x hx => (hmem R hR).2 x hx |>.2)
      have h2' := HMRule1Runs_sizeList (hcK hc) (hcC hc) (candOfR R) (by rw [HMRule1Runs_candLen]; exact (hmem R hR).1)
        (HMRule1Runs_candMem _ _ (fun x hx => (hmem R hR).2 x hx))
      have h3' : size (((hc, h) : R1In), R) = size ((hc, h) : R1In) + size R := size_prod _
      show max (size (((hc, h) : R1In), R)) (size (candOfR R)) + 1 ≤ _
      rw [h3']
      omega
    -- the prefixes of the candidate list: bounded accumulators
    have hSc : ∀ l, l <+: (combList (hcC hc) (min (hcK hc) (hcC hc))).map (fun R => (((hc, h) : R1In), R)) →
        size (l.foldl (fun c x => (c.1, csUpd c.1.1 c.1.2 c.2 (candOfR x.2)))
          (((hc, h) : R1In), (none : Option (ℕ × List ℕ)))) ≤
          size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + hcK hc + 3) := by
      intro P hP
      have hcond : ∀ x ∈ P, x.2.length ≤ hcK (((hc, h) : R1In), (none : Option (ℕ × List ℕ))).1.1 ∧
          ∀ y ∈ x.2, 1 ≤ y ∧ y ≤ hcC (((hc, h) : R1In), (none : Option (ℕ × List ℕ))).1.1 := by
        intro x hx
        obtain ⟨R, hR, rfl⟩ := List.mem_map.1 (hP.subset hx)
        exact hmem R hR
      have key := HMRule1Runs_foldGood P (((hc, h) : R1In), (none : Option (ℕ × List ℕ))) trivial hcond
      have hsz := HMRule1Runs_sizeOpt (hcK hc) (hcC hc) _ key.2
      rw [size_prod, key.1]
      dsimp only
      exact Nat.add_le_add_left hsz _
    have hfold := Stepped.foldWhile_runs (start := rule1Start) (nxt := rule1Next)
      (M := Stepped.ofFun fun p : R1In × List ℕ => candOfR p.2)
      (g := fun acc _ l => (acc.1, csUpd acc.1.1 acc.1.2 acc.2 l))
      (c₀ := fun a => (a, none)) hO (fun _ => 1) (fun x => candOfR x.2)
      (size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + 1))
      (size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + hcK hc + 3))
      (size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + 2)) hM hx hSc
    have hT : (((combList (hcC hc) (min (hcK hc) (hcC hc))).map (fun R => (((hc, h) : R1In), R))).map
        (fun x => (fun _ => 1) x + 1)).sum = 2 * (combList (hcC hc) (min (hcK hc) (hcC hc))).length := by
      exact HMRule1Runs_sumMap _ _
    have hfold' : (Stepped.foldWhile rule1Start rule1Next
        (Stepped.ofFun fun p : R1In × List ℕ => candOfR p.2)
        (fun acc _ l => (acc.1, csUpd acc.1.1 acc.1.2 acc.2 l)) fun a => (a, none)).Runs (hc, h)
        (2 * (combList (hcC hc) (min (hcK hc) (hcC hc))).length)
        (size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + 1) +
          ((size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + hcK hc + 3)) +
            (size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + 2))) + 1)
        (((hc, h) : R1In), ((combList (hcC hc) (min (hcK hc) (hcC hc))).map candOfR).foldl (csUpd hc h) none) := by
      rw [← HMRule1Runs_foldEq hc h (combList (hcC hc) (min (hcK hc) (hcC hc))) none]
      exact Stepped.Runs.mono hfold (le_of_eq hT) le_rfl
    have hr := Stepped.branch_runs_inr (M₁ := Stepped.ofFun fun _ : R1In => (none : RuleOut)) hsel
      (Stepped.mapOut_runs (f := rule1Fin) hfold')
    have hcs : csRuleL hc h = rule1Fin (((hc, h) : R1In),
        ((combList (hcC hc) (min (hcK hc) (hcC hc))).map candOfR).foldl (csUpd hc h) none) := by
      simp only [csRuleL, candL, rule1Fin, hst']
      cases ((combList (hcC hc) (min (hcK hc) (hcC hc))).map candOfR).foldl (csUpd hc h) none with
      | none => rfl
      | some p => rfl
    refine ⟨2 * (combList (hcC hc) (min (hcK hc) (hcC hc))).length,
      size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + 1) +
        (size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + hcK hc + 3) +
          (size ((hc, h) : R1In) + (hcK hc * (size (hcC hc) + 1) + 2))) + 1 + 1, ?_, ?_, ?_⟩
    · rw [hcs]
      exact Stepped.Runs.mono hr le_rfl le_rfl
    · omega
    · omega

end RingCSP.Sparse3
