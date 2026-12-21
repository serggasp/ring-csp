module

public import RingCSP.ContSp.WhileRuns
public import RingCSP.ContSp.KSDefs

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSP.Cont

/-- The Bool test of an element of the loop: `x ∉ F ∪ R` and `mem (insert x F)`. -/
private def K3_g (F R : List ℕ) (mem : Finset ℕ → Bool) (y : ℕ) : Bool :=
  !(F.contains y || R.contains y) && mem (insert y F.toFinset)

private theorem K3_size_pair {α β : Type} [HasSize α] [HasSize β] (a : α) (b : β) :
    size (a, b) = size a + size b := rfl

private theorem K3_size_nil : size ([] : List ℕ) = 1 := by
  change (([] : List ℕ).map fun x => size x + 1).sum + 1 = 1
  simp

private theorem K3_size_cons (a : ℕ) (A : List ℕ) : size (a :: A) = size a + 1 + size A := by
  change ((a :: A).map fun x => size x + 1).sum + 1 =
    size a + 1 + ((A.map fun x => size x + 1).sum + 1)
  simp only [List.map_cons, List.sum_cons]
  omega

private theorem K3_size_app (A : List ℕ) (x : ℕ) : size (A ++ [x]) = size A + size x + 1 := by
  induction A with
  | nil => simp only [List.nil_append, K3_size_cons, K3_size_nil]; omega
  | cons a A ih => rw [List.cons_append, K3_size_cons, K3_size_cons, ih]; omega

private theorem K3_size_nat {a u : ℕ} (h : a ≤ u) : size a ≤ size u := by
  change a.size + 1 ≤ u.size + 1
  have := Nat.size_le_size h
  omega

private theorem K3_size_list {u : ℕ} : ∀ A : List ℕ, (∀ y ∈ A, y ≤ u) →
    size A ≤ A.length * (size u + 2) + 1
  | [], _ => by rw [K3_size_nil]; simp
  | a :: A, h => by
    have ha : size a ≤ size u := K3_size_nat (h a (by simp))
    have hA := K3_size_list A (fun y hy => h y (by simp [hy]))
    rw [K3_size_cons, List.length_cons]
    have e : (A.length + 1) * (size u + 2) = A.length * (size u + 2) + (size u + 2) := by ring
    rw [e]
    omega

private theorem K3_size_bound {u : ℕ} (A : List ℕ) (hu : ∀ y ∈ A, y ≤ u) (hl : A.length ≤ u) :
    size A ≤ (u + 2) * (size u + 2) := by
  have h1 := K3_size_list A hu
  have h2 : A.length * (size u + 2) ≤ u * (size u + 2) := Nat.mul_le_mul_right _ hl
  have h3 : (u + 2) * (size u + 2) = u * (size u + 2) + 2 * (size u + 2) := by ring
  rw [h3]
  omega

private theorem K3_toFinset (F : List ℕ) (x : ℕ) :
    (F.orderedInsert (· ≤ ·) x).toFinset = insert x F.toFinset := by
  ext y
  simp [List.mem_orderedInsert]

private theorem K3_range (x u : ℕ) (h : x < u) :
    List.range' x (u - x) = x :: List.range' (x + 1) (u - (x + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, u - x = n + 1 := ⟨u - x - 1, by omega⟩
  rw [hn, show u - (x + 1) = n by omega]
  rfl

/-- The size of a loop state, exactly. -/
private theorem K3_size_state {C : Type} [HasSize C] (ctx : C) (u ℓ : ℕ) (F R : List ℕ) (x : ℕ)
    (A : List ℕ) :
    size (ctx, ((u, ℓ), F, R), x, A) =
      size ctx + size u + size ℓ + size F + size R + size x + size A := by
  simp only [K3_size_pair]
  omega

private theorem K3_sel_skip {C : Type} [HasSize C] (ctx : C) (u ℓ : ℕ) (F R : List ℕ) (x : ℕ)
    (A : List ℕ) (hk : x < u) (hs : (F.contains x || R.contains x) = true) :
    actSel (ctx, ((u, ℓ), F, R), x, A) = .inr (.inl (ctx, ((u, ℓ), F, R), x + 1, A)) := by
  unfold actSel
  dsimp only
  rw [if_neg (by omega), if_pos hs]

private theorem K3_sel_query {C : Type} [HasSize C] (ctx : C) (u ℓ : ℕ) (F R : List ℕ) (x : ℕ)
    (A : List ℕ) (hk : x < u) (hs : (F.contains x || R.contains x) = false) :
    actSel (ctx, ((u, ℓ), F, R), x, A) = .inr (.inr (ctx, ((u, ℓ), F, R), x, A)) := by
  unfold actSel
  dsimp only
  rw [if_neg (by omega), if_neg (by rw [hs]; simp)]

private theorem K3_sel_stop {C : Type} [HasSize C] (ctx : C) (u ℓ : ℕ) (F R : List ℕ) (x : ℕ)
    (A : List ℕ) (hk : u ≤ x) : actSel (ctx, ((u, ℓ), F, R), x, A) = .inl A := by
  unfold actSel
  dsimp only
  rw [if_pos hk]

/-- An element skipped (`x ∈ F ∪ R`): one step. -/
private theorem K3_skip {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (ctx : C)
    (u ℓ : ℕ) (F R : List ℕ) (x : ℕ) (A : List ℕ) (hk : x < u)
    (hs : (F.contains x || R.contains x) = true) :
    ∃ S : ℕ, S ≤ size ctx + size u + size ℓ + size F + size R + size x + size A + size u + 4 ∧
      (actBody O).Runs (ctx, ((u, ℓ), F, R), x, A) 1 S
        (Sum.inl (ctx, ((u, ℓ), F, R), x + 1, A)) := by
  have h1 := Stepped.ofFun_runs (Sum.inl : AS C → AS C ⊕ List ℕ)
    (ctx, ((u, ℓ), F, R), x + 1, A)
  have h2 : (actBody O).Runs (ctx, ((u, ℓ), F, R), x, A) 1 _ _ :=
    Stepped.branch_runs_inr (K3_sel_skip ctx u ℓ F R x A hk hs)
      (Stepped.branch_runs_inl rfl h1)
  refine ⟨_, ?_, h2⟩
  have e1 : size (ctx, ((u, ℓ), F, R), x + 1, A) =
      size ctx + size u + size ℓ + size F + size R + size (x + 1) + size A :=
    K3_size_state ctx u ℓ F R (x + 1) A
  have e2 : size (ctx, ((u, ℓ), F, R), x, A) =
      size ctx + size u + size ℓ + size F + size R + size x + size A :=
    K3_size_state ctx u ℓ F R x A
  have e3 : size (x + 1) ≤ size u := K3_size_nat (by omega)
  have e4 : size (Sum.inl (ctx, ((u, ℓ), F, R), x + 1, A) : AS C ⊕ List ℕ) =
      size (ctx, ((u, ℓ), F, R), x + 1, A) + 1 := rfl
  rw [e4, e1]
  rw [e1] at e4
  rw [e2] at *
  omega

/-- An element with `x ∉ F ∪ R`: one query and one step. -/
private theorem K3_query {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (ctx : C)
    (u ℓ : ℕ) (mem : Finset ℕ → Bool) (F R : List ℕ) (x : ℕ) (A : List ℕ) (tO SO : ℕ)
    (hk : x < u) (hs : (F.contains x || R.contains x) = false)
    (hq : O.Runs (ctx, F.orderedInsert (· ≤ ·) x) tO SO (mem (insert x F.toFinset))) :
    ∃ S : ℕ, S ≤ size ctx + size u + size ℓ + size F + size R + size x + size A + size u + SO + 8 ∧
      (actBody O).Runs (ctx, ((u, ℓ), F, R), x, A) (tO + 1 + 1) S
        (Sum.inl (ctx, ((u, ℓ), F, R), x + 1,
          if mem (insert x F.toFinset) then A ++ [x] else A)) := by
  have hu : actUpd ((ctx, ((u, ℓ), F, R), x, A), mem (insert x F.toFinset)) =
      Sum.inl (ctx, ((u, ℓ), F, R), x + 1,
        if mem (insert x F.toFinset) then A ++ [x] else A) := rfl
  have h1 : (Stepped.mapIn actAsk O).Runs (ctx, ((u, ℓ), F, R), x, A) tO SO (mem (insert x F.toFinset)) :=
    Stepped.mapIn_runs hq
  have h2 := Stepped.bind_runs h1
    (Stepped.ofFun_runs (actUpd) ((ctx, ((u, ℓ), F, R), x, A), mem (insert x F.toFinset)))
  have h3 := Stepped.branch_runs_inr (sel := actSel)
    (M₁ := Stepped.ofFun (Sum.inr : List ℕ → AS C ⊕ List ℕ))
    (M₂ := Stepped.branch id (Stepped.ofFun (Sum.inl : AS C → AS C ⊕ List ℕ))
      (Stepped.bind (Stepped.mapIn actAsk O) (Stepped.ofFun actUpd)))
    (K3_sel_query ctx u ℓ F R x A hk hs)
    (Stepped.branch_runs_inr (sel := id) (M₁ := Stepped.ofFun (Sum.inl : AS C → AS C ⊕ List ℕ))
      (M₂ := Stepped.bind (Stepped.mapIn actAsk O) (Stepped.ofFun actUpd))
      (a := Sum.inr (ctx, ((u, ℓ), F, R), x, A)) (y := (ctx, ((u, ℓ), F, R), x, A)) rfl h2)
  have hB : ∀ b : Bool, size b = 1 := fun _ => rfl
  have hsz : ∀ b : Bool, size (actUpd ((ctx, ((u, ℓ), F, R), x, A), b)) ≤
      size ctx + size u + size ℓ + size F + size R + size x + size A + size u + 2 := by
    intro b
    have e : actUpd ((ctx, ((u, ℓ), F, R), x, A), b) =
        Sum.inl (ctx, ((u, ℓ), F, R), x + 1, if b then A ++ [x] else A) := by
      cases b <;> rfl
    rw [e]
    have e3 : size (x + 1) ≤ size u := K3_size_nat (by omega)
    have e4 : size (Sum.inl (ctx, ((u, ℓ), F, R), x + 1, if b then A ++ [x] else A) : AS C ⊕ List ℕ) =
        size (ctx, ((u, ℓ), F, R), x + 1, if b then A ++ [x] else A) + 1 := rfl
    rw [e4]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [K3_size_state]
      omega
    · simp only [if_true]
      rw [K3_size_state, K3_size_app]
      omega
  rw [← hu]
  refine ⟨_, ?_, h3⟩
  have hb := hsz (mem (insert x F.toFinset))
  have hs1 : size (ctx, ((u, ℓ), F, R), x, A) =
      size ctx + size u + size ℓ + size F + size R + size x + size A := K3_size_state ctx u ℓ F R x A
  have hs2 : size ((ctx, ((u, ℓ), F, R), x, A), mem (insert x F.toFinset)) =
      size (ctx, ((u, ℓ), F, R), x, A) + 1 := by
    rw [K3_size_pair, hB]
  omega

/-- The loop ends at `x ≥ u`: one body step, then the stop. -/
private theorem K3_stop_run {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (ctx : C)
    (u ℓ : ℕ) (F R : List ℕ) (x : ℕ) (A : List ℕ) (hk : u ≤ x) :
    ∃ S : ℕ, S ≤ size A + 4 ∧ (whileM (actBody O)).Runs (ctx, ((u, ℓ), F, R), x, A) 2 S A := by
  have h1 := Stepped.ofFun_runs (Sum.inr : List ℕ → AS C ⊕ List ℕ) A
  have h2 : (actBody O).Runs (ctx, ((u, ℓ), F, R), x, A) 1 _ (Sum.inr A) :=
    Stepped.branch_runs_inl (K3_sel_stop ctx u ℓ F R x A hk) h1
  have h3 := whileM_stop (actBody O) h2
  refine ⟨_, ?_, h3⟩
  have e : size (Sum.inr A : AS C ⊕ List ℕ) = size A + 1 := rfl
  omega

/-- The loop, by induction on `u - x`: the output is `A` followed by the accepted `y ∈ [x, u)`. -/
private theorem K3_loop {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (ctx : C)
    (u ℓ : ℕ) (mem : Finset ℕ → Bool) (F R : List ℕ) (tO SO : ℕ) (hF : F.length + 1 ≤ ℓ)
    (hFu : ∀ y ∈ F, y < u)
    (hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) →
      O.Runs (ctx, q) tO SO (mem q.toFinset)) :
    ∀ k : ℕ, ∀ (x : ℕ) (A : List ℕ), u - x ≤ k → x ≤ u → A.length ≤ x → (∀ y ∈ A, y < x) →
    ∃ T S : ℕ, (whileM (actBody O)).Runs (ctx, ((u, ℓ), F, R), x, A) T S
        (A ++ (List.range' x (u - x)).filter (K3_g F R mem)) ∧
      T ≤ (u - x + 1) * (tO + 3) ∧
      S ≤ size ctx + size F + size R + size ℓ + 5 * size u + (u + 2) * (size u + 2) + SO + 9 := by
  have hsu : ∀ v : ℕ, 1 ≤ size v := fun v => by change 1 ≤ v.size + 1; omega
  have stop : ∀ (x : ℕ) (A : List ℕ), u ≤ x → x ≤ u → A.length ≤ x → (∀ y ∈ A, y < x) →
      ∃ T S : ℕ, (whileM (actBody O)).Runs (ctx, ((u, ℓ), F, R), x, A) T S
        (A ++ (List.range' x (u - x)).filter (K3_g F R mem)) ∧
      T ≤ (u - x + 1) * (tO + 3) ∧
      S ≤ size ctx + size F + size R + size ℓ + 5 * size u + (u + 2) * (size u + 2) + SO + 9 := by
    intro x A hk hxu hAl hAx
    obtain ⟨S, hS, hr⟩ := K3_stop_run O ctx u ℓ F R x A hk
    have hx : u - x = 0 := by omega
    have hM := K3_size_bound (u := u) A (fun y hy => by have := hAx y hy; omega) (by omega)
    have hpos : 1 * (tO + 3) ≤ (u - x + 1) * (tO + 3) := Nat.mul_le_mul_right _ (by omega)
    have e : A ++ (List.range' x (u - x)).filter (K3_g F R mem) = A := by
      rw [hx]; simp
    refine ⟨2, S, ?_, ?_, ?_⟩
    · rw [e]; exact hr
    · omega
    · have := hsu u
      omega
  intro k
  induction k with
  | zero =>
    intro x A hk hxu hAl hAx
    exact stop x A (by omega) hxu hAl hAx
  | succ k ih =>
    intro x A hk hxu hAl hAx
    by_cases hx : u ≤ x
    · exact stop x A hx hxu hAl hAx
    have hxu' : x < u := by omega
    have hsu' := hsu u
    have hsx : size x ≤ size u := K3_size_nat (by omega)
    by_cases hs : (F.contains x || R.contains x) = true
    · obtain ⟨S0, hS0, hr0⟩ := K3_skip O ctx u ℓ F R x A hxu' hs
      obtain ⟨T', S', hr', hT', hS'⟩ := ih (x + 1) A (by omega) (by omega) (by omega)
        (fun y hy => by have := hAx y hy; omega)
      have hc := whileM_cont (actBody O) hr0 hr'
      have hM := K3_size_bound (u := u) A (fun y hy => by have := hAx y hy; omega) (by omega)
      have hgx : K3_g F R mem x = false := by unfold K3_g; rw [hs]; simp
      have eo : A ++ (List.range' x (u - x)).filter (K3_g F R mem) =
          A ++ (List.range' (x + 1) (u - (x + 1))).filter (K3_g F R mem) := by
        rw [K3_range x u hxu', List.filter_cons, hgx]
        simp
      have hid : (u - x + 1) * (tO + 3) = (u - (x + 1) + 1) * (tO + 3) + (tO + 3) := by
        rw [show u - x + 1 = (u - (x + 1) + 1) + 1 by omega]; ring
      refine ⟨1 + 1 + T', max (S0 + 1) S', ?_, ?_, ?_⟩
      · rw [eo]; exact hc
      · omega
      · have hS1 : S0 + 1 ≤ size ctx + size F + size R + size ℓ + 5 * size u + (u + 2) * (size u + 2) + SO + 9 := by
          omega
        exact max_le hS1 hS'
    · have hs' : (F.contains x || R.contains x) = false := by simpa using hs
      have hq := hO (F.orderedInsert (· ≤ ·) x)
        (by
          have := (List.perm_orderedInsert (· ≤ ·) x F).length_eq
          simp only [List.length_cons] at this
          omega)
        (fun y hy => by
          rcases (List.mem_orderedInsert _).1 hy with h1 | h1
          · omega
          · exact hFu y h1)
      rw [K3_toFinset] at hq
      obtain ⟨S0, hS0, hr0⟩ := K3_query O ctx u ℓ mem F R x A tO SO hxu' hs' hq
      have hlen : (if mem (insert x F.toFinset) then A ++ [x] else A).length ≤ x + 1 := by
        split_ifs
        · simp only [List.length_append, List.length_singleton]; omega
        · omega
      have hel : ∀ y ∈ (if mem (insert x F.toFinset) then A ++ [x] else A), y < x + 1 := by
        intro y hy
        split_ifs at hy with hb
        · rcases List.mem_append.1 hy with h1 | h1
          · have := hAx y h1; omega
          · simp at h1; omega
        · have := hAx y hy; omega
      obtain ⟨T', S', hr', hT', hS'⟩ := ih (x + 1)
        (if mem (insert x F.toFinset) then A ++ [x] else A) (by omega) (by omega) hlen hel
      have hc := whileM_cont (actBody O) hr0 hr'
      have hM := K3_size_bound (u := u) A (fun y hy => by have := hAx y hy; omega) (by omega)
      have hgx : K3_g F R mem x = mem (insert x F.toFinset) := by
        unfold K3_g; rw [hs']; simp
      have eo : A ++ (List.range' x (u - x)).filter (K3_g F R mem) =
          (if mem (insert x F.toFinset) then A ++ [x] else A) ++
            (List.range' (x + 1) (u - (x + 1))).filter (K3_g F R mem) := by
        rw [K3_range x u hxu', List.filter_cons, hgx]
        by_cases hb : mem (insert x F.toFinset) = true <;> simp [hb]
      have hid : (u - x + 1) * (tO + 3) = (u - (x + 1) + 1) * (tO + 3) + (tO + 3) := by
        rw [show u - x + 1 = (u - (x + 1) + 1) + 1 by omega]; ring
      refine ⟨tO + 1 + 1 + 1 + T', max (S0 + 1) S', ?_, ?_, ?_⟩
      · rw [eo]; exact hc
      · omega
      · exact max_le (by omega) hS'

/-- The output of the loop from `(0, [])` is the sorted list of the active elements. -/
private theorem K3_out (u : ℕ) (F R : List ℕ) (mem : Finset ℕ → Bool) :
    ([] ++ (List.range' 0 (u - 0)).filter (K3_g F R mem)) =
      sortL (active u mem ⟨F.toFinset, R.toFinset⟩) := by
  rw [List.nil_append, Nat.sub_zero, ← List.range_eq_range']
  unfold sortL
  have hs1 : ((List.range u).filter (K3_g F R mem)).SortedLT :=
    (((List.pairwise_lt_range : List.Pairwise (· < ·) (List.range u))).sublist
      List.filter_sublist).sortedLT
  have hs2 := Finset.sortedLT_sort (active u mem ⟨F.toFinset, R.toFinset⟩)
  refine List.SortedLT.eq_of_mem_iff hs1 hs2 ?_
  intro y
  rw [Finset.mem_sort]
  simp only [List.mem_filter, List.mem_range, active, Finset.mem_filter, Finset.mem_range,
    K3_g, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, List.contains_iff_mem,
    decide_eq_true_eq, Bool.not_eq_true]
  have c1 : ∀ (L : List ℕ) (z : ℕ), L.contains z = false ↔ z ∉ L.toFinset := by
    intro L z
    rw [Bool.eq_false_iff, Ne, List.mem_toFinset, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, by rwa [← c1], by rwa [← c1], h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨(c1 F y).2 h2, (c1 R y).2 h3⟩, h4⟩

/-- **K3.** The active elements, increasing. -/
theorem actM_runs : ∃ c : ℕ, ∀ {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (x : C)
    (u ℓ : ℕ) (mem : Finset ℕ → Bool) (F R : List ℕ) (tO SO : ℕ),
    F.length + 1 ≤ ℓ → (∀ y ∈ F, y < u) →
    (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
    ∃ T S : ℕ, (actM O).Runs (x, ((u, ℓ), F, R)) T S
        (sortL (active u mem ⟨F.toFinset, R.toFinset⟩)) ∧
      T ≤ c * (u + 2) * (tO + 2) ∧
      S ≤ c * (size x + SO + size F + size R + size ℓ + (u + 2) * (size u + 2)) := by
  refine ⟨10, ?_⟩
  intro C _ O x u ℓ mem F R tO SO hF hFu hO
  obtain ⟨T, S, hr, hT, hS⟩ := K3_loop O x u ℓ mem F R tO SO hF hFu hO (u - 0) 0 []
    (by omega) (Nat.zero_le _) (by simp) (by simp)
  rw [K3_out u F R mem] at hr
  have hsu : size u ≤ (u + 2) * (size u + 2) := by
    have h1 : 1 * (size u + 2) ≤ (u + 2) * (size u + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpos : 1 ≤ size u := by change 1 ≤ u.size + 1; omega
  have hM6 : 6 ≤ (u + 2) * (size u + 2) := by
    have h1 : 2 * 3 ≤ (u + 2) * (size u + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨T, S, ?_, ?_, ?_⟩
  · unfold actM
    exact Stepped.mapIn_runs hr
  · have h1 : (u - 0 + 1) * (tO + 3) ≤ 10 * (u + 2) * (tO + 2) := by
      rw [Nat.sub_zero]
      nlinarith
    omega
  · omega

end RingCSP.ContSp
