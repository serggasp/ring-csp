module

public import RingCSP.Sparse3.HMRule1Runs
public import RingCSP.ContSp.WhileRuns
public import RingCSP.Sparse3.HBSubs

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSP.Sparse2

private theorem HMRun1Runs_size_nil {α : Type} [HasSize α] : size ([] : List α) = 1 := rfl

private theorem HMRun1Runs_size_cons {α : Type} [HasSize α] (a : α) (l : List α) :
    size (a :: l) = size a + 1 + size l := by
  show ((a :: l).map fun x => size x + 1).sum + 1 = size a + 1 + ((l.map fun x => size x + 1).sum + 1)
  simp only [List.map_cons, List.sum_cons]
  omega

private theorem HMRun1Runs_size_append {α : Type} [HasSize α] (l₁ l₂ : List α) :
    size (l₁ ++ l₂) + 1 = size l₁ + size l₂ := by
  induction l₁ with
  | nil => rw [List.nil_append, HMRun1Runs_size_nil]; omega
  | cons a l ih => rw [List.cons_append, HMRun1Runs_size_cons, HMRun1Runs_size_cons]; omega

private theorem HMRun1Runs_size_sublist {α : Type} [HasSize α] {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : size l₁ ≤ size l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [HMRun1Runs_size_cons]; omega
  | cons_cons a _ ih => rw [HMRun1Runs_size_cons, HMRun1Runs_size_cons]; omega

private theorem HMRun1Runs_hunion (acc f : List (List ℕ)) :
    size (hunion acc f) + 1 ≤ size acc + size f := by
  induction f generalizing acc with
  | nil => simp [hunion]
  | cons e f ih =>
    have h1 := ih (hins e acc)
    have h2 : size (hins e acc) ≤ size acc + size e + 1 := by
      unfold hins
      split
      · omega
      · have := HMRun1Runs_size_append acc [e]
        rw [HMRun1Runs_size_cons, HMRun1Runs_size_nil] at this
        omega
    have e1 : hunion acc (e :: f) = hunion (hins e acc) f := rfl
    rw [e1, HMRun1Runs_size_cons]
    omega

private theorem HMRun1Runs_mapdiff (l : List ℕ) (g : List (List ℕ)) :
    size (g.map fun e => ldiff e l) ≤ size g := by
  induction g with
  | nil => exact le_rfl
  | cons e g ih =>
    rw [List.map_cons, HMRun1Runs_size_cons, HMRun1Runs_size_cons]
    have : size (ldiff e l) ≤ size e := HMRun1Runs_size_sublist List.filter_sublist
    omega

private theorem HMRun1Runs_hslink (l : List ℕ) (h : List (List ℕ)) (s : ℕ) :
    size (hslink l h s) ≤ size h := by
  unfold hslink hdedup
  have h1 := HMRun1Runs_hunion [] ((h.filter fun e => e.length == s && lsub l e).map fun e => ldiff e l)
  have h2 := HMRun1Runs_mapdiff l (h.filter fun e => e.length == s && lsub l e)
  have h3 := HMRun1Runs_size_sublist (List.filter_sublist (l := h) (p := fun e => e.length == s && lsub l e))
  rw [HMRun1Runs_size_nil] at h1
  omega

private theorem HMRun1Runs_fold (hc : HCtx) (h : List (List ℕ)) (ls : List (List ℕ)) :
    ∀ (acc : Option (ℕ × List ℕ)) (s : ℕ) (l : List ℕ), ls.foldl (csUpd hc h) acc = some (s, l) →
      acc = some (s, l) ∨ l ∈ ls := by
  induction ls with
  | nil => intro acc s l e; exact .inl e
  | cons a ls ih =>
    intro acc s l e
    rcases ih _ s l e with e' | e'
    · unfold csUpd at e'
      split at e'
      · exact .inl e'
      · split at e'
        · cases e'; exact .inr List.mem_cons_self
        · split at e'
          · cases e'; exact .inr List.mem_cons_self
          · exact .inl e'
    · exact .inr (List.mem_cons_of_mem _ e')

private theorem HMRun1Runs_sizeL (c k : ℕ) (l : List ℕ) (hlen : l.length ≤ k)
    (hv : ∀ v ∈ l, v < c) : size l ≤ (k + 1) * (size c + 1) := by
  induction l generalizing k with
  | nil => rw [HMRun1Runs_size_nil]; nlinarith
  | cons a l ih =>
    rw [HMRun1Runs_size_cons]
    have ha : a < c := hv a List.mem_cons_self
    have h1 := ih (k - 1) (by simp at hlen; omega) (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
    have h2 : size a ≤ size c := by
      show Nat.size a + 1 ≤ Nat.size c + 1
      have := Nat.size_le_size ha.le
      omega
    simp at hlen
    have hk : k = (k - 1) + 1 := by omega
    rw [hk]
    nlinarith

private theorem HMRun1Runs_sizeRule (hc : HCtx) (h : List (List ℕ)) (hC : 1 ≤ hcC hc)
    (hK : 1 ≤ hcK hc) : size (csRuleL hc h) ≤ size h + (hcK hc + 1) * (size (hcC hc) + 1) + 1 := by
  unfold csRuleL
  split
  · show 1 ≤ _; omega
  · split
    · show 1 ≤ _; omega
    · rename_i s l e
      have hm := HMRun1Runs_fold hc h _ none s l e
      rcases hm with hm | hm
      · cases hm
      have hc' := (HBSubs_candL (hcC hc) (min (hcK hc) (hcC hc)) (by omega) (min_le_right _ _)).2 l
      obtain ⟨_, hlen, hv⟩ := hc'.1 hm
      have h1 := HMRun1Runs_sizeL (hcC hc) (hcK hc) l (le_trans hlen (min_le_left _ _)) hv
      have h2 := HMRun1Runs_hslink l h s
      show size l + size (hslink l h s) + 1 ≤ _
      omega

private theorem HMRun1Runs_fixed (hc : HCtx) (h₀ : List (List ℕ)) (x : List ℕ) (t : ℕ)
    (hn : csRuleL hc (run1L hc h₀ x t).2 = none) : ∀ m, run1L hc h₀ x (t + m) = run1L hc h₀ x t := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : run1L hc h₀ x (t + (m + 1)) = run1StepL hc x (run1L hc h₀ x (t + m)) := by
      unfold run1L
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
    rw [e, ih]
    unfold run1StepL
    rw [hn]

/-- One round of the loop. -/
private theorem HMRun1Runs_round (C₁ : ℕ) (hC₁ : ∀ (hc : HCtx) (h : List (List ℕ)), 1 ≤ hcC hc →
      1 ≤ hcK hc → ∃ T S : ℕ, rule1M.Runs (hc, h) T S (csRuleL hc h) ∧
      T ≤ C₁ * ((combList (hcC hc) (min (hcK hc) (hcC hc))).length + 1) ∧
      S ≤ C₁ * (size hc + size h + (hcK hc + 1) * (size (hcC hc) + 1) + 1))
    (hc : HCtx) (x : List ℕ) (st : List ℕ × List (List ℕ)) (B : ℕ) (hC : 1 ≤ hcC hc)
    (hK : 1 ≤ hcK hc) (hst : size st ≤ B)
    (hnext : ∀ y : Run1St, run1Upd ((hc, x, st), csRuleL hc st.2) = .inl y → size y.2.2 ≤ B) :
    ∃ T S : ℕ, run1Body.Runs (hc, x, st) T S (run1Upd ((hc, x, st), csRuleL hc st.2)) ∧
      T ≤ C₁ * ((combList (hcC hc) (min (hcK hc) (hcC hc))).length + 1) + 2 ∧
      S ≤ (C₁ + 7) * (size hc + size x + B + (hcK hc + 1) * (size (hcC hc) + 1) + 1) := by
  obtain ⟨T, S, hR, hT, hS⟩ := hC₁ hc st.2 hC hK
  have h1 : (Stepped.mapIn (fun z : Run1St => (z.1, z.2.2.2)) rule1M).Runs (hc, x, st) T S
      (csRuleL hc st.2) := Stepped.mapIn_runs hR
  have h2 := Stepped.bind_runs h1 (Stepped.ofFun_runs run1Upd ((hc, x, st), csRuleL hc st.2))
  refine ⟨_, _, h2, by omega, ?_⟩
  generalize hKd : (hcK hc + 1) * (size (hcC hc) + 1) = K at hS ⊢
  have hsz := HMRun1Runs_sizeRule hc st.2 hC hK
  rw [hKd] at hsz
  have hst2 : size st.2 ≤ size st := by
    obtain ⟨a, b⟩ := st
    show size b ≤ size a + size b
    omega
  have hout : size (run1Upd ((hc, x, st), csRuleL hc st.2)) ≤ size hc + size x + B + 1 := by
    revert hnext
    rcases csRuleL hc st.2 with _ | ⟨q, f⟩
    · intro _
      show size st + 1 ≤ _
      omega
    · intro hn
      have : size (if lsub q x then (lunion st.1 q, hmin (hunion st.2 f))
          else (st.1, hmin (hins q st.2))) ≤ B :=
        hn (hc, x, if lsub q x then (lunion st.1 q, hmin (hunion st.2 f))
          else (st.1, hmin (hins q st.2))) rfl
      show size hc + (size x + size (if lsub q x then (lunion st.1 q, hmin (hunion st.2 f))
          else (st.1, hmin (hins q st.2)))) + 1 ≤ _
      omega
  have e1 : size ((hc, x, st), csRuleL hc st.2) = size hc + (size x + size st) + size (csRuleL hc st.2) :=
    rfl
  have e2 : size (hc, x, st) = size hc + (size x + size st) := rfl
  rw [e1, e2]
  have hm := Nat.mul_le_mul_left C₁ (show size hc + size st.2 + K + 1 ≤
      size hc + size x + B + K + 1 by omega)
  have e3 : (C₁ + 7) * (size hc + size x + B + K + 1) =
      C₁ * (size hc + size x + B + K + 1) + 7 * (size hc + size x + B + K + 1) := by ring
  rw [e3]
  omega

theorem HMRun1Runs_main : ∃ C : ℕ, ∀ (hc : HCtx) (h₀ : List (List ℕ)) (x : List ℕ) (T₀ B : ℕ),
    1 ≤ hcC hc → 1 ≤ hcK hc → csRuleL hc (run1L hc h₀ x T₀).2 = none →
    (∀ t ≤ T₀, size (run1L hc h₀ x t) ≤ B) →
    ∃ T S : ℕ, run1M.Runs (hc, x, ([], h₀)) T S (run1L hc h₀ x T₀) ∧
      T ≤ C * (T₀ + 1) * ((combList (hcC hc) (min (hcK hc) (hcC hc))).length + 2) ∧
      S ≤ C * (size hc + size x + B + (hcK hc + 1) * (size (hcC hc) + 1) + 1) := by
  obtain ⟨C₁, hC₁⟩ := HMRule1Runs_main
  refine ⟨C₁ + 8, ?_⟩
  intro hc h₀ x T₀ B hC hK hstop hB
  generalize hL : (combList (hcC hc) (min (hcK hc) (hcC hc))).length = L
  generalize hX : size hc + size x + B + (hcK hc + 1) * (size (hcC hc) + 1) + 1 = X
  have hround := fun st hst hnext => HMRun1Runs_round C₁ hC₁ hc x st B hC hK hst hnext
  rw [hL, hX] at hround
  have hX1 : 1 ≤ X := by omega
  have hBX : B + 1 ≤ X := by omega
  have hW : (C₁ + 7) * X + 1 ≤ (C₁ + 8) * X := by nlinarith
  have hW' : X ≤ (C₁ + 8) * X := by nlinarith
  -- the claim, downwards from `T₀`
  have key : ∀ d, d ≤ T₀ → run1M.Runs (hc, x, run1L hc h₀ x (T₀ - d))
      ((d + 1) * (C₁ * (L + 1) + 3)) ((C₁ + 8) * X) (run1L hc h₀ x T₀) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      obtain ⟨T, S, hr, hT, hS⟩ := hround (run1L hc h₀ x T₀) (hB T₀ le_rfl) (by
        intro y hy; rw [hstop] at hy; cases hy)
      rw [hstop] at hr
      have hr' : run1M.Runs (hc, x, run1L hc h₀ x T₀) (T + 1)
          (max S (size (run1L hc h₀ x T₀)) + 1) (run1L hc h₀ x T₀) :=
        RingCSP.ContSp.whileM_stop run1Body hr
      have hb := hB T₀ le_rfl
      refine hr'.mono (by omega) ?_
      omega
    | succ d ih =>
      intro hd
      have htt : T₀ - d = T₀ - (d + 1) + 1 := by omega
      generalize ht : T₀ - (d + 1) = t at htt ⊢
      rw [htt] at ih
      have ih' := ih (by omega)
      have htT : t + (d + 1) = T₀ := by omega
      have hbt := hB t (by omega)
      have hnext : run1L hc h₀ x (t + 1) = run1StepL hc x (run1L hc h₀ x t) := by
        unfold run1L; rw [Function.iterate_succ_apply']
      have hbt1 := hB (t + 1) (by omega)
      rw [hnext] at ih' hbt1
      by_cases hn : csRuleL hc (run1L hc h₀ x t).2 = none
      · -- stopped earlier: the result is the same
        have hfix := HMRun1Runs_fixed hc h₀ x t hn (d + 1)
        rw [htT] at hfix
        rw [hfix]
        obtain ⟨T, S, hr, hT, hS⟩ := hround (run1L hc h₀ x t) hbt (by
          intro y hy; rw [hn] at hy; cases hy)
        rw [hn] at hr
        have hr' : run1M.Runs (hc, x, run1L hc h₀ x t) (T + 1)
            (max S (size (run1L hc h₀ x t)) + 1) (run1L hc h₀ x t) :=
          RingCSP.ContSp.whileM_stop run1Body hr
        refine hr'.mono ?_ ?_
        · have : (d + 1 + 1) * (C₁ * (L + 1) + 3) =
              (C₁ * (L + 1) + 3) + (d + 1) * (C₁ * (L + 1) + 3) := by ring
          rw [this]; omega
        · omega
      · obtain ⟨q, f, hqf⟩ : ∃ q f, csRuleL hc (run1L hc h₀ x t).2 = some (q, f) := by
          rcases h' : csRuleL hc (run1L hc h₀ x t).2 with _ | ⟨q, f⟩
          · exact absurd h' hn
          · exact ⟨q, f, rfl⟩
        generalize hs : run1L hc h₀ x t = st at hqf hbt hbt1 ih'
        have hup : run1Upd ((hc, x, st), some (q, f)) = .inl (hc, x, run1StepL hc x st) := by
          unfold run1StepL; rw [hqf]; rfl
        obtain ⟨T, S, hr, hT, hS⟩ := hround st hbt (by
          intro y hy; rw [hqf, hup] at hy; cases hy; exact hbt1)
        rw [hqf, hup] at hr
        have hc' := RingCSP.ContSp.whileM_cont run1Body hr ih'
        refine hc'.mono ?_ ?_
        · have : (d + 1 + 1) * (C₁ * (L + 1) + 3) =
              (C₁ * (L + 1) + 3) + (d + 1) * (C₁ * (L + 1) + 3) := by ring
          rw [this]; omega
        · omega
  have h0 := key T₀ le_rfl
  rw [Nat.sub_self] at h0
  have e0 : run1L hc h₀ x 0 = ([], h₀) := rfl
  rw [e0] at h0
  refine ⟨_, _, h0, ?_, le_rfl⟩
  have : C₁ * (L + 1) + 3 ≤ (C₁ + 8) * (L + 2) := by nlinarith
  calc (T₀ + 1) * (C₁ * (L + 1) + 3) ≤ (T₀ + 1) * ((C₁ + 8) * (L + 2)) :=
        Nat.mul_le_mul_left _ this
    _ = (C₁ + 8) * (T₀ + 1) * (L + 2) := by ring

end RingCSP.Sparse3
