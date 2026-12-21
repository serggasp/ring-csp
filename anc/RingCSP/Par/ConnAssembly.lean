module

public import RingCSP.Par.ParityIff
public import RingCSP.Par.FormSize
public import RingCSP.Par.ConnArith
public import RingCSP.Par.CostLemmas

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private theorem le_foldr_min {l : List (WithTop ℕ)} {a : WithTop ℕ} (h : ∀ x ∈ l, a ≤ x) :
    a ≤ l.foldr min ⊤ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons]
    exact le_min (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem foldr_min_le {l : List (WithTop ℕ)} {x : WithTop ℕ} (hx : x ∈ l) :
    l.foldr min ⊤ ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

private theorem sum_cast_le {α : Type} (l : List α) (f : α → ℕ) (T : ℝ)
    (h : ∀ a ∈ l, (f a : ℝ) ≤ T) : (((l.map f).sum : ℕ) : ℝ) ≤ l.length * T := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    linarith

private theorem tBound_nonneg (c r : ℝ) (hc : 0 < c) (W : ℕ) : 0 ≤ tBound c r W := by
  unfold tBound; positivity

/-- The cost of `connAlg`: at most `2` (constant run) or `n` times a bound for every root. -/
private theorem connAlg_cost_le (AP : (n W : ℕ) → PInst n → PAlg n) (n W : ℕ)
    (G : SimpleGraph (Fin n)) (p : ConnProb n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n))
    (T : ℝ) (hT : 0 ≤ T) (h : ∀ r : Fin n, ((AP n W (kForm G r p)).cost w ω : ℝ) ≤ T) :
    ((connAlg AP n W G p).cost w ω : ℝ) ≤ max 2 (((n : ℝ) + 1) * T) := by
  classical
  unfold connAlg
  split_ifs with h0
  · rw [PAlg.cost_singleton]
    have := PProg.cost_le (⟨0, 1, [.one]⟩ : PProg n) w ω
    simp only [CharP.cast_eq_zero, zero_add, one_pow, List.length_cons, List.length_nil,
      Nat.cast_one] at this
    norm_num at this
    have h2 : (((⟨0, 1, [.one]⟩ : PProg n).cost w ω : ℕ) : ℝ) ≤ 2 := by exact_mod_cast this
    exact h2.trans (le_max_left _ _)
  · rw [PAlg.cost_flatMap]
    have hs := sum_cast_le (List.finRange n) (fun r => (AP n W (kForm G r p)).cost w ω) T
      (fun r _ => h r)
    rw [List.length_finRange] at hs
    refine le_max_of_le_right (hs.trans ?_)
    nlinarith

theorem corConnected_of (hP : CorParityIsolation) : CorConnected := by
  classical
  obtain ⟨c, hc, AP, hmain, hsparse⟩ := hP 4 3 (by norm_num) (by norm_num)
  obtain ⟨C1, hC1, hC1'⟩ := absorb_rateLL c hc
  have hLL : ∀ n, 0 ≤ rateLL n := fun n => (rateS_nonneg n).trans (rateS_le_rateLL n)
  refine ⟨max C1 2, by positivity, connAlg AP, ?_, ?_⟩
  · intro n W G p w hw
    -- the family of root `r`
    let 𝓕 : Fin n → Finset (Finset (Fin n)) := fun r =>
      Finset.univ.filter fun X => r ∈ X ∧ IsSolution G p X
    have hfam : ∀ r X, Odd ((kForm G r p).extCount X) ↔ X ∈ 𝓕 r := by
      intro r X
      rw [odd_extCount_iff]
      simp [𝓕]
    have hR := fun r => hmain n W (kForm G r p) (𝓕 r) w (kForm_isKCNF G r p)
      (kForm_N_le G r p) hw (hfam r)
    have hsub : ∀ r, optW G p w ≤ wStar (𝓕 r) w := by
      intro r
      unfold optW wStar
      apply Finset.inf_mono
      intro X hX
      simp only [𝓕, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      simpa using hX.2
    refine ⟨?_, ?_, ?_⟩
    · intro ω
      unfold connAlg
      split_ifs with h0
      · rw [PAlg.output_singleton, result_one_prog]
        unfold optW wStar
        refine (Finset.inf_le (by simpa using h0)).trans ?_
        simp [wsum]
      · rw [PAlg.output_flatMap]
        apply le_foldr_min
        intro x hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
        exact (hsub r).trans ((hR r).1 ω)
    · unfold connAlg
      split_ifs with h0
      · have hopt : optW G p w = 0 := by
          apply le_antisymm
          · unfold optW wStar
            refine (Finset.inf_le (by simpa using h0)).trans ?_
            simp [wsum]
          · exact zero_le
        have : ∀ ω, PAlg.output [(⟨0, 1, [.one]⟩ : PProg n)] w ω = optW G p w := by
          intro ω
          rw [PAlg.output_singleton, result_one_prog, hopt]
        rw [prob_of_forall this]
        norm_num
      · have hlow : ∀ ω, optW G p w ≤
            PAlg.output ((List.finRange n).flatMap fun r => AP n W (kForm G r p)) w ω := by
          intro ω
          rw [PAlg.output_flatMap]
          apply le_foldr_min
          intro x hx
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
          exact (hsub r).trans ((hR r).1 ω)
        by_cases hne : (Finset.univ.filter (IsSolution G p)).Nonempty
        · obtain ⟨X0, hX0, hX0eq⟩ := Finset.exists_mem_eq_inf _ hne
            (fun X => ((wsum w X : ℕ) : WithTop ℕ))
          have hopt : optW G p w = (wsum w X0 : WithTop ℕ) := by
            unfold optW wStar
            convert hX0eq
          have hX0s : IsSolution G p X0 := by simpa using hX0
          have hX0ne : X0.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            rintro rfl
            exact h0 hX0s
          obtain ⟨r, hr⟩ := hX0ne
          have hFr : wStar (𝓕 r) w = optW G p w := by
            apply le_antisymm
            · rw [hopt]
              unfold wStar
              apply Finset.inf_le
              simp [𝓕, hr, hX0s]
            · exact hsub r
          refine (hR r).2.1.trans (prob_mono ?_)
          intro ω hω
          apply le_antisymm _ (hlow ω)
          rw [PAlg.output_flatMap]
          refine (foldr_min_le ?_).trans_eq (hω.trans hFr)
          exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
        · have hopt : optW G p w = ⊤ := by
            unfold optW wStar
            rw [Finset.not_nonempty_iff_eq_empty] at hne
            convert Finset.inf_empty
          have : ∀ ω, PAlg.output ((List.finRange n).flatMap fun r => AP n W (kForm G r p)) w ω
              = optW G p w := by
            intro ω
            have := hlow ω
            rw [hopt] at this ⊢
            exact top_le_iff.mp this
          rw [prob_of_forall this]
          norm_num
    · intro ω
      have hb := connAlg_cost_le AP n W G p w ω (tBound c (rateLL n) W)
        (tBound_nonneg c _ hc W) (fun r => (hR r).2.2 ω)
      refine hb.trans (max_le ?_ ?_)
      · exact (le_max_right C1 2).trans (le_tBound _ _ (by
          exact (by norm_num : (1:ℝ) ≤ 2).trans (le_max_right _ _)) (hLL n) W)
      · exact (hC1' n W).trans (tBound_mono C1 _ _ (by linarith) (le_max_left _ _) (hLL n) W)
  · intro a
    obtain ⟨c', hc', hc'b⟩ := hsparse (4 * a + 4)
    obtain ⟨C2, hC2, hC2'⟩ := absorb_rateS c' hc'
    refine ⟨max C2 2, by positivity, ?_⟩
    intro n W G p w ω hw hm
    have hb := connAlg_cost_le AP n W G p w ω (tBound c' (rateS n) W)
      (tBound_nonneg c' _ hc' W) (fun r => by
        apply hc'b n W (kForm G r p) w ω (kForm_isKCNF G r p) (kForm_N_le G r p) hw
        have h1 := kForm_length_le G r p
        have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos r).ne'
        have h2 : (4 * a + 4) * n = 4 * (a * n) + 4 * n := by ring
        omega)
    refine hb.trans (max_le ?_ ?_)
    · exact (le_max_right C2 2).trans (le_tBound _ _ (by
        exact (by norm_num : (1:ℝ) ≤ 2).trans (le_max_right _ _)) (rateS_nonneg n) W)
    · exact (hC2' n W).trans
        (tBound_mono C2 _ _ (by linarith) (le_max_left _ _) (rateS_nonneg n) W)

end RingCSP.Par
