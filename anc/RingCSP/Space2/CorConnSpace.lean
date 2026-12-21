module

public import RingCSP.Space2.CorParSpace
public import RingCSP.Par.ConnAssembly

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Par

open Classical in
/-- The family of root `r`: the solutions containing `r`. -/
private noncomputable def C1_fam {n : ℕ} (G : SimpleGraph (Fin n)) (p : ConnProb n)
    (r : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun X => r ∈ X ∧ IsSolution G p X

private theorem C1_le_foldr_min {l : List (WithTop ℕ)} {a : WithTop ℕ} (h : ∀ x ∈ l, a ≤ x) :
    a ≤ l.foldr min ⊤ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons]
    exact le_min (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem C1_foldr_min_le {l : List (WithTop ℕ)} {x : WithTop ℕ} (hx : x ∈ l) :
    l.foldr min ⊤ ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

private theorem C1_sum_cast_le {α : Type} (l : List α) (f : α → ℕ) (T : ℝ)
    (h : ∀ a ∈ l, (f a : ℝ) ≤ T) : (((l.map f).sum : ℕ) : ℝ) ≤ l.length * T := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    linarith

private theorem C1_tBound_nonneg (c r : ℝ) (hc : 0 < c) (W : ℕ) : 0 ≤ tBound c r W := by
  unfold tBound; positivity

private theorem C1_sBound_nonneg {c : ℝ} (hc : 0 < c) (n W : ℕ) : 0 ≤ sBound c n W := by
  unfold sBound; positivity

private theorem C1_sBound_one {cf : ℝ} (h2 : 2 ≤ cf) (n W : ℕ) : 1 ≤ sBound cf n W := by
  unfold sBound
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hW : (1 : ℝ) ≤ (W : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hA : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ cf := Real.one_le_rpow hn (by linarith)
  have hB : (1 : ℝ) ≤ ((W : ℝ) + 1) ^ cf := Real.one_le_rpow hW (by linarith)
  have h1 := mul_le_mul h2 hA zero_le_one (by linarith : (0 : ℝ) ≤ cf)
  have h3 := mul_le_mul h1 hB zero_le_one (mul_nonneg (by linarith) (by linarith))
  linarith

private theorem C1_sBound_mono {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (n W : ℕ) :
    sBound c n W ≤ sBound c' n W := by
  unfold sBound
  have hc' : 0 ≤ c' := hc.trans hcc
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hW : (1 : ℝ) ≤ (W : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hA : ((n : ℝ) + 1) ^ c ≤ ((n : ℝ) + 1) ^ c' := Real.rpow_le_rpow_of_exponent_le hn hcc
  have hB : ((W : ℝ) + 1) ^ c ≤ ((W : ℝ) + 1) ^ c' := Real.rpow_le_rpow_of_exponent_le hW hcc
  exact mul_le_mul (mul_le_mul hcc hA (Real.rpow_nonneg (by linarith) _) hc')
    hB (Real.rpow_nonneg (by linarith) _) (mul_nonneg hc' (Real.rpow_nonneg (by linarith) _))

/-- The constant run `[⟨0, 1, [.one 0]⟩]` outputs `0`. -/
private theorem C1_result_one {n : ℕ} (D B : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    RPProg.result (⟨D, B, [.one 0]⟩ : RPProg n) w ω = 0 := by
  have h0 : rrun (dOracle D w ω) [(.one 0 : RInstr (DQ n))] 0 = 1 := by
    simp [rrun, rstep]
  have hk := result_one_prog (n := n) D B w ω
  have hv : (runO (PRing D) (dOracle D w ω) ([.one] : List (OInstr (DQ n)))).getLastD 0 = 1 := by
    simp [runO]
  unfold PProg.result at hk
  dsimp only at hk
  rw [hv] at hk
  unfold RPProg.result
  dsimp only
  rw [h0]
  exact hk

private theorem C1_cost_one {n : ℕ} :
    ((RPAlg.cost [(⟨0, 1, [.one 0]⟩ : RPProg n)] : ℕ) : ℝ) ≤ 2 := by
  rw [RPAlg.cost_singleton]
  have h := RPProg.cost_le (⟨0, 1, [.one 0]⟩ : RPProg n)
  norm_num at h
  exact_mod_cast h

private theorem C1_space_one {n : ℕ} :
    RPAlg.space [(⟨0, 1, [.one 0]⟩ : RPProg n)] = 1 := by
  rw [RPAlg.space_singleton]
  rfl

theorem corConnectedSpace_of (hP : CorParityIsolationSpace) : CorConnectedSpace := by
  classical
  obtain ⟨c, hc, AP, hmain, hsparse⟩ := hP 4 3 (by norm_num) (by norm_num)
  obtain ⟨C1, hC1, hC1'⟩ := absorb_rateLL c hc
  obtain ⟨cf, hcf2, hcfC1, hcfc⟩ : ∃ cf : ℝ, 2 ≤ cf ∧ C1 ≤ cf ∧ c ≤ cf :=
    ⟨max (max C1 c) 2, le_max_right _ _, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
  have hcf : 0 < cf := by linarith
  have hLL : ∀ n : ℕ, 0 ≤ rateLL n := fun n => (rateS_nonneg n).trans (rateS_le_rateLL n)
  have hfam : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n) (r : Fin n)
      (X : Finset (Fin n)), Odd ((kForm G r p).extCount X) ↔ X ∈ C1_fam G p r := by
    intro n G p r X
    rw [odd_extCount_iff]
    simp [C1_fam]
  have hR : ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n) (w : Fin n → ℕ),
      (∀ v, w v ≤ W) → ∀ r : Fin n,
      (∀ ω, wStar (C1_fam G p r) w ≤ (AP n W (kForm G r p)).output w ω) ∧
      1 / 2 ≤ prob (fun ω => (AP n W (kForm G r p)).output w ω = wStar (C1_fam G p r) w) ∧
      ((AP n W (kForm G r p)).cost : ℝ) ≤ tBound c (rateLL n) W ∧
      ((AP n W (kForm G r p)).space : ℝ) ≤ sBound c n W := fun n W G p w hw r =>
    hmain n W (kForm G r p) (C1_fam G p r) w (kForm_isKCNF G r p) (kForm_N_le G r p) hw
      (hfam n G p r)
  have hspace : ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n),
      ((rconnAlg AP n W G p).space : ℝ) ≤ sBound cf n W := by
    intro n W G p
    have hS : 0 ≤ sBound cf n W := C1_sBound_nonneg hcf n W
    have hnat : (rconnAlg AP n W G p).space ≤ ⌊sBound cf n W⌋₊ := by
      unfold rconnAlg
      split_ifs with h0
      · rw [C1_space_one]
        exact Nat.le_floor (by exact_mod_cast C1_sBound_one hcf2 n W)
      · apply RPAlg.space_flatMap_le
        intro r _
        apply Nat.le_floor
        have h := (hR n W G p (fun _ => 0) (fun _ => Nat.zero_le _) r).2.2.2
        exact h.trans (C1_sBound_mono hc.le hcfc n W)
    exact (by exact_mod_cast hnat :
      ((rconnAlg AP n W G p).space : ℝ) ≤ ((⌊sBound cf n W⌋₊ : ℕ) : ℝ)).trans (Nat.floor_le hS)
  refine ⟨cf, hcf, rconnAlg AP, ?_, ?_⟩
  · intro n W G p w hw
    have hRw := hR n W G p w hw
    have hsub : ∀ r, optW G p w ≤ wStar (C1_fam G p r) w := by
      intro r
      unfold optW wStar
      apply Finset.inf_mono
      intro X hX
      simp only [C1_fam, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      simpa using hX.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ω
      unfold rconnAlg
      split_ifs with h0
      · rw [RPAlg.output_singleton, C1_result_one]
        unfold optW wStar
        refine (Finset.inf_le (by simpa using h0)).trans ?_
        simp [wsum]
      · rw [RPAlg.output_flatMap]
        apply C1_le_foldr_min
        intro x hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
        exact (hsub r).trans ((hRw r).1 ω)
    · unfold rconnAlg
      split_ifs with h0
      · have hopt : optW G p w = 0 := by
          apply le_antisymm
          · unfold optW wStar
            refine (Finset.inf_le (by simpa using h0)).trans ?_
            simp [wsum]
          · exact zero_le
        have : ∀ ω, RPAlg.output [(⟨0, 1, [.one 0]⟩ : RPProg n)] w ω = optW G p w := by
          intro ω
          rw [RPAlg.output_singleton, C1_result_one, hopt]
        rw [prob_of_forall this]
        norm_num
      · have hlow : ∀ ω, optW G p w ≤
            RPAlg.output ((List.finRange n).flatMap fun r => AP n W (kForm G r p)) w ω := by
          intro ω
          rw [RPAlg.output_flatMap]
          apply C1_le_foldr_min
          intro x hx
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
          exact (hsub r).trans ((hRw r).1 ω)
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
          have hFr : wStar (C1_fam G p r) w = optW G p w := by
            apply le_antisymm
            · rw [hopt]
              unfold wStar
              apply Finset.inf_le
              simp [C1_fam, hr, hX0s]
            · exact hsub r
          refine (hRw r).2.1.trans (prob_mono ?_)
          intro ω hω
          apply le_antisymm _ (hlow ω)
          rw [RPAlg.output_flatMap]
          refine (C1_foldr_min_le ?_).trans_eq (hω.trans hFr)
          exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
        · have hopt : optW G p w = ⊤ := by
            unfold optW wStar
            rw [Finset.not_nonempty_iff_eq_empty] at hne
            convert Finset.inf_empty
          have : ∀ ω, RPAlg.output ((List.finRange n).flatMap fun r => AP n W (kForm G r p)) w ω
              = optW G p w := by
            intro ω
            have := hlow ω
            rw [hopt] at this ⊢
            exact top_le_iff.mp this
          rw [prob_of_forall this]
          norm_num
    · unfold rconnAlg
      split_ifs with h0
      · refine C1_cost_one.trans ?_
        exact hcf2.trans (le_tBound cf (rateLL n) (by linarith) (hLL n) W)
      · rw [RPAlg.cost_flatMap]
        have hs := C1_sum_cast_le (List.finRange n) (fun r => (AP n W (kForm G r p)).cost)
          (tBound c (rateLL n) W) (fun r _ => (hRw r).2.2.1)
        rw [List.length_finRange] at hs
        refine hs.trans ?_
        have hT := C1_tBound_nonneg c (rateLL n) hc W
        have h1 := hC1' n W
        have h2 := tBound_mono C1 cf (rateLL n) (by linarith) hcfC1 (hLL n) W
        nlinarith
    · exact hspace n W G p
  · intro a
    obtain ⟨c', hc', hc'b⟩ := hsparse (4 * a + 4)
    obtain ⟨C2, hC2, hC2'⟩ := absorb_rateS c' hc'
    refine ⟨max C2 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
    intro n W G p hm
    unfold rconnAlg
    split_ifs with h0
    · refine C1_cost_one.trans ?_
      exact (by norm_num : (2 : ℝ) ≤ max C2 2).trans (le_tBound (max C2 2) (rateS n)
        ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right C2 2)) (rateS_nonneg n) W)
    · rw [RPAlg.cost_flatMap]
      have hs := C1_sum_cast_le (List.finRange n) (fun r => (AP n W (kForm G r p)).cost)
        (tBound c' (rateS n) W) (fun r _ => by
          apply hc'b n W (kForm G r p) (kForm_isKCNF G r p) (kForm_N_le G r p)
          have h1 := kForm_length_le G r p
          have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos r).ne'
          have h2 : (4 * a + 4) * n = 4 * (a * n) + 4 * n := by ring
          omega)
      rw [List.length_finRange] at hs
      refine hs.trans ?_
      have hT := C1_tBound_nonneg c' (rateS n) hc' W
      have h1 := hC2' n W
      have h2 := tBound_mono C2 (max C2 2) (rateS n) (by linarith) (le_max_left _ _)
        (rateS_nonneg n) W
      nlinarith

theorem corConnectedSpace : CorConnectedSpace :=
  corConnectedSpace_of corParityIsolationSpace

end RingCSP.Space2
