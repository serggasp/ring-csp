module

public import RingCSP.WR.SparseProg
public import RingCSP.WR.Spars
public import RingCSP.WR.Heavy
public import RingCSP.WR.HeavyFacts

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q : Type}

private theorem WRK1_last {R : Type} [CommRing R] {h : Q → R} {P : List (OInstr Q)} {a : R}
    (hP : (runO R h P).getLast? = some a) :
    P ≠ [] ∧ (runO R h P).getD (P.length - 1) 0 = a := by
  have hne : P ≠ [] := by rintro rfl; simp [runO] at hP
  refine ⟨hne, ?_⟩
  rw [List.getLast?_eq_getElem?, length_runO] at hP
  rw [List.getD_eq_getElem?_getD, hP]
  simp

private theorem WRK1_add (R : Type) [CommRing R] (h : Q → R) {P P' : List (OInstr Q)} {a b : R}
    (hP : (runO R h P).getLast? = some a) (hP' : (runO R h P').getLast? = some b) :
    (runO R h (obinop .add P P')).getLast? = some (a + b) := by
  obtain ⟨hne, ha⟩ := WRK1_last hP
  obtain ⟨hne', hb⟩ := WRK1_last hP'
  have hp := List.length_pos_of_ne_nil hne
  have hq := List.length_pos_of_ne_nil hne'
  have snoc : ∀ (X : List (OInstr Q)) (i j : ℕ), runO R h (X ++ [.add i j]) =
      runO R h X ++ [(runO R h X).getD i 0 + (runO R h X).getD j 0] := by
    intro X i j; simp only [RingCSP.Prog.runO_eq_foldl, List.foldl_append]; rfl
  have hlt : P.length - 1 < (runO R h P).length := by rw [length_runO]; omega
  have hge : (runO R h P).length ≤ P.length + P'.length - 1 := by rw [length_runO]; omega
  have e : P.length + P'.length - 1 - (runO R h P).length = P'.length - 1 := by
    rw [length_runO]; omega
  unfold obinop
  rw [snoc, List.getLast?_concat, runO_append_oshift, List.getD_append _ _ _ _ hlt,
    List.getD_append_right _ _ _ _ hge, e, ha, hb]

private theorem WRK1_sum (R : Type) [CommRing R] (h : Q → R) {ι : Type} (P : ι → List (OInstr Q))
    (v : ι → R) (l : List ι) (hl : ∀ i ∈ l, (runO R h (P i)).getLast? = some (v i)) :
    (runO R h (osumProg P l)).getLast? = some ((l.map v).sum) := by
  induction l with
  | nil => simp [osumProg, runO]
  | cons i l ih =>
    simp only [osumProg, List.map_cons, List.sum_cons]
    exact WRK1_add R h (hl i (by simp)) (ih fun j hj => hl j (by simp [hj]))

private theorem WRK1_osum_len {ι : Type} (P : ι → List (OInstr Q)) (l : List ι) (b : ℝ)
    (hb : ∀ i ∈ l, ((P i).length : ℝ) ≤ b) :
    ((osumProg P l).length : ℝ) ≤ l.length * (b + 1) + 1 := by
  have hle : (l.map fun i => ((P i).length : ℝ)).sum ≤ l.length • b := by
    refine (List.sum_le_length_nsmul _ b fun x hx => ?_).trans (by simp)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hb i hi
  rw [length_osumProg]
  push_cast
  rw [nsmul_eq_mul] at hle
  simp only [List.map_map, Function.comp_def] at hle ⊢
  linarith

theorem coreProg_ok {Q : Type} (A₀ : Alg) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hA : ∀ S : Shape, S.Reduced → ComputesWithin A₀ S
      ((2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))))
    {k n ν : ℕ} (hk : 2 ≤ k) (hn : 29 * LD (ΔW k n) + 19 ≤ n) (hν : 1 ≤ ν) (ψ : Fml)
    (hψ : WfL k n [ψ]) (w : Wts Q n) :
    WRCorrect (coreProg A₀ k n ν ψ w) ν n ψ w ∧
      ((coreProg A₀ k n ν ψ w).length : ℝ) ≤ coreCost c₀ k n ν := by
  classical
  have hs : UniformInK.s0U k ≤ sW k n := le_max_left _ _
  obtain ⟨hleaves, hleaf⟩ := spars_facts k (sW k n) n (by omega) hs ψ hψ
  have hβ : 2 ≤ 2 ^ UniformInK.betaU k (sW k n) := by
    have : 1 ≤ UniformInK.betaU k (sW k n) := by unfold UniformInK.betaU; nlinarith
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this
  have hΔβ : 2 ^ UniformInK.betaU k (sW k n) ≤ ΔW k n := by
    unfold ΔW; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hΔ2 : 2 ≤ ΔW k n := hβ.trans hΔβ
  have hsc2 : 2 ≤ sparseCost c₀ k n (ΔW k n) ν := by
    have hpc : 0 ≤ profCost c₀ k n (ΔW k n) ν := by unfold profCost; positivity
    have hnP : (1 : ℝ) ≤ nPrW n (ΔW k n) := by
      have : 1 ≤ nPrW n (ΔW k n) := by unfold nPrW; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
      exact_mod_cast this
    unfold sparseCost
    nlinarith
  -- one restricted formula
  have hα : ∀ y ∈ RingCSP.Main.spLeaves k (sW k n) n ψ, ∀ α : Fin n → Bool,
      WRCorrect (if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y)
          then [.zero]
          else sparseProg A₀ k n (ΔW k n) ν
            (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
            (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α)) ν n
        (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
        (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α) ∧
      ((if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y)
          then [.zero]
          else sparseProg A₀ k n (ΔW k n) ν
            (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
            (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α) : List (OInstr Q)).length : ℝ) + 1 ≤
        sparseCost c₀ k n (ΔW k n) ν := by
    intro y hy α
    obtain ⟨hwf, hlen⟩ := hleaf y hy
    split_ifs with hnil
    · refine ⟨fun R _ _ h => ?_, ?_⟩
      · rw [zw_eq_zero_of_nil h _ _ hnil]; simp [runO]
      · simp; linarith
    · have hm : (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y)).length ≤
          ΔW k n * n :=
        (length_restr_le _ _ _).trans (hlen.trans (Nat.mul_le_mul_right _ hΔβ))
      have hwf' := wfL_restr _ α _ hwf hnil
      have hocc' := occ_restr_le (ΔW k n) _ hwf α
      exact ⟨(sparseProg_ok A₀ c₀ hc₀ hA _ _ hk hwf' hocc' hm hΔ2 hn hν).1,
        WRS2_sparseProg_len A₀ c₀ hc₀ hA _ _ hk hwf' hocc' hm hΔ2 hn hν⟩
  refine ⟨?_, ?_⟩
  · intro R _ h2 h
    unfold coreProg
    rw [zw_spars h k (sW k n) n (by omega) hs ψ hψ w]
    refine WRK1_sum R h _ _ _ fun y hy => ?_
    rw [zw_heavy h (heavy n (ΔW k n) (RingCSP.Main.leafG y)) (RingCSP.Main.leafG y) w,
      ← Finset.sum_map_toList]
    exact WRK1_sum R h _ _ _ fun α _ => (hα y hy α).1 R h2 h
  · have hC1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) := one_le_pow₀ (by norm_num)
    have hinner : ∀ y ∈ RingCSP.Main.spLeaves k (sW k n) n ψ,
        ((osumProg (fun α =>
          if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y) then
            [.zero]
          else sparseProg A₀ k n (ΔW k n) ν
            (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
            (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α))
          (hAsg (heavy n (ΔW k n) (RingCSP.Main.leafG y))).toList).length : ℝ) ≤
        (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * sparseCost c₀ k n (ΔW k n) ν + 1 := by
      intro y hy
      refine (WRK1_osum_len _ _ (sparseCost c₀ k n (ΔW k n) ν - 1)
        fun α _ => by linarith [(hα y hy α).2]).trans ?_
      rw [Finset.length_toList, card_hAsg]
      have hH : (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card ≤ k * n / (Nat.log 2 n + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
        have h1 := card_heavy_mul_le (ΔW k n) _ (hleaf y hy).1
        have h2 := (hleaf y hy).2
        refine Nat.le_of_mul_le_mul_right (c := 2 ^ UniformInK.betaU k (sW k n)) ?_
          (by positivity)
        calc (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card * (Nat.log 2 n + 1) *
              2 ^ UniformInK.betaU k (sW k n)
            = (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card * ΔW k n := by unfold ΔW; ring
          _ ≤ (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card * (ΔW k n + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ ≤ k * (RingCSP.Main.leafG y).length := h1
          _ ≤ k * (2 ^ UniformInK.betaU k (sW k n) * n) := Nat.mul_le_mul_left _ h2
          _ = k * n * 2 ^ UniformInK.betaU k (sW k n) := by ring
      have hp : ((2 ^ (heavy n (ΔW k n) (RingCSP.Main.leafG y)).card : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) := by
        push_cast; exact pow_le_pow_right₀ (by norm_num) hH
      have := mul_le_mul_of_nonneg_right hp (by linarith : (0 : ℝ) ≤ sparseCost c₀ k n (ΔW k n) ν)
      linarith
    unfold coreProg
    refine (WRK1_osum_len _ _ _ hinner).trans ?_
    unfold coreCost
    have hL : ((RingCSP.Main.spLeaves k (sW k n) n ψ).length : ℝ) ≤
        (2 : ℝ) ^ (n / 2 ^ sW k n + 1) := by exact_mod_cast hleaves
    have hX : (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * sparseCost c₀ k n (ΔW k n) ν + 1 + 1 ≤
        (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * (sparseCost c₀ k n (ΔW k n) ν + 1) + 1 := by
      nlinarith
    have := mul_le_mul hL hX (by positivity) (by positivity)
    linarith

end RingCSP.WR
