module

public import RingCSP.Space2.RCore
public import RingCSP.Space2.RCoreArith
public import RingCSP.Space.SpaceSqrt
public import RingCSP.WR.ThmWeightedRate
public import RingCSP.WR.ArithSmall

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space Finset
open RingCSP.WR Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

private theorem W6_core (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∃ a' d' : ℕ, 1 ≤ a' ∧
    ∀ (Q : Type) (n ν : ℕ) (ψ : Fml) (w : Wts Q n), 1 ≤ ν → WfL k n [ψ] →
      ∃ P : RP Q, RCorrectAt P (fun R _ => (2 : R) ^ ν = 0) (fun R _ h => ZW R h n ψ w) ∧
        RRegsIn P (a' * (n + ν + 1) ^ d') ∧ ∀ r, ((P r).length : ℝ) ≤ wrBound c n ν := by
  obtain ⟨c₀, hc₀, a, d, A₀, hA⟩ := spaceRcspSqrt
  obtain ⟨c₁, hc₁, n₀, h₁⟩ := arith_rcore k hk c₀ hc₀ a d
  obtain ⟨a₁, d₁, hreg⟩ := rcore_regs_poly k a d
  obtain ⟨c₂, hc₂, h₂⟩ := arith_small n₀
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, a₁ + 3, d₁, by omega, ?_⟩
  intro Q n ν ψ w hν hψ
  have hX : 1 ≤ (n + ν + 1) ^ d₁ := Nat.one_le_pow _ _ (by omega)
  by_cases hn : n₀ ≤ n
  · obtain ⟨hn', hcost⟩ := h₁ n ν hn hν
    obtain ⟨hcor, hR, hlen⟩ := rcoreProg_ok A₀ c₀ hc₀ a d hA hk hn' hν ψ hψ w
    refine ⟨_, hcor, hR.mono ?_, fun r => ((hlen r).trans hcost).trans
      (wrBound_mono_c (le_max_left _ _) n ν)⟩
    have := hreg n ν
    nlinarith
  · refine ⟨rbruteProg n ψ w, rbruteProg_correct n ψ w _, (rbruteProg_regs n ψ w).mono ?_,
      fun r => ?_⟩
    · nlinarith
    · calc (((rbruteProg n ψ w) r).length : ℝ) ≤ (bruteCost n : ℝ) := by
            exact_mod_cast length_rbruteProg_le n ψ w r
        _ ≤ wrBound c₂ n ν := h₂ n ν (by omega) hν
        _ ≤ _ := wrBound_mono_c (le_max_right _ _) n ν

private theorem W6_cProg_correct (I : WRInst) (C : (R : Type) → [CommRing R] → Prop) :
    RCorrectAt (rcProg I) C (fun _ _ h => ((List.finRange I.m).map fun c =>
      if I.scope c = ∅ then h ⟨c, fun _ => false⟩ else 1).prod) := by
  unfold rcProg
  refine rprodL_correct _ _ C _ 1 (fun c _ => ?_) (fun c _ => ?_)
  · by_cases hs : I.scope c = ∅
    · intro r _ _ _ h regs
      simp [hs, rrunFrom_cons, rstep]
    · intro r _ _ _ h regs
      simp [hs, rrunFrom_cons, rstep]
  · by_cases hs : I.scope c = ∅
    · simp only [hs, ↓reduceIte]; exact rWE_regs (Q := I.Query) (.q ⟨c, fun _ => false⟩)
    · simp only [hs, ↓reduceIte]; exact rWE_regs (Q := I.Query) .one

private theorem W6_cProg_regs (I : WRInst) : RRegsIn (rcProg I) 2 := by
  unfold rcProg
  refine rprodL_regs _ _ 1 (fun c _ => ?_) le_rfl
  by_cases hs : I.scope c = ∅
  · simp only [hs, ↓reduceIte]; exact rWE_regs (Q := I.Query) (.q ⟨c, fun _ => false⟩)
  · simp only [hs, ↓reduceIte]; exact rWE_regs (Q := I.Query) .one

theorem thmWeightedRateSpace : ThmWeightedRateSpace := by
  classical
  intro k hk
  obtain ⟨c, hc, a', d', ha', hcore⟩ := W6_core (k + 1) (by omega)
  obtain ⟨c', hc', htop⟩ := arith_top k (by omega) c hc
  have hex : ∀ (I : WRInst) (ν : ℕ), ((∀ cl ∈ I.F, cl ≠ []) ∧ I.IsKCNF k ∧ I.WidthLE k ∧ 1 ≤ ν) →
      ∃ P : RP I.Query, RCorrectAt P (fun R _ => (2 : R) ^ ν = 0)
          (fun R _ h => ZW R h (Unary.nU I) (Unary.ψU I) (Unary.wU I)) ∧
        RRegsIn P (a' * (Unary.nU I + ν + 1) ^ d') ∧
        ∀ r, ((P r).length : ℝ) ≤ wrBound c (Unary.nU I) ν := by
    rintro I ν ⟨hF, hK, hW, hν⟩
    exact hcore I.Query (Unary.nU I) ν (Unary.ψU I) (Unary.wU I) hν
      (wf_ψU I k (by omega) hF hK hW)
  let A : WRRAlg := fun I ν =>
    if h : (∀ cl ∈ I.F, cl ≠ []) ∧ I.IsKCNF k ∧ I.WidthLE k ∧ 1 ≤ ν then
      rmulP (rcProg I) (Classical.choose (hex I ν h)) 0
    else [.zero 0]
  refine ⟨c', hc', a' * 2 ^ (k * d') + 1, d', A, ?_⟩
  intro I ν hν hK hW
  have hB1 : 1 ≤ wrBound c' I.size ν := one_le_wrBound hc'.le _ _
  have hm0 : (0 : ℝ) ≤ 2 * I.m := by positivity
  have hX1 : (1 : ℝ) ≤ ((I.size : ℝ) + ν + 1) ^ d' := one_le_pow₀ (by linarith [(Nat.cast_nonneg I.size : (0:ℝ) ≤ _), (Nat.cast_nonneg ν : (0:ℝ) ≤ _)])
  have hSp1 : (1 : ℝ) ≤ ((a' * 2 ^ (k * d') + 1 : ℕ) : ℝ) * ((I.size : ℝ) + ν + 1) ^ d' := by
    have : (1 : ℝ) ≤ ((a' * 2 ^ (k * d') + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 _
    nlinarith
  by_cases hF : ∀ cl ∈ I.F, cl ≠ []
  · have h : (∀ cl ∈ I.F, cl ≠ []) ∧ I.IsKCNF k ∧ I.WidthLE k ∧ 1 ≤ ν := ⟨hF, hK, hW, hν⟩
    have hA : A I ν = rmulP (rcProg I) (Classical.choose (hex I ν h)) 0 := dif_pos h
    obtain ⟨hcor, hR, hlen⟩ := Classical.choose_spec (hex I ν h)
    have h2 : Unary.nU I ≤ 2 ^ k * I.size := by
      have := nU_le I k hW
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      unfold WRInst.size
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hA, length_rmulP]
      have hc0 : (rcProg I 0).length = 2 * I.m + 1 := by
        unfold rcProg
        rw [length_rprodL]
        have : ∀ c : Fin I.m, ((if I.scope c = ∅ then
            (fun r => [RInstr.query r ⟨c, fun _ => false⟩] : RP I.Query) else fun r => [.one r])
              (0 + 1)).length = 1 := by
          intro c; split_ifs <;> rfl
        simp only [this, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
        omega
      rw [hc0]
      have h1 : I.size ≤ k * Unary.nU I := size_le_nU I k (by omega) hW
      have ht := htop I.size (Unary.nU I) ν hν h1 h2
      have hl := hlen (0 + 1)
      push_cast
      linarith
    · intro ins hins i hi
      rw [hA] at hins
      have hK1 : 1 ≤ a' * (Unary.nU I + ν + 1) ^ d' :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (pow_pos (by omega) _).ne')
      have hreg := rmulP_regs (rcProg I) _ 2 _ (W6_cProg_regs I) hR hK1 0 ins hins i hi
      have hlt : i < a' * (Unary.nU I + ν + 1) ^ d' + 1 := by
        have := hreg.2; omega
      have hpow : (Unary.nU I + ν + 1) ^ d' ≤ 2 ^ (k * d') * (I.size + ν + 1) ^ d' := by
        rw [pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left (by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          nlinarith) d'
      have hX : 1 ≤ (I.size + ν + 1) ^ d' := Nat.one_le_pow _ _ (by omega)
      have hnat : i < (a' * 2 ^ (k * d') + 1) * (I.size + ν + 1) ^ d' := by
        have := Nat.mul_le_mul_left a' hpow
        nlinarith
      have : ((i : ℕ) : ℝ) < (((a' * 2 ^ (k * d') + 1) * (I.size + ν + 1) ^ d' : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this ⊢
      exact this
    · intro R _ h2 f
      rw [hA, unary_Z]
      refine (rmulP_correct (rcProg I) _ (fun R _ => (2 : R) ^ ν = 0) _ _ _
        (W6_cProg_correct I _) hcor hR).rrun R h2 (I.oracle f) |>.trans ?_
      congr 1
  · have hA : A I ν = [.zero 0] := dif_neg (fun h => hF h.1)
    refine ⟨?_, ?_, ?_⟩
    · rw [hA]
      simp only [List.length_singleton, Nat.cast_one]
      linarith
    · intro ins hins i hi
      rw [hA, List.mem_singleton] at hins
      subst hins
      simp [RInstr.regs] at hi
      subst hi
      push_cast at hSp1 ⊢
      linarith
    · intro R _ _ f
      rw [hA]
      push Not at hF
      obtain ⟨cl, hcl, rfl⟩ := hF
      have hZ : I.Z R f = 0 := by
        unfold WRInst.Z
        refine Finset.sum_eq_zero fun φ _ => ?_
        rw [if_neg]
        intro hs
        obtain ⟨l, hl, _⟩ := hs [] hcl
        simp at hl
      rw [hZ]
      simp [rrun, rstep]

end RingCSP.Space2
