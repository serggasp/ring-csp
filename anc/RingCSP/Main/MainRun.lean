module

public import RingCSP.Main.Basics
public import RingCSP.Main.SpStack
public import RingCSP.Main.LeafRun
public import CountKSat.Walk

@[expose] public section

namespace RingCSP.Main

open Groundwork Groundwork.Sparsify CountKSat UniformInK RingCSP.Front

/-- An element of a list is at most its `foldr max 0`. -/
private theorem mainRun_le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The arithmetic bound on `stackSz`. -/
private theorem mainRun_stack_arith (P γ n m s e : ℕ) (hγ : 1 ≤ γ) (hn : n ≤ e) (hm : m ≤ e) :
    (γ * n + 1) * (P * (m + n + s + 3) ^ 2) + 1 ≤ (4 * P + 1) * (e + γ + s + 2) ^ 4 := by
  set X := e + γ + s + 2 with hX
  have hX1 : 1 ≤ X := by omega
  have h1 : γ * n + 1 ≤ X ^ 2 := by
    have : γ * n + 1 ≤ γ * (n + 1) := by nlinarith
    have h2 : γ * (n + 1) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    rw [sq]; omega
  have h2 : (m + n + s + 3) ^ 2 ≤ 4 * X ^ 2 := by
    have : m + n + s + 3 ≤ 2 * X := by omega
    calc (m + n + s + 3) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 4 * X ^ 2 := by ring
  have h3 : (γ * n + 1) * (P * (m + n + s + 3) ^ 2) ≤ X ^ 2 * (P * (4 * X ^ 2)) :=
    Nat.mul_le_mul h1 (Nat.mul_le_mul le_rfl h2)
  have h4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have h5 : X ^ 2 * (P * (4 * X ^ 2)) = 4 * P * X ^ 4 := by ring
  nlinarith

/-- The final size arithmetic. -/
private theorem mainRun_size_arith (K c₁ d₁ X Sx B st : ℕ) (hX : 1 ≤ X) (hSx : Sx ≤ K * X ^ 4)
    (hst : st ≤ K * X ^ 4) (hB : B ≤ X) :
    Sx + (B + 1 + (c₁ * (st + 2) ^ d₁ + 1)) + 1 + 1 ≤
      (K + 7 + c₁ * (K + 2) ^ d₁) * X ^ (4 * d₁ + 4) := by
  have hp4 : X ^ 4 ≤ X ^ (4 * d₁ + 4) := Nat.pow_le_pow_right hX (by omega)
  have hp1 : X ≤ X ^ (4 * d₁ + 4) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ _ := Nat.pow_le_pow_right hX (by omega)
  have hp0 : 1 ≤ X ^ (4 * d₁ + 4) := Nat.one_le_pow _ _ hX
  have hpd : X ^ (4 * d₁) ≤ X ^ (4 * d₁ + 4) := Nat.pow_le_pow_right hX (by omega)
  have hst2 : st + 2 ≤ (K + 2) * X ^ 4 := by
    have : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
    nlinarith
  have hSm : c₁ * (st + 2) ^ d₁ ≤ c₁ * (K + 2) ^ d₁ * X ^ (4 * d₁ + 4) := by
    calc c₁ * (st + 2) ^ d₁ ≤ c₁ * ((K + 2) * X ^ 4) ^ d₁ :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hst2 _)
      _ = c₁ * (K + 2) ^ d₁ * X ^ (4 * d₁) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul le_rfl hpd
  have hKX : K * X ^ 4 ≤ K * X ^ (4 * d₁ + 4) := Nat.mul_le_mul le_rfl hp4
  nlinarith

/-- **K02b. Correctness, steps and state size of the machine.** -/
theorem mainM_runs (k : ℕ) (hk : 1 ≤ k) : ∃ c d : ℕ, ∀ (sch : ℕ → ℕ) (outF : ℕ → List Bool),
    (∀ n, s0U k ≤ sch n) → ∀ F : RingCSPSpec.Formula, RingCSPSpec.IsKCNF k F →
    (mainM k sch outF).Runs (encWord F) (mainT k sch F)
      (c * (encLen F + 2 ^ betaU k (sch (nVars F)) + sch (nVars F) + 2) ^ d)
      (outF (RingCSPSpec.countSat F)) := by
  obtain ⟨c₁, d₁, hL⟩ := leafT_runs
  set K := 4 * (2 ^ (k + 1) * (k + 2)) + 1 with hK
  refine ⟨K + 7 + c₁ * (K + 2) ^ d₁, 4 * d₁ + 4, ?_⟩
  intro sch outF hsch F hF
  set n := nVars F with hn
  set s := sch n with hs
  set ψ := ren F with hψdef
  set X := encLen F + 2 ^ betaU k s + s + 2 with hX
  have hX1 : 1 ≤ X := le_trans (by norm_num) (Nat.le_add_left 2 _)
  have hp0 : 1 ≤ X ^ (4 * d₁ + 4) := Nat.one_le_pow _ _ hX1
  unfold mainM countM
  refine Stepped.mapOut_runs ?_
  cases h : hasEmpty F with
  | true =>
    have hsel : preSel sch (encWord F) = .inl 0 := by rw [preSel_encWord, h]; rfl
    have ht : mainT k sch F = 1 := by simp [mainT, h]
    rw [ht, countSat_of_hasEmpty F h]
    refine (Stepped.branch_runs_inl hsel (Stepped.ofFun_runs id 0)).mono le_rfl ?_
    have h0 : size (0 : ℕ) = 1 := rfl
    simp only [id, h0, max_self]
    calc 1 + 1 + 1 ≤ (K + 7 + c₁ * (K + 2) ^ d₁) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul le_rfl hp0
  | false =>
    have hsel : preSel sch (encWord F) = .inr (spIn s n ψ) := by rw [preSel_encWord, h]; rfl
    have hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n := by
      intro cl hcl
      refine ⟨?_, ren_isKCNF k F hF cl hcl, ren_WF F cl hcl⟩
      rintro rfl
      have := (nil_mem_ren_iff F).1 hcl
      rw [h] at this
      exact Bool.false_ne_true this
    obtain ⟨_, hspec, hsum⟩ := spLeaves_spec k s n hk (hsch n) ψ hψ
    have hlv : leaves (spStep k) (bsumU (PaddedDescent.tauOf s) k * n) (spRoot (spIn s n ψ)) =
        lvs k sch F := rfl
    have hlv' : spLeaves k s n ψ = lvs k sch F := rfl
    rw [hlv'] at hspec hsum
    have hstack : stackSz k s n ψ.length ≤ K * X ^ 4 := by
      unfold stackSz
      have := mainRun_stack_arith (2 ^ (k + 1) * (k + 2)) (2 ^ betaU k s) n ψ.length s (encLen F)
        (Nat.one_le_two_pow) (nVars_le_encLen F) (length_ren_le_encLen F)
      rw [hK, hX]
      exact this
    have hrun := CountKSat.walkSum_runs (spStep k) (root := spRoot) (T := leafT)
      (bsumU (PaddedDescent.tauOf s) k * n) (spIn s n ψ)
      (by rw [hlv]; exact fun y hy => (hspec y hy).1)
      (fun y => (leafG y).numSat n) (tLeaf k sch F + 2)
      (c₁ * (stackSz k s n ψ.length + 2) ^ d₁) (stackSz k s n ψ.length) (n + 1)
      (by
        rw [hlv]
        intro y hy
        obtain ⟨-, hy1, hwf, -, -⟩ := hspec y hy
        have hlen : y.1.2.length = n := by rw [hy1]; simp [spIn]
        refine (hL y n hlen hwf).mono ?_ ?_
        · have := mainRun_le_foldr_max (List.mem_map_of_mem
            (f := fun y => 2 * RingCSP.Alg.tsz (RingCSP.Alg.leafRoot (leafC y))) hy)
          unfold tLeaf
          omega
        · have hsz := spLeaf_size k s n hk (hsch n) ψ hψ y (by rw [hlv']; exact hy)
          exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) _))
      (fun i => spStack_size k s n hk (hsch n) ψ hψ i)
      (by
        rw [hlv, ← hsum]
        have := numSat_le n ψ
        have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega)
    rw [hlv] at hrun
    have hval : RingCSPSpec.countSat F = ((lvs k sch F).map fun y => (leafG y).numSat n).sum := by
      rw [← hsum, countSat_eq_numSat]
    have ht : mainT k sch F = (lvs k sch F).length * (tLeaf k sch F + 4) + 1 := by
      simp [mainT, h]
    rw [hval, ht]
    refine (Stepped.branch_runs_inr hsel hrun).mono ?_ ?_
    · rw [show tLeaf k sch F + 2 + 2 = tLeaf k sch F + 4 by ring]
      omega
    · have := mainRun_size_arith K c₁ d₁ X (stackSz k s n ψ.length) (n + 1)
        (stackSz k s n ψ.length) hX1 hstack hstack
        (by
          have := nVars_le_encLen F
          have h2 := Nat.zero_le (2 ^ betaU k s)
          rw [hX]; omega)
      simpa using this

end RingCSP.Main
