module

public import RingCSP.Group3.G3Defs
public import RingCSP.Main.MainRun

@[expose] public section

namespace RingCSP.Group3

open Groundwork RingCSP.Front RingCSP.Main UniformInK

/-- An element of a list is at most its `foldr max 0`. -/
private theorem WalkRun_le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The arithmetic bound on `stackSz`. -/
private theorem WalkRun_stack_arith (P γ n m s e : ℕ) (hγ : 1 ≤ γ) (hn : n ≤ e) (hm : m ≤ e) :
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
private theorem WalkRun_size_arith (K c₁ d₁ X Sx B st : ℕ) (hX : 1 ≤ X) (hSx : Sx ≤ K * X ^ 4)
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

/-- **Group3-09.** The summing walk counts the models of any CNF with nonempty clauses of width
`≤ k` on `n` variables, within `walkTR` steps and polynomial state size. -/
theorem walkT_runsR (k : ℕ) (hk : 1 ≤ k) : ∃ c d : ℕ, ∀ (s n : ℕ) (ψ : RCNF), s0U k ≤ s →
    (∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) →
    (walkT k).Runs (spIn s n ψ) (walkTR k s n ψ)
      (c * (n + ψ.length + 2 ^ betaU k s + s + 2) ^ d) (ψ.numSat n) := by
  obtain ⟨c₁, d₁, hL⟩ := leafT_runs
  set K := 4 * (2 ^ (k + 1) * (k + 2)) + 1 with hK
  refine ⟨K + 7 + c₁ * (K + 2) ^ d₁, 4 * d₁ + 4, ?_⟩
  intro s n ψ hs hψ
  obtain ⟨_, hspec, hsum⟩ := spLeaves_spec k s n hk hs ψ hψ
  set X := n + ψ.length + 2 ^ betaU k s + s + 2 with hX
  have hX1 : 1 ≤ X := le_trans (by norm_num) (Nat.le_add_left 2 _)
  have hstack : stackSz k s n ψ.length ≤ K * X ^ 4 := by
    unfold stackSz
    have := WalkRun_stack_arith (2 ^ (k + 1) * (k + 2)) (2 ^ betaU k s) n ψ.length s
      (n + ψ.length) Nat.one_le_two_pow (by omega) (by omega)
    rw [hK, hX]
    exact this
  have hlv : Groundwork.Sparsify.leaves (spStep k) (bsumU (PaddedDescent.tauOf s) k * n) (spRoot (spIn s n ψ)) =
      spLeaves k s n ψ := rfl
  have hrun := CountKSat.walkSum_runs (spStep k) (root := spRoot) (T := leafT)
    (bsumU (PaddedDescent.tauOf s) k * n) (spIn s n ψ)
    (by rw [hlv]; exact fun y hy => (hspec y hy).1)
    (fun y => (leafG y).numSat n) (tLeafR k s n ψ + 2)
    (c₁ * (stackSz k s n ψ.length + 2) ^ d₁) (stackSz k s n ψ.length) (n + 1)
    (by
      rw [hlv]
      intro y hy
      obtain ⟨-, hy1, hwf, -, -⟩ := hspec y hy
      have hlen : y.1.2.length = n := by rw [hy1]; simp [spIn]
      refine (hL y n hlen hwf).mono ?_ ?_
      · have := WalkRun_le_foldr_max (List.mem_map_of_mem
          (f := fun y => 2 * RingCSP.Alg.tsz (RingCSP.Alg.leafRoot (leafC y))) hy)
        unfold tLeafR
        omega
      · have hsz := spLeaf_size k s n hk hs ψ hψ y hy
        exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) _))
    (fun i => spStack_size k s n hk hs ψ hψ i)
    (by
      rw [hlv, ← hsum]
      have := numSat_le n ψ
      have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega)
  rw [hlv] at hrun
  rw [hsum]
  unfold walkTR
  refine hrun.mono ?_ ?_
  · exact le_of_eq (by ring)
  · have := WalkRun_size_arith K c₁ d₁ X (stackSz k s n ψ.length) (n + 1)
      (stackSz k s n ψ.length) hX1 hstack hstack
        (by have := Nat.zero_le (2 ^ betaU k s); rw [hX]; omega)
    exact le_trans (by omega) this

end RingCSP.Group3
