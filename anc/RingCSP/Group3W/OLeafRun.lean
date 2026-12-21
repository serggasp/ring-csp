module

public import RingCSP.Group3W.WideDefs
public import RingCSP.Group3W.WalkRun

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Main UniformInK

/-- The input of the inner walk is `spIn s (n + 1) …` with `n + 1 = |y.2.1|`. -/
theorem oLeafIn_eq (s : ℕ) (y : ODn) :
    oLeafIn s y = (spIn s y.2.1.length (oLeafF y.1), y.2.2) := by
  have h : y.2.1 = List.replicate y.2.1.length () :=
    List.eq_replicate_iff.2 ⟨rfl, fun b _ => Subsingleton.elim _ _⟩
  unfold oLeafIn spIn
  rw [← h]

/-- **The outer leaf machine**: `0` on a leaf formula with an empty clause (one step), otherwise
the weighted walk of width `k'`. -/
theorem oLeafT_runs (k' : ℕ) (hk : 1 ≤ k') : ∃ c d : ℕ, ∀ (s : ℕ) (y : ODn), s0U k' ≤ s →
    (∀ cl ∈ oLeafF y.1, cl.length ≤ k' ∧ ∀ l ∈ cl, l.1 < y.2.1.length) → 0 < y.2.2.2 →
    (oLeafT k' s).Runs y
      (if (oLeafF y.1).any List.isEmpty then 1
        else walkTW k' s y.2.1.length (oLeafF y.1) y.2.2.1)
      (c * (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) ^ d)
      (oLeafV k' s y) := by
  obtain ⟨c, d, hW⟩ := wWalk_runs k' hk
  refine ⟨c + 3, d + 1, ?_⟩
  intro s y hs hψ hM
  have hsz : size y.2.2 ≤ size y := by
    simp only [size_prod]; omega
  have hsz0 : size (0 : ℕ) = 1 := by simp
  have h2b : 0 < 2 ^ betaU k' s := by positivity
  unfold oLeafT
  cases hE : (oLeafF y.1).any List.isEmpty
  · have hne : ∀ cl ∈ oLeafF y.1, cl ≠ [] := by
      intro cl hcl h0
      have := (List.any_eq_false.1 hE) cl hcl
      exact this (by rw [h0]; rfl)
    have h1 := hW s y.2.1.length (oLeafF y.1) y.2.2 hs
      (fun cl hcl => ⟨hne cl hcl, (hψ cl hcl).1, (hψ cl hcl).2⟩) hM
    have h2 : (Stepped.mapIn (oLeafIn s) (wWalk k')).Runs y
        (walkTW k' s y.2.1.length (oLeafF y.1) y.2.2.1)
        (c * (y.2.1.length + (oLeafF y.1).length + size y.2.2 + 2 ^ betaU k' s + s + 2) ^ d)
        (oLeafV k' s y) := by
      refine Stepped.mapIn_runs (f := oLeafIn s) (a := y) ?_
      rw [oLeafIn_eq]
      unfold oLeafV
      rw [if_neg (by simp [hE])]
      exact h1
    have h3 := Stepped.ite_runs_false (p := fun y : ODn => (oLeafF y.1).any List.isEmpty)
      (M := Stepped.const 0) (a := y) hE h2
    rw [if_neg (by simp [hE])]
    refine h3.mono le_rfl ?_
    have hB1 : 1 ≤ (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) ^ (d + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have hBB : y.2.1.length + (oLeafF y.1).length + size y.2.2 + 2 ^ betaU k' s + s + 2 ≤
        y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2 := by omega
    have hpow : (y.2.1.length + (oLeafF y.1).length + size y.2.2 + 2 ^ betaU k' s + s + 2) ^ d ≤
        (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) ^ (d + 1) :=
      le_trans (Nat.pow_le_pow_left hBB d)
        (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : c * (y.2.1.length + (oLeafF y.1).length + size y.2.2 + 2 ^ betaU k' s + s + 2) ^ d ≤
        c * (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) ^ (d + 1) :=
      Nat.mul_le_mul_left _ hpow
    nlinarith
  · have h1 : (Stepped.const (0 : ℕ) : Stepped ODn ℕ).Runs y 1 (max (size y) (size (0 : ℕ)) + 1) 0 :=
      Stepped.const_runs (0 : ℕ) y
    have h3 := Stepped.ite_runs_true (p := fun y : ODn => (oLeafF y.1).any List.isEmpty)
      (M := Stepped.const 0) (N := Stepped.mapIn (oLeafIn s) (wWalk k')) (a := y) hE h1
    rw [if_pos (by simp [hE]), oLeafV, if_pos (by simp [hE])]
    refine h3.mono le_rfl ?_
    rw [hsz0]
    have hB : 1 ≤ (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) := by omega
    have hle : (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) ≤
        (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) ^ (d + 1) :=
      Nat.le_self_pow (by omega) _
    have hmul : (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) ^ (d + 1) ≤
        (c + 3) * (y.2.1.length + (oLeafF y.1).length + size y + 2 ^ betaU k' s + s + 2) ^ (d + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

end RingCSP.Group3W
