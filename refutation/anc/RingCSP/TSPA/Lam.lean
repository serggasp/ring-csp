module

public import RingCSP.TSPA.CountDeg
public import RingCSP.TSPA.RRate
public import RingCSP.TSPA.MaskProps

@[expose] public section

namespace RingCSP.TSPA

open RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

private lemma Lam_sum_le {α : Type} (l : List α) (f : α → ℕ) (M : ℝ)
    (h : ∀ x ∈ l, (f x : ℝ) ≤ M) : (((l.map f).sum : ℕ) : ℝ) ≤ l.length * M := by
  rw [Nat.cast_list_sum, List.map_map]
  have := List.sum_le_length_nsmul (l.map ((Nat.cast : ℕ → ℝ) ∘ f)) M (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa [nsmul_eq_mul] using this

theorem aLam_le (c' : ℝ) (hc' : 0 < c') : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℕ,
    ∀ G : Digraph, G.WellFormed → 2 ≤ G.n → (aLam c' G : ℝ) ≤ c * (2 : ℝ) ^ (c₀ * tspRate G.n) := by
  obtain ⟨a, ha, K, hK⟩ := tCountLam_le_deg c' hc'
  obtain ⟨b, hb, c2, hc2⟩ := idx_rate
  refine ⟨a + b, by linarith, c2 * (K + 2), fun G hwf hn => ?_⟩
  have hτ0 : 0 ≤ tspRate G.n := by unfold tspRate; positivity
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (a * tspRate G.n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg ha.le hτ0)
  have hGn : (0 : ℝ) ≤ G.n := by positivity
  have hP1 : (1 : ℝ) ≤ ((G.n : ℝ) + 1) ^ (8 * rA G.n) :=
    one_le_pow₀ (by linarith)
  -- the count of one index: `0` or the count on a subgraph of out-degree `≤ tDeg`
  have hcnt : ∀ i, (aCnt c' G i : ℝ) ≤ K * (2 : ℝ) ^ (a * tspRate G.n) := by
    intro i
    unfold aCnt
    rcases hm : alsxMask G i with _ | mask
    · simp only [Option.elim]
      have : (0 : ℝ) ≤ K * (2 : ℝ) ^ (a * tspRate G.n) := by positivity
      simpa using this
    · obtain ⟨-, hdeg⟩ := alsxMask_deg hwf hn hm
      have hsub : (subDig G mask).WellFormed := subDig_wf hwf mask
      have h2 : 2 ≤ (subDig G mask).n := by rw [subDig_n]; exact hn
      have key := hK (subDig G mask) hsub h2 (fun v => by rw [subDig_n]; exact hdeg v)
      rw [subDig_n] at key
      simpa only [Option.elim] using key
  -- the term of one index
  have hterm : ∀ i ∈ List.range ((G.n * G.n) ^ rA G.n),
      ((16 * (G.n + 1) ^ (8 * rA G.n) + aCnt c' G i + 1 : ℕ) : ℝ) ≤
        ((K : ℝ) + 2) * (17 * ((G.n : ℝ) + 1) ^ (8 * rA G.n) * (2 : ℝ) ^ (a * tspRate G.n)) := by
    intro i _
    have hc := hcnt i
    have hE := hE1
    have hP := hP1
    have hK0 : (0 : ℝ) ≤ K := by positivity
    push_cast
    nlinarith
  have hsum := Lam_sum_le (List.range ((G.n * G.n) ^ rA G.n))
    (fun i => 16 * (G.n + 1) ^ (8 * rA G.n) + aCnt c' G i + 1) _ hterm
  rw [List.length_range] at hsum
  unfold aLam
  have hidx := hc2 G.n hn
  push_cast at hidx
  rw [add_mul, Real.rpow_add (by norm_num)]
  calc _ ≤ (((G.n * G.n) ^ rA G.n : ℕ) : ℝ) *
        (((K : ℝ) + 2) * (17 * ((G.n : ℝ) + 1) ^ (8 * rA G.n) * (2 : ℝ) ^ (a * tspRate G.n))) := hsum
    _ = ((K : ℝ) + 2) * (2 : ℝ) ^ (a * tspRate G.n) *
        ((((G.n * G.n) ^ rA G.n : ℕ) : ℝ) * (17 * ((G.n : ℝ) + 1) ^ (8 * rA G.n))) := by
        push_cast; ring
    _ ≤ ((K : ℝ) + 2) * (2 : ℝ) ^ (a * tspRate G.n) * ((c2 : ℝ) * (2 : ℝ) ^ (b * tspRate G.n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        push_cast at hidx ⊢
        exact hidx
    _ = ((c2 * (K + 2) : ℕ) : ℝ) * ((2 : ℝ) ^ (a * tspRate G.n) * (2 : ℝ) ^ (b * tspRate G.n)) := by
        push_cast; ring

end RingCSP.TSPA
