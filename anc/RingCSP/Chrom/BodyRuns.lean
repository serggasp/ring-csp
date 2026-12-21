module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Chrom.SmallRuns
public import RingCSP.Chrom.LargeRuns
public import RingCSP.Chrom.ColSize

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem BodyRuns_col0 (g : CG) (hg : CGOK g) : colAns g 0 = (g.1 == 0) := by
  rw [Bool.eq_iff_iff, colAns_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨φ, h1, -⟩
    by_contra h
    exact absurd (h1 0 (by change 0 < g.1; omega)) (Nat.not_lt_zero _)
  · intro h
    refine ⟨fun _ => 0, fun x hx => ?_, fun e he => ?_⟩
    · change x < g.1 at hx; omega
    · have := (hg e he).1; omega

private theorem BodyRuns_colNil (g : CG) (hE : g.2 = []) (q : ℕ) (hq : 1 ≤ q) :
    colAns g q = true := by
  rw [colAns_eq_true]
  exact ⟨fun _ => 0, fun _ _ => hq, fun e he => by
    change e ∈ g.2 at he; simp [hE] at he⟩

private theorem BodyRuns_col1 (g : CG) (hg : CGOK g) (hE : g.2 ≠ []) : colAns g 1 = false := by
  rw [Bool.eq_false_iff, ne_eq, colAns_eq_true]
  rintro ⟨φ, h1, h2⟩
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hE
  obtain ⟨ha, hb, -⟩ := hg e he
  have := h1 _ ha
  have := h1 _ hb
  exact h2 e he (by omega)

private theorem BodyRuns_lam_pos (c : ℝ) (m q : ℕ) : 1 ≤ bodyLam c m q := by
  unfold bodyLam
  split_ifs with h
  · exact Nat.one_le_ceil_iff.2 (by positivity)
  · have : 1 ≤ q0 m := by unfold q0; omega
    exact Nat.one_le_pow _ _ (by omega)

private theorem BodyRuns_pow (X a e : ℕ) (hX : 2 ≤ X) (ha : a ≤ X ^ e) (k : ℕ) (hk : 2 ≤ k) :
    a + 3 ≤ X ^ (e + k) := by
  have h1 : 1 ≤ X ^ e := Nat.one_le_pow _ _ (by omega)
  have h2 : 4 ≤ X ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ X ^ 2 := Nat.pow_le_pow_left hX 2
      _ ≤ X ^ k := Nat.pow_le_pow_right (by omega) hk
  rw [pow_add]
  nlinarith

/-- **H16.** -/
theorem body_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e : ℕ, ∀ (g : CG) (q : ℕ), CGOK g → g.1 ≤ 2 * g.2.length →
      q ≤ g.1 →
      ∃ t Sz : ℕ, t ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ∧
        Sz ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ∧
        (bodyM c1 cp x0).Runs (g, q) t Sz (colAns g q) := by
  obtain ⟨x0, c, hc, e₁, hs⟩ := small_runs c1 hc1 cp
  obtain ⟨e₂, hl⟩ := large_runs
  refine ⟨x0, c, hc, e₁ + e₂ + 4, ?_⟩
  intro g q hg hn hq
  have hlam := BodyRuns_lam_pos c g.2.length q
  have hX : 2 ≤ bodyLam c g.2.length q * (g.2.length + 2) := by nlinarith
  set X := bodyLam c g.2.length q * (g.2.length + 2) with hXdef
  have h3 : 3 ≤ X ^ (e₁ + e₂ + 4) := by
    simpa using BodyRuns_pow X 0 0 hX (by simp) (e₁ + e₂ + 4) (by omega)
  -- the immediate answers
  have triv : ∀ b : Bool, bodySel (g, q) = .inl b → b = colAns g q →
      ∃ t Sz : ℕ, t ≤ X ^ (e₁ + e₂ + 4) ∧ Sz ≤ X ^ (e₁ + e₂ + 4) ∧
        (bodyM c1 cp x0).Runs (g, q) t Sz (colAns g q) := by
    intro b hsel hb
    refine ⟨1, 3, by omega, h3, ?_⟩
    have h := Stepped.branch_runs_inl
      (M₂ := Stepped.branch id (smallM c1 cp x0) largeM) hsel
      (Stepped.ofFun_runs (id : Bool → Bool) b)
    rw [← hb]
    simpa [bodyM] using h
  by_cases hq0 : q = 0
  · subst hq0
    exact triv _ (by simp [bodySel]) (BodyRuns_col0 g hg).symm
  by_cases hE : g.2 = []
  · exact triv true (by simp [bodySel, hq0, hE]) (BodyRuns_colNil g hE q (by omega)).symm
  have hm : 1 ≤ g.2.length := List.length_pos_iff.2 hE
  by_cases hq1 : q = 1
  · subst hq1
    exact triv false (by simp [bodySel, hE]) (BodyRuns_col1 g hg hE).symm
  by_cases hqs : q ≤ q0 g.2.length
  · obtain ⟨t, Sz, ht, hSz, hR⟩ := hs g q hg hn hm (by omega) hqs
    have hsel : bodySel (g, q) = .inr (.inl (g, q)) := by
      simp [bodySel, hq0, hE, hq1, hqs]
    have hR' := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : Bool → Bool)) hsel
      (Stepped.branch_runs_inl (sel := id) (M₂ := largeM) rfl hR)
    refine ⟨t, Sz + 1 + 1, ?_, ?_, hR'⟩
    · exact ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have := BodyRuns_pow X Sz e₁ hX hSz (e₂ + 4) (by omega)
      rw [← add_assoc] at this
      omega
  · have hL : bodyLam c g.2.length q = q ^ (2 * g.2.length / q) := by
      unfold bodyLam; simp only [hqs, ↓reduceIte]
    obtain ⟨t, Sz, ht, hSz, hR⟩ := hl g q hg hn (by omega) (by omega)
    rw [← hL] at ht hSz
    have hsel : bodySel (g, q) = .inr (.inr (g, q)) := by
      simp [bodySel, hq0, hE, hq1, hqs]
    have hR' := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : Bool → Bool)) hsel
      (Stepped.branch_runs_inr (sel := id) (M₁ := smallM c1 cp x0) rfl hR)
    refine ⟨t, Sz + 1 + 1, ?_, ?_, hR'⟩
    · exact ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have := BodyRuns_pow X Sz e₂ hX hSz (e₁ + 4) (by omega)
      have e : e₂ + (e₁ + 4) = e₁ + e₂ + 4 := by omega
      rw [e] at this
      omega

end RingCSP.Chrom
