module

public import RingCSP.ContSp.VSegRuns
public import RingCSP.ContSp.ChLargeSp
public import RingCSP.Chrom.BodyRuns

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Chrom RingCSP.Unif Groundwork

private theorem ChS1_col0 (g : CG) (hg : CGOK g) : colAns g 0 = (g.1 == 0) := by
  rw [Bool.eq_iff_iff, colAns_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨φ, h1, -⟩
    by_contra h
    exact absurd (h1 0 (by change 0 < g.1; omega)) (Nat.not_lt_zero _)
  · intro h
    refine ⟨fun _ => 0, fun x hx => ?_, fun e he => ?_⟩
    · change x < g.1 at hx; omega
    · have := (hg e he).1; omega

private theorem ChS1_colNil (g : CG) (hE : g.2 = []) (q : ℕ) (hq : 1 ≤ q) :
    colAns g q = true := by
  rw [colAns_eq_true]
  exact ⟨fun _ => 0, fun _ _ => hq, fun e he => by
    change e ∈ g.2 at he; simp [hE] at he⟩

private theorem ChS1_col1 (g : CG) (hg : CGOK g) (hE : g.2 ≠ []) : colAns g 1 = false := by
  rw [Bool.eq_false_iff, ne_eq, colAns_eq_true]
  rintro ⟨φ, h1, h2⟩
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hE
  obtain ⟨ha, hb, -⟩ := hg e he
  have := h1 _ ha
  have := h1 _ hb
  exact h2 e he (by omega)

private theorem ChS1_lam_pos (c : ℝ) (m q : ℕ) : 1 ≤ bodyLam c m q := by
  unfold bodyLam
  split_ifs with h
  · exact Nat.one_le_ceil_iff.2 (by positivity)
  · have : 1 ≤ q0 m := by unfold q0; omega
    exact Nat.one_le_pow _ _ (by omega)

private theorem ChS1_pow (X a e : ℕ) (hX : 2 ≤ X) (ha : a ≤ X ^ e) (k : ℕ) (hk : 2 ≤ k) :
    a + 3 ≤ X ^ (e + k) := by
  have h1 : 1 ≤ X ^ e := Nat.one_le_pow _ _ (by omega)
  have h2 : 4 ≤ X ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ X ^ 2 := Nat.pow_le_pow_left hX 2
      _ ≤ X ^ k := Nat.pow_le_pow_right (by omega) hk
  rw [pow_add]
  nlinarith

private theorem ChS1_colWord_eq (g : CG) (q : ℕ) (hn : g.1 ≤ 2 * g.2.length)
    (hq : q ≤ q0 g.2.length) : colWord (g, q) = vInput g.2.length (colInst g q) := by
  unfold colWord
  rw [colArg_eq (g, q) hn hq]

private theorem ChS1_bodyLam_eq (c : ℝ) (m q : ℕ) (hq : q ≤ q0 m) :
    bodyLam c m q = ⌈(2 : ℝ) ^ (c * m * (2 * Real.logb 2 q) /
      Real.sqrt (Real.logb 2 (2 + (m : ℝ))))⌉₊ := by
  unfold bodyLam
  simp only [hq, ↓reduceIte]

private theorem ChS1_bound (c : ℝ) (hc : 0 < c) (g : CG) (hg : CGOK g)
    (hn : g.1 ≤ 2 * g.2.length) (hm : 1 ≤ g.2.length) (q : ℕ) (hq2 : 2 ≤ q)
    (hq : q ≤ q0 g.2.length) :
    vLam c g.2.length (colInst g q) * ((vInput g.2.length (colInst g q)).length + 1) ≤
      (bodyLam c g.2.length q * (g.2.length + 2)) ^ 14 := by
  have hqm : q ≤ g.2.length + 2 := hq.trans (q0_le _)
  have h1 := colLam_le c hc g hg hn hm q hq2 hqm
  have h2 := colWord_length g hg hn q hqm
  have hV : vLam c g.2.length (colInst g q) ≤ bodyLam c g.2.length q * (g.2.length + 2) ^ 6 := by
    rw [ChS1_bodyLam_eq c _ q hq]
    exact h1
  calc vLam c g.2.length (colInst g q) * ((vInput g.2.length (colInst g q)).length + 1)
      ≤ (bodyLam c g.2.length q * (g.2.length + 2) ^ 6) * (g.2.length + 2) ^ 8 :=
        Nat.mul_le_mul hV h2
    _ = bodyLam c g.2.length q * (g.2.length + 2) ^ 14 := by ring
    _ ≤ bodyLam c g.2.length q ^ 14 * (g.2.length + 2) ^ 14 :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
    _ = (bodyLam c g.2.length q * (g.2.length + 2)) ^ 14 := by ring

private theorem ChS1_space (B X m : ℕ) (hB : 2 ≤ B) (hX : X + 1 ≤ B ^ 8) (hm : m + 2 ≤ B) :
    X + m + 1 ≤ B ^ 9 := by
  have h8 : B ≤ B ^ 8 := Nat.le_self_pow (by norm_num) B
  have h9 : B ^ 9 = B ^ 8 * B := by ring
  have h2 : B ^ 8 * 2 ≤ B ^ 8 * B := Nat.mul_le_mul_left _ hB
  rw [h9]
  linarith

/-- The small branch of the body with `vSegM` (as `small_runs`), space in `(m + 2)`. -/
private theorem ChS1_small (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e : ℕ, ∀ (g : CG) (q : ℕ), CGOK g →
      g.1 ≤ 2 * g.2.length → 1 ≤ g.2.length → 2 ≤ q → q ≤ q0 g.2.length →
      ∃ t Sz : ℕ, t ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ∧
        Sz ≤ (g.2.length + 2) ^ e ∧
        (smallSM c1 cp x0).Runs (g, q) t Sz (colAns g q) := by
  obtain ⟨x0, hx0, c, hc, e', hv⟩ := vSegM_runs c1 hc1 cp
  refine ⟨x0, hx0, c, hc, 14 * e' + 11, ?_⟩
  intro g q hg hn hm hq2 hq
  obtain ⟨t, Sz, ht, hSz, hrun⟩ :=
    hv g.2.length (colInst g q) hm (colInst_wf g hg q (by omega))
  have hX := ChS1_bound c hc g hg hn hm q hq2 hq
  have hqm : q ≤ g.2.length + 2 := hq.trans (q0_le _)
  have hW := colWord_length g hg hn q hqm
  have hpos : 0 < bodyLam c g.2.length q * (g.2.length + 2) :=
    Nat.mul_pos (by have := ChS1_lam_pos c g.2.length q; omega) (by omega)
  have hsp := ChS1_space (g.2.length + 2) _ g.2.length (by omega) hW (by omega)
  have hS2 : ((vInput g.2.length (colInst g q)).length + g.2.length + 1) ^ e' ≤
      (g.2.length + 2) ^ (14 * e' + 11) := by
    calc ((vInput g.2.length (colInst g q)).length + g.2.length + 1) ^ e'
        ≤ ((g.2.length + 2) ^ 9) ^ e' := Nat.pow_le_pow_left hsp e'
      _ = (g.2.length + 2) ^ (9 * e') := (pow_mul _ _ _).symm
      _ ≤ (g.2.length + 2) ^ (14 * e' + 11) := Nat.pow_le_pow_right (by omega) (by omega)
  have hSzB : Sz ≤ (g.2.length + 2) ^ (14 * e' + 11) := hSz.trans hS2
  have htB : t ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ (14 * e' + 11) :=
    ((ht.trans (Nat.pow_le_pow_left hX e')).trans (le_of_eq (pow_mul _ _ _).symm)).trans
      (Nat.pow_le_pow_right hpos (by omega))
  refine ⟨t, Sz, htB, hSzB, ?_⟩
  have hA : vAns g.2.length (colInst g q) = colAns g q :=
    Bool.eq_iff_iff.2 ((vAns_eq_true _ _).trans ((colInst_hasCost g hg q (by omega)).trans
      (colAns_eq_true g q).symm))
  have hinner : (Stepped.mapIn colWord (vSegM c1 cp x0)).Runs (g, q) t Sz
      [vAns g.2.length (colInst g q)] := by
    apply Stepped.mapIn_runs
    rw [ChS1_colWord_eq g q hn hq]
    exact hrun
  have hout := Stepped.mapOut_runs (f := fun w : List Bool => w.headD false) hinner
  have heq : (fun w : List Bool => w.headD false) [vAns g.2.length (colInst g q)] =
      colAns g q := by
    simp [hA]
  unfold smallSM
  rw [← heq]
  exact hout

/-- **Ch-S1.** `body_runs` for `chBodySM`, with polynomial space. -/
theorem chBodySM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e : ℕ, ∀ (g : CG) (q : ℕ), CGOK g →
      g.1 ≤ 2 * g.2.length → q ≤ g.1 →
      ∃ t Sz : ℕ, t ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ∧
        Sz ≤ (g.2.length + 2) ^ e ∧
        (RingCSP.ContSp.chBodySM c1 cp x0).Runs (g, q) t Sz (colAns g q) := by
  obtain ⟨x0, hx0, c, hc, e₁, hs⟩ := ChS1_small c1 hc1 cp
  obtain ⟨e₂, hl⟩ := large_runs_sp
  refine ⟨x0, hx0, c, hc, e₁ + e₂ + 2, ?_⟩
  intro g q hg hn hq
  have hlam := ChS1_lam_pos c g.2.length q
  have hX : 2 ≤ bodyLam c g.2.length q * (g.2.length + 2) := by nlinarith
  set X := bodyLam c g.2.length q * (g.2.length + 2) with hXdef
  have hB2 : 2 ≤ g.2.length + 2 := by omega
  have h3 : 3 ≤ (g.2.length + 2) ^ (e₁ + e₂ + 2) := by
    have h := ChS1_pow (g.2.length + 2) 0 0 hB2 (by simp) (e₁ + e₂ + 2) (by omega)
    simp only [zero_add] at h
    exact h
  -- the immediate answers
  have triv : ∀ b : Bool, bodySel (g, q) = .inl b → b = colAns g q →
      ∃ t Sz : ℕ, t ≤ X ^ (e₁ + e₂ + 2) ∧ Sz ≤ (g.2.length + 2) ^ (e₁ + e₂ + 2) ∧
        (RingCSP.ContSp.chBodySM c1 cp x0).Runs (g, q) t Sz (colAns g q) := by
    intro b hsel hb
    refine ⟨1, 3, Nat.one_le_pow _ _ (by omega), h3, ?_⟩
    have h := Stepped.branch_runs_inl
      (M₂ := Stepped.branch id (smallSM c1 cp x0) largeM) hsel
      (Stepped.ofFun_runs (id : Bool → Bool) b)
    rw [← hb]
    simpa [RingCSP.ContSp.chBodySM] using h
  by_cases hq0 : q = 0
  · subst hq0
    exact triv _ (by simp [bodySel]) (ChS1_col0 g hg).symm
  by_cases hE : g.2 = []
  · exact triv true (by simp [bodySel, hq0, hE]) (ChS1_colNil g hE q (by omega)).symm
  have hm : 1 ≤ g.2.length := List.length_pos_iff.2 hE
  by_cases hq1 : q = 1
  · subst hq1
    exact triv false (by simp [bodySel, hE]) (ChS1_col1 g hg hE).symm
  by_cases hqs : q ≤ q0 g.2.length
  · obtain ⟨t, Sz, ht, hSz, hR⟩ := hs g q hg hn hm (by omega) hqs
    have hsel : bodySel (g, q) = .inr (.inl (g, q)) := by
      simp [bodySel, hq0, hE, hq1, hqs]
    have hR' := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : Bool → Bool)) hsel
      (Stepped.branch_runs_inl (sel := id) (M₂ := largeM) rfl hR)
    refine ⟨t, Sz + 1 + 1, ?_, ?_, hR'⟩
    · exact ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have h1 := ChS1_pow (g.2.length + 2) Sz e₁ hB2 hSz 2 (le_refl 2)
      have h2 : (g.2.length + 2) ^ (e₁ + 2) ≤ (g.2.length + 2) ^ (e₁ + e₂ + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · have hL : bodyLam c g.2.length q = q ^ (2 * g.2.length / q) := by
      unfold bodyLam; simp only [hqs, ↓reduceIte]
    obtain ⟨t, Sz, ht, hSz, hR⟩ := hl g q hg hn (by omega) (by omega)
    rw [← hL] at ht
    have hsel : bodySel (g, q) = .inr (.inr (g, q)) := by
      simp [bodySel, hq0, hE, hq1, hqs]
    have hR' := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : Bool → Bool)) hsel
      (Stepped.branch_runs_inr (sel := id) (M₁ := smallSM c1 cp x0) rfl hR)
    refine ⟨t, Sz + 1 + 1, ?_, ?_, hR'⟩
    · exact ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have h1 := ChS1_pow (g.2.length + 2) Sz e₂ hB2 hSz 2 (le_refl 2)
      have h2 : (g.2.length + 2) ^ (e₂ + 2) ≤ (g.2.length + 2) ^ (e₁ + e₂ + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

end RingCSP.ContSp
