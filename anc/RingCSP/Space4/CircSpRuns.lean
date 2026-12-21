module

public import RingCSP.Space4.CircSegValue
public import RingCSP.ContSp.ESegRuns
public import RingCSP.ContSp.EngSegRuns

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSP.Circ RingCSP.ContSp RingCSP.Unif RingCSP.UnifSeg
  Groundwork

/-- Inversion of `branch` on the left: a run from a left state is a run of the left machine. -/
private theorem CircSpRuns_inl_reaches {α α₁ α₂ β : Type} {sel : α → α₁ ⊕ α₂}
    {M₁ : Stepped α₁ β} {M₂ : Stepped α₂ β} {S t : ℕ} {b : β}
    {s' : (Stepped.branch sel M₁ M₂).σ} (h : (Stepped.branch sel M₁ M₂).Reaches S b s' t) :
    ∀ s : M₁.σ, s' = .inl s → M₁.Reaches S b s t := by
  induction h with
  | halt ho hs =>
    intro s e
    subst e
    exact .halt ho (by change size s + 1 ≤ _ at hs; omega)
  | step ho hs _ ih =>
    intro s e
    subst e
    exact .step ho (by change size s + 1 ≤ _ at hs; omega) (ih _ rfl)

private theorem CircSpRuns_branch_inl {α α₁ α₂ β : Type} {sel : α → α₁ ⊕ α₂}
    {M₁ : Stepped α₁ β} {M₂ : Stepped α₂ β} {a : α} {x : α₁} {S t : ℕ} {b : β}
    (hs : sel a = .inl x) (h : (Stepped.branch sel M₁ M₂).Runs a t S b) : M₁.Runs x t S b := by
  have e : (Stepped.branch sel M₁ M₂).init a = .inl (M₁.init x) := by
    change (match sel a with | .inl x => _ | .inr y => _) = _
    rw [hs]
  unfold Stepped.Runs at h
  rw [e] at h
  exact CircSpRuns_inl_reaches h _ rfl

private theorem CircSpRuns_size_bools (l : List Bool) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change ((b :: l).map fun x => size x + 1).sum + 1 = _
    change (l.map fun x => size x + 1).sum + 1 = _ at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    change 1 + 1 + _ + 1 = _
    omega

private theorem CircSpRuns_pow_const (Y c : ℕ) (hY : 2 ≤ Y) : c ≤ Y ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY c)

private theorem CircSpRuns_poly (Y n c k x : ℕ) (hn : n ≤ Y) (hY : 2 ≤ Y) (hx : x ≤ c * n ^ k) :
    x ≤ Y ^ (c + k) := by
  calc x ≤ c * n ^ k := hx
    _ ≤ Y ^ c * Y ^ k := Nat.mul_le_mul (CircSpRuns_pow_const Y c hY) (Nat.pow_le_pow_left hn k)
    _ = Y ^ (c + k) := (pow_add _ _ _).symm

private theorem CircSpRuns_time (t T n J : ℕ) (htT : t ≤ 2 * T) (hT1 : 1 ≤ T) (hn2 : 2 ≤ n)
    (hJ : 2 ≤ J) : t + 1 + 1 ≤ (T * n) ^ J := by
  have hY2 : 2 ≤ T * n := le_trans hn2 (Nat.le_mul_of_pos_left n hT1)
  have h0 : T * 2 ≤ T * n := Nat.mul_le_mul_left _ hn2
  have h2 : T * n * 2 ≤ (T * n) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ hY2
  have h3 : (T * n) ^ 2 ≤ (T * n) ^ J := Nat.pow_le_pow_right (by omega) hJ
  omega

private theorem CircSpRuns_space (sp Sz s1 s2 M X : ℕ) (h0 : 1 ≤ M) (h1 : sp ≤ M) (h2 : Sz ≤ M)
    (h3 : s1 ≤ 3 * M) (h4 : s2 ≤ 3 * M) (h5 : M * 8 ≤ X) :
    max (sp + Sz) (max s1 s2 + 1) + 1 + 1 ≤ X := by
  have : max s1 s2 ≤ 3 * M := max_le h3 h4
  have : max (sp + Sz) (max s1 s2 + 1) ≤ 3 * M + 1 := max_le (by omega) (by omega)
  omega

private theorem CircSpRuns_input_pos (C : Circ (List ℚ)) : 1 ≤ (exactInput C).length := by
  unfold exactInput Circ.nats
  simp [encNats, encNat]
  omega

/-- **The run of `cirSM`**: the output word of the amplitude, within the running time of
`cirM_runs` and with states of polynomial size. `x0`, `c` do not depend on `φ`; `e'` does. -/
theorem cirSM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (φ : Polynomial ℤ), φ.Monic → 1 ≤ φ.natDegree → ∃ e' : ℕ,
      ∀ (C : Circ (List ℚ)) (b : ℕ), C.Shape → CoordsLen φ.natDegree C → 1 ≤ b → HeightLE b C →
        ∃ (N : List ℤ) (D : ℕ), 1 ≤ D ∧ N.length = φ.natDegree ∧
          ofFrac φ N D = amp (C.map (ofCoords φ)) ∧
          ∃ t Sz : ℕ,
            t ≤ (cirLam c φ.natDegree (redOf φ) (exactInput C) *
                  ((exactInput C).length + 1)) ^ e' ∧
            Sz ≤ ((exactInput C).length + 1) ^ e' ∧
            (cirSM c1 cp x0 φ.natDegree (redOf φ)).Runs (exactInput C) t Sz
              (exactOutput N D) := by
  obtain ⟨x0, hx0, c, hc, hseg⟩ := segEvalM_runs c1 hc1
  obtain ⟨a, d', hsz⟩ := hseg cp
  obtain ⟨x0', c', hc', hold⟩ := cirM_runs c1 hc1 cp
  refine ⟨x0, hx0, c, hc, fun φ hφ hd => ?_⟩
  have hred : (redOf φ).length = φ.natDegree := by simp [redOf]
  obtain ⟨a1, hsp⟩ := cPrep_size_le φ.natDegree hd (redOf φ) hred
  obtain ⟨a2, hpost⟩ := cPost_len_le φ.natDegree (redOf φ)
  obtain ⟨e0, hold'⟩ := hold φ hφ hd
  obtain ⟨B, hB⟩ : ∃ B, B = a1 + 8 := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = a + (B + 3) * d' := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = a2 + 3 * (B + 2) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = e0 + K1 + K2 + B + 6 := ⟨_, rfl⟩
  refine ⟨J, fun C b hC hcl hb hH => ?_⟩
  set d := φ.natDegree with hd_def
  set red := redOf φ with hred_def
  set w := exactInput C with hw_def
  set n := w.length + 1 with hn_def
  have hn2 : 2 ≤ n := by
    have := CircSpRuns_input_pos C
    rw [← hw_def] at this
    omega
  have hn1 : 1 ≤ n := by omega
  cases hs : cSel d red w with
  | inl x =>
    obtain ⟨N, D, hD1, hNl, hval, t, Sz, ht, hSz, hrun⟩ := hold' C b hC hcl hb hH
    refine ⟨N, D, hD1, hNl, hval, t, Sz + 1, ?_, ?_, ?_⟩
    · have h1 : cirLam c' d red w = 1 := by simp only [cirLam, hs]
      have h2 : cirLam c d red w = 1 := by simp only [cirLam, hs]
      have ht' : t ≤ (cirLam c' d red w * n) ^ e0 := ht
      rw [h1, one_mul] at ht'
      rw [h2, one_mul]
      exact ht'.trans (Nat.pow_le_pow_right hn1 (by omega))
    · have h1 : cirLam c' d red w = 1 := by simp only [cirLam, hs]
      have hSz' : Sz ≤ (cirLam c' d red w * n) ^ e0 := hSz
      rw [h1, one_mul] at hSz'
      have h3 : n ^ e0 * 2 ≤ n ^ (e0 + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ hn2
      have h4 : 1 ≤ n ^ e0 := Nat.one_le_pow _ _ hn1
      have h5 : n ^ (e0 + 1) ≤ n ^ J := Nat.pow_le_pow_right hn1 (by omega)
      change Sz + 1 ≤ n ^ J
      omega
    · unfold cirM at hrun
      have h1 := CircSpRuns_branch_inl hs hrun
      exact Stepped.branch_runs_inl hs h1
  | inr p =>
    have hparse : cParse d w = toParsed C := cParse_exactInput d hd C hC hcl
    have hI : idleOK (toParsed C) = true ∧ actQ (toParsed C) ≠ [] := by
      by_cases h1 : idleOK (toParsed C) = true
      · by_cases h2 : actQ (toParsed C) = []
        · exfalso
          simp [cSel, hparse, h1, h2] at hs
        · exact ⟨h1, h2⟩
      · exfalso
        simp [cSel, hparse, h1] at hs
    obtain ⟨p', hsel', hsd, -, -, -, -, -⟩ := cSel_inr φ hφ hd C hC hcl hI.1 hI.2
    rw [← hd_def, ← hred_def, ← hw_def, hs] at hsel'
    cases hsel'
    set S := cShape (toParsed C) with hS_def
    have hredS : S.Reduced := by
      have hSC : S = cShape (C.map (ofCoords φ)) := by
        rw [hS_def, toParsed, cShape_map, cShape_map]
      rw [hSC]
      refine cShape_reduced (C.map (ofCoords φ)) (SelSem_shape_map _ C hC) ?_
      rw [Z2_actQ_map]
      rw [← Z2_actQ_map (fun l : List ℚ => l.map fun q => (q.num, q.den)) C]
      exact hI.2
    have hW : cWord p = encNats (shapeNats S) := by
      unfold cWord
      rw [hsd, RingCSP.Value.shapeNats_sdNats]
    have hdesc : descLen S = (cWord p).length := by
      rw [hW]
      rfl
    have hdec : decodeShape (cWord p) = sdata S := by rw [hW, decodeShape_enc]
    have hmd : 0 < cMod p := by unfold cMod; exact pow_pos (by norm_num) _
    obtain ⟨t, Sz, hrun, ht, hSz⟩ := hsz cWord cMod cLf p S hredS hdec hmd
    obtain ⟨N, D, hD1, hNl, hval, hpe⟩ := cirSegCore_post c1 hc1 cp x0 φ hφ hd C hC hcl p hs
    refine ⟨N, D, hD1, hNl, hval, ?_⟩
    set V := (((cirTS c1 cp).valF ((cirTS c1 cp).height (p, segRoot x0 cp (cWord p)))
      (p, segRoot x0 cp (cWord p)) : ZMod (cMod p)).val) with hV
    have hrun' : (cirSegCore c1 cp x0).Runs p t Sz V := hrun
    have hB2 := Stepped.bind_runs hrun' (Stepped.ofFun_runs (cPost d red) (p, V))
    have hB3 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : List Bool → List Bool))
      hs hB2
    rw [hpe] at hB3
    -- the time
    obtain ⟨T, hT⟩ : ∃ T, T = ⌈TsqU c S⌉₊ := ⟨_, rfl⟩
    have hTpos : 0 < TsqU c S := by
      unfold TsqU
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hT1 : 1 ≤ T := by
      rw [hT]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
    have hlam : cirLam c d red w = T := by
      simp only [cirLam, hs]
      rw [hparse, hT]
    have htT : t ≤ 2 * T := by
      have h1 : TsqU c S ≤ (T : ℝ) := by rw [hT]; exact Nat.le_ceil _
      have h2 : (t : ℝ) ≤ ((2 * T : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    -- the sizes
    obtain ⟨hsp1, hNb, hWl⟩ := hsp w p hs
    rw [← hn_def] at hsp1 hNb hWl
    have hspB : size p ≤ n ^ B := by rw [hB]; exact CircSpRuns_poly n n a1 8 _ le_rfl hn2 hsp1
    have hNB : p.N ≤ n ^ B := by rw [hB]; exact CircSpRuns_poly n n a1 8 _ le_rfl hn2 hNb
    have hWB : (cWord p).length ≤ n ^ B := by
      rw [hB]; exact CircSpRuns_poly n n a1 8 _ le_rfl hn2 hWl
    have hmdS : size (cMod p) = p.N + 2 := by
      unfold cMod
      rw [size_nat, Nat.size_pow]
    have hB1 : 1 ≤ n ^ B := Nat.one_le_pow _ _ hn1
    have h3B : 3 * n ^ B + 3 ≤ n ^ (B + 3) := by
      have h8 : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn2 3
      rw [pow_add]
      calc 3 * n ^ B + 3 ≤ n ^ B * 8 := by omega
        _ ≤ n ^ B * n ^ 3 := Nat.mul_le_mul_left _ (by simpa using h8)
    have hSzK : Sz ≤ n ^ K1 := by
      have hin : size p + size (cMod p) + descLen S + 1 ≤ n ^ (B + 3) := by
        rw [hmdS, hdesc]; omega
      calc Sz ≤ a * (size p + size (cMod p) + descLen S + 1) ^ d' := hSz
        _ ≤ n ^ a * (n ^ (B + 3)) ^ d' :=
            Nat.mul_le_mul (CircSpRuns_pow_const n a hn2) (Nat.pow_le_pow_left hin d')
        _ = n ^ K1 := by rw [← pow_mul, ← pow_add, hK1]
    have hVlt : V < 2 ^ p.N := by
      have : NeZero (cMod p) := ⟨hmd.ne'⟩
      have := ZMod.val_lt (((cirTS c1 cp).valF ((cirTS c1 cp).height
        (p, segRoot x0 cp (cWord p))) (p, segRoot x0 cp (cWord p)) : ZMod (cMod p)))
      exact this
    have hVs : Nat.size V ≤ p.N := Nat.size_le.2 hVlt
    have hpV : size (p, V) ≤ 3 * n ^ B := by
      change size p + (Nat.size V + 1) ≤ _
      omega
    have hout : (cPost d red (p, V)).length ≤ n ^ K2 := by
      have hb2 : size p + Nat.size V + 1 ≤ n ^ (B + 2) := by
        have h4 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
        rw [pow_add]
        calc _ ≤ n ^ B * 4 := by omega
          _ ≤ n ^ B * n ^ 2 := Nat.mul_le_mul_left _ (by simpa using h4)
      calc _ ≤ a2 * (size (p, V).1 + Nat.size (p, V).2 + 1) ^ 3 := hpost (p, V)
        _ ≤ n ^ a2 * (n ^ (B + 2)) ^ 3 :=
            Nat.mul_le_mul (CircSpRuns_pow_const n a2 hn2) (Nat.pow_le_pow_left hb2 3)
        _ = n ^ K2 := by rw [← pow_mul, ← pow_add, hK2, mul_comm (B + 2)]
    have hsout : size (cPost d red (p, V)) ≤ 3 * n ^ K2 := by
      rw [CircSpRuns_size_bools]
      have : 1 ≤ n ^ K2 := Nat.one_le_pow _ _ hn1
      omega
    -- into one power
    obtain ⟨M, hM⟩ : ∃ M, M = n ^ (K1 + K2 + B) := ⟨_, rfl⟩
    have hBM : n ^ B ≤ M := by rw [hM]; exact Nat.pow_le_pow_right hn1 (by omega)
    have hK1M : n ^ K1 ≤ M := by rw [hM]; exact Nat.pow_le_pow_right hn1 (by omega)
    have hK2M : n ^ K2 ≤ M := by rw [hM]; exact Nat.pow_le_pow_right hn1 (by omega)
    have hMJ : M * 8 ≤ n ^ J := by
      have h8 : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn2 3
      calc M * 8 ≤ M * n ^ 3 := Nat.mul_le_mul_left _ (by simpa using h8)
        _ = n ^ (K1 + K2 + B + 3) := by rw [hM, ← pow_add]
        _ ≤ n ^ J := Nat.pow_le_pow_right hn1 (by omega)
    have hpV' : size (p, V) ≤ 3 * M := by omega
    have hsout' : size (exactOutput N D) ≤ 3 * M := by
      have h := hsout
      rw [hpe] at h
      omega
    have hM1 : 1 ≤ M := le_trans hB1 hBM
    have hspM : size p ≤ M := by omega
    have hSzM : Sz ≤ M := by omega
    refine ⟨t + 1 + 1, max (size p + Sz) (max (size (p, V)) (size (exactOutput N D)) + 1)
      + 1 + 1, ?_, ?_, ?_⟩
    · rw [hlam]
      exact CircSpRuns_time t T n J htT hT1 hn2 (by omega)
    · exact CircSpRuns_space _ _ _ _ _ _ hM1 (by omega) (by omega) hpV' hsout' hMJ
    · exact hB3

end RingCSP.Space4
