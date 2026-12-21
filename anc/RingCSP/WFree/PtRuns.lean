module

public import RingCSP.WFree.PtCore

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

/-! ### Size helpers (copies of E4 privates) -/

private theorem P3_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  apply Nat.size_le.2
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

private theorem P3_size_prod (l : List ℕ) (C : ℕ) (hC : ∀ k ∈ l, Nat.size k ≤ C) :
    Nat.size l.prod ≤ l.length * C + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.prod_cons, List.length_cons]
    have h1 := P3_size_mul x l.prod
    have h2 := hC x (by simp)
    have h3 := ih (fun k hk => hC k (by simp [hk]))
    nlinarith

private theorem P3_size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.2 (Nat.lt_two_pow_self)

private theorem P3_elem_le (l : List ℕ) (k : ℕ) (hk : k ∈ l) : Nat.size k + 2 ≤ size l := by
  rw [size_list]
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) hk)
  rw [size_nat] at h
  omega

private theorem P3_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons x l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem P3_b_facts (b : BCsp) :
    b.dom.length ≤ size b ∧ b.sc.length ≤ size b ∧ (∀ d ∈ b.dom, Nat.size d ≤ size b) ∧
      1 ≤ size b := by
  have hsz : size b = size b.1 + size b.2.1 + size b.2.2.1 + size b.2.2.2 := by
    show size (b.1, b.2.1, b.2.2.1, b.2.2.2) = _
    simp only [size_prod]
    omega
  have hdl : b.2.1.length ≤ size b.2.1 := P3_len_le_size b.2.1
  have hsl : b.2.2.1.length ≤ size b.2.2.1 := P3_len_le_size b.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show b.2.1.length ≤ size b
    omega
  · show b.2.2.1.length ≤ size b
    omega
  · intro d hd
    have hd' : d ∈ b.2.1 := hd
    have := P3_elem_le b.2.1 d hd'
    omega
  · have h1 : 1 ≤ size b.2.1 := by rw [size_list]; omega
    omega

private theorem P3_domAt_size (b : BCsp) (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b)
    (hB : 1 ≤ size b) (x : ℕ) : Nat.size (b.domAt x) ≤ size b := by
  unfold BCsp.domAt
  by_cases h : x < b.dom.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hd _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    exact (Nat.size_le.2 (by norm_num)).trans hB

private theorem P3_freeF_size (b : BCsp) (hdl : b.dom.length ≤ size b)
    (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b) (hB1 : 1 ≤ size b) :
    Nat.size (freeF b) ≤ size b * size b + 1 := by
  unfold freeF
  have hn : (List.range b.n).length ≤ size b := by
    rw [List.length_range]; exact hdl
  have hL : ((((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt)).length
      ≤ size b := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hn
  have h := P3_size_prod (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt)
    (size b) (by
    intro k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hk
    exact P3_domAt_size b hd hB1 x)
  have h2 : (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt).length
      * size b ≤ size b * size b := Nat.mul_le_mul_right _ hL
  omega

private theorem P3_keptC_len (b : BCsp) (hm : b.sc.length ≤ size b) :
    (keptC b).length ≤ size b := by
  unfold keptC
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_range]
  exact hm

private theorem P3_pow_const (Y c : ℕ) (hY : 2 ≤ Y) : c ≤ Y ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY c)

private theorem P3_inl_val (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (e v : ℕ)
    (h : ptSel ev (b, e) = .inl v) : v = 0 ∨ v = freeF b := by
  unfold ptSel at h
  dsimp only at h
  split at h
  · cases h; exact Or.inl rfl
  · split_ifs at h <;> cases h <;> simp

private theorem P3_inr_kc (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (e : ℕ)
    (z : EPrep × ℕ) (h : ptSel ev (b, e) = .inr z) : z.1.kc = keptC b := by
  unfold ptSel at h
  dsimp only at h
  split at h
  · cases h
  · split_ifs at h
    cases h
    rfl

private theorem P3_size_F (p : EPrep) : Nat.size p.F ≤ size p := by
  show Nat.size p.2.2.2.2.2.2.2.2.2 ≤ size p
  simp only [size_prod, size_nat]
  omega

private theorem P3_time (a d T B t L Y E : ℕ) (hE : a + 2 * d + 7 ≤ E) (hT1 : 1 ≤ T)
    (hB2 : 2 ≤ B) (hL : L ≤ B ^ 2) (hY : Y ≤ B ^ 2) (ht : t ≤ a * L ^ 2 * (T + Y ^ d)) :
    t + 1 + 1 ≤ (T * B) ^ E := by
  obtain ⟨X, hX⟩ : ∃ X, X = T * B := ⟨_, rfl⟩
  rw [← hX]
  have hBX : B ≤ X := by rw [hX]; nlinarith
  have hTX : T ≤ X := by rw [hX]; nlinarith
  have hX2 : 2 ≤ X := by omega
  have h1 : a ≤ X ^ a := P3_pow_const X a hX2
  have h2 : L ^ 2 ≤ X ^ 4 := by
    calc L ^ 2 ≤ (B ^ 2) ^ 2 := Nat.pow_le_pow_left hL 2
      _ ≤ (X ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hBX 2) 2
      _ = X ^ 4 := by rw [← pow_mul]
  have h3 : T + Y ^ d ≤ 2 * X ^ (2 * d + 1) := by
    have h31 : Y ^ d ≤ X ^ (2 * d) := by
      calc Y ^ d ≤ (B ^ 2) ^ d := Nat.pow_le_pow_left hY d
        _ ≤ (X ^ 2) ^ d := Nat.pow_le_pow_left (Nat.pow_le_pow_left hBX 2) d
        _ = X ^ (2 * d) := by rw [← pow_mul]
    have h32 : X ^ (2 * d) ≤ X ^ (2 * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h33 : X ≤ X ^ (2 * d + 1) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (2 * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h4 : t ≤ X ^ a * X ^ 4 * (2 * X ^ (2 * d + 1)) :=
    ht.trans (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
  have h5 : X ^ a * X ^ 4 * (2 * X ^ (2 * d + 1)) = 2 * X ^ (a + 2 * d + 5) := by
    rw [show a + 2 * d + 5 = a + 4 + (2 * d + 1) by omega, pow_add, pow_add]; ring
  have hp : 1 ≤ X ^ (a + 2 * d + 5) := Nat.one_le_pow _ _ (by omega)
  have h7 : X ^ (a + 2 * d + 5) * X ^ 2 ≤ X ^ E := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : X ^ (a + 2 * d + 5) * 4 ≤ X ^ (a + 2 * d + 5) * X ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith

private theorem P3_space (a d s0 Z : ℕ) (hZ : 2 ≤ Z) :
    8 * (Z ^ (a + 2 * d) + s0 * Z ^ s0 + Z + 1) ≤ Z ^ (a + 2 * s0 + 2 * d + 12) := by
  obtain ⟨P, hP⟩ : ∃ P, P = Z ^ (a + 2 * d + 2 * s0 + 1) := ⟨_, rfl⟩
  have hs0 : s0 * Z ^ s0 ≤ Z ^ (2 * s0) := by
    calc s0 * Z ^ s0 ≤ Z ^ s0 * Z ^ s0 := Nat.mul_le_mul_right _ (P3_pow_const Z s0 hZ)
      _ = Z ^ (2 * s0) := by rw [← pow_add]; congr 1; omega
  have hP1 : Z ^ (a + 2 * d) ≤ P := hP ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hP2 : Z ^ (2 * s0) ≤ P := hP ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have hZP : Z ≤ P := by
    rw [hP]
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hE : Z ^ (a + 2 * s0 + 2 * d + 12) = P * Z ^ 11 := by
    rw [hP, ← pow_add]; congr 1; omega
  have h12 : 32 ≤ Z ^ 11 :=
    calc 32 ≤ 2 ^ 11 := by norm_num
      _ ≤ Z ^ 11 := Nat.pow_le_pow_left hZ 11
  rw [hE]
  nlinarith

/-- **P3.** The W-free engine computes the coefficient `gfCoef ev b e` in time
`(ptLam · (size b + e + 2))^{e'}` (`e` in unary: `q = O(m e)` points) and space
`(size b + size e + 1)^{e'}` (`e` in binary). -/
theorem engPtM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ,
      ∀ (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp), b.WF → ∀ e : ℕ,
        ∃ t Sz : ℕ, t ≤ (ptLam c ev b e * (size b + e + 2)) ^ e' ∧
          Sz ≤ (size b + size e + 1) ^ e' ∧
          (engPtM c1 cp x0 ev).Runs (b, e) t Sz (gfCoef ev b e) := by
  obtain ⟨x0, hx0, c, hc, hP2⟩ := ptCoefCore_runs c1 hc1
  obtain ⟨a, d, hcore⟩ := hP2 cp
  obtain ⟨s0, hsel⟩ := ptSel_size
  refine ⟨x0, hx0, c, hc, a + 2 * s0 + 2 * d + 12, fun ev b hb e => ?_⟩
  obtain ⟨hdn, hsn, hdd, hB1⟩ := P3_b_facts b
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = size b + size e + 1 := ⟨_, rfl⟩
  rw [← hZ]
  have hZ2 : 2 ≤ Z := by omega
  have hse : size e ≤ e + 1 := by rw [size_nat]; have := P3_size_le_self e; omega
  have hsp := P3_space a d s0 Z hZ2
  cases hs : ptSel ev (b, e) with
  | inl v =>
    have hv : v = gfCoef ev b e := ptSel_inl ev b hb e v hs
    have hlam : ptLam c ev b e = 1 := by simp only [ptLam, hs]
    have hrun : (engPtM c1 cp x0 ev).Runs (b, e) 1 (max (size v) (size v) + 1 + 1) v := by
      unfold engPtM
      exact Stepped.branch_runs_inl
        (M₂ := Stepped.bind (ptCoefCore c1 cp x0 ev)
          (Stepped.ofFun fun z : (EPrep × ℕ) × ℕ => z.1.1.F * z.2))
        (M₁ := Stepped.ofFun (id : ℕ → ℕ)) hs (Stepped.ofFun_runs (id : ℕ → ℕ) v)
    rw [hv] at hrun
    refine ⟨1, _, Nat.one_le_pow _ _ (by rw [hlam]; omega), ?_, hrun⟩
    rw [← hv]
    have hsv : size v ≤ size b * size b + 2 := by
      rcases P3_inl_val ev b e v hs with h | h
      · subst h; simp
      · rw [h, size_nat]; have := P3_freeF_size b hdn hdd hB1; omega
    have hbZ : size b * size b ≤ Z * Z := Nat.mul_le_mul (by omega) (by omega)
    have h3 : Z * Z + 4 ≤ Z ^ 3 := by
      have : 2 * (Z * Z) ≤ Z * (Z * Z) := Nat.mul_le_mul_right _ hZ2
      have h4 : 4 ≤ Z * Z := Nat.mul_le_mul hZ2 hZ2
      rw [pow_succ, pow_two]
      nlinarith
    have h3E : Z ^ 3 ≤ Z ^ (a + 2 * s0 + 2 * d + 12) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  | inr z =>
    obtain ⟨hgf, -, -, -, -, hrK, hze⟩ := ptSel_inr ev b hb e z hs
    obtain ⟨hz1, hzK⟩ := hsel ev b e z hb hs
    obtain ⟨t, Sz, hrun, ht, hSz⟩ := hcore ev b e z hb hs
    have hB := Stepped.bind_runs (M := ptCoefCore c1 cp x0 ev) hrun
      (Stepped.ofFun_runs (fun z : (EPrep × ℕ) × ℕ => z.1.1.F * z.2) (z, redCoef ev z.1 z.2))
    have hB3 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : ℕ → ℕ)) hs hB
    rw [← hgf] at hB3
    refine ⟨_, _, ?_, ?_, hB3⟩
    · -- time
      obtain ⟨T, hT⟩ : ∃ T, T = ⌈TsqU c (redShape z.1)⌉₊ := ⟨_, rfl⟩
      have hlam : ptLam c ev b e = T := by simp only [ptLam, hs, hT]
      rw [hlam]
      have hTpos : 0 < TsqU c (redShape z.1) := by
        unfold TsqU
        exact Real.rpow_pos_of_pos (by norm_num) _
      have hT1 : 1 ≤ T := by
        rw [hT]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
      have htN : t ≤ a * ptLow z ^ 2 * (T + (size b + size e + 2) ^ d) := by
        have h1 : TsqU c (redShape z.1) ≤ (T : ℝ) := by rw [hT]; exact Nat.le_ceil _
        have h2 : (t : ℝ) ≤ ((a * ptLow z ^ 2 * (T + (size b + size e + 2) ^ d) : ℕ) : ℝ) := by
          push_cast
          refine ht.trans ?_
          gcongr
        exact_mod_cast h2
      have hB2 : 2 ≤ size b + e + 2 := by omega
      have hL : ptLow z ≤ (size b + e + 2) ^ 2 := by
        have hkc : z.1.kc.length ≤ size b := by
          rw [P3_inr_kc ev b e z hs]; exact P3_keptC_len b hsn
        have : z.1.kc.length * z.2 ≤ size b * e := Nat.mul_le_mul hkc hze
        have h2 : size b * e + 2 ≤ (size b + e + 2) * (size b + e + 2) := by nlinarith
        unfold ptLow
        rw [pow_two]
        omega
      have hY : size b + size e + 2 ≤ (size b + e + 2) ^ 2 := by
        have : size b + e + 3 ≤ (size b + e + 2) * (size b + e + 2) := by nlinarith
        rw [pow_two]; omega
      exact P3_time a d T (size b + e + 2) t (ptLow z) (size b + size e + 2) _ (by omega)
        hT1 hB2 hL hY htN
    · -- space
      rw [hgf]
      have hSz' : Sz ≤ Z ^ (a + 2 * d) := by
        have hYZ : size b + size e + 2 ≤ Z ^ 2 := by
          have : Z + 1 ≤ Z * Z := by nlinarith
          rw [pow_two]; omega
        calc Sz ≤ a * (size b + size e + 2) ^ d := hSz
          _ ≤ Z ^ a * (Z ^ 2) ^ d :=
            Nat.mul_le_mul (P3_pow_const Z a hZ2) (Nat.pow_le_pow_left hYZ d)
          _ = Z ^ (a + 2 * d) := by rw [← pow_mul, ← pow_add]
      have hz2 : size z.2 ≤ size e := by
        rw [size_nat, size_nat]; have := Nat.size_le_size hze; omega
      have hr : size (redCoef ev z.1 z.2) ≤ z.1.K + 1 := by
        rw [size_nat]; have := Nat.size_le.2 hrK; omega
      have hFr : size (z.1.F * redCoef ev z.1 z.2) ≤ size z.1 + z.1.K + 1 := by
        have := P3_size_mul z.1.F (redCoef ev z.1 z.2)
        have := Nat.size_le.2 hrK
        have := P3_size_F z.1
        rw [size_nat]; omega
      have hzz : size z = size z.1 + size z.2 := rfl
      have hzr : size (z, redCoef ev z.1 z.2) = size z + size (redCoef ev z.1 z.2) := rfl
      have hz1' : size z.1 ≤ s0 * Z ^ s0 :=
        hz1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hzK' : z.1.K ≤ s0 * Z ^ s0 :=
        hzK.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have : size e ≤ Z := by omega
      omega

end RingCSP.WFree
