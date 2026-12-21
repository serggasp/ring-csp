module

public import RingCSP.Space4.CircSpRuns
public import RingCSP.Space4.CircSpPolyT
public import RingCSP.Circ.ThmA
public import RingCSP.Space2.BridgeSp

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSP.Circ RingCSP.Unif
  Groundwork

/-- Two ceilings of powers of `2`: `⌈2^x⌉₊ ⌈2^y⌉₊ ≤ 4 ⌈2^{x+y}⌉₊` for `x, y ≥ 0`. -/
private theorem CircSpA_ceilmul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌈(2:ℝ) ^ x⌉₊ * ⌈(2:ℝ) ^ y⌉₊ ≤ 4 * ⌈(2:ℝ) ^ (x + y)⌉₊ := by
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ x := Real.one_le_rpow (by norm_num) hx
  have h2 : (1:ℝ) ≤ (2:ℝ) ^ y := Real.one_le_rpow (by norm_num) hy
  have hc1 : ((⌈(2:ℝ) ^ x⌉₊ : ℕ) : ℝ) ≤ 2 * (2:ℝ) ^ x := by
    have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (2:ℝ) ^ x)
    linarith
  have hc2 : ((⌈(2:ℝ) ^ y⌉₊ : ℕ) : ℝ) ≤ 2 * (2:ℝ) ^ y := by
    have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (2:ℝ) ^ y)
    linarith
  have hfin : (2:ℝ) ^ (x + y) ≤ (⌈(2:ℝ) ^ (x + y)⌉₊ : ℝ) := Nat.le_ceil _
  have hxy : (2:ℝ) ^ (x + y) = (2:ℝ) ^ x * (2:ℝ) ^ y := Real.rpow_add (by norm_num) x y
  have hprod : ((⌈(2:ℝ) ^ x⌉₊ * ⌈(2:ℝ) ^ y⌉₊ : ℕ) : ℝ) ≤ ((4 * ⌈(2:ℝ) ^ (x + y)⌉₊ : ℕ) : ℝ) := by
    push_cast
    calc ((⌈(2:ℝ) ^ x⌉₊ : ℕ) : ℝ) * ((⌈(2:ℝ) ^ y⌉₊ : ℕ) : ℝ)
        ≤ (2 * (2:ℝ) ^ x) * (2 * (2:ℝ) ^ y) :=
          mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = 4 * ((2:ℝ) ^ x * (2:ℝ) ^ y) := by ring
      _ ≤ 4 * (⌈(2:ℝ) ^ (x + y)⌉₊ : ℝ) := by rw [← hxy]; linarith
  exact_mod_cast hprod

/-- `⌈2^a⌉₊ ^ j ≤ 4 ^ j ⌈2^{a j}⌉₊` for `a ≥ 0`. -/
private theorem CircSpA_ceilpow (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    (⌈(2:ℝ) ^ a⌉₊) ^ j ≤ 4 ^ j * ⌈(2:ℝ) ^ (a * (j:ℝ))⌉₊ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : 0 ≤ a * (j:ℝ) := mul_nonneg ha (Nat.cast_nonneg j)
    have hm := CircSpA_ceilmul (a * (j:ℝ)) a hj ha
    have e : a * ((j + 1 : ℕ) : ℝ) = a * (j:ℝ) + a := by push_cast; ring
    rw [e, pow_succ, pow_succ]
    calc (⌈(2:ℝ) ^ a⌉₊) ^ j * ⌈(2:ℝ) ^ a⌉₊
        ≤ (4 ^ j * ⌈(2:ℝ) ^ (a * (j:ℝ))⌉₊) * ⌈(2:ℝ) ^ a⌉₊ := Nat.mul_le_mul_right _ ih
      _ = 4 ^ j * (⌈(2:ℝ) ^ (a * (j:ℝ))⌉₊ * ⌈(2:ℝ) ^ a⌉₊) := by ring
      _ ≤ 4 ^ j * (4 * ⌈(2:ℝ) ^ (a * (j:ℝ) + a)⌉₊) := Nat.mul_le_mul_left _ hm
      _ = 4 ^ j * 4 * ⌈(2:ℝ) ^ (a * (j:ℝ) + a)⌉₊ := by ring

/-- The arithmetic of the bound: with `T, S ≤ Y^{e'}` and `w ≤ Y`, `Y ≥ 3`, the bound of the
run of `stepped_singleTape` is at most `C₀ (q+2)^2 Y^{2J}`, `J = (e'+2) q + e' + 1`. -/
private theorem CircSpA_gen (C0 q e' Y T S w : ℕ) (hY : 3 ≤ Y) (hT : T ≤ Y ^ e') (hS : S ≤ Y ^ e')
    (hw : w ≤ Y) :
    C0 * (q * (T + 1) * (w + S + 1) ^ q + w + 1) ^ 2 ≤
      C0 * (q + 2) ^ 2 * Y ^ (2 * ((e' + 2) * q + e' + 1)) := by
  have hY1 : 1 ≤ Y := by omega
  have hYe : 1 ≤ Y ^ e' := Nat.one_le_pow _ _ hY1
  have hA : Y ≤ Y ^ (e' + 1) := Nat.le_self_pow (by omega) Y
  have hB : Y ^ e' ≤ Y ^ (e' + 1) := Nat.pow_le_pow_right hY1 (by omega)
  have hC : Y ^ (e' + 2) = Y ^ (e' + 1) * Y := pow_succ Y (e' + 1)
  have hD : Y ^ (e' + 1) * 3 ≤ Y ^ (e' + 1) * Y := Nat.mul_le_mul_left _ hY
  -- T + 1 ≤ Y^{e'+1}
  have h1 : T + 1 ≤ Y ^ (e' + 1) := by
    have := Nat.mul_le_mul_left (Y ^ e') hY
    rw [pow_succ]
    linarith
  -- w + S + 1 ≤ Y^{e'+2}
  have h2 : w + S + 1 ≤ Y ^ (e' + 2) := by linarith
  have h3 : (w + S + 1) ^ q ≤ Y ^ ((e' + 2) * q) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h2 q
  set J := (e' + 2) * q + e' + 1 with hJ
  have hJ1 : 1 ≤ J := by omega
  have hYJ : Y ^ J = Y ^ (e' + 1) * Y ^ ((e' + 2) * q) := by
    rw [← pow_add, hJ]; congr 1; ring
  have h4 : q * (T + 1) * (w + S + 1) ^ q ≤ q * Y ^ J := by
    calc q * (T + 1) * (w + S + 1) ^ q ≤ q * Y ^ (e' + 1) * Y ^ ((e' + 2) * q) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left q h1) h3
      _ = q * Y ^ J := by rw [hYJ]; ring
  have h5 : w + 1 ≤ 2 * Y ^ J := by
    have : Y ≤ Y ^ J := Nat.le_self_pow (by omega) Y
    omega
  have h6 : q * (T + 1) * (w + S + 1) ^ q + w + 1 ≤ (q + 2) * Y ^ J := by
    nlinarith
  calc C0 * (q * (T + 1) * (w + S + 1) ^ q + w + 1) ^ 2
      ≤ C0 * ((q + 2) * Y ^ J) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 2)
    _ = C0 * (q + 2) ^ 2 * Y ^ (2 * J) := by
          rw [mul_pow, ← pow_mul, mul_comm J 2]; ring

/-- The space arithmetic: with `w + 1 ≤ X`, `S ≤ X^{e'}`, `X ≥ 2`, the space bound of
`stepped_singleTape_space` is at most `C₀ (q+1) X^{(e'+2) q + 1}`. -/
private theorem CircSpA_space (C0 q e' X w S : ℕ) (hX : 2 ≤ X) (hw : w + 1 ≤ X)
    (hS : S ≤ X ^ e') :
    C0 * (q * (w + S + 1) ^ q + w + 1) ≤ C0 * (q + 1) * X ^ ((e' + 2) * q + 1) := by
  have hX1 : 1 ≤ X := by omega
  have hA : X ^ e' ≤ X ^ (e' + 1) := Nat.pow_le_pow_right hX1 (by omega)
  have hB : X ≤ X ^ (e' + 1) := Nat.le_self_pow (by omega) X
  have hC : X ^ (e' + 2) = X ^ (e' + 1) * X := pow_succ X (e' + 1)
  have hD : X ^ (e' + 1) * 2 ≤ X ^ (e' + 1) * X := Nat.mul_le_mul_left _ hX
  have h1 : w + S + 1 ≤ X ^ (e' + 2) := by omega
  have h2 : (w + S + 1) ^ q ≤ X ^ ((e' + 2) * q) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h1 q
  have h3 : X ^ ((e' + 2) * q + 1) = X ^ ((e' + 2) * q) * X := pow_succ _ _
  have h4 : 1 ≤ X ^ ((e' + 2) * q) := Nat.one_le_pow _ _ hX1
  have h5 : q * (w + S + 1) ^ q + w + 1 ≤ (q + 1) * X ^ ((e' + 2) * q + 1) := by
    rw [h3]
    have : q * (w + S + 1) ^ q ≤ q * X ^ ((e' + 2) * q) := Nat.mul_le_mul_left _ h2
    have : q * X ^ ((e' + 2) * q) ≤ q * (X ^ ((e' + 2) * q) * X) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    have : X ≤ X ^ ((e' + 2) * q) * X := Nat.le_mul_of_pos_left _ h4
    nlinarith
  calc C0 * (q * (w + S + 1) ^ q + w + 1) ≤ C0 * ((q + 1) * X ^ ((e' + 2) * q + 1)) :=
        Nat.mul_le_mul_left _ h5
    _ = C0 * (q + 1) * X ^ ((e' + 2) * q + 1) := by ring

/-- The input bound in terms of `Z = n + m + 4^k + b + 1`. -/
private theorem CircSpA_W (d P m n b : ℕ) (hd : 1 ≤ d) :
    40 * d * P * (m + 1) * (n + b + 1) ^ 2 + 1 ≤
      41 * d * (n + m + P + b + 1) ^ 4 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = n + m + P + b + 1 := ⟨_, rfl⟩
  rw [← hZ]
  have h1 : P ≤ Z := by omega
  have h2 : m + 1 ≤ Z := by omega
  have h3 : n + b + 1 ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have h4 : 40 * d * P * (m + 1) * (n + b + 1) ^ 2 ≤ 40 * d * Z * Z * Z ^ 2 := by gcongr
  have h5 : 1 ≤ d * Z ^ 4 := Nat.mul_le_mul hd (Nat.one_le_pow _ _ hZ1)
  have h6 : 40 * d * Z * Z * Z ^ 2 = 40 * (d * Z ^ 4) := by ring
  have h7 : 41 * d * Z ^ 4 = 41 * (d * Z ^ 4) := by ring
  omega

/-- **`thm:circuits`(`it:circ-exact`)** in polynomial space. -/
theorem circExactSpace : CircExactSpace := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, hx0, cr, hcr, hrun⟩ := cirSM_runs c1 hc1 cp
  intro φ hφ hd
  obtain ⟨e', hE⟩ := hrun φ hφ hd
  obtain ⟨hP⟩ := cirSM_isPolyT c1 cp x0 φ.natDegree (redOf φ) hx0 htab
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C0, q0, hinj, hTM⟩ :=
    RingCSP.Space2.stepped_singleTape_space (cirSM c1 cp x0 φ.natDegree (redOf φ))
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = 2 * ((e' + 2) * q0 + e' + 1) := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ, F = (e' + 2) * q0 + 1 := ⟨_, rfl⟩
  obtain ⟨cA, cc, hcA, habs⟩ := absorb_pow E
  obtain ⟨cT, hcT⟩ : ∃ cT : ℕ,
      cT = C0 * (q0 + 2) ^ 2 * 4 ^ E * 4 ^ E * (82 * φ.natDegree) ^ E * cc * 4 := ⟨_, rfl⟩
  obtain ⟨cS, hcS⟩ : ∃ cS : ℕ, cS = C0 * (q0 + 1) * (41 * φ.natDegree) ^ F := ⟨_, rfl⟩
  refine ⟨4 * cr * (E : ℝ) + cA,
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) hcr.le) (Nat.cast_nonneg E)) hcA,
    Γ, i1, i2, i3, i4, TM, enc, cT + cS, 2 * E + 4 * F, hinj, ?_⟩
  intro C k b hC hcl hk1 hark hm hb hH
  obtain ⟨N, D, hD, hNl, hof, t, Sz, ht, hSz, hr⟩ := hE C b hC hcl hb hH
  refine ⟨N, D, hD, hNl, hof, ?_⟩
  have hTr := hTM _ _ _ _ hr
  have hw : (exactInput C).length ≤ 40 * φ.natDegree * 4 ^ k * (C.m + 1) * (C.n + b + 1) ^ 2 :=
    input_len_le φ.natDegree hd C k b hC hcl hark hk1 hb hH
  have hL := cirLam_le cr hcr φ hd C k hC hcl hark hk1 hm
  have hcirc : 0 ≤ 4 * cr * circExp k C.m := mul_nonneg (by linarith) (circExp_nonneg k C.m)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ, Λ = ⌈(2:ℝ) ^ (4 * cr * circExp k C.m)⌉₊ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 40 * φ.natDegree * 4 ^ k * (C.m + 1) * (C.n + b + 1) ^ 2 :=
    ⟨_, rfl⟩
  have hWZ : W + 1 ≤ 41 * φ.natDegree * (C.n + C.m + 4 ^ k + b + 1) ^ 4 := by
    rw [hW]; exact CircSpA_W _ _ _ _ _ hd
  rw [← hΛ] at hL
  rw [← hW] at hw
  have hΛpos : 0 < Λ := by rw [hΛ]; exact Nat.ceil_pos.mpr (by positivity)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = 4 * (Λ * (W + 1)) := ⟨_, rfl⟩
  have hLW : 0 < Λ * (W + 1) := Nat.mul_pos hΛpos (by omega)
  have hY3 : 3 ≤ Y := by rw [hY]; omega
  have hBase : cirLam cr φ.natDegree (redOf φ) (exactInput C) * ((exactInput C).length + 1) ≤ Y := by
    rw [hY]
    calc cirLam cr φ.natDegree (redOf φ) (exactInput C) * ((exactInput C).length + 1)
        ≤ Λ * (W + 1) := Nat.mul_le_mul hL (by omega)
      _ ≤ 4 * (Λ * (W + 1)) := by omega
  have htY : t ≤ Y ^ e' := le_trans ht (Nat.pow_le_pow_left hBase e')
  have hWLW : W + 1 ≤ Λ * (W + 1) := Nat.le_mul_of_pos_left (W + 1) hΛpos
  have hsY : Sz ≤ Y ^ e' :=
    le_trans hSz (Nat.pow_le_pow_left (by omega) e')
  have hwY : (exactInput C).length ≤ Y := by
    rw [hY]; omega
  have hmain := CircSpA_gen C0 q0 e' Y t Sz (exactInput C).length hY3 htY hsY hwY
  rw [← hEdef] at hmain
  have hYE : Y ^ E = 4 ^ E * Λ ^ E * (W + 1) ^ E := by rw [hY, mul_pow, mul_pow, mul_assoc]
  have hΛE : Λ ^ E ≤ 4 ^ E * ⌈(2:ℝ) ^ (4 * cr * circExp k C.m * (E:ℝ))⌉₊ := by
    rw [hΛ]; exact CircSpA_ceilpow _ hcirc E
  have hW1 : W + 1 ≤ 82 * φ.natDegree * (4 ^ k * C.m) * (C.n + b + 1) ^ 2 := by
    have hQ : 1 ≤ φ.natDegree * (4 ^ k * C.m) * (C.n + b + 1) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos hd (Nat.mul_pos (by positivity) hm)) (by positivity)
    have hm1 : C.m + 1 ≤ 2 * C.m := by omega
    calc W + 1 = 40 * φ.natDegree * 4 ^ k * (C.m + 1) * (C.n + b + 1) ^ 2 + 1 := by rw [hW]
      _ ≤ 40 * φ.natDegree * 4 ^ k * (2 * C.m) * (C.n + b + 1) ^ 2 + 1 := by
          gcongr
      _ = 80 * (φ.natDegree * (4 ^ k * C.m) * (C.n + b + 1) ^ 2) + 1 := by ring
      _ ≤ 82 * φ.natDegree * (4 ^ k * C.m) * (C.n + b + 1) ^ 2 := by
          have : 82 * φ.natDegree * (4 ^ k * C.m) * (C.n + b + 1) ^ 2
              = 82 * (φ.natDegree * (4 ^ k * C.m) * (C.n + b + 1) ^ 2) := by ring
          rw [this]; omega
  have hWE : (W + 1) ^ E ≤ (82 * φ.natDegree) ^ E * (cc * ⌈(2:ℝ) ^ (cA * circExp k C.m)⌉₊)
      * (C.n + b + 1) ^ (2 * E) := by
    calc (W + 1) ^ E ≤ (82 * φ.natDegree * (4 ^ k * C.m) * (C.n + b + 1) ^ 2) ^ E :=
          Nat.pow_le_pow_left hW1 E
      _ = (82 * φ.natDegree) ^ E * (4 ^ k * C.m) ^ E * (C.n + b + 1) ^ (2 * E) := by
          rw [mul_pow, mul_pow, ← pow_mul]
      _ ≤ (82 * φ.natDegree) ^ E * (cc * ⌈(2:ℝ) ^ (cA * circExp k C.m)⌉₊)
            * (C.n + b + 1) ^ (2 * E) := by
          gcongr
          exact habs k C.m hk1 hm
  have hprod : ⌈(2:ℝ) ^ (4 * cr * circExp k C.m * (E:ℝ))⌉₊ * ⌈(2:ℝ) ^ (cA * circExp k C.m)⌉₊
      ≤ 4 * ⌈(2:ℝ) ^ ((4 * cr * (E:ℝ) + cA) * circExp k C.m)⌉₊ := by
    have hx : 0 ≤ 4 * cr * circExp k C.m * (E:ℝ) :=
      mul_nonneg hcirc (Nat.cast_nonneg E)
    have hy : 0 ≤ cA * circExp k C.m := mul_nonneg hcA.le (circExp_nonneg k C.m)
    have := CircSpA_ceilmul _ _ hx hy
    rw [show 4 * cr * circExp k C.m * (E:ℝ) + cA * circExp k C.m
        = (4 * cr * (E:ℝ) + cA) * circExp k C.m by ring] at this
    exact this
  have htime : C0 * (q0 * (t + 1) * ((exactInput C).length + Sz + 1) ^ q0
      + (exactInput C).length + 1) ^ 2 ≤ exactBound (4 * cr * (E : ℝ) + cA) cT (2 * E) k b C := by
    unfold exactBound
    rw [hcT]
    calc C0 * (q0 * (t + 1) * ((exactInput C).length + Sz + 1) ^ q0 + (exactInput C).length + 1) ^ 2
        ≤ C0 * (q0 + 2) ^ 2 * Y ^ E := hmain
      _ = C0 * (q0 + 2) ^ 2 * (4 ^ E * Λ ^ E * (W + 1) ^ E) := by rw [hYE]
      _ ≤ C0 * (q0 + 2) ^ 2 * (4 ^ E * (4 ^ E * ⌈(2:ℝ) ^ (4 * cr * circExp k C.m * (E:ℝ))⌉₊)
            * ((82 * φ.natDegree) ^ E * (cc * ⌈(2:ℝ) ^ (cA * circExp k C.m)⌉₊)
              * (C.n + b + 1) ^ (2 * E))) := by
            gcongr
      _ = C0 * (q0 + 2) ^ 2 * 4 ^ E * 4 ^ E * (82 * φ.natDegree) ^ E * cc
            * (⌈(2:ℝ) ^ (4 * cr * circExp k C.m * (E:ℝ))⌉₊ * ⌈(2:ℝ) ^ (cA * circExp k C.m)⌉₊)
            * (C.n + b + 1) ^ (2 * E) := by ring
      _ ≤ C0 * (q0 + 2) ^ 2 * 4 ^ E * 4 ^ E * (82 * φ.natDegree) ^ E * cc
            * (4 * ⌈(2:ℝ) ^ ((4 * cr * (E:ℝ) + cA) * circExp k C.m)⌉₊)
            * (C.n + b + 1) ^ (2 * E) := by
            gcongr
      _ = C0 * (q0 + 2) ^ 2 * 4 ^ E * 4 ^ E * (82 * φ.natDegree) ^ E * cc * 4
            * ⌈(2:ℝ) ^ ((4 * cr * (E:ℝ) + cA) * circExp k C.m)⌉₊ * (C.n + b + 1) ^ (2 * E) := by
            ring
  -- space
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = C.n + C.m + 4 ^ k + b + 1 := ⟨_, rfl⟩
  rw [← hZ] at hWZ
  rw [← hZ]
  have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.le_add_left 1 _
  have hX2 : 2 ≤ W + 1 := by
    have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ 40 * φ.natDegree * 4 ^ k * (C.m + 1) * (C.n + b + 1) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) this) (by omega)) (by positivity)
    omega
  have hSzX : Sz ≤ (W + 1) ^ e' := le_trans hSz (Nat.pow_le_pow_left (by omega) e')
  have hsp := CircSpA_space C0 q0 e' (W + 1) (exactInput C).length Sz hX2 (by omega) hSzX
  rw [← hFdef] at hsp
  have hspace : C0 * (q0 * ((exactInput C).length + Sz + 1) ^ q0 + (exactInput C).length + 1)
      ≤ cS * Z ^ (4 * F) := by
    refine hsp.trans ?_
    rw [hcS]
    calc C0 * (q0 + 1) * (W + 1) ^ F ≤ C0 * (q0 + 1) * (41 * φ.natDegree * Z ^ 4) ^ F := by
          gcongr
      _ = C0 * (q0 + 1) * (41 * φ.natDegree) ^ F * Z ^ (4 * F) := by
          rw [mul_pow, ← pow_mul]; ring
  refine RingCSP.Space2.OutputsWithinTimeSpace.mono hTr (htime.trans ?_) (hspace.trans ?_)
  · unfold exactBound
    have hnb : 1 ≤ C.n + b + 1 := by omega
    gcongr
    · omega
    · omega
  · gcongr
    · omega
    · omega

end RingCSP.Space4
