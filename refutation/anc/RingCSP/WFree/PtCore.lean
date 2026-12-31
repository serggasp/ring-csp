module

public import RingCSP.WFree.PtValue
public import RingCSP.WFree.Fourier
public import RingCSP.WFree.Prime
public import RingCSP.ContSp.ESegRuns

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

private theorem P2_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons x l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem P2_encNats_len (l : List ℕ) : (encNats l).length ≤ 2 * size l := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
    have hx : (encNat x).length = 2 * x.size + 1 := by
      simp [encNat, ← Nat.size_eq_bits_len]
      omega
    have e1 : (encNats (x :: l)).length = (encNat x).length + (encNats l).length := by
      simp [encNats]
    rw [size_list] at ih ⊢
    rw [e1, hx]
    simp only [List.map_cons, List.sum_cons, size_nat] at ih ⊢
    omega

private theorem P2_flat (sc : List (List ℕ)) :
    (((sc.map fun s => s.length :: s).flatten).map fun x => size x + 1).sum ≤
      2 * (sc.map fun s => size s + 1).sum := by
  induction sc with
  | nil => simp
  | cons x rest ih =>
    have h1 := P2_len_le_size x
    have h2 : Nat.size x.length ≤ x.length := Nat.size_le.2 Nat.lt_two_pow_self
    have h3 : size x.length = Nat.size x.length + 1 := rfl
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
      List.sum_cons] at ih ⊢
    rw [size_list] at h1 ⊢
    omega

private theorem P2_sdNats_size (sd : SData) : size (sdNats sd) ≤ 2 * size sd + 1 := by
  have h := P2_flat sd.sc
  have hs : size sd = size sd.n + size sd.m + size sd.dom + size sd.sc := by
    show size (sd.n, sd.m, sd.dom, sd.sc) = _
    simp only [size_prod]
    omega
  rw [hs]
  simp only [sdNats, size_list, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil] at h ⊢
  omega

private theorem P2_pow_const (Y c : ℕ) (hY : 2 ≤ Y) : c ≤ Y ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY c)

private theorem P2_foldl_add (v : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun c y => c + v y) 0 = ∑ y ∈ Finset.range k, v y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih, Finset.sum_range_succ]

private def P2_wd (b : BCsp) (k : ℕ) : BCsp := (b.1, b.2.1, b.2.2.1, List.replicate k ())

/-- The facts of the prepared data needed for the space bound. -/
private theorem P2_prep (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (e : ℕ)
    (p : EPrep) (e' : ℕ) (hz : ptSel ev (b, e) = .inr (p, e')) :
    sdata (redShape p) = p.sd ∧ p.kc ≠ [] := by
  unfold ptSel at hz
  dsimp only at hz
  split at hz
  · cases hz
  · rename_i a ha
    split_ifs at hz with h1 h2
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    have hs : eSel ev (P2_wd b e) = .inr (redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b),
        KV (redSD b) * (e - a + 1), List.replicate e (), a, freeF b) := by
      unfold eSel
      rw [show a0 ev (P2_wd b e) = a0 ev b from rfl, ha]
      have hD : (P2_wd b e).D = e := by simp [P2_wd, BCsp.D, BCsp.deg]
      simp only [hD]
      simp only [h1, show ¬ keptC (P2_wd b e) = [] from h2, ite_false]
      rfl
    exact ⟨sdata_shapeOfSD (redSD b) (eSel_valid ev (P2_wd b e) hb _ hs), h2⟩

private theorem P2_size_powlt (q n x : ℕ) (h : x < q ^ n) : size x ≤ n * Nat.size q + 1 := by
  rw [size_nat]
  have h1 : q ^ n ≤ (2 ^ Nat.size q) ^ n := Nat.pow_le_pow_left (Nat.lt_size_self q).le n
  rw [← pow_mul, mul_comm] at h1
  have := Nat.size_le.2 (lt_of_lt_of_le h h1)
  omega

private theorem P2_time (L T1 Ssum N1 : ℕ) (Ts Yd : ℝ) (a : ℕ) (ha : 100 ≤ a) (hTs : 0 < Ts)
    (hYd : 1 ≤ Yd) (hL : 2 ≤ L) (hN : N1 ≤ 2 * L + 1) (hT1 : T1 ≤ 8 * (L + 2) ^ 2)
    (hsum : (Ssum : ℝ) ≤ (N1 : ℝ) * (2 * Ts + 3)) :
    ((T1 + 1 + (Ssum + 1 + 1) : ℕ) : ℝ) ≤ (a : ℝ) * (L : ℝ) ^ 2 * (Ts + Yd) := by
  have hN1 : (N1 : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast hN
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hT1r : (T1 : ℝ) ≤ 8 * ((L : ℝ) + 2) ^ 2 := by exact_mod_cast hT1
  have h1 : (Ssum : ℝ) ≤ (2 * (L : ℝ) + 1) * (2 * Ts + 3) :=
    hsum.trans (mul_le_mul_of_nonneg_right hN1 (by linarith))
  have h2 : 2 * (L : ℝ) + 1 ≤ 2 * (L : ℝ) ^ 2 := by nlinarith
  have h3 : (2 * (L : ℝ) + 1) * (2 * Ts + 3) ≤ 2 * (L : ℝ) ^ 2 * (2 * Ts + 3) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 8 * ((L : ℝ) + 2) ^ 2 ≤ 32 * (L : ℝ) ^ 2 := by nlinarith
  have hL4 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have har : (100 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h6 : 4 * Ts + 41 ≤ (a : ℝ) * (Ts + Yd) := by nlinarith
  have hLp : 0 ≤ (L : ℝ) ^ 2 := by positivity
  have h7 : (L : ℝ) ^ 2 * (4 * Ts + 41) ≤ (L : ℝ) ^ 2 * ((a : ℝ) * (Ts + Yd)) :=
    mul_le_mul_of_nonneg_left h6 hLp
  push_cast
  nlinarith

private theorem P2_size_q (m e' q : ℕ) (h : q ≤ 2 * (m * e' + 2) + 2) :
    Nat.size q ≤ Nat.size m + Nat.size e' + 3 := by
  apply Nat.size_le.2
  have hm : m < 2 ^ Nat.size m := Nat.lt_size_self m
  have he : e' < 2 ^ Nat.size e' := Nat.lt_size_self e'
  have h1 : m * e' < 2 ^ Nat.size m * 2 ^ Nat.size e' := Nat.mul_lt_mul'' hm he
  have h2 : 2 ^ (Nat.size m + Nat.size e' + 3) = 2 ^ Nat.size m * 2 ^ Nat.size e' * 8 := by
    rw [pow_add, pow_add]; norm_num
  rw [h2]
  omega

private theorem P2_Hbound (Y A P K se Q : ℕ) (hY : 2 ≤ Y) (hP : P ≤ A * Y ^ A)
    (hK : K ≤ A * Y ^ A) (hse : se ≤ Y) (hQ : Q ≤ P + se + 3) :
    5 * P + se + 6 * ((K + 1) * Q) + 20 ≤ Y ^ ((2 * A + 1) * 102) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y ^ (2 * A + 1) := ⟨_, rfl⟩
  have hAY : A * Y ^ A ≤ Z := by
    rw [hZ]
    calc A * Y ^ A ≤ Y ^ A * Y ^ A := Nat.mul_le_mul_right _ (P2_pow_const Y A hY)
      _ = Y ^ (2 * A) := by rw [← pow_add]; ring_nf
      _ ≤ Y ^ (2 * A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hYZ : Y ≤ Z := by
    rw [hZ]
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ (2 * A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hZ2 : 2 ≤ Z := by omega
  have hQZ : Q ≤ 5 * Z := by omega
  have hKQ : (K + 1) * Q ≤ (2 * Z) * (5 * Z) := Nat.mul_le_mul (by omega) hQZ
  have hZZ : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z (by omega)
  have hsum : 5 * P + se + 6 * ((K + 1) * Q) + 20 ≤ 86 * (Z * Z) := by nlinarith
  have h86 : 86 ≤ Z ^ 100 :=
    (show 86 ≤ 100 by norm_num).trans (P2_pow_const Z 100 hZ2)
  calc 5 * P + se + 6 * ((K + 1) * Q) + 20 ≤ 86 * (Z * Z) := hsum
    _ ≤ Z ^ 100 * (Z * Z) := Nat.mul_le_mul_right _ h86
    _ = Y ^ ((2 * A + 1) * 102) := by rw [hZ, ← pow_mul]; ring

private theorem P2_space (H X Sz Y k d5 a5 : ℕ) (hY : 2 ≤ Y) (hH : H ≤ Y ^ k)
    (hX : X = a5 * H ^ d5) (hS : Sz ≤ 9 * H + X + 60) :
    Sz ≤ (2 * a5 + 100) * Y ^ (k * (d5 + 1)) := by
  have h1 : Y ^ k ≤ Y ^ (k * (d5 + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h2 : H ^ d5 ≤ Y ^ (k * (d5 + 1)) :=
    (Nat.pow_le_pow_left hH d5).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by nlinarith))
  have h3 : 1 ≤ Y ^ (k * (d5 + 1)) := Nat.one_le_pow _ _ (by omega)
  have h4 : X ≤ a5 * Y ^ (k * (d5 + 1)) := by rw [hX]; exact Nat.mul_le_mul_left _ h2
  nlinarith

/-- **P2.** The core computes the reduced coefficient: `q − 1` evaluations of the segment tree
and the prime search; space polynomial in the sizes of the instance and of the target (no
dependence on `e` beyond its bit length). -/
theorem ptCoefCore_runs (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ cp : ℕ, ∃ a d : ℕ,
      ∀ (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (e : ℕ) (z : EPrep × ℕ), b.WF →
        ptSel ev (b, e) = .inr z →
        ∃ t Sz : ℕ, (ptCoefCore c1 cp x0 ev).Runs z t Sz (redCoef ev z.1 z.2) ∧
          (t : ℝ) ≤ a * ((ptLow z : ℕ) : ℝ) ^ 2 * (TsqU c (redShape z.1) + (size b + size e + 2) ^ d) ∧
          Sz ≤ a * (size b + size e + 2) ^ d := by
  obtain ⟨x0, hx0, c, hc, hE5⟩ := segEvalM_runs c1 hc1
  refine ⟨x0, hx0, c, hc, fun cp => ?_⟩
  obtain ⟨a5, d5, hseg⟩ := hE5 cp
  obtain ⟨A, hA⟩ := ptSel_size
  refine ⟨2 * a5 + 100, (2 * A + 1) * 102 * (d5 + 1), ?_⟩
  intro ev b e z hb hz
  obtain ⟨p, e'⟩ := z
  obtain ⟨hgf, hred, hdec, hKeq, hkc, hlt2, hze⟩ := ptSel_inr ev b hb e (p, e') hz
  obtain ⟨hPz, hKz⟩ := hA ev b e (p, e') hb hz
  obtain ⟨hsdv, hkcne⟩ := P2_prep ev b hb e p e' hz
  simp only at hgf hred hdec hKeq hkc hlt2 hze hPz hKz
  -- the prime
  obtain ⟨L, hL⟩ : ∃ L, L = ptLow (p, e') := ⟨_, rfl⟩
  have hLdef : L = p.kc.length * e' + 2 := hL
  obtain ⟨T1, S1, hpr, hT1, hS1⟩ := primeFromM_runs L
  obtain ⟨q, hq⟩ : ∃ q, q = primeFrom L := ⟨_, rfl⟩
  rw [← hq] at hpr
  obtain ⟨hqp, hLq, hq2L, -⟩ := primeFrom_spec L
  rw [← hq] at hqp hLq hq2L
  have hq2 : 2 ≤ q := hqp.two_le
  have hK1 : 1 ≤ p.K := by rw [hKeq]; unfold KV; omega
  have hm1 : 1 ≤ p.kc.length := List.length_pos_iff.2 hkcne
  obtain ⟨E, hEd⟩ : ∃ E, E = (redShape p).m * e' + 1 := ⟨_, rfl⟩
  have hE : E ≤ q - 1 := by rw [hEd, ← hkc]; omega
  have he'E : e' < E := by
    rw [hEd, ← hkc]
    have := Nat.le_mul_of_pos_left e' hm1
    omega
  have hM : 0 < q ^ p.K := by positivity
  have hqK : q ^ p.K < q ^ (p.K + 1) := Nat.pow_lt_pow_right hq2 (by omega)
  have hqq : q < q ^ (p.K + 1) := by
    calc q = q ^ 1 := (pow_one q).symm
      _ < q ^ (p.K + 1) := Nat.pow_lt_pow_right hq2 (by omega)
  -- sizes of numbers
  obtain ⟨G0, hG0⟩ : ∃ G0, G0 = (p.K + 1) * Nat.size q := ⟨_, rfl⟩
  have hnum : ∀ x, x < q ^ (p.K + 1) → size x ≤ G0 + 1 := by
    intro x hx; rw [hG0]; exact P2_size_powlt q _ x hx
  obtain ⟨P, hPd⟩ : ∃ P, P = size p := ⟨_, rfl⟩
  obtain ⟨se, hsed⟩ : ∃ se, se = size e' := ⟨_, rfl⟩
  have hdesc : descLen (redShape p) ≤ 4 * P + 2 := by
    have h1 : descLen (redShape p) = (encNats (sdNats p.sd)).length := by
      unfold descLen; rw [shapeNats_sdNats, hsdv]
    have h2 := P2_encNats_len (sdNats p.sd)
    have h3 := P2_sdNats_size p.sd
    have h4 : size p.sd ≤ size p := by
      show size p.1 ≤ size p
      rw [size_prod p]; omega
    omega
  obtain ⟨H, hHd⟩ : ∃ H, H = 5 * P + se + 6 * G0 + 20 := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = a5 * H ^ d5 := ⟨_, rfl⟩
  have hsd : size (ptData ((p, e'), q)) = P + se + size q + size (q ^ p.K) := by
    show size p + (size e' + (size q + size (q ^ p.K))) = _
    omega
  have hsq := hnum q hqq
  have hsM := hnum _ hqK
  -- the body
  obtain ⟨vv, hvv⟩ : ∃ vv : ℕ → ℕ, vv = fun j =>
      (∑ i ∈ Finset.range E, truncCoef ev p e' i * teich q p.K (j + 1) ^ i) % q ^ p.K :=
    ⟨_, rfl⟩
  obtain ⟨vterm, hvt⟩ : ∃ vterm : ℕ → ℕ, vterm = fun j => ptTerm ((ptData ((p, e'), q), j), vv j) :=
    ⟨_, rfl⟩
  have hvtlt : ∀ j, vterm j < q ^ p.K := by
    intro j; rw [hvt]; show _ % q ^ p.K < q ^ p.K; exact Nat.mod_lt _ hM
  have hbody : ∀ j, ∃ tj : ℕ, (j < q - 1 →
      (Stepped.bind (Stepped.mapIn ptEnvAt (ptEvalM c1 cp x0 ev)) (Stepped.ofFun ptTerm)).Runs
        (ptData ((p, e'), q), j) tj (H + X + 2) (vterm j)) ∧
      (tj : ℝ) ≤ 2 * TsqU c (redShape p) + 2 := by
    intro j
    have hTs : 0 < TsqU c (redShape p) := by
      unfold TsqU; exact Real.rpow_pos_of_pos (by norm_num) _
    by_cases hj : j < q - 1
    swap
    · exact ⟨0, fun h => absurd h hj, by push_cast; linarith⟩
    obtain ⟨T, hTd⟩ : ∃ T, T = teich q p.K (j + 1) := ⟨_, rfl⟩
    have hT : T < q ^ p.K := by rw [hTd]; exact teich_lt q p.K (j + 1) hq2
    obtain ⟨t, Sz, hr, ht, hSz⟩ := hseg (E := PtEnv) ptWord ptMod (ptLf ev)
      (p, e', T, q ^ p.K) (redShape p) hred hdec (by show 0 < q ^ p.K; exact hM)
    have hr2 : (ptEvalM c1 cp x0 ev).Runs (p, e', T, q ^ p.K) t Sz (vv j) := by
      have hv := ptEval_value c1 hc1 cp x0 ev b hb e (p, e') hz T (q ^ p.K) hM
      unfold ptEvalM
      convert hr using 1
      rw [hvv, hEd, hTd] at *
      exact hv.symm
    rw [hTd] at hr2
    have hb1 := Stepped.mapIn_runs (f := ptEnvAt) (a := (ptData ((p, e'), q), j)) hr2
    have hb2 := Stepped.bind_runs hb1 (Stepped.ofFun_runs ptTerm ((ptData ((p, e'), q), j), vv j))
    refine ⟨t + 1 + 1, fun _ => ?_, ?_⟩
    · rw [hvt]
      refine hb2.mono le_rfl ?_
      have hsT := hnum T (hT.trans hqK)
      have hsj := hnum j (by omega)
      have hsv : size (vv j) ≤ G0 + 1 := hnum _ ((show vv j < q ^ p.K by
        rw [hvv]; exact Nat.mod_lt _ hM).trans hqK)
      have hst := hnum _ ((hvtlt j).trans hqK)
      rw [hvt] at hst
      have henv : size ((p, e', T, q ^ p.K) : PtEnv) = P + se + size T + size (q ^ p.K) := by
        show size p + (size e' + (size T + size (q ^ p.K))) = _
        omega
      have hin : size ((p, e', T, q ^ p.K) : PtEnv) + size (ptMod (p, e', T, q ^ p.K)) +
          descLen (redShape p) + 1 ≤ H := by
        rw [henv, show ptMod (p, e', T, q ^ p.K) = q ^ p.K from rfl]; omega
      have hSzX : Sz ≤ X := by
        rw [hXd]; exact hSz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin _))
      have hdj : size (ptData ((p, e'), q), j) = size (ptData ((p, e'), q)) + size j := rfl
      have hdjv : size ((ptData ((p, e'), q), j), vv j) =
          size (ptData ((p, e'), q)) + size j + size (vv j) := rfl
      rw [hdjv, hdj]
      beta_reduce at hst
      omega
    · have := ht
      push_cast
      linarith
  choose tf htf using hbody
  have hfoldlt' : ∀ k ≤ q - 1, ∑ y ∈ Finset.range k, vterm y < q ^ (p.K + 1) := by
    intro k hk'
    calc ∑ y ∈ Finset.range k, vterm y ≤ ∑ _y ∈ Finset.range k, q ^ p.K :=
          Finset.sum_le_sum fun y _ => (hvtlt y).le
      _ = k * q ^ p.K := by simp
      _ < q ^ (p.K + 1) := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_lt_mul_of_pos_left (by omega) hM
  have hfoldlt : (List.range (q - 1)).foldl (fun c y => c + vterm y) 0 < q ^ (p.K + 1) := by
    rw [P2_foldl_add]; exact hfoldlt' _ le_rfl
  -- the fold
  have hfold : (ptSumM c1 cp x0 ev).Runs (ptData ((p, e'), q))
      (∑ y ∈ Finset.range (q - 1), (tf y + 1))
      (size (ptData ((p, e'), q)) + size (q - 1) + (G0 + 1 + (H + X + 2)) + 1)
      ((List.range (q - 1)).foldl (fun c y => c + vterm y) 0) := by
    refine (Stepped.foldRange_runs (N := fun d : PtData => d.q - 1)
      (M := Stepped.bind (Stepped.mapIn ptEnvAt (ptEvalM c1 cp x0 ev)) (Stepped.ofFun ptTerm))
      (g := fun (acc : ℕ) (_ : ℕ) (v : ℕ) => acc + v) (c₀ := fun _ : PtData => (0 : ℕ))
      (a := ptData ((p, e'), q)) tf vterm (G0 + 1) (H + X + 2)
      (fun y hy => (htf y).1 hy) ?_).mono le_rfl le_rfl
    intro k hk
    show size ((List.range k).foldl (fun c y => c + vterm y) 0) ≤ G0 + 1
    rw [P2_foldl_add]
    apply hnum
    have hk' : k ≤ q - 1 := hk
    calc ∑ y ∈ Finset.range k, vterm y ≤ ∑ _y ∈ Finset.range k, q ^ p.K :=
          Finset.sum_le_sum fun y _ => (hvtlt y).le
      _ = k * q ^ p.K := by simp
      _ < q ^ (p.K + 1) := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_lt_mul_of_pos_left (by omega) hM
  -- the value
  have hV : ptFin (ptData ((p, e'), q), (List.range (q - 1)).foldl (fun c y => c + vterm y) 0) =
      redCoef ev p e' := by
    rw [P2_foldl_add]
    have hc' : truncCoef ev p e' e' < q ^ p.K := by
      rw [truncCoef_self]
      exact lt_of_lt_of_le hlt2 (Nat.pow_le_pow_left hq2 _)
    have hF := fourier_coef q p.K E e' (truncCoef ev p e') hqp hK1 hE he'E hc'
    rw [truncCoef_self] at hF
    rw [← hF, hvt, hvv]
    have hmax : max 1 (q ^ p.K) = q ^ p.K := max_eq_right hM
    unfold ptFin ptTerm
    dsimp only [ptData, PtData.q, PtData.M]
    rw [hmax]
  have hB1 := Stepped.bind_runs (M := ptSumM c1 cp x0 ev) (N := Stepped.ofFun ptFin) hfold
    (Stepped.ofFun_runs ptFin _)
  rw [hV] at hB1
  have hB2 := Stepped.mapIn_runs (f := ptData) (a := ((p, e'), q)) hB1
  have hP0 := Stepped.mapIn_runs (f := ptLow) (a := (p, e')) (hL ▸ hpr)
  have hB3 := Stepped.bind_runs hP0 hB2
  refine ⟨_, _, hB3, ?_, ?_⟩
  · rw [← hL]
    show _ ≤ _ * _ * (TsqU c (redShape p) + _)
    have hTs : 0 < TsqU c (redShape p) := by
      unfold TsqU; exact Real.rpow_pos_of_pos (by norm_num) _
    have hYd : (1 : ℝ) ≤ ((size b : ℝ) + size e + 2) ^ ((2 * A + 1) * 102 * (d5 + 1)) :=
      one_le_pow₀ (by
        have : (0 : ℝ) ≤ size b := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ size e := Nat.cast_nonneg _
        linarith)
    generalize ((size b : ℝ) + size e + 2) ^ ((2 * A + 1) * 102 * (d5 + 1)) = Yd at hYd ⊢
    generalize TsqU c (redShape p) = Ts at hTs htf ⊢
    have hsum : ((∑ y ∈ Finset.range (q - 1), (tf y + 1) : ℕ) : ℝ) ≤
        ((q - 1 : ℕ) : ℝ) * (2 * Ts + 3) := by
      push_cast
      calc ∑ y ∈ Finset.range (q - 1), ((tf y : ℝ) + 1)
          ≤ ∑ _y ∈ Finset.range (q - 1), (2 * Ts + 3) :=
            Finset.sum_le_sum fun y _ => by linarith [(htf y).2]
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact P2_time L T1 _ (q - 1) Ts Yd (2 * a5 + 100) (by omega) hTs hYd (by omega) (by omega) hT1 hsum
  · have hsL := hnum L (lt_of_le_of_lt hLq hqq)
    have hsq1 := hnum (q - 1) (by omega)
    have hsr := hnum (redCoef ev p e') ((lt_of_lt_of_le hlt2 (Nat.pow_le_pow_left hq2 _)).trans hqK)
    have hsf := hnum _ hfoldlt
    have hpe : size (p, e') = P + se := by rw [hPd, hsed]; rfl
    have hdv : size (ptData ((p, e'), q), (List.range (q - 1)).foldl (fun c y => c + vterm y) 0) =
        size (ptData ((p, e'), q)) + size ((List.range (q - 1)).foldl (fun c y => c + vterm y) 0) := rfl
    rw [hdv, hpe]
    have hSz : max (P + se + S1)
        (max (size (ptData ((p, e'), q)) + (size (ptData ((p, e'), q)) + size (q - 1) + (G0 + 1 + (H + X + 2)) + 1))
            (max (size (ptData ((p, e'), q)) + size ((List.range (q - 1)).foldl (fun c y => c + vterm y) 0))
                (size (redCoef ev p e')) + 1) + 1) + 1 ≤ 9 * H + X + 60 := by
      omega
    refine P2_space H X _ _ _ d5 a5 (by omega) ?_ hXd hSz
    -- H in the size of the input
    have hYb : size b + size e + 1 ≤ size b + size e + 2 := by omega
    have hPA : P ≤ A * (size b + size e + 2) ^ A :=
      hPd ▸ hPz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hKA : p.K ≤ A * (size b + size e + 2) ^ A :=
      hKz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hse : se ≤ size b + size e + 2 := by
      have := Nat.size_le_size hze
      rw [hsed, size_nat, size_nat]; omega
    have hmP : Nat.size p.kc.length ≤ P := by
      have h1 : Nat.size p.kc.length ≤ p.kc.length := Nat.size_le.2 Nat.lt_two_pow_self
      have h2 := P2_len_le_size p.kc
      have h3 : size p = size p.1 + (size p.2.1 + (size p.2.2.1 + (size p.2.2.2.1 +
          (size p.2.2.2.2.1 + size p.2.2.2.2.2)))) := rfl
      have h4 : size p.kc = size p.2.2.2.2.1 := rfl
      omega
    have hQ : Nat.size q ≤ P + se + 3 := by
      have h1 := P2_size_q p.kc.length e' q (by omega)
      have h2 : Nat.size e' + 1 = se := by rw [hsed, size_nat]
      omega
    rw [hHd, hG0]
    exact P2_Hbound _ A P p.K se (Nat.size q) (by omega) hPA hKA hse hQ

end RingCSP.WFree
