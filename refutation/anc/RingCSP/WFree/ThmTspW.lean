module

public import RingCSP.WFree.WTop
public import RingCSP.WFree.WTPolyT
public import RingCSP.WFree.BridgeW
public import RingCSP.ContSp.ThmTspSp

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2 RingCSPSpecSpace3 RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

private theorem F1_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by
  unfold tspRate
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (Real.sqrt_nonneg _)

/-- The time arithmetic of `thm:tsp` (copy of `F2_arith`). -/
private theorem F1_arith (c C e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀) (Λ P T : ℕ)
    (hT : T ≤ c * (Λ * (P + 2)) ^ e)
    (hΛ : (Λ : ℝ) ≤ C * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C) :
    T ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ * (P + 1) ^ ((C + 1) * e) := by
  set a : ℝ := (2 : ℝ) ^ (c₀ * r) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (mul_nonneg hc₀.le hr)
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have h1 : (T : ℝ) ≤ c * ((Λ : ℝ) * ((P : ℝ) + 2)) ^ e := by exact_mod_cast hT
  have h2 : (Λ : ℝ) * ((P : ℝ) + 2) ≤ (2 * C) * a * ((P : ℝ) + 1) ^ (C + 1) := by
    calc (Λ : ℝ) * ((P : ℝ) + 2) ≤ (C * a * ((P : ℝ) + 1) ^ C) * (2 * ((P : ℝ) + 1)) :=
          mul_le_mul hΛ (by linarith) (by positivity) (by positivity)
      _ = (2 * C) * a * ((P : ℝ) + 1) ^ (C + 1) := by ring
  have h3 : a ^ e ≤ (2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r) := by
    calc a ^ e ≤ a ^ (e + 1) := pow_le_pow_right₀ ha1 (by omega)
      _ = (2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r) := by
        rw [ha, ← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        ring
  have h4 := Nat.le_ceil ((2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r))
  have h5 : (T : ℝ) ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ *
      ((P : ℝ) + 1) ^ ((C + 1) * e) := by
    calc (T : ℝ) ≤ c * ((2 * C) * a * ((P : ℝ) + 1) ^ (C + 1)) ^ e :=
          h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 e)
            (by positivity))
      _ = c * (2 * C) ^ e * a ^ e * ((P : ℝ) + 1) ^ ((C + 1) * e) := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ *
          ((P : ℝ) + 1) ^ ((C + 1) * e) := by
        gcongr
        exact h3.trans h4
  exact_mod_cast h5

/-- The measure `Λ ≤ c_L 2^{c₀ r}` gives `Λ ≤ C 2^{c₀ r} (P+1)^C` for `C ≥ c_L` (copy of `F2_lam`). -/
private theorem F1_lam (Λ P cL C : ℕ) (c₀ r : ℝ) (hC : cL ≤ C)
    (hL : (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r)) :
    (Λ : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C := by
  have hC' : (cL : ℝ) ≤ C := by exact_mod_cast hC
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (c₀ * r) := by positivity
  have hP1 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ C :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) P])
  calc (Λ : ℝ) ≤ (cL : ℝ) * (2 : ℝ) ^ (c₀ * r) := hL
    _ ≤ (C : ℝ) * (2 : ℝ) ^ (c₀ * r) := mul_le_mul_of_nonneg_right hC' hpos.le
    _ ≤ (C : ℝ) * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C :=
        le_mul_of_one_le_right (by positivity) hP1

/-- The squared measure (copy of `F2_lam_sq`): `Λ² ≤ C 2^{2 c₀ r} (P+1)^C` for `C ≥ c_L² + 1`. -/
private theorem F1_lam_sq (Λ P cL C : ℕ) (c₀ r : ℝ) (hC : cL * cL + 1 ≤ C)
    (hL : (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r)) :
    ((Λ ^ 2 : ℕ) : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) * ((P : ℝ) + 1) ^ C := by
  have hC' : (cL : ℝ) * cL + 1 ≤ C := by exact_mod_cast hC
  have hpow : ((2 : ℝ) ^ (c₀ * r)) ^ 2 = (2 : ℝ) ^ ((2 * c₀) * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hP1 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ C :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) P])
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((2 * c₀) * r) := by positivity
  have hsq : (Λ : ℝ) ^ 2 ≤ ((cL : ℝ) * (2 : ℝ) ^ (c₀ * r)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Λ) hL 2
  have hcL : (cL : ℝ) ^ 2 ≤ C := by rw [sq]; linarith
  calc ((Λ ^ 2 : ℕ) : ℝ) = (Λ : ℝ) ^ 2 := Nat.cast_pow Λ 2
    _ ≤ ((cL : ℝ) * (2 : ℝ) ^ (c₀ * r)) ^ 2 := hsq
    _ = (cL : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * c₀) * r) := by rw [mul_pow, hpow]
    _ ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) := mul_le_mul_of_nonneg_right hcL hpos.le
    _ ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) * ((P : ℝ) + 1) ^ C :=
        le_mul_of_one_le_right (by positivity) hP1

/-- The space arithmetic (copy of `F2_space`): `S ≤ c (P+2)^e` gives `S ≤ c (2C)^e (P+1)^{(C+1)e}`. -/
private theorem F1_space (c C e P S : ℕ) (hC : 1 ≤ C) (hS : S ≤ c * (P + 2) ^ e) :
    S ≤ c * (2 * C) ^ e * (P + 1) ^ ((C + 1) * e) := by
  have h1 : (P + 2) ^ e ≤ (2 * (P + 1)) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : (2 * (P + 1)) ^ e = 2 ^ e * (P + 1) ^ e := mul_pow _ _ _
  have h3 : 2 ^ e ≤ (2 * C) ^ e := Nat.pow_le_pow_left (by omega) e
  have h4 : (P + 1) ^ e ≤ (P + 1) ^ ((C + 1) * e) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc S ≤ c * (P + 2) ^ e := hS
    _ ≤ c * (2 ^ e * (P + 1) ^ e) := by rw [← h2]; exact Nat.mul_le_mul_left c h1
    _ ≤ c * ((2 * C) ^ e * (P + 1) ^ ((C + 1) * e)) :=
        Nat.mul_le_mul_left c (Nat.mul_le_mul h3 h4)
    _ = c * (2 * C) ^ e * (P + 1) ^ ((C + 1) * e) := by ring

/-- `|output|` of the counts: every count is at most `n^n` (copy of `F3_encNats_length`). -/
private theorem F1_encNat_length (k : ℕ) : (encNat k).length = 2 * Nat.size k + 1 := by
  simp [encNat, Nat.size_eq_bits_len, List.length_flatMap, mul_comm]

private theorem F1_encNats_length (K : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, Nat.size x ≤ K) →
    (encNats l).length ≤ l.length * (2 * K + 1)
  | [], _ => by simp [encNats]
  | a :: l, h => by
      have ha : Nat.size a ≤ K := h a (by simp)
      have hl := F1_encNats_length K l (fun x hx => h x (by simp [hx]))
      have hea : (encNat a).length ≤ 2 * K + 1 := by rw [F1_encNat_length]; omega
      have hsplit : encNats (a :: l) = encNat a ++ encNats l := by simp [encNats]
      rw [hsplit, List.length_append, List.length_cons]
      nlinarith

private theorem F1_hamCount_le (G : Digraph) (w : ℕ) : G.hamCount w ≤ G.n ^ G.n := by
  classical
  unfold Digraph.hamCount
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem F1_size_hamCount (G : Digraph) (hG : 2 ≤ G.n) (w : ℕ) :
    Nat.size (G.hamCount w) ≤ G.n * G.n := by
  rw [Nat.size_le]
  calc G.hamCount w ≤ G.n ^ G.n := F1_hamCount_le G w
    _ < (2 ^ G.n) ^ G.n := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
    _ = 2 ^ (G.n * G.n) := by rw [← pow_mul]

private theorem F1_count_bound (G : Digraph) (hG : 2 ≤ G.n) :
    (encNats G.hamCounts).length ≤ (G.n * G.W + 1) * (2 * (G.n * G.n) + 1) := by
  have h := F1_encNats_length (G.n * G.n) G.hamCounts (by
    intro x hx
    simp only [Digraph.hamCounts, List.mem_map, List.mem_range] at hx
    obtain ⟨w, _, rfl⟩ := hx
    exact F1_size_hamCount G hG w)
  have hlen : G.hamCounts.length = G.n * G.W + 1 := by simp [Digraph.hamCounts]
  rw [hlen] at h
  exact h

/-- The polynomial algebra: `n + |input| + |output| + 1 ≤ 7 N^4` for `N = n + |input| + W + 1`. -/
private theorem F1_poly7 (n len W out : ℕ) (hout : out ≤ (n * W + 1) * (2 * (n * n) + 1)) :
    n + len + out + 1 ≤ 7 * (n + len + W + 1) ^ 4 := by
  set N := n + len + W + 1 with hNdef
  have hN : 1 ≤ N := by omega
  have hnN : n ≤ N := by omega
  have hWN : W ≤ N := by omega
  have h1 : n * W ≤ N * N := Nat.mul_le_mul hnN hWN
  have h2 : n * W + 1 ≤ 2 * (N * N) := by nlinarith
  have h3 : n * n ≤ N * N := Nat.mul_le_mul hnN hnN
  have h4 : 2 * (n * n) + 1 ≤ 3 * (N * N) := by nlinarith
  have h5 : out ≤ (2 * (N * N)) * (3 * (N * N)) := hout.trans (Nat.mul_le_mul h2 h4)
  have h6 : N ≤ N * N := Nat.le_mul_of_pos_left N (by omega)
  have h7 : N * N ≤ (N * N) * (N * N) := Nat.le_mul_of_pos_left (N * N) (by nlinarith)
  have h8 : (N * N) * (N * N) = N ^ 4 := by ring
  have h9 : n + len ≤ N := by omega
  nlinarith

/-- The polynomial algebra with the `W` term: `n + W + |input| + |output| + 1 ≤ 8 N^4`. -/
private theorem F1_poly (n len W out : ℕ) (hout : out ≤ (n * W + 1) * (2 * (n * n) + 1)) :
    n + W + len + out + 1 ≤ 8 * (n + len + W + 1) ^ 4 := by
  have hA := F1_poly7 n len W out hout
  have hW : W ≤ (n + len + W + 1) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) (n + len + W + 1))
  omega

/-- **F1.** `thm:tsp`, minimum, with W-free space. -/
theorem thm_tsp_min_spaceW : ThmTspMinSpaceW := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, c', hc', c, e, hrun⟩ := minTopW_runs c1 hc1 cp
  obtain ⟨hP⟩ := minTopW_isPolyT c1 cp x0 hx0 htab
  obtain ⟨c₀, hc₀, cL, hlam⟩ := RingCSP.Cont.TM.tMinLam_le c' hc'
  set C : ℕ := cL * cL + 1 with hCdef
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    io_bridge_space2 (minTopW c1 cp x0) (((e + 1 : ℕ) : ℝ) * (2 * c₀))
      (mul_pos (by positivity) (by linarith)) (c * (2 * C) ^ e) ((C + 1) * e)
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
  intro G hwf hn
  obtain ⟨T, S, hr, hT, hS⟩ := hrun G hwf hn
  have hL := hlam G hwf hn
  have hΛ := F1_lam_sq (RingCSP.Cont.TM.tMinLam c' G) (G.n + G.W + (encNats G.nats).length) cL C
    c₀ (tspRate G.n) le_rfl hL
  have hT' := F1_arith c C e (2 * c₀) (tspRate G.n) (F1_rate_nonneg G.n) (by linarith)
    (RingCSP.Cont.TM.tMinLam c' G ^ 2) (G.n + G.W + (encNats G.nats).length) T hT hΛ
  have hS' := F1_space c C e (G.n + (encNats G.nats).length) S (by omega) hS
  have hfin := hTM (encNats G.nats) (optWord (tspMinL G)) (tspRate G.n)
    (G.n + G.W + (encNats G.nats).length) (G.n + (encNats G.nats).length) T S
    (F1_rate_nonneg G.n) (by omega) (by omega) hr hT' hS'
  refine ⟨tspMinL G, tspMinL_isOptMin G hwf hn, ?_⟩
  unfold tspBound wfSpace
  have hB : G.n + (encNats G.nats).length + G.W + 1 =
      G.n + G.W + (encNats G.nats).length + 1 := by omega
  rw [hB]
  exact hfin

/-- **F1.** `thm:tsp`, counts, with output-sensitive W-free space. -/
theorem thm_tsp_count_spaceW : ThmTspCountSpaceW := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, c', hc', c, e, hrun⟩ := countTopW_runs c1 hc1 cp
  obtain ⟨hP⟩ := countTopW_isPolyT c1 cp x0 hx0 htab
  intro a
  obtain ⟨c₀, hc₀, cL, hlam⟩ := RingCSP.Cont.TM.tCountLam_le c' hc' a
  set C : ℕ := cL + 1 with hCdef
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    io_bridge_space2 (countTopW c1 cp x0) (((e + 1 : ℕ) : ℝ) * c₀) (mul_pos (by positivity) hc₀)
      (c * (2 * C) ^ e) ((C + 1) * e)
  -- the output length is polynomial in `n + |input| + W`, so the time parameter may absorb it
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'' * 8 ^ e'', 4 * e'', hinj, ?_⟩
  intro G hwf hn harc
  obtain ⟨T, S, hr, hT, hS⟩ := hrun G hwf hn
  have hL := hlam G hwf hn harc
  have hLo := F1_count_bound G hn
  have hTQ : T ≤ c * (RingCSP.Cont.TM.tCountLam c' (RingCSP.Cont.padG G) *
      (G.n + G.W + (encNats G.nats).length + (encNats G.hamCounts).length + 2)) ^ e :=
    hT.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (by omega)) e))
  have hΛ := F1_lam (RingCSP.Cont.TM.tCountLam c' (RingCSP.Cont.padG G))
    (G.n + G.W + (encNats G.nats).length + (encNats G.hamCounts).length) cL C c₀ (tspRate G.n)
    (by omega) hL
  have hT' := F1_arith c C e c₀ (tspRate G.n) (F1_rate_nonneg G.n) hc₀
    (RingCSP.Cont.TM.tCountLam c' (RingCSP.Cont.padG G))
    (G.n + G.W + (encNats G.nats).length + (encNats G.hamCounts).length) T hTQ hΛ
  have hS' := F1_space c C e (G.n + (encNats G.nats).length + (encNats G.hamCounts).length) S
    (by omega) hS
  have hfin := hTM (encNats G.nats) (encNats G.hamCounts) (tspRate G.n)
    (G.n + G.W + (encNats G.nats).length + (encNats G.hamCounts).length)
    (G.n + (encNats G.nats).length + (encNats G.hamCounts).length) T S
    (F1_rate_nonneg G.n) (by omega) (by omega) hr hT' hS'
  have hpoly := F1_poly G.n (encNats G.nats).length G.W (encNats G.hamCounts).length hLo
  have hpow := Nat.pow_le_pow_left hpoly e''
  have hpowEq : (8 * (G.n + (encNats G.nats).length + G.W + 1) ^ 4) ^ e'' =
      8 ^ e'' * (G.n + (encNats G.nats).length + G.W + 1) ^ (4 * e'') := by
    rw [mul_pow, ← pow_mul]
  have ht : c'' * ⌈(2 : ℝ) ^ (c₀'' * tspRate G.n)⌉₊ *
      (G.n + G.W + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ e'' ≤
      tspBound c₀'' (c'' * 8 ^ e'') (4 * e'') G.n G.W (encNats G.nats).length := by
    unfold tspBound
    calc c'' * ⌈(2 : ℝ) ^ (c₀'' * tspRate G.n)⌉₊ *
          (G.n + G.W + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ e''
        ≤ c'' * ⌈(2 : ℝ) ^ (c₀'' * tspRate G.n)⌉₊ *
          (8 ^ e'' * (G.n + (encNats G.nats).length + G.W + 1) ^ (4 * e'')) :=
          Nat.mul_le_mul_left _ (hpow.trans (le_of_eq hpowEq))
      _ = c'' * 8 ^ e'' * ⌈(2 : ℝ) ^ (c₀'' * tspRate G.n)⌉₊ *
          (G.n + (encNats G.nats).length + G.W + 1) ^ (4 * e'') := by ring
  have hs : c'' * (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ e'' ≤
      wfSpaceOut (c'' * 8 ^ e'') (4 * e'') G.n (encNats G.nats).length
        (encNats G.hamCounts).length := by
    unfold wfSpaceOut
    have h1 : (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ e'' ≤
        8 ^ e'' * (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ (4 * e'') :=
      calc (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ e''
          ≤ (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ (4 * e'') :=
            Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 8 ^ e'' * (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^
            (4 * e'') := Nat.le_mul_of_pos_left _ (by positivity)
    calc c'' * (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ e''
        ≤ c'' * (8 ^ e'' * (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^
            (4 * e'')) := Nat.mul_le_mul_left _ h1
      _ = c'' * 8 ^ e'' * (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^
            (4 * e'') := by ring
  exact RingCSP.Space2.OutputsWithinTimeSpace.mono hfin ht hs

/-- **F1.** `thm:tsp` with `W`-free space: both statements. -/
theorem thm_tsp_spaceW : ThmTspSpaceW := ⟨thm_tsp_min_spaceW, thm_tsp_count_spaceW⟩

end RingCSP.WFree
