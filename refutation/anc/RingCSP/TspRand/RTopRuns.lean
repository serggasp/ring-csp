module

public import RingCSP.TspRand.RMDefs
public import RingCSP.TspRand.RCoreRuns
public import RingCSP.TspRand.RDecodeIO
public import RingCSP.TspRand.RGW
public import RingCSP.WFree.WTop

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM RingCSP.WFree

private theorem RTopRuns_replicate_foldl (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) [] = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; simp [List.replicate_succ]

/-- The pad loop of `t` (as `T3_padLoop_runs`). -/
private theorem RTopRuns_padLoop_runs (t : DigT) :
    wPadLoop.Runs t (2 * wPadLen t) (4 * (size t + wPadLen t + 2))
      ((List.range (wPadLen t)).foldl (fun c (_ : ℕ) => (() : Unit) :: c) []) := by
  have hM : ∀ y < wPadLen t,
      (Stepped.ofFun fun _ : DigT × ℕ => ()).Runs (t, y) 1 (size t + wPadLen t + 2) () := by
    intro y hy
    refine Stepped.Runs.mono (Stepped.ofFun_runs (fun _ : DigT × ℕ => ()) (t, y)) le_rfl ?_
    have hy' := size_nat_le' y
    simp only [size_prod, size_unit]
    omega
  have hc : ∀ k ≤ wPadLen t,
      size ((List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) []) ≤ 2 * wPadLen t + 1 := by
    intro k hk
    have hs := size_list_le' (List.replicate k ()) k 1 (by simp)
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
    rw [RTopRuns_replicate_foldl]
    omega
  have hr := Stepped.foldRange_runs (N := wPadLen)
    (M := Stepped.ofFun fun _ : DigT × ℕ => ()) (g := fun acc _ _ => () :: acc)
    (c₀ := fun _ => []) (a := t) (fun _ => 1) (fun _ => ())
    (2 * wPadLen t + 1) (size t + wPadLen t + 2) hM hc
  unfold wPadLoop
  refine Stepped.Runs.mono hr ?_ ?_
  · simp [Finset.sum_const, Finset.card_range]
    omega
  · have := size_nat_le' (wPadLen t)
    omega

private theorem RTopRuns_flat_len (L : List Bool) :
    (L.flatMap fun b => [true, b]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [List.flatMap_cons, ih]; omega

private theorem RTopRuns_encNat_len (x : ℕ) : (encNat x).length = 2 * (Nat.bits x).length + 1 := by
  unfold encNat
  rw [List.length_append, RTopRuns_flat_len]
  simp

private theorem RTopRuns_size_le_enc (x : ℕ) : size x ≤ (encNat x).length := by
  rw [RTopRuns_encNat_len, size_nat, Nat.size_eq_bits_len]
  omega

private theorem RTopRuns_enc_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    (encNat x).length ≤ (encNats l).length := by
  unfold encNats
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)

private theorem RTopRuns_size_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    size x ≤ (encNats l).length :=
  (RTopRuns_size_le_enc x).trans (RTopRuns_enc_mem l x hx)

private theorem RTopRuns_len_le (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
    have h1 := RTopRuns_encNat_len x
    have h2 : (encNats (x :: l)).length = (encNat x).length + (encNats l).length := by
      simp only [encNats, List.flatMap_cons, List.length_append]
    rw [h2]
    simp only [List.length_cons]
    omega

private theorem RTopRuns_enc_append (l1 l2 : List ℕ) :
    (encNats l1).length + (encNats l2).length = (encNats (l1 ++ l2)).length := by
  unfold encNats
  rw [List.flatMap_append, List.length_append]

/-- The number of arcs is at most the input length. -/
private theorem RTopRuns_M_le (G : Digraph) (ρ : Fin G.arcs.length → Fin (2 * G.arcs.length)) :
    G.arcs.length ≤ (RingCSPSpecTspRand.randWord G ρ).length := by
  have h1 : (rhoList ρ).length = G.arcs.length := by simp [rhoList]
  have h2 := RTopRuns_len_le (rhoList ρ)
  have h3 := RTopRuns_enc_append G.nats (rhoList ρ)
  have h4 : RingCSPSpecTspRand.randWord G ρ = encNats (G.nats ++ rhoList ρ) := rfl
  rw [h4]
  omega

/-- The weight bound is at most the input length (in size). -/
private theorem RTopRuns_W_le (G : Digraph) (ρ : Fin G.arcs.length → Fin (2 * G.arcs.length)) :
    size G.W ≤ (RingCSPSpecTspRand.randWord G ρ).length := by
  have hmem : G.W ∈ G.nats := by unfold Digraph.nats; simp
  have h3 := RTopRuns_enc_append G.nats (rhoList ρ)
  have h4 : RingCSPSpecTspRand.randWord G ρ = encNats (G.nats ++ rhoList ρ) := rfl
  have := RTopRuns_size_mem G.nats G.W hmem
  rw [h4]
  omega

private theorem RTopRuns_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem RTopRuns_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem RTopRuns_size_add (a b : ℕ) : size (a + b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (a.size + b.size + 1) = 2 * 2 ^ (a.size + b.size) := by rw [pow_succ]; ring
  have h4 : a + b < 2 ^ (a.size + b.size + 1) := by linarith
  have := Nat.size_le.2 h4
  omega

private theorem RTopRuns_size_t (t : DigT) : size t = size t.1 + (size t.2.1 + size t.2.2) := by
  rw [show t = (t.1, t.2.1, t.2.2) from rfl]; rfl

private theorem RTopRuns_size_nW (t : DigT) : size (t.1 * t.2.1) ≤ size t := by
  have := RTopRuns_size_mul t.1 t.2.1
  have := RTopRuns_size_t t
  omega

private theorem RTopRuns_rep_size (k : ℕ) : size (List.replicate k ()) ≤ 2 * k + 1 := by
  have := size_list_le' (List.replicate k ()) k 1 (by simp)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
  omega

/-- Powers: `(A X)^e ≤ K^e (A Z)^(4e)` when `X ≤ K Z^4` and `A ≥ 1`. -/
private theorem RTopRuns_absorb (A Z X K e : ℕ) (hA : 1 ≤ A) (hX : X ≤ K * Z ^ 4) :
    (A * X) ^ e ≤ K ^ e * (A * Z) ^ (4 * e) := by
  calc (A * X) ^ e ≤ (A * (K * Z ^ 4)) ^ e := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hX) e
    _ = K ^ e * A ^ e * (Z ^ 4) ^ e := by ring
    _ ≤ K ^ e * A ^ (4 * e) * (Z ^ 4) ^ e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (by omega)))
    _ = K ^ e * (A * Z) ^ (4 * e) := by rw [mul_pow, ← pow_mul]; ring

private theorem RTopRuns_size_optmap (o : Option ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j ≤ j) :
    size (o.map f) ≤ size o := by
  cases o with
  | none => simp
  | some j =>
    simp only [Option.map_some, size_some]
    have := RTopRuns_size_mono (hf j)
    omega

private theorem RTopRuns_rMinLam_pos (c : ℝ) (G : Digraph) : 1 ≤ rMinLam c G := by
  have hpos : 0 < ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    positivity
  unfold rMinLam
  exact le_trans (Nat.succ_le_of_lt hpos) (Nat.le_add_right _ _)

/-! ### Option bounds (as in `RCoreRuns`) -/

private def RTopRuns_OptBound (N : ℕ) (o : Option ℕ) : Prop :=
  o = none ∨ ∃ v, v ≤ N ∧ o = some v

private theorem RTopRuns_optBound_min {N : ℕ} {a b : Option ℕ} (ha : RTopRuns_OptBound N a)
    (hb : RTopRuns_OptBound N b) : RTopRuns_OptBound N (optMin a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨min v w, le_trans (min_le_left _ _) hv, rfl⟩

private theorem RTopRuns_foldl_optBound {α : Type} (N : ℕ) (l : List α) (v : α → Option ℕ)
    (hv : ∀ i, RTopRuns_OptBound N (v i)) (b : Option ℕ) (hb : RTopRuns_OptBound N b) :
    RTopRuns_OptBound N (l.foldl (fun acc i => optMin acc (v i)) b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons i l ih => exact ih _ (RTopRuns_optBound_min hb (hv i))

private theorem RTopRuns_optBound_size {N : ℕ} {o : Option ℕ} (h : RTopRuns_OptBound N o) :
    size o ≤ size N + 1 := by
  rcases h with rfl | ⟨v, hv, rfl⟩
  · simp
  · simp only [size_some]
    have := RTopRuns_size_mono hv
    omega

private theorem RTopRuns_firstOdd_bound (H : Digraph) :
    RTopRuns_OptBound (H.n * H.W) (firstOddSpec H) := by
  unfold firstOddSpec
  cases hh : (List.range (H.n * H.W + 1)).find? (fun j => decide (rCoef H j % 2 = 1)) with
  | none => exact Or.inl rfl
  | some i =>
    right
    refine ⟨i, ?_, rfl⟩
    have := List.mem_range.1 (List.mem_of_find?_eq_some hh)
    omega

/-- The minimum over the containers is bounded by `n W` (or none). -/
private theorem RTopRuns_rMin_bound (G' : Digraph) :
    RTopRuns_OptBound (G'.n * G'.W) (rMinSpec G') := by
  have hres : ∀ (A : Finset ℕ), RTopRuns_OptBound (G'.n * G'.W)
      (firstOddSpec (restrictG G' A)) := by
    intro A
    have h := RTopRuns_firstOdd_bound (restrictG G' A)
    have hnW : (restrictG G' A).n * (restrictG G' A).W = G'.n * G'.W := rfl
    rw [hnW] at h
    exact h
  have hbody : ∀ K : Finset ℕ, RTopRuns_OptBound (G'.n * G'.W) (rBodySpec G' K) := by
    intro K
    unfold rBodySpec
    exact RTopRuns_foldl_optBound (G'.n * G'.W) (List.range G'.arcs.length)
      (fun i => firstOddSpec (restrictG G' (insert i K)))
      (fun i => hres (insert i K)) none (Or.inl rfl)
  unfold rMinSpec contFoldSpec
  exact RTopRuns_foldl_optBound (G'.n * G'.W) _ (rBodySpec G') (fun K => hbody K) none
    (Or.inl rfl)

/-- The size of the decoded digraph with the new weights, polynomial in `n + L + 2`. -/
private theorem RTopRuns_size_t_bound (G : Digraph) (hG : G.WellFormed) (hn2 : 2 ≤ G.n)
    (ρl : List ℕ) (hρ : ∀ i < G.arcs.length, ρl.getD i 0 < 2 * G.arcs.length)
    (L : ℕ) (hM : G.arcs.length ≤ L) (hW : size G.W ≤ L) :
    size (ofDig (gW G ρl)) ≤ 30 * (G.n + L + 2) ^ 3 := by
  have hH := gW_wf G hG ρl hρ
  obtain ⟨Zs, hZs⟩ : ∃ Z, Z = G.n + L + 2 := ⟨_, rfl⟩
  rw [← hZs]
  have hn : G.n ≤ Zs := by omega
  have hM' : G.arcs.length ≤ Zs := by omega
  have hL : L ≤ Zs := by omega
  have hZ4 : 4 ≤ Zs := by omega
  have hZZ : Zs ≤ Zs * Zs := Nat.le_mul_of_pos_left Zs (by omega)
  have hZZZ : Zs * Zs ≤ Zs * Zs * Zs := Nat.le_mul_of_pos_right _ (by omega)
  have hb1 : bMul G.n G.arcs.length ≤ 3 * (Zs * Zs) := by
    unfold bMul
    have h1 : G.n * G.arcs.length ≤ Zs * Zs := Nat.mul_le_mul hn hM'
    nlinarith
  have hsb : size (bMul G.n G.arcs.length) ≤ 3 * (Zs * Zs) + 1 := by
    have := size_nat_le' (bMul G.n G.arcs.length)
    omega
  have hsbW : size (bMul G.n G.arcs.length * G.W) ≤ 3 * (Zs * Zs) + 1 + L := by
    have := RTopRuns_size_mul (bMul G.n G.arcs.length) G.W
    omega
  have hs2M : size (2 * G.arcs.length) ≤ 2 * Zs + 1 := by
    have := size_nat_le' (2 * G.arcs.length)
    omega
  have hWH : (gW G ρl).W = bMul G.n G.arcs.length * G.W + 2 * G.arcs.length := rfl
  have hnH : (gW G ρl).n = G.n := rfl
  have hsW' : size (bMul G.n G.arcs.length * G.W + 2 * G.arcs.length) ≤ 8 * (Zs * Zs) := by
    have := RTopRuns_size_add (bMul G.n G.arcs.length * G.W) (2 * G.arcs.length)
    nlinarith
  have hsarc : ∀ a ∈ (gW G ρl).arcs, size a ≤ 12 * (Zs * Zs) := by
    intro a ha
    obtain ⟨h1, h2, -, h4⟩ := hH.1 a ha
    rw [hnH] at h1 h2
    rw [hWH] at h4
    have e1 : size a = size a.1 + (size a.2.1 + size a.2.2) := rfl
    have e2 := size_nat_le' a.1
    have e3 := size_nat_le' a.2.1
    have e4 := RTopRuns_size_mono h4
    nlinarith
  have hlen : (gW G ρl).arcs.length ≤ G.arcs.length := le_of_eq (gW_arcs_length G ρl)
  have hlist := size_list_le' (gW G ρl).arcs (G.arcs.length) (12 * (Zs * Zs)) hlen hsarc
  have hk : G.arcs.length * (12 * (Zs * Zs) + 1) ≤ Zs * (12 * (Zs * Zs) + 1) :=
    Nat.mul_le_mul_right _ hM'
  have hst : size (ofDig (gW G ρl)) =
      size G.n + (size (bMul G.n G.arcs.length * G.W + 2 * G.arcs.length) +
        size (gW G ρl).arcs) := by
    rw [← hWH]
    rfl
  have hsn := size_nat_le' G.n
  rw [hst]
  nlinarith

/-- **R07.** -/
theorem rTop_runs (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      ∀ ρ : Fin G.arcs.length → Fin (2 * G.arcs.length),
      ∃ T S : ℕ, (rTop c1 cp x0).Runs (RingCSPSpecTspRand.randWord G ρ) T S
          (optWord (rAns G (rhoList ρ))) ∧
        T ≤ c * (rMinLam c' (gW G (rhoList ρ)) ^ 2 *
          (G.n + G.W + (RingCSPSpecTspRand.randWord G ρ).length + 2)) ^ e ∧
        S ≤ c * (G.n + (RingCSPSpecTspRand.randWord G ρ).length + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', cc, ee, hcore⟩ := rCoreW_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', (11 + cc * 37 ^ ee) + (401 + cc * 40 ^ ee), 4 * ee + 4, ?_⟩
  intro G hG hn ρ
  obtain ⟨L, hL⟩ : ∃ L, L = (RingCSPSpecTspRand.randWord G ρ).length := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨Zs, hZs⟩ : ∃ Z, Z = G.n + L + 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = G.n + G.W + L + 2 := ⟨_, rfl⟩
  rw [← hZs, ← hZ]
  have hZn : G.n ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hZsZ : Zs ≤ Z := by omega
  have hZs4 : 4 ≤ Zs := by omega
  -- the decoded digraph
  obtain ⟨t, ht_def⟩ : ∃ t : DigT, t = ofDig (gW G (rhoList ρ)) := ⟨_, rfl⟩
  have hdec : decR (RingCSPSpecTspRand.randWord G ρ) = t := by rw [decR_randWord, ht_def]
  have htoDig : toDig t = gW G (rhoList ρ) := by rw [ht_def]; rfl
  have hn1 : t.1 = G.n := by rw [ht_def]; rfl
  have hW1 : t.2.1 = bMul G.n G.arcs.length * G.W + 2 * G.arcs.length := by
    rw [ht_def]; rfl
  have hm1 : t.2.2.length = G.arcs.length := by
    rw [ht_def]; exact gW_arcs_length G _
  have hρ : ∀ i < G.arcs.length, (rhoList ρ).getD i 0 < 2 * G.arcs.length :=
    fun i hi => rhoList_lt ρ i hi
  have hWF : (toDig t).WellFormed := by
    rw [htoDig]; exact gW_wf G hG (rhoList ρ) hρ
  have hn2 : 2 ≤ t.1 := by rw [hn1]; exact hn
  have hML : G.arcs.length ≤ L := by rw [hL]; exact RTopRuns_M_le G ρ
  have hWL : size G.W ≤ L := by rw [hL]; exact RTopRuns_W_le G ρ
  have hSz : size t ≤ 30 * Zs ^ 3 := by
    rw [ht_def, hZs]
    exact RTopRuns_size_t_bound G hG hn (rhoList ρ) hρ L hML hWL
  -- the core
  obtain ⟨Tc, Sc, hrc, hTc, hSc⟩ := hcore t hWF hn2
  rw [htoDig] at hrc hTc
  have hw : wPadLen t = 2 * G.n + 2 := by unfold wPadLen; rw [hn1]
  -- the pad, the core, the division
  have hp := RTopRuns_padLoop_runs t
  rw [RTopRuns_replicate_foldl] at hp
  have hd := Stepped.ofFun_runs rDiv
    ((t, List.replicate (wPadLen t) ()), rMinSpec (gW G (rhoList ρ)))
  have hN := Stepped.bind_runs hrc hd
  have hB := Stepped.bind_runs hp hN
  have hMI := Stepped.mapIn_runs (f := decR)
    (M := Stepped.bind wPadLoop (Stepped.bind (rCoreW c1 cp x0) (Stepped.ofFun rDiv)))
    (a := RingCSPSpecTspRand.randWord G ρ) (by rw [hdec]; exact hB)
  have hRD : rDiv ((t, List.replicate (wPadLen t) ()), rMinSpec (gW G (rhoList ρ))) =
      rAns G (rhoList ρ) := by
    show (rMinSpec (gW G (rhoList ρ))).map (fun j => j / bMul t.1 t.2.2.length) =
      (rMinSpec (gW G (rhoList ρ))).map (fun j => j / bMul G.n G.arcs.length)
    rw [hn1, hm1]
  have hfin : optWord (rDiv ((t, List.replicate (wPadLen t) ()), rMinSpec (gW G (rhoList ρ)))) =
      optWord (rAns G (rhoList ρ)) := by rw [hRD]
  have key := Stepped.mapOut_runs (f := optWord) hMI
  rw [hfin] at key
  refine ⟨_, _, key, ?_, ?_⟩
  · -- time
    have hA1 : 1 ≤ rMinLam c' (gW G (rhoList ρ)) ^ 2 :=
      Nat.one_le_pow _ _ (RTopRuns_rMinLam_pos _ _)
    have hAZ : Z ≤ rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z := Nat.le_mul_of_pos_left Z hA1
    have hP1 : 1 ≤ rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z := le_trans hZ1 hAZ
    have hsZ : Zs ^ 3 ≤ Z ^ 4 := by
      have h1 : Zs ^ 3 ≤ Z ^ 3 := Nat.pow_le_pow_left hZsZ 3
      have h2 : Z ^ 3 ≤ Z ^ 4 := by
        rw [show Z ^ 4 = Z ^ 3 * Z by ring]
        exact Nat.le_mul_of_pos_right _ hZ1
      omega
    have hSZ : size t ≤ 30 * Z ^ 4 := by omega
    have hZZ1 : 1 ≤ Z * Z := by
      have := Nat.mul_le_mul hZ1 hZ1
      omega
    have hbZ : bMul G.n G.arcs.length ≤ 3 * (Z * Z) := by
      unfold bMul
      have h1 : G.n * G.arcs.length ≤ Z * Z := Nat.mul_le_mul hZn (by omega)
      have e2 : 2 * G.n * G.arcs.length = 2 * (G.n * G.arcs.length) := by ring
      omega
    have hW'Z : t.2.1 ≤ 5 * (Z * Z * Z) := by
      rw [hW1]
      have h1 : bMul G.n G.arcs.length * G.W ≤ 3 * (Z * Z) * Z :=
        Nat.mul_le_mul hbZ (by omega)
      have e3 : 3 * (Z * Z) * Z = 3 * (Z * Z * Z) := by ring
      have h2 : Z ≤ Z * Z * Z := Nat.le_mul_of_pos_left Z (Nat.mul_pos hZ1 hZ1)
      have h3 : G.arcs.length ≤ Z * Z * Z := le_trans (by omega) h2
      omega
    have hnW : t.1 * t.2.1 ≤ Z * (5 * (Z * Z * Z)) := by
      have := Nat.mul_le_mul hZn hW'Z
      rw [hn1]
      exact this
    have hXb : size t + t.1 * t.2.1 + 2 ≤ 37 * Z ^ 4 := by
      have e : Z * (5 * (Z * Z * Z)) = 5 * Z ^ 4 := by ring
      have hZ4' : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ1
      omega
    have habs := RTopRuns_absorb (rMinLam c' (gW G (rhoList ρ)) ^ 2) Z
      (size t + t.1 * t.2.1 + 2) 37 ee hA1 hXb
    have hTc2 : Tc ≤ cc * (37 ^ ee * (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee)) :=
      hTc.trans (Nat.mul_le_mul_left _ habs)
    have hPE2 : (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee) ≤
        (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) :=
      Nat.pow_le_pow_right hP1 (by omega)
    have hPE1 : rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z ≤
        (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) :=
      Nat.le_self_pow (by omega) _
    have hTfin : Tc ≤ cc * 37 ^ ee * (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) := by
      calc Tc ≤ cc * (37 ^ ee * (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee)) := hTc2
        _ ≤ cc * (37 ^ ee * (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPE2)
        _ = cc * 37 ^ ee * (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) := by ring
    have hEpos : 1 ≤ (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) :=
      le_trans hP1 hPE1
    have hE : (11 + cc * 37 ^ ee + (401 + cc * 40 ^ ee)) *
        (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) =
        11 * (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) +
          cc * 37 ^ ee * (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) +
          (401 + cc * 40 ^ ee) * (rMinLam c' (gW G (rhoList ρ)) ^ 2 * Z) ^ (4 * ee + 4) := by
      ring
    rw [hw, hE]
    omega
  · -- space
    have hSP1 : size (t, List.replicate (wPadLen t) ()) =
        size t + size (List.replicate (wPadLen t) ()) := rfl
    have hSP2 : size ((t, List.replicate (wPadLen t) ()), rMinSpec (gW G (rhoList ρ))) =
        size (t, List.replicate (wPadLen t) ()) + size (rMinSpec (gW G (rhoList ρ))) := rfl
    obtain ⟨Y, hYdef⟩ : ∃ Y, Y = Zs ^ 3 := ⟨_, rfl⟩
    rw [← hYdef] at hSz
    have hZsY : Zs ≤ Y := by rw [hYdef]; exact Nat.le_self_pow (by norm_num) Zs
    have hY64 : 64 ≤ Y := by
      rw [hYdef]
      have := Nat.pow_le_pow_left hZs4 3
      norm_num at this
      exact this
    have hnZs : G.n ≤ Zs := by omega
    have hsrep := RTopRuns_rep_size (wPadLen t)
    have hso : size (rMinSpec (gW G (rhoList ρ))) ≤ size t + 1 := by
      rw [← htoDig]
      have h1 := RTopRuns_optBound_size (RTopRuns_rMin_bound (toDig t))
      have h2 : size ((toDig t).n * (toDig t).W) ≤ size t := RTopRuns_size_nW t
      omega
    have hRDs : size (rDiv ((t, List.replicate (wPadLen t) ()), rMinSpec (gW G (rhoList ρ)))) ≤
        size (rMinSpec (gW G (rhoList ρ))) := by
      show size ((rMinSpec (gW G (rhoList ρ))).map (fun j => j / bMul t.1 t.2.2.length)) ≤ _
      exact RTopRuns_size_optmap _ _ (fun j => Nat.div_le_self _ _)
    have hSc2 : Sc ≤ cc * 40 ^ ee * Y ^ ee := by
      have h1 : size t + t.1 + 2 ≤ 40 * Y := by rw [hn1]; omega
      calc Sc ≤ cc * (size t + t.1 + 2) ^ ee := hSc
        _ ≤ cc * (40 * Y) ^ ee := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 ee)
        _ = cc * 40 ^ ee * Y ^ ee := by rw [mul_pow]; ring
    have hYe : 1 ≤ Y ^ ee := Nat.one_le_pow _ _ (by omega)
    have hYQ : Y ≤ Y * Y ^ ee := Nat.le_mul_of_pos_right Y hYe
    have hKQ : cc * 40 ^ ee * Y ^ ee ≤ cc * 40 ^ ee * (Y * Y ^ ee) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have hQ : Y * Y ^ ee ≤ Zs ^ (4 * ee + 4) := by
      rw [hYdef, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hcQ : (400 + cc * 40 ^ ee) * (Y * Y ^ ee) ≤
        (11 + cc * 37 ^ ee + (401 + cc * 40 ^ ee)) * Zs ^ (4 * ee + 4) :=
      Nat.mul_le_mul (by omega) hQ
    have hdist : (400 + cc * 40 ^ ee) * (Y * Y ^ ee) =
        400 * (Y * Y ^ ee) + cc * 40 ^ ee * (Y * Y ^ ee) := by ring
    have h3Q : 3 ≤ Y * Y ^ ee := le_trans (by omega) hYQ
    omega

end RingCSP.TspRand
