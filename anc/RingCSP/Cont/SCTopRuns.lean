module

public import RingCSP.Cont.SCMemRuns
public import RingCSP.Cont.SCBodyRuns
public import RingCSP.Cont.SCDPRuns
public import RingCSP.Cont.SCMem
public import RingCSP.Cont.SCDown
public import RingCSP.Cont.KMFoldRuns
public import RingCSP.Cont.KMConts

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork

/-! ### Helpers -/

private theorem T_size_nat_le (n : ℕ) : size n ≤ n + 1 := by
  have : n.size ≤ n := Nat.size_le.2 n.lt_two_pow_self
  simp only [size_nat]; omega

private theorem T_size_list_le {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  rw [size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := h x hx; omega)
  rw [List.length_map, smul_eq_mul] at this
  omega

private theorem T_size_replicate (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  rw [size_list]
  simp [List.map_replicate, List.sum_replicate]
  ring

private theorem T_map_getD_range {β : Type} (l : List β) (d : β) :
    (List.range l.length).map (fun f => l.getD f d) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getElem?_eq_getElem h2]

private theorem T_foldl_getD {β γ δ : Type} (l : List β) (d : β) (h : β → δ) (g : γ → δ → γ)
    (c0 : γ) : (List.range l.length).foldl (fun c f => g c (h (l.getD f d))) c0 =
      (l.map h).foldl g c0 := by
  conv_rhs => rw [← T_map_getD_range l d]
  rw [List.map_map, List.foldl_map]
  rfl

private theorem T_unary_fold (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit) = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih]; rfl

private theorem T_pad_runs (t : SCT) :
    padLoop.Runs t (2 * scPadLen t) (2 * size t + 4 * scPadLen t + 6)
      (List.replicate (scPadLen t) ()) := by
  have h := Stepped.foldRange_runs (N := scPadLen) (M := Stepped.ofFun fun _ : SCT × ℕ => ())
    (g := fun acc _ _ => () :: acc) (c₀ := fun _ => ([] : List Unit)) (a := t)
    (fun _ => 1) (fun _ => ()) (2 * scPadLen t + 1) (size t + size (scPadLen t) + 2)
    (fun y hy => (Stepped.ofFun_runs _ (t, y)).mono le_rfl (by
      have := Nat.size_le_size hy.le
      simp only [size_prod, size_nat, size_unit]; omega))
    (fun k hk => by rw [T_unary_fold, T_size_replicate]; omega)
  rw [T_unary_fold] at h
  refine h.mono ?_ ?_
  · simp; omega
  · have := T_size_nat_le (scPadLen t); omega

private theorem T_optMin_le {B : ℕ} {a b : Option ℕ} (ha : ∀ v, a = some v → v ≤ B)
    (hb : ∀ v, b = some v → v ≤ B) : ∀ v, optMin a b = some v → v ≤ B := by
  intro v h
  cases a with
  | none => exact hb v (by simpa [optMin] using h)
  | some a =>
    cases b with
    | none => exact ha v (by simpa [optMin] using h)
    | some b =>
      simp only [optMin, Option.some.injEq] at h
      subst h
      exact le_trans (min_le_left _ _) (ha a rfl)

private theorem T_foldl_le {B : ℕ} {α : Type} (f : α → Option ℕ) : ∀ (L : List α) (acc : Option ℕ),
    (∀ x ∈ L, ∀ v, f x = some v → v ≤ B) → (∀ v, acc = some v → v ≤ B) →
    ∀ v, (L.foldl (fun acc x => optMin acc (f x)) acc) = some v → v ≤ B
  | [], _, _, hacc => hacc
  | x :: L, _, hf, hacc => fun v h =>
    T_foldl_le f L _ (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (T_optMin_le hacc (hf x (List.mem_cons_self))) v h

private theorem T_size_opt_le (o : Option ℕ) (B : ℕ) (h : ∀ v, o = some v → v ≤ B) :
    size o ≤ B + 2 := by
  cases o with
  | none => simp
  | some v => have := h v rfl; have := T_size_nat_le v; simp only [size_some]; omega

private theorem T_scSparse_le (J : SCInst) : ∀ v, scSparse J = some v → v ≤ J.n * J.W := by
  unfold scSparse
  refine T_foldl_le (fun r => lowestCoeff (scCsp J r) (J.n * J.W)) _ none ?_ (by simp)
  intro r _ v hv
  unfold lowestCoeff at hv
  have := List.mem_of_find?_eq_some hv
  have := List.mem_range.1 this
  omega

private theorem T_acc_size (I : SCInst) (L : List (List ℕ)) (j : ℕ) :
    size ((List.range j).foldl (fun a y => optMin a (scSparse (subInst I (L.getD y []).toFinset)))
      none) ≤ I.n * I.W + 2 := by
  apply T_size_opt_le
  refine T_foldl_le (fun y => scSparse (subInst I (L.getD y []).toFinset)) _ none ?_ (by simp)
  intro y _ v hv
  have h := T_scSparse_le _ v hv
  have e1 : (subInst I (L.getD y []).toFinset).n = I.n := rfl
  have e2 : (subInst I (L.getD y []).toFinset).W = I.W := rfl
  rw [e1, e2] at h
  exact h

private theorem T_sum_pow_le {α : Type} (f : α → ℕ) (e : ℕ) (he : e ≠ 0) :
    ∀ l : List α, (l.map fun a => f a ^ e).sum ≤ (l.map f).sum ^ e
  | [] => by simp [he]
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    have := T_sum_pow_le f e he l
    have h2 := pow_add_pow_le (Nat.zero_le (f a)) (Nat.zero_le (l.map f).sum) he
    omega

private theorem T_one_le_engLam (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.one_le_ceil_iff.2 (by unfold TsqU; positivity)

private theorem T_one_le_scLamR (c : ℝ) (J : SCInst) (pad : List Unit) (r : List ℕ) :
    1 ≤ scLamR c J pad r := by
  unfold scLamR; split
  · exact T_one_le_engLam _ _ _
  · exact le_rfl

private theorem T_size_nats (l : List ℕ) : size l ≤ 2 * (encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (encNat x).length = 2 * Nat.size x + 1 := by
      simp [encNat, Nat.size_eq_bits_len]; ring
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

private theorem T_len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : 1 ≤ (encNat x).length := by simp [encNat]
    omega

private theorem T_sets_le (S : List (List ℕ)) :
    (S.map fun F => size F + 1).sum ≤
      ((S.map fun F => F.length :: F).flatten.map fun x => size x + 1).sum := by
  induction S with
  | nil => simp
  | cons F S ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append]
    have e : size F = (F.map fun x => size x + 1).sum + 1 := rfl
    have : 1 ≤ size F.length := by simp
    omega

private theorem T_size_tI (I : SCInst) :
    size ((I.n, I.W, I.sets, I.wt) : SCT) ≤ size I.nats := by
  have h1 := T_sets_le I.sets
  have e : size ((I.n, I.W, I.sets, I.wt) : SCT) =
      size I.n + (size I.W + ((I.sets.map fun F => size F + 1).sum + 1 +
        ((I.wt.map fun x => size x + 1).sum + 1))) := rfl
  rw [e]
  simp only [SCInst.nats, size_list, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil]
  simp only [size_list] at h1
  omega

set_option maxHeartbeats 800000 in
theorem scTopM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ (n0 : ℕ) (I : SCInst), I.WellFormed →
      (n0 ≤ I.n → 1 ≤ scL I.n ∧ 2 * scK I * scL I.n ≤ I.n) →
      ∃ T S : ℕ, (scTopM c1 cp x0 n0).Runs (encNats I.nats) T S (optWord (scAnswer I n0)) ∧
        T ≤ c * (scLam c' n0 I * (I.n + I.W + (encNats I.nats).length + 2)) ^ e ∧
        S ≤ c * (scLam c' n0 I * (I.n + I.W + (encNats I.nats).length + 2)) ^ e := by
  obtain ⟨cM, hM⟩ := scMemM_runs
  obtain ⟨x0, c', hc', cB, eB, hB⟩ := scBodyM_runs c1 hc1 cp
  obtain ⟨cD, hD⟩ := scDPM_runs
  obtain ⟨cF, hF⟩ := contFoldM_runs
  refine ⟨x0, c', hc', 100 * (8 * (cF + cM + cB + cD + 2)) ^ (4 * eB + 3 * cM + 3 * cD + cF + 20),
    4 * eB + 3 * cM + 3 * cD + cF + 20, ?_⟩
  intro n0 I hwf hpar
  set E := 4 * eB + 3 * cM + 3 * cD + cF + 20 with hE
  set B := 8 * (cF + cM + cB + cD + 2) with hBdef
  have ht : decSC (encNats I.nats) = (I.n, I.W, I.sets, I.wt) := by
    have := decSC_enc I
    generalize decSC (encNats I.nats) = t at this ⊢
    subst this
    rfl
  set tI : SCT := (I.n, I.W, I.sets, I.wt) with htIdef
  have htI : toSC tI = I := rfl
  set pad := List.replicate (scPadLen tI) () with hpaddef
  set xl := (encNats I.nats).length with hxl
  set P := I.n + I.W + xl + 2 with hP
  set Λ := scLam c' n0 I with hΛ
  -- basic size facts
  have hszt : size tI ≤ 2 * xl + 1 := (T_size_tI I).trans (T_size_nats _)
  have hm : I.m ≤ xl := by
    refine le_trans ?_ (T_len_le_enc _)
    have h1 : I.sets.length ≤ ((I.sets.map fun F => F.length :: F).flatten).length := by
      rw [List.length_flatten, List.map_map]
      have := List.length_le_sum_of_one_le ((I.sets.map (List.length ∘ fun F => F.length :: F)))
        (by intro x hx; simp at hx; obtain ⟨a, -, rfl⟩ := hx; simp)
      simpa using this
    simp only [SCInst.nats, SCInst.m, List.length_append, List.length_cons, List.length_nil]
    omega
  have hP2 : 2 ≤ P := by omega
  have hpadP : scPadLen tI ≤ P ^ 3 := by
    have e : scPadLen tI = (I.n + 1) * (I.m + 1) * (I.W + 1) := rfl
    rw [e, pow_three]
    have h1 : I.n + 1 ≤ P := by omega
    have h2 : I.m + 1 ≤ P := by omega
    have h3 : I.W + 1 ≤ P := by omega
    calc (I.n + 1) * (I.m + 1) * (I.W + 1) ≤ P * P * P := by gcongr
      _ = P * (P * P) := by ring
  have hpadR := T_pad_runs tI
  have hP3 : 4 * P ≤ P ^ 3 := by
    have : 2 * 2 ≤ P * P := Nat.mul_le_mul hP2 hP2
    calc 4 * P ≤ P * P * P := by nlinarith
      _ = P ^ 3 := by ring
  have hfin : ∀ Tc Sc, (scCoreM c1 cp x0 n0).Runs (tI, pad) Tc Sc (scAnswer I n0) →
      (scTopM c1 cp x0 n0).Runs (encNats I.nats) (2 * scPadLen tI + 1 + Tc)
        (max (size tI + (2 * size tI + 4 * scPadLen tI + 6)) Sc + 1) (optWord (scAnswer I n0)) := by
    intro Tc Sc h
    exact Stepped.mapOut_runs (Stepped.mapIn_runs (by rw [ht]; exact Stepped.bind_runs hpadR h))
  have hfinal : ∀ Tc Sc Λ : ℕ, scLam c' n0 I = Λ → 1 ≤ Λ →
      (scCoreM c1 cp x0 n0).Runs (tI, pad) Tc Sc (scAnswer I n0) →
      Tc ≤ 98 * (B * (Λ * P)) ^ E → Sc ≤ 97 * (B * (Λ * P)) ^ E →
      ∃ T S : ℕ, (scTopM c1 cp x0 n0).Runs (encNats I.nats) T S (optWord (scAnswer I n0)) ∧
        T ≤ 100 * B ^ E * (scLam c' n0 I * P) ^ E ∧
        S ≤ 100 * B ^ E * (scLam c' n0 I * P) ^ E := by
    intro Tc Sc Λ hΛ hΛ1 h hT hS
    refine ⟨_, _, hfin Tc Sc h, ?_, ?_⟩
    all_goals
      rw [hΛ, mul_assoc, ← mul_pow]
      have hY : 8 * P ≤ B * (Λ * P) := by
        have : 16 * P ≤ B * (Λ * P) := by
          have h1 : P ≤ Λ * P := Nat.le_mul_of_pos_left _ hΛ1
          have h2 : 16 ≤ B := by omega
          exact Nat.mul_le_mul h2 h1
        omega
      have hY3 : 8 * P ^ 3 ≤ (B * (Λ * P)) ^ 3 := by
        calc 8 * P ^ 3 = (2 * P) ^ 3 := by ring
          _ ≤ (B * (Λ * P)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hYE : (B * (Λ * P)) ^ 3 ≤ (B * (Λ * P)) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have := hszt
      omega
  by_cases hn : I.n < n0
  · -- small `n`: the DP
    have hΛv : scLam c' n0 I = 2 ^ I.n := by simp only [scLam, hn, ite_true]
    obtain ⟨TD, SD, hDr, hTD, hSD⟩ := hD tI hwf
    have hans : scAnswer I n0 = scDP I := by simp only [scAnswer, hn, ite_true]
    have hcore : (scCoreM c1 cp x0 n0).Runs (tI, pad) TD (SD + 1) (scAnswer I n0) := by
      rw [hans]
      exact Stepped.branch_runs_inl (x := (tI, pad)) (by simp [show tI.1 = I.n from rfl, hn]) hDr
    have hΛ1 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
    refine hfinal TD (SD + 1) (2 ^ I.n) hΛv hΛ1 hcore ?_ ?_
    · have h1 : cD * 2 ^ I.n + cD ≤ B * (2 ^ I.n * P) := by
        have : 2 ^ I.n ≤ 2 ^ I.n * P := Nat.le_mul_of_pos_right _ (by omega)
        nlinarith
      have hYE : B * (2 ^ I.n * P) ≤ (B * (2 ^ I.n * P)) ^ E := by
        calc B * (2 ^ I.n * P) = (B * (2 ^ I.n * P)) ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.mul_pos (by positivity) (by omega))) (by omega)
      have : TD ≤ cD * 2 ^ I.n + cD := hTD
      omega
    · set Y := B * (2 ^ I.n * P) with hY
      have hY1 : 1 ≤ Y := Nat.mul_pos (by omega) (Nat.mul_pos (by positivity) (by omega))
      have hR : size tI + scPadLen tI + 2 ≤ Y ^ 3 := by
        have hY8 : 8 * P ≤ Y := by
          have h1 : P ≤ 2 ^ I.n * P := Nat.le_mul_of_pos_left _ hΛ1
          have h2 : 16 ≤ B := by omega
          have := Nat.mul_le_mul h2 h1
          omega
        have : 8 * P ^ 3 ≤ Y ^ 3 := by
          calc 8 * P ^ 3 = (2 * P) ^ 3 := by ring
            _ ≤ Y ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      have h1 : cD * 2 ^ I.n ≤ Y := by
        have : 2 ^ I.n ≤ 2 ^ I.n * P := Nat.le_mul_of_pos_right _ (by omega)
        rw [hY]; nlinarith
      have h2 : SD ≤ Y * (Y ^ 3) ^ cD := by
        have : tI.1 = I.n := rfl
        rw [this] at hSD
        calc SD ≤ cD * 2 ^ I.n * (size tI + scPadLen tI + 2) ^ cD := hSD
          _ ≤ Y * (Y ^ 3) ^ cD := by gcongr
      have h3 : Y * (Y ^ 3) ^ cD ≤ Y ^ E := by
        rw [← pow_mul, ← pow_succ']
        exact Nat.pow_le_pow_right hY1 (by omega)
      have h4 : 1 ≤ Y ^ E := Nat.one_le_pow _ _ hY1
      omega
  · -- large `n`: containers
    have hn' : n0 ≤ I.n := by omega
    obtain ⟨hℓ, -⟩ := hpar hn'
    set u := I.m with hu
    set ℓ := scL I.n with hℓdef
    set k := scK I with hk
    set d := scD I.n k with hd
    set N := (dfsList u ℓ (memSC I)).length with hN
    set L := contsL u ℓ d ((dfsList u ℓ (memSC I)).map sortL) with hL
    set sC : Finset ℕ → ℕ := fun C => ((scBL (subInst I C)).map fun r =>
      scLamR c' (subInst I C) pad r).sum with hsC
    set Λ2 := ((scConts I).map sC).sum with hΛ2
    have hΛeq : scLam c' n0 I = (N + 1) * (d + 1) * 2 ^ (k * ℓ) + Λ2 := by
      simp only [scLam, hn, ite_false]; rfl
    have hLmap : L.map List.toFinset = scConts I :=
      contsL_dfs u ℓ d (memSC I) (memSC_downClosed I) hℓ
    have hLlen : L.length ≤ N := by
      have := contsL_length_le u ℓ d ((dfsList u ℓ (memSC I)).map sortL)
      simpa using this
    have hLlt : ∀ K ∈ L, ∀ i ∈ K, i < u := contsL_lt u ℓ d _
    have hKsz : ∀ K ∈ L, size K ≤ 2 * u * (u + 1) + 1 := by
      intro K hK
      have hl : K.length ≤ 2 * u := by
        obtain ⟨X, -, rfl⟩ := List.mem_map.1 hK
        exact contOfL_length_le u ℓ d _ X
      exact size_list_le' K (2 * u) u hl (fun x hx => size_nat_le (hLlt K hK x hx))
    -- the oracle
    set tO := cM * 2 ^ (k * ℓ) + cM with htO
    set SO := cM * 2 ^ (k * ℓ) * (size tI + scPadLen tI + (ℓ * (u + 1) + 1) + 2) ^ cM with hSO
    have hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) →
        scMemM.Runs ((tI, pad), q) tO SO (memSC I q.toFinset) := by
      intro q hq hqu
      obtain ⟨T, S, hr, hT, hS⟩ := hM tI q hwf hqu
      have e : memOracle (toSC tI) q.toFinset = memSC I q.toFinset := memOracle_eq I _
      rw [e] at hr
      have hp : 2 ^ (k * q.length) ≤ 2 ^ (k * ℓ) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hq)
      have hsq : size q ≤ ℓ * (u + 1) + 1 := by
        have := T_size_list_le q u (fun y hy => (T_size_nat_le y).trans (hqu y hy))
        have : q.length * (u + 1) ≤ ℓ * (u + 1) := Nat.mul_le_mul_right _ hq
        omega
      refine hr.mono ?_ ?_
      · have : T ≤ cM * 2 ^ (k * q.length) + cM := hT
        have : cM * 2 ^ (k * q.length) ≤ cM * 2 ^ (k * ℓ) := Nat.mul_le_mul_left _ hp
        omega
      · calc S ≤ cM * 2 ^ (k * q.length) * (size tI + scPadLen tI + size q + 2) ^ cM := hS
          _ ≤ SO := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (Nat.pow_le_pow_left (by omega) _)
    -- the body
    set bB : List ℕ → ℕ := fun K => cB * ((scBL (subInst I K.toFinset)).map fun r =>
      (scLamR c' (subInst I K.toFinset) pad r *
        (size tI + scPadLen tI + size K + 2)) ^ eB).sum + cB with hbB
    have hB' : ∀ K : List ℕ, ∃ T S : ℕ, (∀ i ∈ K, i < u) →
        (scBodyM c1 cp x0).Runs ((tI, pad), K) T S (scSparse (subInst I K.toFinset)) ∧
          T ≤ bB K ∧ S ≤ bB K := by
      intro K
      by_cases hK : ∀ i ∈ K, i < u
      · obtain ⟨T, S, hr, hT, hS⟩ := hB tI K hwf hK
        exact ⟨T, S, fun _ => ⟨hr, hT, hS⟩⟩
      · exact ⟨0, 0, fun h => absurd h hK⟩
    choose tB sB hBK using hB'
    set SB := (L.map sB).sum with hSB
    have hBr : ∀ K ∈ L, (scBodyM c1 cp x0).Runs ((tI, pad), K) (tB K) SB
        (scSparse (subInst I K.toFinset)) := fun K hK =>
      ((hBK K (hLlt K hK)).1).mono le_rfl (List.le_sum_of_mem (List.mem_map_of_mem hK))
    have hc : ∀ j ≤ L.length, size ((List.range j).foldl (fun a y =>
        (fun acc (_ : ℕ) v => optMin acc v) a y
          ((fun K : List ℕ => scSparse (subInst I K.toFinset)) (L.getD y [])))
        ((fun _ : SCC => (none : Option ℕ)) (tI, pad))) ≤ I.n * I.W + 2 := by
      intro j _
      exact T_acc_size I L j
    obtain ⟨TF, SF, hFr, hTF, hSF⟩ := hF scMemM (scBodyM c1 cp x0) (fun acc _ v => optMin acc v)
      (fun _ => none) (tI, pad) u ℓ d (memSC I) tO SO SB (I.n * I.W + 2) tB
      (fun K => scSparse (subInst I K.toFinset)) hO hBr hc
    have hval : (List.range L.length).foldl (fun a y =>
        (fun acc (_ : ℕ) v => optMin acc v) a y
          ((fun K : List ℕ => scSparse (subInst I K.toFinset)) (L.getD y [])))
        ((fun _ : SCC => (none : Option ℕ)) (tI, pad)) = scAnswer I n0 := by
      have e1 := T_foldl_getD L [] (fun K => scSparse (subInst I K.toFinset)) optMin none
      have e2 : scAnswer I n0 = (scConts I).foldl (fun acc C => optMin acc (scSparse (subInst I C)))
          none := by simp only [scAnswer, hn, ite_false]
      rw [e2, ← hLmap, List.foldl_map]
      exact e1.trans (List.foldl_map ..)
    have hFr' : (contFoldM scMemM (scBodyM c1 cp x0) (fun acc _ v => optMin acc v)
        (fun _ => none)).Runs ((tI, pad), (u, ℓ, d)) TF SF (scAnswer I n0) := hval ▸ hFr
    have hcore : (scCoreM c1 cp x0 n0).Runs (tI, pad) TF (SF + 1) (scAnswer I n0) :=
      Stepped.branch_runs_inr (y := (tI, pad)) (by simp [show tI.1 = I.n from rfl, hn])
        (Stepped.mapIn_runs hFr')
    -- arithmetic
    rw [← hN] at hTF hSF
    rw [← hL] at hTF
    set Λ1 := (N + 1) * (d + 1) * 2 ^ (k * ℓ) with hΛ1def
    set Λ' := Λ1 + Λ2 with hΛ'def
    have hΛ1 : 1 ≤ Λ1 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
    have hN1 : N + 1 ≤ Λ1 := by
      rw [hΛ1def, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
    have hd1 : d + 1 ≤ Λ1 := by
      rw [hΛ1def, mul_comm (N + 1), mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
    have h2k : 2 ^ (k * ℓ) ≤ Λ1 := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    set Y := B * (Λ' * P) with hYdef
    have hgen : ∀ a ≤ B, a * Λ' ≤ Y := by
      intro a ha
      have : Λ' ≤ Λ' * P := Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul ha this
    have hYP : 16 * P ≤ Y := by
      have h1 : P ≤ Λ' * P := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 16 ≤ B := by omega
      exact Nat.mul_le_mul h2 h1
    clear_value Y
    have hY1 : 1 ≤ Y := by omega
    have hYΛ : 16 * Λ' ≤ Y := hgen 16 (by omega)
    have hYpow : ∀ j ≤ E, Y ^ j ≤ Y ^ E := fun j hj => Nat.pow_le_pow_right hY1 hj
    have hY3 : 8 * P ^ 3 ≤ Y ^ 3 := by
      calc 8 * P ^ 3 = (2 * P) ^ 3 := by ring
        _ ≤ Y ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hPP : 2 * (P * P) ≤ P ^ 3 := by
      calc 2 * (P * P) ≤ P * (P * P) := Nat.mul_le_mul_right _ hP2
        _ = P ^ 3 := by ring
    have hℓn : ℓ ≤ I.n := Nat.div_le_self _ _
    have huP : u + 1 ≤ P := by omega
    have huu : u * (u + 1) ≤ P * P := Nat.mul_le_mul (by omega) huP
    have hℓu : ℓ * (u + 1) ≤ P * P := Nat.mul_le_mul (by omega) huP
    have hnW : I.n * I.W ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
    -- the body sum
    set R := size tI + scPadLen tI + (2 * u * (u + 1) + 1) + 2 with hRdef
    have hRY : R ≤ Y ^ 3 := by
      have : 2 * u * (u + 1) = 2 * (u * (u + 1)) := by ring
      omega
    clear_value R
    have hbK : ∀ K ∈ L, bB K ≤ cB * (R * sC K.toFinset) ^ (eB + 1) + cB := by
      intro K hK
      have hQ : size tI + scPadLen tI + size K + 2 ≤ R := by have := hKsz K hK; omega
      have h1 : ((scBL (subInst I K.toFinset)).map fun r =>
          (scLamR c' (subInst I K.toFinset) pad r *
            (size tI + scPadLen tI + size K + 2)) ^ eB).sum ≤
          ((scBL (subInst I K.toFinset)).map fun r =>
          (scLamR c' (subInst I K.toFinset) pad r * R) ^ (eB + 1)).sum := by
        apply List.sum_le_sum
        intro r _
        have ha := T_one_le_scLamR c' (subInst I K.toFinset) pad r
        have hR1 : 1 ≤ R := by omega
        calc (scLamR c' (subInst I K.toFinset) pad r *
              (size tI + scPadLen tI + size K + 2)) ^ eB
            ≤ (scLamR c' (subInst I K.toFinset) pad r * R) ^ eB := by gcongr
          _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos ha hR1) (by omega)
      have h2 := T_sum_pow_le (fun r => scLamR c' (subInst I K.toFinset) pad r * R)
        (eB + 1) (by omega) (scBL (subInst I K.toFinset))
      have h3 : ((scBL (subInst I K.toFinset)).map fun r =>
          scLamR c' (subInst I K.toFinset) pad r * R).sum = R * sC K.toFinset := by
        rw [List.sum_map_mul_right, mul_comm]
      rw [h3] at h2
      show cB * _ + cB ≤ _
      have := Nat.mul_le_mul_left cB (h1.trans h2)
      omega
    have hbsum : (L.map bB).sum ≤ cB * (R * Λ2) ^ (eB + 1) + cB * N := by
      have h1 : (L.map bB).sum ≤ (L.map fun K => cB * (R * sC K.toFinset) ^ (eB + 1) + cB).sum :=
        List.sum_le_sum hbK
      have h2 : (L.map fun K => cB * (R * sC K.toFinset) ^ (eB + 1) + cB).sum =
          cB * (L.map fun K => (R * sC K.toFinset) ^ (eB + 1)).sum + cB * L.length := by
        rw [List.sum_map_add, List.sum_map_mul_left]
        simp [mul_comm]
      have h3 := T_sum_pow_le (fun K : List ℕ => R * sC K.toFinset) (eB + 1) (by omega) L
      have h4 : (L.map fun K : List ℕ => R * sC K.toFinset).sum = R * Λ2 := by
        rw [List.sum_map_mul_left, hΛ2, ← hLmap, List.map_map]
        rfl
      rw [h4] at h3
      have := Nat.mul_le_mul_left cB h3
      have := Nat.mul_le_mul_left cB hLlen
      omega
    have hRΛ : R * Λ2 ≤ Y ^ 4 := by
      calc R * Λ2 ≤ Y ^ 3 * Y := Nat.mul_le_mul hRY (by omega)
        _ = Y ^ 4 := by ring
    have hbY : (L.map bB).sum ≤ Y ^ (4 * eB + 5) + Y := by
      have h1 : cB * (R * Λ2) ^ (eB + 1) ≤ Y * (Y ^ 4) ^ (eB + 1) :=
        Nat.mul_le_mul (by
          have := hgen cB (by omega)
          have : cB ≤ cB * Λ' := Nat.le_mul_of_pos_right _ (by omega)
          omega) (Nat.pow_le_pow_left hRΛ _)
      have h2 : Y * (Y ^ 4) ^ (eB + 1) = Y ^ (4 * eB + 5) := by ring
      have h3 : cB * N ≤ Y := by
        have := hgen cB (by omega)
        have : cB * N ≤ cB * Λ' := Nat.mul_le_mul_left _ (by omega)
        omega
      omega
    have hTsum : (L.map fun K => tB K + 1).sum ≤ (L.map bB).sum + N := by
      have h1 : (L.map fun K => tB K + 1).sum ≤ (L.map fun K => bB K + 1).sum :=
        List.sum_le_sum fun K hK => by have := (hBK K (hLlt K hK)).2.1; omega
      have h2 : (L.map fun K => bB K + 1).sum = (L.map bB).sum + L.length := by
        rw [List.sum_map_add]; simp
      omega
    have hSB : SB ≤ (L.map bB).sum := List.sum_le_sum fun K hK => (hBK K (hLlt K hK)).2.2
    have hulY : u + ℓ + d + 2 ≤ Y := by omega
    have htOY : tO + 1 ≤ Y := by
      have := hgen (2 * cM + 1) (by omega)
      have : cM * 2 ^ (k * ℓ) ≤ cM * Λ' := Nat.mul_le_mul_left _ (by omega)
      have e : (2 * cM + 1) * Λ' = 2 * (cM * Λ') + Λ' := by ring
      have : cM ≤ cM * Λ' := Nat.le_mul_of_pos_right _ (by omega)
      rw [htO]
      omega
    have hN1Y : N + 1 ≤ Y := by omega
    have hcFY : cF ≤ Y := by
      have := hgen cF (by omega)
      have : cF ≤ cF * Λ' := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hT1 : cF * (N + 1) * (u + ℓ + d + 2) ^ cF * (tO + 1) ≤ Y ^ (cF + 3) := by
      calc cF * (N + 1) * (u + ℓ + d + 2) ^ cF * (tO + 1) ≤ Y * Y * Y ^ cF * Y :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hcFY hN1Y) (Nat.pow_le_pow_left hulY _)) htOY
        _ = Y ^ (cF + 3) := by ring
    refine hfinal TF (SF + 1) Λ' hΛeq (by omega) hcore ?_ ?_ <;> rw [← hYdef]
    · have := hYpow (cF + 3) (by omega)
      have := hYpow (4 * eB + 5) (by omega)
      have := hYpow 1 (by omega)
      rw [pow_one] at this
      omega
    · have hYpow1 : ∀ j ≤ E - 1, Y ^ j ≤ Y ^ (E - 1) := fun j hj => Nat.pow_le_pow_right hY1 hj
      have hYE : Y ^ E = Y * Y ^ (E - 1) := by
        rw [← pow_succ']; congr 1
      have hs1 : size (tI, pad) ≤ Y ^ 3 := by
        have e : size (tI, pad) = size tI + size pad := rfl
        rw [e, hpaddef, T_size_replicate]
        omega
      have hs2 : SO ≤ Y ^ (3 * cM + 1) := by
        have hR' : size tI + scPadLen tI + (ℓ * (u + 1) + 1) + 2 ≤ Y ^ 3 := by omega
        have h1 : cM * 2 ^ (k * ℓ) ≤ Y := by
          have := hgen cM (by omega)
          have : cM * 2 ^ (k * ℓ) ≤ cM * Λ' := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [hSO]
        calc cM * 2 ^ (k * ℓ) * (size tI + scPadLen tI + (ℓ * (u + 1) + 1) + 2) ^ cM
            ≤ Y * (Y ^ 3) ^ cM := Nat.mul_le_mul h1 (Nat.pow_le_pow_left hR' _)
          _ = Y ^ (3 * cM + 1) := by rw [← pow_mul, ← pow_succ', mul_comm]
      have hs4 : I.n * I.W + 2 ≤ Y ^ 3 := by omega
      have hs5 : (N + 1) * (u + ℓ + d + 2) ^ cF ≤ Y ^ (cF + 1) := by
        calc (N + 1) * (u + ℓ + d + 2) ^ cF ≤ Y * Y ^ cF :=
            Nat.mul_le_mul hN1Y (Nat.pow_le_pow_left hulY _)
          _ = Y ^ (cF + 1) := by rw [← pow_succ']
      have a1 := hYpow1 3 (by omega)
      have a2 := hYpow1 (3 * cM + 1) (by omega)
      have a3 := hYpow1 (4 * eB + 5) (by omega)
      have a4 := hYpow1 (cF + 1) (by omega)
      have a5 := hYpow1 1 (by omega)
      rw [pow_one] at a5
      have hin : size (tI, pad) + SO + SB + (I.n * I.W + 2) + (N + 1) * (u + ℓ + d + 2) ^ cF ≤
          6 * Y ^ (E - 1) := by omega
      have := Nat.mul_le_mul hcFY hin
      have h1 : 1 ≤ Y ^ E := Nat.one_le_pow _ _ hY1
      have e : Y * (6 * Y ^ (E - 1)) = 6 * Y ^ E := by rw [hYE]; ring
      omega

end RingCSP.Cont.SC
