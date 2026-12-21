module

public import RingCSP.ContSp.SCBodySp
public import RingCSP.ContSp.SCMemSp
public import RingCSP.ContSp.KSFold
public import RingCSP.Cont.SCTopRuns

@[expose] public section

namespace RingCSP.ContSp

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.Unif Groundwork

private theorem SCS3_size_nat_le (n : ℕ) : size n ≤ n + 1 := by
  have : n.size ≤ n := Nat.size_le.2 n.lt_two_pow_self
  simp only [size_nat]; omega

private theorem SCS3_size_list_le {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  rw [size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := h x hx; omega)
  rw [List.length_map, smul_eq_mul] at this
  omega

private theorem SCS3_size_replicate (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  rw [size_list]
  simp [List.map_replicate, List.sum_replicate]
  ring

private theorem SCS3_map_getD_range {β : Type} (l : List β) (d : β) :
    (List.range l.length).map (fun f => l.getD f d) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getElem?_eq_getElem h2]

private theorem SCS3_foldl_getD {β γ δ : Type} (l : List β) (d : β) (h : β → δ) (g : γ → δ → γ)
    (c0 : γ) : (List.range l.length).foldl (fun c f => g c (h (l.getD f d))) c0 =
      (l.map h).foldl g c0 := by
  conv_rhs => rw [← SCS3_map_getD_range l d]
  rw [List.map_map, List.foldl_map]
  rfl

private theorem SCS3_unary_fold (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit) = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih]; rfl

private theorem SCS3_pad_runs (t : SCT) :
    padLoop.Runs t (2 * scPadLen t) (2 * size t + 4 * scPadLen t + 6)
      (List.replicate (scPadLen t) ()) := by
  have h := Stepped.foldRange_runs (N := scPadLen) (M := Stepped.ofFun fun _ : SCT × ℕ => ())
    (g := fun acc _ _ => () :: acc) (c₀ := fun _ => ([] : List Unit)) (a := t)
    (fun _ => 1) (fun _ => ()) (2 * scPadLen t + 1) (size t + size (scPadLen t) + 2)
    (fun y hy => (Stepped.ofFun_runs _ (t, y)).mono le_rfl (by
      have := Nat.size_le_size hy.le
      simp only [size_prod, size_nat, size_unit]; omega))
    (fun k hk => by rw [SCS3_unary_fold, SCS3_size_replicate]; omega)
  rw [SCS3_unary_fold] at h
  refine h.mono ?_ ?_
  · simp; omega
  · have := SCS3_size_nat_le (scPadLen t); omega

private theorem SCS3_optMin_le {B : ℕ} {a b : Option ℕ} (ha : ∀ v, a = some v → v ≤ B)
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

private theorem SCS3_foldl_le {B : ℕ} {α : Type} (f : α → Option ℕ) : ∀ (L : List α) (acc : Option ℕ),
    (∀ x ∈ L, ∀ v, f x = some v → v ≤ B) → (∀ v, acc = some v → v ≤ B) →
    ∀ v, (L.foldl (fun acc x => optMin acc (f x)) acc) = some v → v ≤ B
  | [], _, _, hacc => hacc
  | x :: L, _, hf, hacc => fun v h =>
    SCS3_foldl_le f L _ (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (SCS3_optMin_le hacc (hf x (List.mem_cons_self))) v h

private theorem SCS3_size_opt_le (o : Option ℕ) (B : ℕ) (h : ∀ v, o = some v → v ≤ B) :
    size o ≤ B + 2 := by
  cases o with
  | none => simp
  | some v => have := h v rfl; have := SCS3_size_nat_le v; simp only [size_some]; omega

private theorem SCS3_scSparse_le (J : SCInst) : ∀ v, scSparse J = some v → v ≤ J.n * J.W := by
  unfold scSparse
  refine SCS3_foldl_le (fun r => lowestCoeff (scCsp J r) (J.n * J.W)) _ none ?_ (by simp)
  intro r _ v hv
  unfold lowestCoeff at hv
  have := List.mem_of_find?_eq_some hv
  have := List.mem_range.1 this
  omega

private theorem SCS3_acc_size (I : SCInst) (L : List (List ℕ)) (j : ℕ) :
    size ((List.range j).foldl (fun a y => optMin a (scSparse (subInst I (L.getD y []).toFinset)))
      none) ≤ I.n * I.W + 2 := by
  apply SCS3_size_opt_le
  refine SCS3_foldl_le (fun y => scSparse (subInst I (L.getD y []).toFinset)) _ none ?_ (by simp)
  intro y _ v hv
  have h := SCS3_scSparse_le _ v hv
  have e1 : (subInst I (L.getD y []).toFinset).n = I.n := rfl
  have e2 : (subInst I (L.getD y []).toFinset).W = I.W := rfl
  rw [e1, e2] at h
  exact h

private theorem SCS3_sum_pow_le {α : Type} (f : α → ℕ) (e : ℕ) (he : e ≠ 0) :
    ∀ l : List α, (l.map fun a => f a ^ e).sum ≤ (l.map f).sum ^ e
  | [] => by simp [he]
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    have := SCS3_sum_pow_le f e he l
    have h2 := pow_add_pow_le (Nat.zero_le (f a)) (Nat.zero_le (l.map f).sum) he
    omega

private theorem SCS3_one_le_engLam (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.one_le_ceil_iff.2 (by unfold TsqU; positivity)

private theorem SCS3_one_le_scLamR (c : ℝ) (J : SCInst) (pad : List Unit) (r : List ℕ) :
    1 ≤ scLamR c J pad r := by
  unfold scLamR; split
  · exact SCS3_one_le_engLam _ _ _
  · exact le_rfl

private theorem SCS3_size_nats (l : List ℕ) : size l ≤ 2 * (encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (encNat x).length = 2 * Nat.size x + 1 := by
      simp [encNat, Nat.size_eq_bits_len]; ring
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

private theorem SCS3_len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : 1 ≤ (encNat x).length := by simp [encNat]
    omega

private theorem SCS3_sets_le (S : List (List ℕ)) :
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

private theorem SCS3_size_tI (I : SCInst) :
    size ((I.n, I.W, I.sets, I.wt) : SCT) ≤ size I.nats := by
  have h1 := SCS3_sets_le I.sets
  have e : size ((I.n, I.W, I.sets, I.wt) : SCT) =
      size I.n + (size I.W + ((I.sets.map fun F => size F + 1).sum + 1 +
        ((I.wt.map fun x => size x + 1).sum + 1))) := rfl
  rw [e]
  simp only [SCInst.nats, size_list, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil]
  simp only [size_list] at h1
  omega

private theorem SCS3_scD_le (n k : ℕ) (hℓ : 1 ≤ scL n) :
    scD n k ≤ 4096 * n ^ 12 := by
  set s := Nat.sqrt (Nat.log 2 n) with hs
  have hℓe : scL n = n / (s + 1) := rfl
  set ℓ := scL n with hℓdef
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hℓe; simp at hℓe; omega
  have hnl : n < 2 * ℓ * (s + 1) := by
    have h1 := Nat.div_add_mod n (s + 1)
    have h2 := Nat.mod_lt n (Nat.succ_pos s)
    rw [← hℓe] at h1
    nlinarith
  set a := 6 * n / (k * ℓ) with ha
  have hak : a * (k * ℓ) ≤ 6 * n := Nat.div_mul_le_self _ _
  have hak2 : a * k < 12 * (s + 1) := by
    by_contra hc
    replace hc := not_lt.mp hc
    have : 12 * (s + 1) * ℓ ≤ a * k * ℓ := Nat.mul_le_mul_right _ hc
    nlinarith
  have hd : scD n k = (a + 1) ^ k := rfl
  rw [hd]
  have h2s : 2 ^ s ≤ n := by
    have : s ≤ Nat.log 2 n := Nat.sqrt_le_self _
    exact le_trans (Nat.pow_le_pow_right (by norm_num) this) (Nat.pow_log_le_self 2 hn0)
  calc (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    _ = 2 ^ (a * k) := by rw [← pow_mul]
    _ ≤ 2 ^ (12 * (s + 1)) := Nat.pow_le_pow_right (by norm_num) hak2.le
    _ = 4096 * (2 ^ s) ^ 12 := by rw [← pow_mul]; ring
    _ ≤ 4096 * n ^ 12 := by gcongr

private theorem SCS3_space_arith (Z E cF cM eB n0 s1 SO SB nW ul SF : ℕ) (hZ1 : 1 ≤ Z)
    (hE1 : 3 ≤ E - 1) (hE2 : 3 * cM + 1 ≤ E - 1) (hE3 : 3 * eB + 1 ≤ E - 1)
    (hE4 : 13 * cF ≤ E - 1) (hE : 1 ≤ E)
    (hs1 : s1 ≤ Z ^ 3) (hs2 : SO ≤ Z ^ (3 * cM + 1)) (hs3 : SB ≤ Z ^ (3 * eB + 1) + Z ^ 3)
    (hs4 : nW ≤ Z ^ 3) (hs5 : ul ≤ Z ^ (13 * cF)) (hcF : cF ≤ Z)
    (hSF : SF ≤ cF * (s1 + SO + SB + nW + ul)) : SF + 1 ≤ 97 * 2 ^ n0 * Z ^ E := by
  have hZpow1 : ∀ j ≤ E - 1, Z ^ j ≤ Z ^ (E - 1) := fun j hj => Nat.pow_le_pow_right hZ1 hj
  have hZE : Z ^ E = Z * Z ^ (E - 1) := by
    rw [← pow_succ']; congr 1; omega
  have a1 := hZpow1 3 hE1
  have a2 := hZpow1 _ hE2
  have a3 := hZpow1 _ hE3
  have a4 := hZpow1 _ hE4
  have hin : s1 + SO + SB + nW + ul ≤ 6 * Z ^ (E - 1) := by omega
  have := Nat.mul_le_mul hcF hin
  have e : Z * (6 * Z ^ (E - 1)) = 6 * Z ^ E := by rw [hZE]; ring
  have h1 : 1 ≤ Z ^ E := Nat.one_le_pow _ _ hZ1
  have h2 : Z ^ E ≤ 2 ^ n0 * Z ^ E := Nat.le_mul_of_pos_left _ (by positivity)
  rw [mul_assoc]
  omega

private theorem SCS3_time_arith (Y E cF eB TF T1 T2 : ℕ) (hY1 : 1 ≤ Y)
    (hE1 : cF + 3 ≤ E) (hE2 : 4 * eB + 6 ≤ E) (hE3 : 2 ≤ E)
    (h1 : T1 ≤ Y ^ (cF + 3)) (h2 : T2 ≤ Y ^ (4 * eB + 6) + Y ^ 2) (hTF : TF ≤ T1 + T2) :
    TF ≤ 98 * Y ^ E := by
  have := Nat.pow_le_pow_right hY1 hE1
  have := Nat.pow_le_pow_right hY1 hE2
  have := Nat.pow_le_pow_right hY1 hE3
  omega

set_option maxHeartbeats 800000 in
/-- **SC-S3.** `scTopM_runs` for `scTopSM`: time polynomial in `scLam²`, space polynomial (times
`2^{n0}`). -/
theorem scTopSM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ (n0 : ℕ) (I : SCInst), I.WellFormed →
      (n0 ≤ I.n → 1 ≤ scL I.n ∧ 2 * scK I * scL I.n ≤ I.n) →
      ∃ T S : ℕ, (RingCSP.ContSp.scTopSM c1 cp x0 n0).Runs (encNats I.nats) T S
          (optWord (scAnswer I n0)) ∧
        T ≤ c * (scLam c' n0 I ^ 2 * (I.n + I.W + (encNats I.nats).length + 2)) ^ e ∧
        S ≤ c * 2 ^ n0 * (I.n + I.W + (encNats I.nats).length + 2) ^ e := by
  obtain ⟨cM, hM⟩ := scMemM_runs_sp
  obtain ⟨x0, hx0, c', hc', cB, eB, hB⟩ := scBodySM_runs c1 hc1 cp
  obtain ⟨cD, hD⟩ := scDPM_runs
  obtain ⟨cF, hF⟩ := contFoldSM_runs
  set E := 4 * eB + 3 * cM + 3 * cD + 16 * cF + 40 with hE
  set B := 8 * (cF + cM + cB + cD + 2) with hBdef
  refine ⟨x0, hx0, c', hc', 100 * B ^ E, E, ?_⟩
  intro n0 I hwf hpar
  clear_value E B
  have hB16 : 16 ≤ B := by omega
  have hBF : cF ≤ B := by omega
  have hBM : cM ≤ B := by omega
  have hBB : cB ≤ B := by omega
  have hEs1 : 3 ≤ E - 1 := by omega
  have hEs2 : 3 * cM + 1 ≤ E - 1 := by omega
  have hEs3 : 3 * eB + 1 ≤ E - 1 := by omega
  have hEs4 : 13 * cF ≤ E - 1 := by omega
  have hEs5 : 1 ≤ E := by omega
  have hEt1 : cF + 3 ≤ E := by omega
  have hEt2 : 4 * eB + 6 ≤ E := by omega
  have hEt3 : 2 ≤ E := by omega
  have ht : decSC (encNats I.nats) = (I.n, I.W, I.sets, I.wt) := by
    have := decSC_enc I
    generalize decSC (encNats I.nats) = t at this ⊢
    subst this
    rfl
  set tI : SCT := (I.n, I.W, I.sets, I.wt) with htIdef
  set pad := List.replicate (scPadLen tI) () with hpaddef
  set xl := (encNats I.nats).length with hxl
  set P := I.n + I.W + xl + 2 with hP
  have hszt : size tI ≤ 2 * xl + 1 := (SCS3_size_tI I).trans (SCS3_size_nats _)
  have hm : I.m ≤ xl := by
    refine le_trans ?_ (SCS3_len_le_enc _)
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
  have hpadR := SCS3_pad_runs tI
  have hP3 : 4 * P ≤ P ^ 3 := by
    have : 2 * 2 ≤ P * P := Nat.mul_le_mul hP2 hP2
    calc 4 * P ≤ P * P * P := by nlinarith
      _ = P ^ 3 := by ring
  have hPP : 2 * (P * P) ≤ P ^ 3 := by
    calc 2 * (P * P) ≤ P * (P * P) := Nat.mul_le_mul_right _ hP2
      _ = P ^ 3 := by ring
  -- the space scale
  set Z := B * P with hZdef
  have hZP : 16 * P ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have hZ1 : 1 ≤ Z := by omega
  have hZ3 : 8 * P ^ 3 ≤ Z ^ 3 := by
    calc 8 * P ^ 3 = (2 * P) ^ 3 := by ring
      _ ≤ Z ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hZpow : ∀ j ≤ E, Z ^ j ≤ Z ^ E := fun j hj => Nat.pow_le_pow_right hZ1 hj
  have h2n0 : 1 ≤ 2 ^ n0 := Nat.one_le_two_pow
  have hfin : ∀ Tc Sc, (RingCSP.ContSp.scCoreSM c1 cp x0 n0).Runs (tI, pad) Tc Sc (scAnswer I n0) →
      (RingCSP.ContSp.scTopSM c1 cp x0 n0).Runs (encNats I.nats) (2 * scPadLen tI + 1 + Tc)
        (max (size tI + (2 * size tI + 4 * scPadLen tI + 6)) Sc + 1) (optWord (scAnswer I n0)) := by
    intro Tc Sc h
    exact Stepped.mapOut_runs (Stepped.mapIn_runs (by rw [ht]; exact Stepped.bind_runs hpadR h))
  have hfinal : ∀ Tc Sc Λ : ℕ, scLam c' n0 I = Λ → 1 ≤ Λ →
      (RingCSP.ContSp.scCoreSM c1 cp x0 n0).Runs (tI, pad) Tc Sc (scAnswer I n0) →
      Tc ≤ 98 * (B * (Λ ^ 2 * P)) ^ E → Sc ≤ 97 * 2 ^ n0 * Z ^ E →
      ∃ T S : ℕ, (RingCSP.ContSp.scTopSM c1 cp x0 n0).Runs (encNats I.nats) T S
          (optWord (scAnswer I n0)) ∧
        T ≤ 100 * B ^ E * (scLam c' n0 I ^ 2 * P) ^ E ∧
        S ≤ 100 * B ^ E * 2 ^ n0 * P ^ E := by
    intro Tc Sc Λ hΛ hΛ1 h hT hS
    refine ⟨_, _, hfin Tc Sc h, ?_, ?_⟩
    · rw [hΛ, mul_assoc, ← mul_pow]
      have hY : 8 * P ≤ B * (Λ ^ 2 * P) := by
        have : 16 * P ≤ B * (Λ ^ 2 * P) := by
          have h1 : P ≤ Λ ^ 2 * P := Nat.le_mul_of_pos_left _ (by positivity)
          have h2 : 16 ≤ B := by omega
          exact Nat.mul_le_mul h2 h1
        omega
      have hY3 : 8 * P ^ 3 ≤ (B * (Λ ^ 2 * P)) ^ 3 := by
        calc 8 * P ^ 3 = (2 * P) ^ 3 := by ring
          _ ≤ (B * (Λ ^ 2 * P)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hYE : (B * (Λ ^ 2 * P)) ^ 3 ≤ (B * (Λ ^ 2 * P)) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have e : 100 * B ^ E * 2 ^ n0 * P ^ E = 100 * (2 ^ n0 * Z ^ E) := by
        rw [hZdef, mul_pow]; ring
      rw [e]
      rw [mul_assoc] at hS
      have := hZpow 3 (by omega)
      have : Z ^ E ≤ 2 ^ n0 * Z ^ E := Nat.le_mul_of_pos_left _ (by positivity)
      have : 1 ≤ Z ^ E := Nat.one_le_pow _ _ hZ1
      omega
  by_cases hn : I.n < n0
  · -- small `n`: the DP
    have hΛv : scLam c' n0 I = 2 ^ I.n := by simp only [scLam, hn, ite_true]
    obtain ⟨TD, SD, hDr, hTD, hSD⟩ := hD tI hwf
    have hans : scAnswer I n0 = scDP I := by simp only [scAnswer, hn, ite_true]
    have hcore : (RingCSP.ContSp.scCoreSM c1 cp x0 n0).Runs (tI, pad) TD (SD + 1)
        (scAnswer I n0) := by
      rw [hans]
      exact Stepped.branch_runs_inl (x := (tI, pad)) (by simp [show tI.1 = I.n from rfl, hn]) hDr
    refine hfinal TD (SD + 1) (2 ^ I.n) hΛv Nat.one_le_two_pow hcore ?_ ?_
    · have hY1 : 1 ≤ B * ((2 ^ I.n) ^ 2 * P) :=
        Nat.mul_pos (by omega) (Nat.mul_pos (by positivity) (by omega))
      have h2 : 2 ^ I.n ≤ (2 ^ I.n) ^ 2 * P := by
        have : 2 ^ I.n ≤ (2 ^ I.n) ^ 2 := Nat.le_self_pow (by norm_num) _
        exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
      have h1 : cD * 2 ^ I.n + cD ≤ B * ((2 ^ I.n) ^ 2 * P) := by
        have h3 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
        have h4 : cD * 2 ^ I.n ≤ cD * ((2 ^ I.n) ^ 2 * P) := Nat.mul_le_mul_left _ h2
        have h5 : 2 * cD ≤ B := by omega
        have h6 : 2 * cD * ((2 ^ I.n) ^ 2 * P) ≤ B * ((2 ^ I.n) ^ 2 * P) :=
          Nat.mul_le_mul_right _ h5
        have h7 : cD ≤ cD * ((2 ^ I.n) ^ 2 * P) := Nat.le_mul_of_pos_right _ (by omega)
        have e : 2 * cD * ((2 ^ I.n) ^ 2 * P) = cD * ((2 ^ I.n) ^ 2 * P) + cD * ((2 ^ I.n) ^ 2 * P) := by ring
        omega
      have hYE : B * ((2 ^ I.n) ^ 2 * P) ≤ (B * ((2 ^ I.n) ^ 2 * P)) ^ E :=
        Nat.le_self_pow (by omega) _
      have : TD ≤ cD * 2 ^ I.n + cD := hTD
      omega
    · have h2n : 2 ^ I.n ≤ 2 ^ n0 := Nat.pow_le_pow_right (by norm_num) hn.le
      have hR : size tI + scPadLen tI + 2 ≤ Z ^ 3 := by omega
      have hcD : cD ≤ Z := by
        have : cD ≤ B := by omega
        exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : SD ≤ 2 ^ n0 * (Z * (Z ^ 3) ^ cD) := by
        have e : tI.1 = I.n := rfl
        rw [e] at hSD
        calc SD ≤ cD * 2 ^ I.n * (size tI + scPadLen tI + 2) ^ cD := hSD
          _ ≤ Z * 2 ^ n0 * (Z ^ 3) ^ cD := by gcongr
          _ = 2 ^ n0 * (Z * (Z ^ 3) ^ cD) := by ring
      have h3 : Z * (Z ^ 3) ^ cD ≤ Z ^ E := by
        rw [← pow_mul, ← pow_succ']
        exact Nat.pow_le_pow_right hZ1 (by omega)
      have h4 := Nat.mul_le_mul_left (2 ^ n0) h3
      have h5 : 1 ≤ 2 ^ n0 * Z ^ E := Nat.mul_pos (by positivity) (Nat.one_le_pow _ _ hZ1)
      rw [mul_assoc]
      omega
  · -- large `n`: containers, one at a time
    have hn' : n0 ≤ I.n := by omega
    obtain ⟨hℓ, hkℓ⟩ := hpar hn'
    set u := I.m with hu
    set ℓ := scL I.n with hℓdef
    set k := scK I with hk
    set d := scD I.n k with hd
    set N := (dfsList u ℓ (memSC I)).length with hN
    set sC : Finset ℕ → ℕ := fun C => ((scBL (subInst I C)).map fun r =>
      scLamR c' (subInst I C) pad r).sum with hsC
    set Λ2 := ((scConts I).map sC).sum with hΛ2
    have hΛeq : scLam c' n0 I = (N + 1) * (d + 1) * 2 ^ (k * ℓ) + Λ2 := by
      simp only [scLam, hn, ite_false]; rfl
    have hdc := memSC_downClosed I
    have hLmap : (contsL u ℓ d ((dfsList u ℓ (memSC I)).map sortL)).map List.toFinset =
        scConts I := contsL_dfs u ℓ d (memSC I) hdc hℓ
    have hCsub : ∀ K ∈ scConts I, ∀ i ∈ K, i < u := by
      intro K hK i hi
      rw [← hLmap] at hK
      obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hK
      exact contsL_lt u ℓ d _ L' hL' i (List.mem_toFinset.1 hi)
    have hClen : (scConts I).length ≤ N := by
      show (contsSpec u ℓ d (memSC I)).length ≤ N
      unfold contsSpec; rw [List.length_map]; exact List.length_filter_le _ _
    -- the oracle
    set tO := cM * 2 ^ (k * ℓ) + cM with htO
    set SO := cM * (size tI + scPadLen tI + (ℓ * (u + 1) + 1) + 2) ^ cM with hSO
    have hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) →
        scMemM.Runs ((tI, pad), q) tO SO (memSC I q.toFinset) := by
      intro q hq hqu
      obtain ⟨T, S, hr, hT, hS⟩ := hM tI q hwf hqu
      have e : memOracle (toSC tI) q.toFinset = memSC I q.toFinset := memOracle_eq I _
      rw [e] at hr
      have hp : 2 ^ (k * q.length) ≤ 2 ^ (k * ℓ) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hq)
      have hsq : size q ≤ ℓ * (u + 1) + 1 := by
        have := SCS3_size_list_le q u (fun y hy => (SCS3_size_nat_le y).trans (hqu y hy))
        have : q.length * (u + 1) ≤ ℓ * (u + 1) := Nat.mul_le_mul_right _ hq
        omega
      refine hr.mono ?_ ?_
      · have : T ≤ cM * 2 ^ (k * q.length) + cM := hT
        have : cM * 2 ^ (k * q.length) ≤ cM * 2 ^ (k * ℓ) := Nat.mul_le_mul_left _ hp
        omega
      · calc S ≤ cM * (size tI + scPadLen tI + size q + 2) ^ cM := hS
          _ ≤ SO := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    -- the body
    set R := size tI + scPadLen tI + (u * (u + 1) + 1) + 2 with hRdef
    set tB : Finset ℕ → ℕ := fun K => cB * ((scBL (subInst I K)).map fun r =>
      (scLamR c' (subInst I K) pad r * R) ^ eB).sum + cB with htB
    set SB := cB * R ^ eB + (I.n * I.W + 2) with hSB
    have hBr : ∀ K ∈ contsSpec u ℓ d (memSC I), ∀ L : List ℕ, L.Nodup → L.toFinset = K →
        (RingCSP.ContSp.scBodySM c1 cp x0).Runs ((tI, pad), L) (tB K) SB
          (scSparse (subInst I K)) := by
      intro K hK L hnd hLK
      have hLu : ∀ i ∈ L, i < u := fun i hi =>
        hCsub K hK i (hLK ▸ List.mem_toFinset.2 hi)
      obtain ⟨T, S, hr, hT, hS⟩ := hB tI L hwf hLu
      rw [hLK] at hr hT
      have hlen : L.length ≤ u := by
        rw [← List.toFinset_card_of_nodup hnd]
        calc L.toFinset.card ≤ (Finset.range u).card :=
              Finset.card_le_card (fun i hi => Finset.mem_range.2 (hLu i (List.mem_toFinset.1 hi)))
          _ = u := Finset.card_range u
      have hszL : size L ≤ u * (u + 1) + 1 :=
        size_list_le' L u u hlen (fun x hx => size_nat_le (hLu x hx))
      have hY : size tI + scPadLen tI + size L + 2 ≤ R := by omega
      refine hr.mono ?_ ?_
      · refine hT.trans ?_
        show _ ≤ cB * _ + cB
        gcongr with r hr'
        exact List.sum_le_sum fun r _ => Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hY) _
      · have := Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hY eB)
        omega
    have hBsz : ∀ K ∈ contsSpec u ℓ d (memSC I), size (scSparse (subInst I K)) ≤ SB := by
      intro K _
      have := SCS3_size_opt_le (scSparse (subInst I K)) (I.n * I.W)
        (SCS3_scSparse_le (subInst I K))
      omega
    have hc : ∀ l, l <+: contsSpec u ℓ d (memSC I) →
        size (l.foldl (fun a K => optMin a (scSparse (subInst I K))) (none : Option ℕ)) ≤
          I.n * I.W + 2 := by
      intro l _
      apply SCS3_size_opt_le
      refine SCS3_foldl_le (fun K => scSparse (subInst I K)) l none ?_ (by simp)
      intro K _ v hv
      exact SCS3_scSparse_le (subInst I K) v hv
    obtain ⟨TF, SF, hFr, hTF, hSF⟩ := hF scMemM (RingCSP.ContSp.scBodySM c1 cp x0) optMin
      (fun _ => none) (tI, pad) u ℓ d (memSC I) tO SO SB (I.n * I.W + 2) tB
      (fun K => scSparse (subInst I K)) hℓ hdc hO hBr hBsz hc
    have hval : contFoldSpec u ℓ d (memSC I) (fun K => scSparse (subInst I K)) optMin
        ((fun _ : SCC => (none : Option ℕ)) (tI, pad)) = scAnswer I n0 := by
      rw [scAnswer, ite_eq_right_of_eq_false _ _ (eq_false hn)]; rfl
    rw [hval] at hFr
    have hcore : (RingCSP.ContSp.scCoreSM c1 cp x0 n0).Runs (tI, pad) TF (SF + 1)
        (scAnswer I n0) :=
      Stepped.branch_runs_inr (y := (tI, pad)) (by simp [show tI.1 = I.n from rfl, hn])
        (Stepped.mapIn_runs hFr)
    -- arithmetic
    have hcs : contsSpec u ℓ d (memSC I) = scConts I := rfl
    rw [hcs] at hTF
    rw [← hN] at hTF
    set Λ1 := (N + 1) * (d + 1) * 2 ^ (k * ℓ) with hΛ1def
    set Λ' := Λ1 + Λ2 with hΛ'def
    have hΛ1 : 1 ≤ Λ1 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by positivity)
    have hN1 : N + 1 ≤ Λ1 := by
      rw [hΛ1def, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
    have hd1 : d + 1 ≤ Λ1 := by
      rw [hΛ1def, mul_comm (N + 1), mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
    have h2k : 2 ^ (k * ℓ) ≤ Λ1 := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    have hΛsq : Λ' ≤ Λ' ^ 2 := Nat.le_self_pow (by norm_num) _
    have hN2 : (N + 1) ^ 2 ≤ Λ' ^ 2 := Nat.pow_le_pow_left (by omega) 2
    set Y := B * (Λ' ^ 2 * P) with hYdef
    have hgen : ∀ a ≤ B, a * Λ' ≤ Y := by
      intro a ha
      have : Λ' ≤ Λ' ^ 2 * P := hΛsq.trans (Nat.le_mul_of_pos_right _ (by omega))
      exact Nat.mul_le_mul ha this
    have hgen2 : Λ' ^ 2 ≤ Y :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hYP : 16 * P ≤ Y :=
      Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
    clear_value Y
    have hY1 : 1 ≤ Y := by omega
    have hYΛ : 16 * Λ' ≤ Y := hgen 16 (by omega)
    have hYpow : ∀ j ≤ E, Y ^ j ≤ Y ^ E := fun j hj => Nat.pow_le_pow_right hY1 hj
    have hY3 : 8 * P ^ 3 ≤ Y ^ 3 := by
      calc 8 * P ^ 3 = (2 * P) ^ 3 := by ring
        _ ≤ Y ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hℓn : ℓ ≤ I.n := Nat.div_le_self _ _
    have huP : u + 1 ≤ P := by omega
    have huu : u * (u + 1) ≤ P * P := Nat.mul_le_mul (by omega) huP
    have hℓu : ℓ * (u + 1) ≤ P * P := Nat.mul_le_mul (by omega) huP
    have hnW : I.n * I.W ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
    have hRP : R ≤ 8 * P ^ 3 := by omega
    have hR1 : 1 ≤ R := by omega
    -- the body sum
    have hbK : ∀ K ∈ scConts I, tB K ≤ cB * (R * sC K) ^ (eB + 1) + cB := by
      intro K _
      have h1 : ((scBL (subInst I K)).map fun r =>
          (scLamR c' (subInst I K) pad r * R) ^ eB).sum ≤
          ((scBL (subInst I K)).map fun r =>
          (scLamR c' (subInst I K) pad r * R) ^ (eB + 1)).sum := by
        apply List.sum_le_sum
        intro r _
        have ha := SCS3_one_le_scLamR c' (subInst I K) pad r
        exact Nat.pow_le_pow_right (Nat.mul_pos ha hR1) (by omega)
      have h2 := SCS3_sum_pow_le (fun r => scLamR c' (subInst I K) pad r * R)
        (eB + 1) (by omega) (scBL (subInst I K))
      have h3 : ((scBL (subInst I K)).map fun r =>
          scLamR c' (subInst I K) pad r * R).sum = R * sC K := by
        rw [List.sum_map_mul_right, mul_comm]
      rw [h3] at h2
      show cB * _ + cB ≤ _
      have := Nat.mul_le_mul_left cB (h1.trans h2)
      omega
    have hbsum : ((scConts I).map fun K => tB K + 1).sum ≤
        cB * (R * Λ2) ^ (eB + 1) + (cB + 1) * N := by
      have h1 : ((scConts I).map fun K => tB K + 1).sum ≤
          ((scConts I).map fun K => cB * (R * sC K) ^ (eB + 1) + (cB + 1)).sum :=
        List.sum_le_sum fun K hK => by have := hbK K hK; omega
      have h2 : ((scConts I).map fun K => cB * (R * sC K) ^ (eB + 1) + (cB + 1)).sum =
          cB * ((scConts I).map fun K => (R * sC K) ^ (eB + 1)).sum +
            (cB + 1) * (scConts I).length := by
        rw [List.sum_map_add, List.sum_map_mul_left]
        simp [mul_comm]
      have h3 := SCS3_sum_pow_le (fun K => R * sC K) (eB + 1) (by omega) (scConts I)
      have h4 : ((scConts I).map fun K => R * sC K).sum = R * Λ2 := by
        rw [List.sum_map_mul_left]
      rw [h4] at h3
      have := Nat.mul_le_mul_left cB h3
      have := Nat.mul_le_mul_left (cB + 1) hClen
      omega
    have hRY : R ≤ Y ^ 3 := by omega
    have hRΛ : R * Λ2 ≤ Y ^ 4 := by
      calc R * Λ2 ≤ Y ^ 3 * Y := Nat.mul_le_mul hRY (by omega)
        _ = Y ^ 4 := by ring
    have hle : ∀ a ≤ B, a ≤ Y := by
      intro a ha
      have := hgen a ha
      have : a ≤ a * Λ' := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hcBY := hle cB hBB
    have hcFY := hle cF hBF
    have hbY : ((scConts I).map fun K => tB K + 1).sum ≤ Y ^ (4 * eB + 5) + Y := by
      have h1 : cB * (R * Λ2) ^ (eB + 1) ≤ Y * (Y ^ 4) ^ (eB + 1) :=
        Nat.mul_le_mul hcBY (Nat.pow_le_pow_left hRΛ _)
      have h2 : Y * (Y ^ 4) ^ (eB + 1) = Y ^ (4 * eB + 5) := by ring
      have h3 : (cB + 1) * N ≤ Y := by
        have := hgen (cB + 1) (by omega)
        have : (cB + 1) * N ≤ (cB + 1) * Λ' := Nat.mul_le_mul_left _ (by omega)
        omega
      omega
    have hulY : u + ℓ + d + 2 ≤ Y := by omega
    have htOY : tO + 1 ≤ Y := by
      have := hgen (2 * cM + 1) (by omega)
      have : cM * 2 ^ (k * ℓ) ≤ cM * Λ' := Nat.mul_le_mul_left _ (by omega)
      have e : (2 * cM + 1) * Λ' = 2 * (cM * Λ') + Λ' := by ring
      have : cM ≤ cM * Λ' := Nat.le_mul_of_pos_right _ (by omega)
      rw [htO]
      omega
    have hT1 : cF * (N + 1) ^ 2 * (u + ℓ + d + 2) ^ cF * (tO + 1) ≤ Y ^ (cF + 3) := by
      calc cF * (N + 1) ^ 2 * (u + ℓ + d + 2) ^ cF * (tO + 1) ≤ Y * Y * Y ^ cF * Y :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hcFY (hN2.trans hgen2))
            (Nat.pow_le_pow_left hulY _)) htOY
        _ = Y ^ (cF + 3) := by ring
    have hT2 : cF * ((scConts I).map fun K => tB K + 1).sum ≤ Y ^ (4 * eB + 6) + Y ^ 2 := by
      have := Nat.mul_le_mul hcFY hbY
      have e : Y * (Y ^ (4 * eB + 5) + Y) = Y ^ (4 * eB + 6) + Y ^ 2 := by ring
      omega
    refine hfinal TF (SF + 1) Λ' hΛeq (by omega) hcore ?_ ?_
    · rw [← hYdef]
      exact SCS3_time_arith Y E cF eB TF _ _ hY1 hEt1 hEt2 hEt3 hT1 hT2 hTF
    · have hdP : d ≤ 4096 * P ^ 12 :=
        (SCS3_scD_le I.n k hℓ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hZ12 : 4096 * P ^ 12 ≤ Z ^ 12 := by
        calc 4096 * P ^ 12 = (2 * P) ^ 12 := by ring
          _ ≤ Z ^ 12 := Nat.pow_le_pow_left (by omega) _
      have hulZ : u + ℓ + d + 2 ≤ Z ^ 13 := by
        have : Z ^ 13 = Z * Z ^ 12 := by ring
        have : 2 * Z ^ 12 ≤ Z * Z ^ 12 := Nat.mul_le_mul_right _ (by omega)
        have : Z ≤ Z ^ 12 := Nat.le_self_pow (by norm_num) _
        omega
      have hleZ : ∀ a ≤ B, a ≤ Z := fun a ha => ha.trans (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by norm_num) hP2))
      have hs1 : size (tI, pad) ≤ Z ^ 3 := by
        have e : size (tI, pad) = size tI + size pad := rfl
        rw [e, hpaddef, SCS3_size_replicate]
        omega
      have hs2 : SO ≤ Z ^ (3 * cM + 1) := by
        have hR' : size tI + scPadLen tI + (ℓ * (u + 1) + 1) + 2 ≤ Z ^ 3 := by omega
        calc SO ≤ Z * (Z ^ 3) ^ cM := Nat.mul_le_mul (hleZ cM hBM) (Nat.pow_le_pow_left hR' _)
          _ = Z ^ (3 * cM + 1) := by rw [← pow_mul, ← pow_succ']
      have hs3 : SB ≤ Z ^ (3 * eB + 1) + Z ^ 3 := by
        have hR' : R ≤ Z ^ 3 := by omega
        suffices cB * R ^ eB ≤ Z ^ (3 * eB + 1) by omega
        calc cB * R ^ eB ≤ Z * (Z ^ 3) ^ eB := Nat.mul_le_mul (hleZ cB hBB) (Nat.pow_le_pow_left hR' _)
          _ = Z ^ (3 * eB + 1) := by rw [← pow_mul, ← pow_succ']
      have hs4 : I.n * I.W + 2 ≤ Z ^ 3 := by omega
      have hs5 : (u + ℓ + d + 2) ^ cF ≤ Z ^ (13 * cF) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left hulZ _
      exact SCS3_space_arith Z E cF cM eB n0 _ _ _ _ _ SF hZ1 hEs1 hEs2 hEs3
        hEs4 hEs5 hs1 hs2 hs3 hs4 hs5 (hleZ cF hBF) hSF

end RingCSP.ContSp
