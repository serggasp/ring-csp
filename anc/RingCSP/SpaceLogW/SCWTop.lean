module

public import RingCSP.SpaceLogW.SCWMem
public import RingCSP.SpaceLogW.SCWBody
public import RingCSP.ContSp.KSFold
public import RingCSP.Cont.SCTopRuns

@[expose] public section

namespace RingCSP.SpaceLogW

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp RingCSP.WFree RingCSP.Unif Groundwork

private theorem SCWTop_size_nat_le (n : ℕ) : size n ≤ n + 1 := by
  have : n.size ≤ n := Nat.size_le.2 n.lt_two_pow_self
  simp only [size_nat]; omega

private theorem SCWTop_size_list_le {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  rw [size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := h x hx; omega)
  rw [List.length_map, smul_eq_mul] at this
  omega

private theorem SCWTop_size_replicate (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  rw [size_list]
  simp [List.map_replicate, List.sum_replicate]
  ring

private theorem SCWTop_map_getD_range {β : Type} (l : List β) (d : β) :
    (List.range l.length).map (fun f => l.getD f d) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getElem?_eq_getElem h2]

private theorem SCWTop_foldl_getD {β γ δ : Type} (l : List β) (d : β) (h : β → δ) (g : γ → δ → γ)
    (c0 : γ) : (List.range l.length).foldl (fun c f => g c (h (l.getD f d))) c0 =
      (l.map h).foldl g c0 := by
  conv_rhs => rw [← SCWTop_map_getD_range l d]
  rw [List.map_map, List.foldl_map]
  rfl

private theorem SCWTop_unary_fold (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit) = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih]; rfl

private theorem SCWTop_pad_runs (t : SCT) :
    scwPadLoop.Runs t (2 * scwPadLen t) (2 * size t + 4 * scwPadLen t + 6)
      (List.replicate (scwPadLen t) ()) := by
  have h := Stepped.foldRange_runs (N := scwPadLen) (M := Stepped.ofFun fun _ : SCT × ℕ => ())
    (g := fun acc _ _ => () :: acc) (c₀ := fun _ => ([] : List Unit)) (a := t)
    (fun _ => 1) (fun _ => ()) (2 * scwPadLen t + 1) (size t + size (scwPadLen t) + 2)
    (fun y hy => (Stepped.ofFun_runs _ (t, y)).mono le_rfl (by
      have := Nat.size_le_size hy.le
      simp only [size_prod, size_nat, size_unit]; omega))
    (fun k hk => by rw [SCWTop_unary_fold, SCWTop_size_replicate]; omega)
  rw [SCWTop_unary_fold] at h
  refine h.mono ?_ ?_
  · simp; omega
  · have := SCWTop_size_nat_le (scwPadLen t); omega

private theorem SCWTop_optMin_le {B : ℕ} {a b : Option ℕ} (ha : ∀ v, a = some v → v ≤ B)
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

private theorem SCWTop_foldl_le {B : ℕ} {α : Type} (f : α → Option ℕ) : ∀ (L : List α) (acc : Option ℕ),
    (∀ x ∈ L, ∀ v, f x = some v → v ≤ B) → (∀ v, acc = some v → v ≤ B) →
    ∀ v, (L.foldl (fun acc x => optMin acc (f x)) acc) = some v → v ≤ B
  | [], _, _, hacc => hacc
  | x :: L, _, hf, hacc => fun v h =>
    SCWTop_foldl_le f L _ (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (SCWTop_optMin_le hacc (hf x (List.mem_cons_self))) v h

private theorem SCWTop_size_opt_le (o : Option ℕ) (B : ℕ) (h : ∀ v, o = some v → v ≤ B) :
    size o ≤ B + 2 := by
  cases o with
  | none => simp
  | some v => have := h v rfl; have := SCWTop_size_nat_le v; simp only [size_some]; omega

private theorem SCWTop_scSparse_le (J : SCInst) : ∀ v, scSparse J = some v → v ≤ J.n * J.W := by
  unfold scSparse
  refine SCWTop_foldl_le (fun r => lowestCoeff (scCsp J r) (J.n * J.W)) _ none ?_ (by simp)
  intro r _ v hv
  unfold lowestCoeff at hv
  have := List.mem_of_find?_eq_some hv
  have := List.mem_range.1 this
  omega

private theorem SCWTop_acc_size (I : SCInst) (L : List (List ℕ)) (j : ℕ) :
    size ((List.range j).foldl (fun a y => optMin a (scSparse (subInst I (L.getD y []).toFinset)))
      none) ≤ I.n * I.W + 2 := by
  apply SCWTop_size_opt_le
  refine SCWTop_foldl_le (fun y => scSparse (subInst I (L.getD y []).toFinset)) _ none ?_ (by simp)
  intro y _ v hv
  have h := SCWTop_scSparse_le _ v hv
  have e1 : (subInst I (L.getD y []).toFinset).n = I.n := rfl
  have e2 : (subInst I (L.getD y []).toFinset).W = I.W := rfl
  rw [e1, e2] at h
  exact h

private theorem SCWTop_sum_pow_le {α : Type} (f : α → ℕ) (e : ℕ) (he : e ≠ 0) :
    ∀ l : List α, (l.map fun a => f a ^ e).sum ≤ (l.map f).sum ^ e
  | [] => by simp [he]
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    have := SCWTop_sum_pow_le f e he l
    have h2 := pow_add_pow_le (Nat.zero_le (f a)) (Nat.zero_le (l.map f).sum) he
    omega

private theorem SCWTop_one_le_engLam (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.one_le_ceil_iff.2 (by unfold TsqU; positivity)

private theorem SCWTop_one_le_scLamR (c : ℝ) (J : SCInst) (pad : List Unit) (r : List ℕ) :
    1 ≤ scLamR c J pad r := by
  unfold scLamR; split
  · exact SCWTop_one_le_engLam _ _ _
  · exact le_rfl

private theorem SCWTop_size_nats (l : List ℕ) : size l ≤ 2 * (encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (encNat x).length = 2 * Nat.size x + 1 := by
      simp [encNat, Nat.size_eq_bits_len]; ring
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

private theorem SCWTop_len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : 1 ≤ (encNat x).length := by simp [encNat]
    omega

private theorem SCWTop_sets_le (S : List (List ℕ)) :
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

private theorem SCWTop_size_tI (I : SCInst) :
    size ((I.n, I.W, I.sets, I.wt) : SCT) ≤ size I.nats := by
  have h1 := SCWTop_sets_le I.sets
  have e : size ((I.n, I.W, I.sets, I.wt) : SCT) =
      size I.n + (size I.W + ((I.sets.map fun F => size F + 1).sum + 1 +
        ((I.wt.map fun x => size x + 1).sum + 1))) := rfl
  rw [e]
  simp only [SCInst.nats, size_list, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil]
  simp only [size_list] at h1
  omega

private theorem SCWTop_scD_le (n k : ℕ) (hℓ : 1 ≤ scL n) :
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

private theorem SCWTop_space_arith (Z E cF cM eB n0 s1 SO SB nW ul SF : ℕ) (hZ1 : 1 ≤ Z)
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

private theorem SCWTop_time_arith (Y E cF eB TF T1 T2 : ℕ) (hY1 : 1 ≤ Y)
    (hE1 : cF + 3 ≤ E) (hE2 : 4 * eB + 6 ≤ E) (hE3 : 2 ≤ E)
    (h1 : T1 ≤ Y ^ (cF + 3)) (h2 : T2 ≤ Y ^ (4 * eB + 6) + Y ^ 2) (hTF : TF ≤ T1 + T2) :
    TF ≤ 98 * Y ^ E := by
  have := Nat.pow_le_pow_right hY1 hE1
  have := Nat.pow_le_pow_right hY1 hE2
  have := Nat.pow_le_pow_right hY1 hE3
  omega

private theorem SCWTop_dp_optMin_le {B : ℕ} {a b : Option ℕ} (ha : ∀ v, a = some v → v ≤ B)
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

private theorem SCWTop_dp_foldl_le {B : ℕ} {α : Type} (f : α → Option ℕ) : ∀ (L : List α) (acc : Option ℕ),
    (∀ x ∈ L, ∀ v, f x = some v → v ≤ B) → (∀ v, acc = some v → v ≤ B) →
    ∀ v, (L.foldl (fun acc x => optMin acc (f x)) acc) = some v → v ≤ B
  | [], _, _, hacc => hacc
  | x :: L, _, hf, hacc => fun v h =>
    SCWTop_dp_foldl_le f L _ (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      (SCWTop_dp_optMin_le hacc (hf x (List.mem_cons_self))) v h

private theorem SCWTop_dp_wt_le (I : SCInst) (hw : ∀ w ∈ I.wt, w ≤ I.W) (i : ℕ) : I.wtOf i ≤ I.W := by
  unfold SCInst.wtOf
  rw [List.getD_eq_getElem?_getD]
  cases h : I.wt[i]? with
  | none => simp
  | some w =>
    simp only [Option.getD_some]
    exact hw w (List.mem_of_getElem? h)

/-- A DP entry at `X` is at most `X * W`. -/
private theorem SCWTop_dp_step_le (I : SCInst) (hw : ∀ w ∈ I.wt, w ≤ I.W) (tab : List (Option ℕ))
    (htab : ∀ X v, tab.getD X none = some v → v ≤ X * I.W) (X : ℕ) :
    ∀ v, dpStep I tab X = some v → v ≤ X * I.W := by
  intro v h
  unfold dpStep at h
  split_ifs at h with hX
  · obtain rfl := Option.some.inj h
    simp [hX]
  · apply SCWTop_dp_foldl_le _ _ none _ (by simp) v h
    intro i hi w hw'
    simp only [List.mem_filter, decide_eq_true_eq, ne_eq] at hi
    obtain ⟨-, hy⟩ := hi
    have hy1 : 1 ≤ X &&& setMask (I.setOf i) := Nat.one_le_iff_ne_zero.mpr hy
    have hyX : X &&& setMask (I.setOf i) ≤ X := Nat.and_le_left
    generalize hq : tab.getD (X - (X &&& setMask (I.setOf i))) none = o at hw'
    cases o with
    | none => simp at hw'
    | some u =>
      simp only [Option.map_some, Option.some.injEq] at hw'
      subst hw'
      have hu := htab _ u hq
      have hwt := SCWTop_dp_wt_le I hw i
      obtain ⟨k, rfl⟩ : ∃ k, X = k + 1 := ⟨X - 1, by omega⟩
      have h2 : k + 1 - (k + 1 &&& setMask (I.setOf i)) ≤ k := by omega
      have h3 : (k + 1 - (k + 1 &&& setMask (I.setOf i))) * I.W ≤ k * I.W :=
        Nat.mul_le_mul_right _ h2
      have h4 : (k + 1) * I.W = k * I.W + I.W := by ring
      linarith

private theorem SCWTop_dp_table (I : SCInst) (hw : ∀ w ∈ I.wt, w ≤ I.W) : ∀ k : ℕ,
    ((List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) []).length = k ∧
    ∀ X v, ((List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) []).getD X none = some v →
      v ≤ X * I.W
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hl, hI⟩ := SCWTop_dp_table I hw k
    rw [List.range_succ, List.foldl_concat]
    refine ⟨by rw [List.length_append, hl]; simp, ?_⟩
    intro X v h
    rcases lt_trichotomy X k with hXk | rfl | hXk
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact hXk)] at h
      exact hI X v h
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self, List.getD_cons_zero] at h
      exact SCWTop_dp_step_le I hw _ hI X v h
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl] at h
      obtain ⟨j, hj⟩ : ∃ j, X - k = j + 1 := ⟨X - k - 1, by omega⟩
      rw [hj] at h
      simp at h

private theorem SCWTop_dp_size (I : SCInst) (hw : ∀ w ∈ I.wt, w ≤ I.W) (k : ℕ) (hk : k ≤ 2 ^ I.n) :
    size ((List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) []) ≤
      2 ^ I.n * (I.n + I.W.size + 3) + 1 := by
  obtain ⟨hl, hI⟩ := SCWTop_dp_table I hw k
  set L := (List.range k).foldl (fun tab X => tab ++ [dpStep I tab X]) [] with hLdef
  change (L.map fun x => size x + 1).sum + 1 ≤ _
  have hB : ∀ x ∈ L, size x + 1 ≤ I.n + I.W.size + 3 := by
    intro x hx
    obtain ⟨X, hX, rfl⟩ := List.mem_iff_getElem.1 hx
    have hgetD : L.getD X none = L[X] := by
      rw [List.getD_eq_getElem]
    cases hxv : L[X] with
    | none => change 1 + 1 ≤ _; omega
    | some v =>
      have hv := hI X v (by rw [hgetD, hxv])
      have hXk : X < 2 ^ I.n := by omega
      have hmul : X * I.W ≤ 2 ^ I.n * I.W := Nat.mul_le_mul_right _ hXk.le
      have hsz1 : v.size ≤ (2 ^ I.n * I.W).size := Nat.size_le_size (le_trans hv hmul)
      have hsz2 : (2 ^ I.n * I.W).size ≤ I.n + I.W.size := by
        apply Nat.size_le.2
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)
      change size v + 1 + 1 ≤ _
      change v.size + 1 + 1 + 1 ≤ _
      omega
  calc (L.map fun x => size x + 1).sum + 1 ≤ L.length • (I.n + I.W.size + 3) + 1 := by
        apply Nat.add_le_add_right
        have hsum := List.sum_le_length_nsmul (L.map fun x => size x + 1) (I.n + I.W.size + 3)
          (by
            intro b hb
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
            exact hB x hx)
        rw [List.length_map] at hsum
        exact hsum
    _ = L.length * (I.n + I.W.size + 3) + 1 := by rw [smul_eq_mul]
    _ ≤ 2 ^ I.n * (I.n + I.W.size + 3) + 1 := by
        rw [hl]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1

private theorem SCWTop_dp_getLastD (L : List (Option ℕ)) (k : ℕ) (hk : L.length = k + 1) :
    L.getLastD none = L.getD k none := by
  have hne : L ≠ [] := by intro h; simp [h] at hk
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hk]
  simp [List.getD_eq_getElem?_getD]

/-- `scDPM_runs` with a unary pad of any length `L ≥ n`. -/
private theorem SCWTop_scDPM_runs : ∃ c : ℕ, ∀ (t : SCT) (L : ℕ), (toSC t).WellFormed → t.1 ≤ L →
    ∃ T S : ℕ, scDPM.Runs (t, List.replicate L ()) T S (scDP (toSC t)) ∧
      T ≤ c * 2 ^ t.1 + c ∧ S ≤ c * 2 ^ t.1 * (size t + L + 2) ^ c := by
  refine ⟨30, fun t L hwf hpad => ?_⟩
  have hsets := hwf.2.1
  have hw : ∀ w ∈ (toSC t).wt, w ≤ (toSC t).W := hwf.2.2
  have hsz1 : size t = size t.1 + size t.2 := size_prod t
  have hsz2 : size t.2 = size t.2.1 + size t.2.2 := size_prod t.2
  have hszW : size t.2.1 = t.2.1.size + 1 := size_nat t.2.1
  have hszW' : t.2.1.size ≤ size t := by omega
  have hsz0 : size t.1 = t.1.size + 1 := size_nat t.1
  have hszA : size (t, List.replicate L ()) ≤ 2 * (size t + L + 2) := by
    have hpadsz : size (List.replicate L ()) = 2 * L + 1 := by
      change (List.map (fun x => size x + 1) (List.replicate L ())).sum + 1 = _
      simp [List.map_replicate, List.sum_replicate]
      ring
    have e : size (t, List.replicate L ()) = size t + size (List.replicate L ()) :=
      size_prod _
    rw [e, hpadsz]
    omega
  have hN : scDPN (t, List.replicate L ()) = 2 ^ t.1 := by
    unfold scDPN
    rw [if_pos (by simp only [List.length_replicate]; exact hpad)]
  have hguard : ∀ F ∈ t.2.2.1, ∀ u ∈ F, u ≤ (List.replicate L ()).length := by
    intro F hF u hu
    rw [List.length_replicate]
    have := hsets F hF u hu
    have hu' : u < t.1 := this
    omega
  have hdp : ∀ tab X, dpStepP (t, List.replicate L ()) tab X = dpStep (toSC t) tab X := by
    intro tab X
    unfold dpStepP
    rw [if_pos hguard]
  have hfoldEq : ∀ k, (List.range k).foldl
      (fun c y => c ++ [dpStepP (t, List.replicate L ()) c y]) [] =
      (List.range k).foldl (fun tab X => tab ++ [dpStep (toSC t) tab X]) [] := by
    intro k
    simp only [hdp]
  have hSc : ∀ k ≤ scDPN (t, List.replicate L ()),
      size ((List.range k).foldl
        (fun c y => c ++ [dpStepP (t, List.replicate L ()) c y]) [])
        ≤ 2 ^ t.1 * (t.1 + t.2.1.size + 3) + 1 := by
    intro k hk
    rw [hN] at hk
    rw [hfoldEq k]
    exact SCWTop_dp_size (toSC t) hw k hk
  have hM : ∀ y < scDPN (t, List.replicate L ()),
      (Stepped.ofFun fun p : SCC × ℕ => p.1).Runs
        ((t, List.replicate L ()), y) 1
        (size (t, List.replicate L ()) + 2 ^ t.1 + 5)
        (t, List.replicate L ()) := by
    intro y hy
    rw [hN] at hy
    have hy1 : y.size ≤ y := Nat.size_le.2 Nat.lt_two_pow_self
    have hy2 : size y = y.size + 1 := size_nat y
    refine Stepped.Runs.mono (Stepped.ofFun_runs (fun p : SCC × ℕ => p.1)
      ((t, List.replicate L ()), y)) le_rfl ?_
    change max (size (t, List.replicate L ()) + size y)
        (size (t, List.replicate L ())) + 1 ≤ _
    omega
  have hR := Stepped.foldRange_runs (N := scDPN)
    (M := Stepped.ofFun fun p : SCC × ℕ => p.1)
    (g := fun tab X c => tab ++ [dpStepP c tab X])
    (c₀ := fun _ => ([] : List (Option ℕ)))
    (a := (t, List.replicate L ())) (t := fun _ => 1)
    (v := fun _ => (t, List.replicate L ()))
    (2 ^ t.1 * (t.1 + t.2.1.size + 3) + 1)
    (size (t, List.replicate L ()) + 2 ^ t.1 + 5) hM hSc
  have key : scDP (toSC t) = ((List.range (scDPN (t, List.replicate L ()))).foldl
      (fun c y => c ++ [dpStepP (t, List.replicate L ()) c y]) []).getLastD none := by
    rw [hN, hfoldEq, SCWTop_dp_getLastD _ (2 ^ t.1 - 1)]
    · rfl
    · rw [(SCWTop_dp_table (toSC t) hw (2 ^ t.1)).1]
      have : 0 < 2 ^ t.1 := by positivity
      omega
  refine ⟨∑ _y ∈ range (scDPN (t, List.replicate L ())), (1 + 1),
    size (t, List.replicate L ()) + size (scDPN (t, List.replicate L ()))
      + ((2 ^ t.1 * (t.1 + t.2.1.size + 3) + 1) + (size (t, List.replicate L ()) + 2 ^ t.1 + 5))
      + 1, ?_, ?_, ?_⟩
  · unfold scDPM
    rw [key]
    exact Stepped.mapOut_runs hR
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, hN]
    omega
  · rw [hN]
    have hq : 1 ≤ 2 ^ t.1 := Nat.one_le_two_pow
    have h2n : (2 ^ t.1).size ≤ 2 ^ t.1 := Nat.size_le.2 Nat.lt_two_pow_self
    have hsN : size (2 ^ t.1) = (2 ^ t.1).size + 1 := size_nat _
    have hPq : size t + L + 2 ≤ 2 ^ t.1 * (size t + L + 2) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have hS1 : 2 ^ t.1 * (t.1 + t.2.1.size + 3) ≤
        2 ^ t.1 * (2 * (size t + L + 2) + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    have hqP : 2 ^ t.1 ≤ 2 ^ t.1 * (size t + L + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hPP : size t + L + 2 ≤ (size t + L + 2) ^ 30 :=
      Nat.le_self_pow (by norm_num) _
    have hqPP : 2 ^ t.1 * (size t + L + 2) ≤
        2 ^ t.1 * (size t + L + 2) ^ 30 := Nat.mul_le_mul_left _ hPP
    linarith [hszA, h2n, hsN, hS1, hqP, hqPP, hq, hPq]

/-- An `Option ℕ` bounded by `n W` has size logarithmic in `n` and `W`. -/
private theorem SCWTop_size_opt_log (o : Option ℕ) (n W : ℕ) (h : ∀ v, o = some v → v ≤ n * W) :
    size o ≤ n.size + W.size + 2 := by
  cases o with
  | none => simp
  | some v =>
    have hv := h v rfl
    have h1 : v.size ≤ (n * W).size := Nat.size_le_size hv
    have h2 : (n * W).size ≤ n.size + W.size := by
      apply Nat.size_le.2
      rw [pow_add]
      exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
    simp only [size_some, size_nat]
    omega

private theorem SCWTop_body_term (x A R Y : ℕ) (hx : 1 ≤ x) (hY : Y ≤ R) :
    (x + 1) * (A + 1) * Y ≤ x * (2 * (A + 1) * R) := by
  have h1 : (x + 1) * (A + 1) ≤ x * (2 * (A + 1)) := by nlinarith
  calc (x + 1) * (A + 1) * Y ≤ x * (2 * (A + 1)) * R := Nat.mul_le_mul h1 hY
    _ = x * (2 * (A + 1) * R) := by ring

set_option maxHeartbeats 1600000 in
/-- **C6.** The W-free machine of `thm:setcover`: the optimum, time polynomial in `n + W + |input|`
times the old measure, space `c 2^{n0} (n + |input| + 2)^e`. -/
theorem scTopW_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ (n0 : ℕ) (I : SCInst), I.WellFormed →
      (n0 ≤ I.n → 1 ≤ scL I.n ∧ 2 * scK I * scL I.n ≤ I.n) →
      ∃ T S : ℕ, (scTopW c1 cp x0 n0).Runs (encNats I.nats) T S (optWord (scAnswer I n0)) ∧
        T ≤ c * ((scLam c' n0 I + 1) ^ 2 * (I.n + I.W + (encNats I.nats).length + 2)) ^ e ∧
        S ≤ c * 2 ^ n0 * (I.n + (encNats I.nats).length + 2) ^ e := by
  obtain ⟨cM, hM⟩ := memWM_runs
  obtain ⟨x0, hx0, c', hc', cB, eB, hB⟩ := scBodyW_runs c1 hc1 cp
  obtain ⟨cD, hD⟩ := SCWTop_scDPM_runs
  obtain ⟨cF, hF⟩ := contFoldSM_runs
  set E := 6 * eB + 3 * cM + 3 * cD + 16 * cF + 60 with hE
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
  have ht : decSC (encNats I.nats) = (I.n, I.W, I.sets, I.wt) := by
    have := decSC_enc I
    generalize decSC (encNats I.nats) = t at this ⊢
    subst this
    rfl
  set tI : SCT := (I.n, I.W, I.sets, I.wt) with htIdef
  set pad := List.replicate (scwPadLen tI) () with hpaddef
  set xl := (encNats I.nats).length with hxl
  set P := I.n + I.W + xl + 2 with hP
  set P' := I.n + xl + 2 with hP'
  have hszt : size tI ≤ 2 * xl + 1 := (SCWTop_size_tI I).trans (SCWTop_size_nats _)
  have hm : I.m ≤ xl := by
    refine le_trans ?_ (SCWTop_len_le_enc _)
    have h1 : I.sets.length ≤ ((I.sets.map fun F => F.length :: F).flatten).length := by
      rw [List.length_flatten, List.map_map]
      have := List.length_le_sum_of_one_le ((I.sets.map (List.length ∘ fun F => F.length :: F)))
        (by intro x hx; simp at hx; obtain ⟨a, -, rfl⟩ := hx; simp)
      simpa using this
    simp only [SCInst.nats, SCInst.m, List.length_append, List.length_cons, List.length_nil]
    omega
  have hP2 : 2 ≤ P := by omega
  have hP'2 : 2 ≤ P' := by omega
  have hP'P : P' ≤ P := by omega
  have hpadP : scwPadLen tI ≤ P' ^ 2 := by
    have e : scwPadLen tI = (I.n + 1) * (I.m + 1) := rfl
    rw [e, sq]
    have h1 : I.n + 1 ≤ P' := by omega
    have h2 : I.m + 1 ≤ P' := by omega
    exact Nat.mul_le_mul h1 h2
  have hnpad : I.n ≤ scwPadLen tI := by
    have e : scwPadLen tI = (I.n + 1) * (I.m + 1) := rfl
    rw [e]; nlinarith
  have hpadlen : pad.length = scwPadLen tI := List.length_replicate
  have hpadR := SCWTop_pad_runs tI
  have hP3 : 4 * P' ≤ P' ^ 3 := by
    have : 2 * 2 ≤ P' * P' := Nat.mul_le_mul hP'2 hP'2
    calc 4 * P' ≤ P' * P' * P' := by nlinarith
      _ = P' ^ 3 := by ring
  have hPP : 2 * (P' * P') ≤ P' ^ 3 := by
    calc 2 * (P' * P') ≤ P' * (P' * P') := Nat.mul_le_mul_right _ hP'2
      _ = P' ^ 3 := by ring
  have hsq' : P' ^ 2 = P' * P' := sq P'
  -- the space scale
  set Z := B * P' with hZdef
  have hZP : 16 * P' ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have hZ1 : 1 ≤ Z := by omega
  have hZ3 : 8 * P' ^ 3 ≤ Z ^ 3 := by
    calc 8 * P' ^ 3 = (2 * P') ^ 3 := by ring
      _ ≤ Z ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hZpow : ∀ j ≤ E, Z ^ j ≤ Z ^ E := fun j hj => Nat.pow_le_pow_right hZ1 hj
  have h2n0 : 1 ≤ 2 ^ n0 := Nat.one_le_two_pow
  have hfin : ∀ Tc Sc, (scCoreW c1 cp x0 n0).Runs (tI, pad) Tc Sc (scAnswer I n0) →
      (scTopW c1 cp x0 n0).Runs (encNats I.nats) (2 * scwPadLen tI + 1 + Tc)
        (max (size tI + (2 * size tI + 4 * scwPadLen tI + 6)) Sc + 1)
        (optWord (scAnswer I n0)) := by
    intro Tc Sc h
    exact Stepped.mapOut_runs (Stepped.mapIn_runs (by rw [ht]; exact Stepped.bind_runs hpadR h))
  have hfinal : ∀ Tc Sc Λ : ℕ, scLam c' n0 I = Λ → 1 ≤ Λ →
      (scCoreW c1 cp x0 n0).Runs (tI, pad) Tc Sc (scAnswer I n0) →
      Tc ≤ 98 * (B * (Λ ^ 2 * P)) ^ E → Sc ≤ 97 * 2 ^ n0 * Z ^ E →
      ∃ T S : ℕ, (scTopW c1 cp x0 n0).Runs (encNats I.nats) T S (optWord (scAnswer I n0)) ∧
        T ≤ 100 * B ^ E * ((scLam c' n0 I + 1) ^ 2 * P) ^ E ∧
        S ≤ 100 * B ^ E * 2 ^ n0 * P' ^ E := by
    intro Tc Sc Λ hΛ hΛ1 h hT hS
    refine ⟨_, _, hfin Tc Sc h, ?_, ?_⟩
    · rw [hΛ, mul_assoc, ← mul_pow]
      have hmono : (B * (Λ ^ 2 * P)) ^ E ≤ (B * ((Λ + 1) ^ 2 * P)) ^ E :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (by omega) 2))) _
      have hY : 8 * P ≤ B * (Λ ^ 2 * P) := by
        have : 16 * P ≤ B * (Λ ^ 2 * P) := by
          have h1 : P ≤ Λ ^ 2 * P := Nat.le_mul_of_pos_left _ (by positivity)
          exact Nat.mul_le_mul hB16 h1
        omega
      have hY3 : 8 * P ^ 3 ≤ (B * (Λ ^ 2 * P)) ^ 3 := by
        calc 8 * P ^ 3 = (2 * P) ^ 3 := by ring
          _ ≤ (B * (Λ ^ 2 * P)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hYE : (B * (Λ ^ 2 * P)) ^ 3 ≤ (B * (Λ ^ 2 * P)) ^ E :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hP'3 : P' ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hP'P 3
      omega
    · have e : 100 * B ^ E * 2 ^ n0 * P' ^ E = 100 * (2 ^ n0 * Z ^ E) := by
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
    obtain ⟨TD, SD, hDr, hTD, hSD⟩ := hD tI (scwPadLen tI) hwf hnpad
    have hans : scAnswer I n0 = scDP I := by simp only [scAnswer, hn, ite_true]
    have hcore : (scCoreW c1 cp x0 n0).Runs (tI, pad) TD (SD + 1) (scAnswer I n0) := by
      rw [hans]
      exact Stepped.branch_runs_inl (x := (tI, pad)) (by simp [show tI.1 = I.n from rfl, hn]) hDr
    refine hfinal TD (SD + 1) (2 ^ I.n) hΛv Nat.one_le_two_pow hcore ?_ ?_
    · have h2 : 2 ^ I.n ≤ (2 ^ I.n) ^ 2 * P := by
        have : 2 ^ I.n ≤ (2 ^ I.n) ^ 2 := Nat.le_self_pow (by norm_num) _
        exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
      have h1 : cD * 2 ^ I.n + cD ≤ B * ((2 ^ I.n) ^ 2 * P) := by
        have h4 : cD * 2 ^ I.n ≤ cD * ((2 ^ I.n) ^ 2 * P) := Nat.mul_le_mul_left _ h2
        have h5 : 2 * cD ≤ B := by omega
        have h6 : 2 * cD * ((2 ^ I.n) ^ 2 * P) ≤ B * ((2 ^ I.n) ^ 2 * P) :=
          Nat.mul_le_mul_right _ h5
        have h7 : cD ≤ cD * ((2 ^ I.n) ^ 2 * P) := Nat.le_mul_of_pos_right _ (by positivity)
        have e : 2 * cD * ((2 ^ I.n) ^ 2 * P) =
            cD * ((2 ^ I.n) ^ 2 * P) + cD * ((2 ^ I.n) ^ 2 * P) := by ring
        omega
      have hYE : B * ((2 ^ I.n) ^ 2 * P) ≤ (B * ((2 ^ I.n) ^ 2 * P)) ^ E :=
        Nat.le_self_pow (by omega) _
      have : TD ≤ cD * 2 ^ I.n + cD := hTD
      omega
    · have h2n : 2 ^ I.n ≤ 2 ^ n0 := Nat.pow_le_pow_right (by norm_num) hn.le
      have hR : size tI + scwPadLen tI + 2 ≤ Z ^ 3 := by omega
      have hcD : cD ≤ Z := by
        have : cD ≤ B := by omega
        exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : SD ≤ 2 ^ n0 * (Z * (Z ^ 3) ^ cD) := by
        have e : tI.1 = I.n := rfl
        rw [e] at hSD
        calc SD ≤ cD * 2 ^ I.n * (size tI + scwPadLen tI + 2) ^ cD := hSD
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
    set pad0 := List.replicate (scPadLen tI) () with hpad0
    set sC : Finset ℕ → ℕ := fun C => ((scBL (subInst I C)).map fun r =>
      scLamR c' (subInst I C) pad0 r).sum with hsC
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
    set tO := cM * (u + 2) ^ 4 * (I.W + 2) ^ 4 * 2 ^ (k * ℓ) + cM with htO
    set SO := cM * (size tI + scwPadLen tI + (ℓ * (u + 1) + 1) + 2) ^ cM with hSO
    have hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) →
        memWM.Runs ((tI, pad), q) tO SO (memSC I q.toFinset) := by
      intro q hq hqu
      obtain ⟨T, S, hr, hT, hS⟩ := hM tI pad q hwf hqu
      have e : memOracle (toSC tI) q.toFinset = memSC I q.toFinset := memOracle_eq I _
      rw [e] at hr
      have hp : 2 ^ (k * q.length) ≤ 2 ^ (k * ℓ) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hq)
      have hsq : size q ≤ ℓ * (u + 1) + 1 := by
        have := SCWTop_size_list_le q u (fun y hy => (SCWTop_size_nat_le y).trans (hqu y hy))
        have : q.length * (u + 1) ≤ ℓ * (u + 1) := Nat.mul_le_mul_right _ hq
        omega
      refine hr.mono ?_ ?_
      · have : T ≤ cM * (u + 2) ^ 4 * (I.W + 2) ^ 4 * 2 ^ (k * q.length) + cM := hT
        have : cM * (u + 2) ^ 4 * (I.W + 2) ^ 4 * 2 ^ (k * q.length) ≤
            cM * (u + 2) ^ 4 * (I.W + 2) ^ 4 * 2 ^ (k * ℓ) := Nat.mul_le_mul_left _ hp
        omega
      · calc S ≤ cM * (size tI + pad.length + size q + 2) ^ cM := hS
          _ ≤ SO := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    -- the body
    set R := size tI + scwPadLen tI + (u * (u + 1) + 1) + 2 with hRdef
    set R' := 2 * (I.n * I.W + 1) * R with hR'def
    set tB : Finset ℕ → ℕ := fun K => cB * ((scBL (subInst I K)).map fun r =>
      (scLamR c' (subInst I K) pad0 r * R') ^ eB).sum + cB with htB
    set SB := cB * R ^ eB + (I.n.size + I.W.size + 2) with hSB
    have hBr : ∀ K ∈ contsSpec u ℓ d (memSC I), ∀ L : List ℕ, L.Nodup → L.toFinset = K →
        (scBodyW c1 cp x0).Runs ((tI, pad), L) (tB K) SB (scSparse (subInst I K)) := by
      intro K hK L hnd hLK
      have hLu : ∀ i ∈ L, i < u := fun i hi =>
        hCsub K hK i (hLK ▸ List.mem_toFinset.2 hi)
      obtain ⟨T, S, hr, hT, hS⟩ := hB tI pad L hwf hLu (by rw [hpadlen]; exact hnpad)
      rw [hLK] at hr hT
      have hlen : L.length ≤ u := by
        rw [← List.toFinset_card_of_nodup hnd]
        calc L.toFinset.card ≤ (Finset.range u).card :=
              Finset.card_le_card (fun i hi => Finset.mem_range.2 (hLu i (List.mem_toFinset.1 hi)))
          _ = u := Finset.card_range u
      have hszL : size L ≤ u * (u + 1) + 1 :=
        size_list_le' L u u hlen (fun x hx => size_nat_le (hLu x hx))
      have hY : size tI + pad.length + size L + 2 ≤ R := by omega
      refine hr.mono ?_ ?_
      · refine hT.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (List.sum_le_sum
          fun r _ => Nat.pow_le_pow_left (SCWTop_body_term _ _ _ _
            (SCWTop_one_le_scLamR c' (subInst I K) pad0 r) hY) _)) _)
      · have := Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hY eB)
        omega
    have hBsz : ∀ K ∈ contsSpec u ℓ d (memSC I), size (scSparse (subInst I K)) ≤ SB := by
      intro K _
      have := SCWTop_size_opt_log (scSparse (subInst I K)) I.n I.W
        (SCWTop_scSparse_le (subInst I K))
      omega
    have hc : ∀ l, l <+: contsSpec u ℓ d (memSC I) →
        size (l.foldl (fun a K => optMin a (scSparse (subInst I K))) (none : Option ℕ)) ≤
          I.n.size + I.W.size + 2 := by
      intro l _
      apply SCWTop_size_opt_log
      refine SCWTop_foldl_le (fun K => scSparse (subInst I K)) l none ?_ (by simp)
      intro K _ v hv
      exact SCWTop_scSparse_le (subInst I K) v hv
    obtain ⟨TF, SF, hFr, hTF, hSF⟩ := hF memWM (scBodyW c1 cp x0) optMin
      (fun _ => none) (tI, pad) u ℓ d (memSC I) tO SO SB (I.n.size + I.W.size + 2) tB
      (fun K => scSparse (subInst I K)) hℓ hdc hO hBr hBsz hc
    have hval : contFoldSpec u ℓ d (memSC I) (fun K => scSparse (subInst I K)) optMin
        ((fun _ : SCC => (none : Option ℕ)) (tI, pad)) = scAnswer I n0 := by
      rw [scAnswer, ite_eq_right_of_eq_false _ _ (eq_false hn)]; rfl
    rw [hval] at hFr
    have hcore : (scCoreW c1 cp x0 n0).Runs (tI, pad) TF (SF + 1) (scAnswer I n0) :=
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
    have hP2Y : P ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hP3Y : 8 * P ^ 3 ≤ Y ^ 3 := by
      calc 8 * P ^ 3 = (2 * P) ^ 3 := by ring
        _ ≤ Y ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hℓn : ℓ ≤ I.n := Nat.div_le_self _ _
    have huP : u + 1 ≤ P' := by omega
    have huu : u * (u + 1) ≤ P' * P' := Nat.mul_le_mul (by omega) huP
    have hℓu : ℓ * (u + 1) ≤ P' * P' := Nat.mul_le_mul (by omega) huP
    have hRP' : R ≤ 8 * P' ^ 3 := by omega
    have hRP : R ≤ 8 * P ^ 3 := hRP'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP'P 3))
    have hR1 : 1 ≤ R := by omega
    have hnW : I.n * I.W + 1 ≤ P ^ 2 := by
      have h1 : I.n + 1 ≤ P := by omega
      have h2 : I.W + 1 ≤ P := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have e : (I.n + 1) * (I.W + 1) = I.n * I.W + I.n + I.W + 1 := by ring
      rw [sq]; omega
    have hR'1 : 1 ≤ R' := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) hR1
    have hR'Y : R' ≤ Y ^ 5 := by
      have h1 : R' ≤ 2 * P ^ 2 * (8 * P ^ 3) := by
        rw [hR'def]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hnW) hRP
      have h2 : 2 * P ^ 2 * (8 * P ^ 3) = 16 * P ^ 5 := by ring
      have h3 : (16 * P) ^ 5 ≤ Y ^ 5 := Nat.pow_le_pow_left hYP 5
      have h4 : (16 * P) ^ 5 = 16 ^ 5 * P ^ 5 := by ring
      omega
    -- the body sum
    have hbK : ∀ K ∈ scConts I, tB K ≤ cB * (R' * sC K) ^ (eB + 1) + cB := by
      intro K _
      have h1 : ((scBL (subInst I K)).map fun r =>
          (scLamR c' (subInst I K) pad0 r * R') ^ eB).sum ≤
          ((scBL (subInst I K)).map fun r =>
          (scLamR c' (subInst I K) pad0 r * R') ^ (eB + 1)).sum := by
        apply List.sum_le_sum
        intro r _
        have ha := SCWTop_one_le_scLamR c' (subInst I K) pad0 r
        exact Nat.pow_le_pow_right (Nat.mul_pos ha hR'1) (by omega)
      have h2 := SCWTop_sum_pow_le (fun r => scLamR c' (subInst I K) pad0 r * R')
        (eB + 1) (by omega) (scBL (subInst I K))
      have h3 : ((scBL (subInst I K)).map fun r =>
          scLamR c' (subInst I K) pad0 r * R').sum = R' * sC K := by
        rw [List.sum_map_mul_right, mul_comm]
      rw [h3] at h2
      show cB * _ + cB ≤ _
      have := Nat.mul_le_mul_left cB (h1.trans h2)
      omega
    have hbsum : ((scConts I).map fun K => tB K + 1).sum ≤
        cB * (R' * Λ2) ^ (eB + 1) + (cB + 1) * N := by
      have h1 : ((scConts I).map fun K => tB K + 1).sum ≤
          ((scConts I).map fun K => cB * (R' * sC K) ^ (eB + 1) + (cB + 1)).sum :=
        List.sum_le_sum fun K hK => by have := hbK K hK; omega
      have h2 : ((scConts I).map fun K => cB * (R' * sC K) ^ (eB + 1) + (cB + 1)).sum =
          cB * ((scConts I).map fun K => (R' * sC K) ^ (eB + 1)).sum +
            (cB + 1) * (scConts I).length := by
        rw [List.sum_map_add, List.sum_map_mul_left]
        simp [mul_comm]
      have h3 := SCWTop_sum_pow_le (fun K => R' * sC K) (eB + 1) (by omega) (scConts I)
      have h4 : ((scConts I).map fun K => R' * sC K).sum = R' * Λ2 := by
        rw [List.sum_map_mul_left]
      rw [h4] at h3
      have := Nat.mul_le_mul_left cB h3
      have := Nat.mul_le_mul_left (cB + 1) hClen
      omega
    have hRΛ : R' * Λ2 ≤ Y ^ 6 := by
      calc R' * Λ2 ≤ Y ^ 5 * Y := Nat.mul_le_mul hR'Y (by omega)
        _ = Y ^ 6 := by ring
    have hle : ∀ a ≤ B, a ≤ Y := by
      intro a ha
      have := hgen a ha
      have : a ≤ a * Λ' := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hcBY := hle cB hBB
    have hcFY := hle cF hBF
    have hbY : ((scConts I).map fun K => tB K + 1).sum ≤ Y ^ (6 * eB + 7) + Y := by
      have h1 : cB * (R' * Λ2) ^ (eB + 1) ≤ Y * (Y ^ 6) ^ (eB + 1) :=
        Nat.mul_le_mul hcBY (Nat.pow_le_pow_left hRΛ _)
      have h2 : Y * (Y ^ 6) ^ (eB + 1) = Y ^ (6 * eB + 7) := by ring
      have h3 : (cB + 1) * N ≤ Y := by
        have := hgen (cB + 1) (by omega)
        have : (cB + 1) * N ≤ (cB + 1) * Λ' := Nat.mul_le_mul_left _ (by omega)
        omega
      omega
    have hulY : u + ℓ + d + 2 ≤ Y := by omega
    have htOY : tO + 1 ≤ Y ^ 9 := by
      have hu2 : u + 2 ≤ P := by omega
      have hW2 : I.W + 2 ≤ P := by omega
      have h8 : (u + 2) ^ 4 * (I.W + 2) ^ 4 ≤ P ^ 8 := by
        calc (u + 2) ^ 4 * (I.W + 2) ^ 4 ≤ P ^ 4 * P ^ 4 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hu2 _) (Nat.pow_le_pow_left hW2 _)
          _ = P ^ 8 := by ring
      have hP8 : P ^ 8 ≤ Y ^ 8 := Nat.pow_le_pow_left (by omega) 8
      have hP81 : 1 ≤ P ^ 8 := Nat.one_le_pow _ _ (by omega)
      have hg := hgen (2 * cM + 1) (by omega)
      have hA : cM * 2 ^ (k * ℓ) ≤ cM * Λ' := Nat.mul_le_mul_left _ (by omega)
      have hcl : cM ≤ cM * Λ' := Nat.le_mul_of_pos_right _ (by omega)
      have hX : tO + 1 ≤ (2 * cM + 1) * Λ' * P ^ 8 := by
        have e1 : tO = cM * 2 ^ (k * ℓ) * ((u + 2) ^ 4 * (I.W + 2) ^ 4) + cM := by
          rw [htO]; ring
        have e2 : (2 * cM + 1) * Λ' * P ^ 8 = 2 * (cM * Λ' * P ^ 8) + Λ' * P ^ 8 := by ring
        have f1 : cM * 2 ^ (k * ℓ) * ((u + 2) ^ 4 * (I.W + 2) ^ 4) ≤ cM * Λ' * P ^ 8 :=
          Nat.mul_le_mul hA h8
        have f2 : cM ≤ cM * Λ' * P ^ 8 := hcl.trans (Nat.le_mul_of_pos_right _ (by omega))
        have f3 : 1 ≤ Λ' * P ^ 8 := Nat.mul_pos (by omega) (by omega)
        omega
      calc tO + 1 ≤ (2 * cM + 1) * Λ' * P ^ 8 := hX
        _ ≤ Y * Y ^ 8 := Nat.mul_le_mul hg hP8
        _ = Y ^ 9 := by ring
    have hT1 : cF * (N + 1) ^ 2 * (u + ℓ + d + 2) ^ cF * (tO + 1) ≤ Y ^ (cF + 11) := by
      calc cF * (N + 1) ^ 2 * (u + ℓ + d + 2) ^ cF * (tO + 1) ≤ Y * Y * Y ^ cF * Y ^ 9 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hcFY (hN2.trans hgen2))
            (Nat.pow_le_pow_left hulY _)) htOY
        _ = Y ^ (cF + 11) := by ring
    have hT2 : cF * ((scConts I).map fun K => tB K + 1).sum ≤ Y ^ (6 * eB + 8) + Y ^ 2 := by
      have := Nat.mul_le_mul hcFY hbY
      have e : Y * (Y ^ (6 * eB + 7) + Y) = Y ^ (6 * eB + 8) + Y ^ 2 := by ring
      omega
    refine hfinal TF (SF + 1) Λ' hΛeq (by omega) hcore ?_ ?_
    · rw [← hYdef]
      have := hYpow (cF + 11) (by omega)
      have := hYpow (6 * eB + 8) (by omega)
      have := hYpow 2 (by omega)
      omega
    · have hdP : d ≤ 4096 * P' ^ 12 :=
        (SCWTop_scD_le I.n k hℓ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hZ12 : 4096 * P' ^ 12 ≤ Z ^ 12 := by
        calc 4096 * P' ^ 12 = (2 * P') ^ 12 := by ring
          _ ≤ Z ^ 12 := Nat.pow_le_pow_left (by omega) _
      have hulZ : u + ℓ + d + 2 ≤ Z ^ 13 := by
        have : Z ^ 13 = Z * Z ^ 12 := by ring
        have : 2 * Z ^ 12 ≤ Z * Z ^ 12 := Nat.mul_le_mul_right _ (by omega)
        have : Z ≤ Z ^ 12 := Nat.le_self_pow (by norm_num) _
        omega
      have hleZ : ∀ a ≤ B, a ≤ Z := fun a ha =>
        ha.trans (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by norm_num) hP'2))
      have hs1 : size (tI, pad) ≤ Z ^ 3 := by
        have e : size (tI, pad) = size tI + size pad := rfl
        rw [e, hpaddef, SCWTop_size_replicate]
        omega
      have hs2 : SO ≤ Z ^ (3 * cM + 1) := by
        have hR' : size tI + scwPadLen tI + (ℓ * (u + 1) + 1) + 2 ≤ Z ^ 3 := by omega
        calc SO ≤ Z * (Z ^ 3) ^ cM := Nat.mul_le_mul (hleZ cM hBM) (Nat.pow_le_pow_left hR' _)
          _ = Z ^ (3 * cM + 1) := by rw [← pow_mul, ← pow_succ']
      have hnsz : I.n.size ≤ I.n := Nat.size_le.2 I.n.lt_two_pow_self
      have hWsz : I.W.size ≤ size tI := by
        have h1 : size tI = size I.n + (size I.W + size (I.sets, I.wt)) := rfl
        have h2 : size I.W = I.W.size + 1 := size_nat _
        omega
      have hs4 : I.n.size + I.W.size + 2 ≤ Z ^ 3 := by omega
      have hs3 : SB ≤ Z ^ (3 * eB + 1) + Z ^ 3 := by
        have hR' : R ≤ Z ^ 3 := by omega
        suffices cB * R ^ eB ≤ Z ^ (3 * eB + 1) by omega
        calc cB * R ^ eB ≤ Z * (Z ^ 3) ^ eB :=
              Nat.mul_le_mul (hleZ cB hBB) (Nat.pow_le_pow_left hR' _)
          _ = Z ^ (3 * eB + 1) := by rw [← pow_mul, ← pow_succ']
      have hs5 : (u + ℓ + d + 2) ^ cF ≤ Z ^ (13 * cF) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left hulZ _
      exact SCWTop_space_arith Z E cF cM eB n0 _ _ _ _ _ SF hZ1 hEs1 hEs2 hEs3
        hEs4 hEs5 hs1 hs2 hs3 hs4 hs5 (hleZ cF hBF) hSF

end RingCSP.SpaceLogW
