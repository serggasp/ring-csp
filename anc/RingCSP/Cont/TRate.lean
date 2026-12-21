module

public import RingCSP.Cont.TVars
public import RingCSP.Cont.TArity
public import RingCSP.Cont.ELarge

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

namespace TRate

theorem length_flatMap_range {α : Type} (g : ℕ → List α) (L : ℕ) (hg : ∀ i, (g i).length = L)
    (n : ℕ) : ((List.range n).flatMap g).length = n * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hg]
    ring

theorem getD_flatMap_range {α : Type} (g : ℕ → List α) (L : ℕ) (hg : ∀ i, (g i).length = L)
    (n i j : ℕ) (hi : i < n) (hj : j < L) (d : α) :
    ((List.range n).flatMap g).getD (i * L + j) d = (g i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen := length_flatMap_range g L hg n
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith), hlen]
      congr 1
      omega

theorem nodup_flatMap' {α β : Type} (l : List α) (f : α → List β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup) (hd : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ b ∈ f x, b ∉ f y) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a b ha hb hab
  exact List.disjoint_left.2 fun c hc hc' => hd a ha b hb (fun h => by
    subst h; exact (hab rfl).elim) c hc hc'

theorem mem_bList (δ z : ℕ) (b : ℕ × ℕ × ℕ) : b ∈ bList δ z ↔ b.1 < δ ∧ b.2.1 < z ∧ b.2.2 < z := by
  obtain ⟨l, p, q⟩ := b
  simp [bList]

theorem bList_getD' (δ z ℓ p q : ℕ) (hℓ : ℓ < δ) (hp : p < z) (hq : q < z) :
    (bList δ z).length = δ * z * z ∧ (bList δ z).getD (bIdx z ℓ p q) (0, 0, 0) = (ℓ, p, q) := by
  have hg' : ∀ ℓ' : ℕ, ∀ p' : ℕ, ((List.range z).map fun q' => (ℓ', p', q')).length = z :=
    fun _ _ => by simp
  have hg : ∀ ℓ' : ℕ, ((List.range z).flatMap fun p' => (List.range z).map fun q' =>
      (ℓ', p', q')).length = z * z := fun ℓ' => by
    rw [length_flatMap_range _ z (fun p' => hg' ℓ' p') z]
  have hbl : bList δ z = (List.range δ).flatMap fun ℓ' => (List.range z).flatMap fun p' =>
      (List.range z).map fun q' => (ℓ', p', q') := rfl
  refine ⟨?_, ?_⟩
  · rw [hbl, length_flatMap_range _ (z * z) hg δ, mul_assoc]
  · have hidx : bIdx z ℓ p q = ℓ * (z * z) + (p * z + q) := by unfold bIdx; ring
    have hj : p * z + q < z * z := by nlinarith
    have hA := getD_flatMap_range (fun ℓ' => (List.range z).flatMap fun p' =>
      (List.range z).map fun q' => (ℓ', p', q')) (z * z) hg δ ℓ (p * z + q) hℓ hj (0, 0, 0)
    have hB := getD_flatMap_range (fun p' => (List.range z).map fun q' => (ℓ, p', q')) z
      (fun p' => hg' ℓ p') z p q hp hq (0, 0, 0)
    rw [hbl, hidx, hA, hB]
    simp [List.getD_eq_getElem?_getD, hq]

theorem bList_nodup (δ z : ℕ) : (bList δ z).Nodup := by
  unfold bList
  refine nodup_flatMap' _ _ List.nodup_range (fun ℓ _ => nodup_flatMap' _ _ List.nodup_range
    (fun p _ => List.Nodup.map (fun a b h => by simpa using h) List.nodup_range) ?_) ?_
  · intro x _ y _ hxy b hb hb'
    simp only [List.mem_map, List.mem_range] at hb hb'
    obtain ⟨a, _, rfl⟩ := hb
    obtain ⟨c, _, h2⟩ := hb'
    exact hxy (congrArg (fun t => t.2.1) h2.symm)
  · intro x _ y _ hxy b hb hb'
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hb hb'
    obtain ⟨p1, _, q1, _, h1⟩ := hb
    obtain ⟨p2, _, q2, _, h2⟩ := hb'
    exact hxy (congrArg (fun t => t.1) (h1.trans h2.symm))

theorem take_sum_mono (L : List (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    ((L.take i).map f).sum ≤ ((L.take j).map f).sum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

theorem L_ge (n : ℕ) : 2 ≤ Real.logb 2 ((n : ℝ) + 4) := by
  have e : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
  calc (2 : ℝ) = Real.logb 2 4 := e.symm
    _ ≤ _ := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (by linarith [n.cast_nonneg (α := ℝ)])

theorem LL_ge (n : ℕ) : 1 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
  have h := L_ge n
  calc (1 : ℝ) = Real.logb 2 2 := by simp
    _ ≤ _ := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h

theorem L_le_lin (n : ℕ) : Real.logb 2 ((n : ℝ) + 4) ≤ 2 * ((n : ℝ) + 3) := by
  have hx : (0 : ℝ) < n + 4 := by positivity
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_two_gt_d9
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith [n.cast_nonneg (α := ℝ)]

theorem L_sq_le (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 ((n : ℝ) + 4) ^ 2 ≤ 225 * (5 : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ n + 4 := by positivity
  have h1 := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 10 by norm_num)
  have h2 := Real.log_two_gt_d9
  have hL0 : 0 ≤ Real.logb 2 ((n : ℝ) + 4) := by linarith [L_ge n]
  have hr0 : 0 ≤ ((n : ℝ) + 4) ^ (1 / 10 : ℝ) := by positivity
  have hL : Real.logb 2 ((n : ℝ) + 4) ≤ 15 * ((n : ℝ) + 4) ^ (1 / 10 : ℝ) := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    have : Real.log ((n : ℝ) + 4) ≤ 10 * ((n : ℝ) + 4) ^ (1 / 10 : ℝ) := by
      have e : ((n : ℝ) + 4) ^ (1 / 10 : ℝ) / (1 / 10) = 10 * ((n : ℝ) + 4) ^ (1 / 10 : ℝ) := by ring
      linarith
    nlinarith
  have hsq : Real.logb 2 ((n : ℝ) + 4) ^ 2 ≤ 225 * (((n : ℝ) + 4) ^ (1 / 10 : ℝ)) ^ 2 := by
    nlinarith
  have e2 : (((n : ℝ) + 4) ^ (1 / 10 : ℝ)) ^ 2 = ((n : ℝ) + 4) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h3 : ((n : ℝ) + 4) ^ (1 / 5 : ℝ) ≤ (5 * (n : ℝ)) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow hx (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h3
  rw [e2] at hsq
  nlinarith

theorem tau_ge (n : ℕ) (hn : 1 ≤ n) : 1 ≤ 8 * tspRate n := by
  unfold tspRate
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.logb 2 ((n : ℝ) + 4)
  have hL := L_ge n
  have hLL := LL_ge n
  have hlin := L_le_lin n
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hsL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [mul_div_assoc', le_div_iff₀ hs0]
  have : (1 : ℝ) ≤ Real.logb 2 L ^ 2 := by nlinarith
  nlinarith

theorem anal (c' A1 A2 : ℝ) (hc' : 0 < c') (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    ∃ K c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n →
      2 ≤ K * n * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ^ 2 ∧
      A1 * n * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ^ 2 ≤
        K * n * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ^ 2 ∧
      A2 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 ((n : ℝ) + 4) ^ 2 ≤
        (K * n * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ^ 2) ^ (1 - 1 / 20 : ℝ) ∧
      c' * Real.sqrt 2 * 2 * (K * n * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ^ 2) /
          Real.sqrt (1 / 20 * Real.logb 2 (K * n * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ^ 2))
        + 1 ≤ c₀ * tspRate n := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 225 * (5 : ℝ) ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C * A2 + A1 + 5 := ⟨_, rfl⟩
  have hCA : 0 ≤ C * A2 := mul_nonneg hC0 hA2
  have hM5 : 5 ≤ M := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = M ^ 20 := ⟨_, rfl⟩
  have hMK : M ≤ K := hK ▸ le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = c' * Real.sqrt 2 * 2 * K / Real.sqrt (1 / 20) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by linarith
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  refine ⟨K, B + 8, by positivity, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L := Real.logb 2 ((n : ℝ) + 4) with hLdef
  set LL := Real.logb 2 L with hLLdef
  have hL := L_ge n
  have hLL : 1 ≤ LL := LL_ge n
  have hLL2 : 1 ≤ LL ^ 2 := by nlinarith
  have hKn' : K * n ≤ K * n * LL ^ 2 := le_mul_of_one_le_right (by nlinarith) hLL2
  have hKn : 5 * (n : ℝ) ≤ K * n * LL ^ 2 := by nlinarith
  have hA1K : A1 * n * LL ^ 2 ≤ K * n * LL ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by positivity)
  refine ⟨by linarith, hA1K, ?_, ?_⟩
  · have hsq : L ^ 2 ≤ C * (n : ℝ) ^ (1 / 5 : ℝ) := by rw [hLdef, hC]; exact L_sq_le n hn
    have hn0 : (0 : ℝ) < n := by linarith
    have e1 : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (13 / 15 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have e2 : (n : ℝ) ^ (13 / 15 : ℝ) ≤ (n : ℝ) ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
    have e3 : (K * n) ^ (19 / 20 : ℝ) = M ^ 19 * (n : ℝ) ^ (19 / 20 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by linarith), hK, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith)]
      norm_num
    have e4 : (K * n) ^ (19 / 20 : ℝ) ≤ (K * n * LL ^ 2) ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
    have hM19 : M ≤ M ^ 19 := le_self_pow₀ (by linarith) (by norm_num)
    have hp0 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have hq0 : 0 ≤ (n : ℝ) ^ (19 / 20 : ℝ) := by positivity
    have s1 : A2 * (n : ℝ) ^ (2 / 3 : ℝ) * L ^ 2 ≤ C * A2 * (n : ℝ) ^ (13 / 15 : ℝ) := by
      rw [← e1]
      have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hA2 hp0)
      nlinarith
    have s2 : C * A2 * (n : ℝ) ^ (13 / 15 : ℝ) ≤ M * (n : ℝ) ^ (19 / 20 : ℝ) := by
      have h13 : 0 ≤ (n : ℝ) ^ (13 / 15 : ℝ) := by positivity
      have : C * A2 ≤ M := by linarith
      have := mul_le_mul this e2 h13 (by linarith)
      linarith
    rw [show (1 - 1 / 20 : ℝ) = 19 / 20 by norm_num]
    nlinarith
  · have hlogN : L ≤ Real.logb 2 (K * n * LL ^ 2) :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) (by linarith)
    have hτ := tau_ge n hn
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
    have hden : Real.sqrt (1 / 20) * Real.sqrt L ≤
        Real.sqrt (1 / 20 * Real.logb 2 (K * n * LL ^ 2)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hd0 : 0 < Real.sqrt (1 / 20) * Real.sqrt L := by positivity
    have hX : c' * Real.sqrt 2 * 2 * (K * n * LL ^ 2) /
        Real.sqrt (1 / 20 * Real.logb 2 (K * n * LL ^ 2)) ≤ B * tspRate n := by
      calc c' * Real.sqrt 2 * 2 * (K * n * LL ^ 2) /
            Real.sqrt (1 / 20 * Real.logb 2 (K * n * LL ^ 2))
          ≤ c' * Real.sqrt 2 * 2 * (K * n * LL ^ 2) / (Real.sqrt (1 / 20) * Real.sqrt L) :=
            div_le_div_of_nonneg_left (by positivity) hd0 hden
        _ = B * tspRate n := by
            unfold tspRate
            rw [hBd, ← hLdef, ← hLLdef]
            field_simp
    nlinarith

section
variable (G : Digraph) (r : List ℕ)

theorem bIdx_spec (b : ℕ × ℕ × ℕ) (hb : b ∈ bList (tDelta G.n) (tZ G.n)) :
    bIdx (tZ G.n) b.1 b.2.1 b.2.2 < (bList (tDelta G.n) (tZ G.n)).length ∧
      (bList (tDelta G.n) (tZ G.n)).getD (bIdx (tZ G.n) b.1 b.2.1 b.2.2) (0, 0, 0) = b := by
  rw [mem_bList] at hb
  obtain ⟨h1, h2⟩ := bList_getD' (tDelta G.n) (tZ G.n) b.1 b.2.1 b.2.2 hb.1 hb.2.1 hb.2.2
  refine ⟨?_, h2⟩
  rw [h1]
  obtain ⟨hl, hp, hq⟩ := hb
  unfold bIdx
  have : (b.1 * tZ G.n + b.2.1) + 1 ≤ tDelta G.n * tZ G.n := by nlinarith
  nlinarith

theorem off_add (b : ℕ × ℕ × ℕ) (hb : b ∈ bList (tDelta G.n) (tZ G.n)) :
    bOff G r b + bBits G r b =
      (((bList (tDelta G.n) (tZ G.n)).take (bIdx (tZ G.n) b.1 b.2.1 b.2.2 + 1)).map (bBits G r)).sum := by
  obtain ⟨h1, h2⟩ := bIdx_spec G b hb
  rw [List.take_add_one, List.map_append, List.sum_append]
  unfold bOff
  congr 1
  rw [List.getElem?_eq_getElem h1]
  rw [List.getD_eq_getElem _ _ h1] at h2
  simp [h2]

theorem off_le_tNv (b : ℕ × ℕ × ℕ) (hb : b ∈ bList (tDelta G.n) (tZ G.n)) :
    bOff G r b + bBits G r b ≤ tNv G r := by
  rw [off_add G r b hb]
  unfold tNv
  conv_rhs => rw [← List.take_length (l := bList (tDelta G.n) (tZ G.n))]
  exact take_sum_mono _ _ (bIdx_spec G b hb).1

theorem off_disj (b b' : ℕ × ℕ × ℕ) (hb : b ∈ bList (tDelta G.n) (tZ G.n))
    (h : bIdx (tZ G.n) b.1 b.2.1 b.2.2 < bIdx (tZ G.n) b'.1 b'.2.1 b'.2.2) :
    bOff G r b + bBits G r b ≤ bOff G r b' := by
  rw [off_add G r b hb]
  exact take_sum_mono _ _ h

theorem tScope_spec (h : ℕ) : (tScope G r h).Nodup ∧ ∀ x ∈ tScope G r h, x < tNv G r := by
  have hsub : ∀ b ∈ scBlocks G h, b ∈ bList (tDelta G.n) (tZ G.n) := fun b hb =>
    (List.mem_filter.1 hb).1
  refine ⟨?_, ?_⟩
  · unfold tScope
    refine nodup_flatMap' _ _ ?_ ?_ ?_
    · exact (bList_nodup _ _).filter _
    · intro b _
      exact List.Nodup.map (fun i j hij => by simpa using hij) List.nodup_range
    · intro b hb b' hb' hne x hx hx'
      simp only [List.mem_map, List.mem_range] at hx hx'
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, hij⟩ := hx'
      have hB := bIdx_spec G b (hsub b hb)
      have hB' := bIdx_spec G b' (hsub b' hb')
      rcases lt_trichotomy (bIdx (tZ G.n) b.1 b.2.1 b.2.2) (bIdx (tZ G.n) b'.1 b'.2.1 b'.2.2)
        with hl | he | hl
      · have := off_disj G r b b' (hsub b hb) hl; omega
      · exact hne (hB.2.symm.trans (he ▸ hB'.2))
      · have := off_disj G r b' b (hsub b' hb') hl; omega
  · intro x hx
    unfold tScope at hx
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨b, hb, i, hi, rfl⟩ := hx
    have := off_le_tNv G r b (hsub b hb)
    omega

theorem tBCsp_n : (tBCsp G r).n = tNv G r := by simp [tBCsp, BCsp.n, BCsp.dom]
theorem tBCsp_m : (tBCsp G r).m = tZ G.n := by simp [tBCsp, BCsp.m, BCsp.sc]

theorem tBCsp_scope (k : ℕ) (hk : k < tZ G.n) : (tBCsp G r).scope k = tScope G r k := by
  simp [tBCsp, BCsp.scope, BCsp.sc, hk]

theorem tBCsp_domAt (x : ℕ) (hx : x < tNv G r) : (tBCsp G r).domAt x = 2 := by
  simp [tBCsp, BCsp.domAt, BCsp.dom, hx]

theorem tBCsp_WF : (tBCsp G r).WF := by
  refine ⟨fun d hd => ?_, fun s hs => ?_⟩
  · simp only [tBCsp, BCsp.dom, List.mem_replicate] at hd
    omega
  · simp only [tBCsp, BCsp.sc, List.mem_map, List.mem_range] at hs
    obtain ⟨h, _, rfl⟩ := hs
    obtain ⟨h1, h2⟩ := tScope_spec G r h
    exact ⟨h1, fun x hx => by rw [tBCsp_n]; exact h2 x hx⟩

theorem tBCsp_bCw (k : ℕ) (hk : k < tZ G.n) : bCw (tBCsp G r) k = (tScope G r k).length := by
  unfold bCw
  rw [tBCsp_scope G r k hk]
  have : ∀ x ∈ tScope G r k, Real.logb 2 ((tBCsp G r).domAt x) = 1 := by
    intro x hx
    rw [tBCsp_domAt G r x ((tScope_spec G r k).2 x hx)]
    simp
  rw [List.map_congr_left this]
  simp

theorem listSum_range (z : ℕ) (f : ℕ → ℝ) : ((List.range z).map f).sum = ∑ i ∈ range z, f i := by
  induction z with
  | zero => simp
  | succ z ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem tBCsp_bTw : bTw (tBCsp G r) ≤ 2 * tNv G r := by
  unfold bTw
  rw [tBCsp_m, listSum_range]
  rw [Finset.sum_congr rfl fun k hk => tBCsp_bCw G r k (Finset.mem_range.1 hk)]
  have hcard : ∀ h, (tScope G r h).length = ((range (tNv G r)).filter fun x => x ∈ tScope G r h).card := by
    intro h
    obtain ⟨h1, h2⟩ := tScope_spec G r h
    rw [← List.toFinset_card_of_nodup h1]
    congr 1
    ext x
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hx => ⟨h2 x hx, hx⟩, fun hx => hx.2⟩
  have hnat : ∑ h ∈ range (tZ G.n), (tScope G r h).length ≤ 2 * tNv G r := by
    simp only [hcard, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ x ∈ range (tNv G r), (∑ h ∈ range (tZ G.n), if x ∈ tScope G r h then 1 else 0) ≤ 2 := by
      intro x _
      rw [← Finset.card_filter]
      have := tScope_two G r x
      have e : ((range (tZ G.n)).filter fun h => x ∈ tScope G r h).card =
          ((List.range (tZ G.n)).filter fun h => decide (x ∈ tScope G r h)).length := by
        rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range,
          Multiset.filter_coe, Multiset.coe_card]
      omega
    calc _ ≤ ∑ x ∈ range (tNv G r), 2 := Finset.sum_le_sum this
      _ = 2 * tNv G r := by simp [mul_comm]
  exact_mod_cast hnat
end
end TRate

open TRate in
theorem engLam_tBCsp_le (c' : ℝ) (hc' : 0 < c') : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ G : Digraph,
    G.WellFormed → padN G.n = G.n → (∀ v, (outIdx G v).length ≤ tDeg G.n) →
      ∀ r ∈ tGuesses G, (engLam c' tEvE (tBCsp G r) : ℝ) ≤ 2 ^ (c₀ * tspRate G.n) := by
  obtain ⟨a₁, ha₁⟩ := tNv_le
  obtain ⟨a₂, ha₂⟩ := tScope_le
  obtain ⟨K, c₀, hc₀, hK⟩ := anal c' (max a₁ 0) (max a₂ 0) hc' (le_max_right _ _) (le_max_right _ _)
  refine ⟨c₀, hc₀, fun G hwf hp hdeg r hr => ?_⟩
  have hn : 1 ≤ G.n := by
    have h0 : 0 < padN G.n := Nat.succ_pos _
    rw [hp] at h0; exact h0
  obtain ⟨h1, h2, h3, h4⟩ := hK G.n hn
  have hn' : (0 : ℝ) ≤ G.n := by positivity
  have hLL0 : 0 ≤ Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4)) ^ 2 := by positivity
  have hL0 : 0 ≤ Real.logb 2 ((G.n : ℝ) + 4) ^ 2 := by positivity
  have hN : (tNv G r : ℝ) ≤ K * G.n * Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4)) ^ 2 := by
    refine le_trans (ha₁ G hwf hp hdeg r hr) (le_trans ?_ h2)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn') hLL0
  have hL : bTw (tBCsp G r) ≤ 2 * (K * G.n * Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4)) ^ 2) :=
    le_trans (tBCsp_bTw G r) (by linarith)
  have hB : ∀ k < (tBCsp G r).m, bCw (tBCsp G r) k ≤
      (K * G.n * Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4)) ^ 2) ^ (1 - 1 / 20 : ℝ) := by
    intro k hk
    rw [tBCsp_m] at hk
    rw [tBCsp_bCw G r k hk]
    refine le_trans (ha₂ G hwf hp r hr k hk) (le_trans ?_ h3)
    have : (0 : ℝ) ≤ (G.n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) this) hL0
  have hE := engLam_le c' 2 (1 / 20) _ hc' (by norm_num) (by norm_num) (by norm_num) h1 tEvE
    (tBCsp G r) (tBCsp_WF G r) hL hB
  refine le_trans hE ?_
  set X := c' * Real.sqrt 2 * 2 * (K * G.n * Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4)) ^ 2) /
    Real.sqrt (1 / 20 * Real.logb 2 (K * G.n * Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4)) ^ 2))
  have hX0 : 0 ≤ X := by
    have : 0 ≤ K * G.n * Real.logb 2 (Real.logb 2 ((G.n : ℝ) + 4)) ^ 2 := by linarith
    positivity
  have h2X : (1 : ℝ) ≤ 2 ^ X := Real.one_le_rpow (by norm_num) hX0
  calc (2 : ℝ) ^ X + 1 ≤ 2 ^ (X + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith
    _ ≤ 2 ^ (c₀ * tspRate G.n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h4
end RingCSP.Cont
