module

public import RingCSP.HSM.Defs
public import RingCSP.Cont.SCEta

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

/-! ## Private helpers -/

theorem B14_mem_le {α : Type} [HasSize α] (l : List α) (x : α) (h : x ∈ l) :
    size x + 1 ≤ size l := by
  have h1 : size x + 1 ≤ (l.map fun y => size y + 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun y => size y + 1) h)
  rw [size_list]
  omega

theorem B14_len_le {α : Type} [HasSize α] (l : List α) : l.length + 1 ≤ size l := by
  induction l with
  | nil => rw [size_list]; simp
  | cons x l ih =>
    rw [size_list] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem B14_size_list_le {α : Type} [HasSize α] (l : List α) (M : ℕ)
    (h : ∀ x ∈ l, size x + 1 ≤ M) : size l ≤ l.length * M + 1 := by
  induction l with
  | nil => rw [size_list]; simp
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    rw [size_list] at h2 ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h1 h2 ⊢
    rw [Nat.succ_mul]
    omega

theorem B14_size_tri (x : ℕ × ℕ × ℤ) : size x = size x.1 + (size x.2.1 + size x.2.2) := rfl

theorem B14_size_hi (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) :
    size (I, N, ρL) = size I + (size N + size ρL) := rfl

theorem B14_size_HI (I : HI) : size I = size I.1 + (size I.2.1 + size I.2.2) := rfl

/-- `hM I + 1 ≤ size (I, N, ρL)`. -/
theorem B14_hM_le (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) :
    hM I + 1 ≤ size (I, N, ρL) ∧ size I.2.2 ≤ size (I, N, ρL) := by
  have h1 := B14_len_le I.2.2
  rw [B14_size_hi, B14_size_HI]
  constructor
  · show I.2.2.length + 1 ≤ _
    omega
  · omega

theorem B14_getD_size (l : List (ℕ × ℕ × ℤ)) (j : ℕ) :
    size (l.getD j (0, 0, 0)).1 ≤ size l ∧ size (l.getD j (0, 0, 0)).2.1 ≤ size l := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have h := B14_mem_le l _ (List.getElem_mem hj)
    rw [B14_size_tri] at h
    simp only [Option.getD_some]
    constructor <;> omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    have h1 : 1 ≤ size l := by rw [size_list]; omega
    simp only [Option.getD_none, size_nat, Nat.size_zero]
    constructor <;> omega

theorem B14_perm_mem (k : ℕ) : ∀ (L : List ℕ) (j x : ℕ),
    x ∈ RingCSP.Cont.TM.permUnrank k L j → x ∈ L ∨ x = 0 := by
  induction k with
  | zero =>
    intro L j x h
    simp [RingCSP.Cont.TM.permUnrank] at h
  | succ k ih =>
    intro L j x h
    simp only [RingCSP.Cont.TM.permUnrank, List.mem_cons] at h
    rcases h with rfl | h
    · by_cases hi : j / k.factorial < L.length
      · left
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        simp only [Option.getD_some]
        exact List.getElem_mem hi
      · right
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
    · rcases ih _ _ _ h with h1 | h1
      · left; exact List.mem_of_mem_eraseIdx h1
      · right; exact h1

theorem B14_rho_size (I : HI) (N : List ℕ) (j : ℕ) :
    size (rhoL I N j) ≤ N.length * (2 * size I.2.2 + 1) + 1 := by
  have hX : ∀ j', size (hdI I j') ≤ size I.2.2 ∧ size (tlI I j') ≤ size I.2.2 := fun j' =>
    ⟨(B14_getD_size I.2.2 j').2, (B14_getD_size I.2.2 j').1⟩
  have hpos : 1 ≤ size I.2.2 := by rw [size_list]; omega
  have hlen : (rhoL I N j).length ≤ N.length := by
    unfold rhoL
    rw [List.length_zip, List.length_map]
    exact min_le_left _ _
  have hel : ∀ x ∈ rhoL I N j, size x + 1 ≤ 2 * size I.2.2 + 1 := by
    intro x hx
    obtain ⟨a, b⟩ := x
    have hx' : (a, b) ∈ List.zip (N.map (hdI I)) (RingCSP.Cont.TM.permUnrank N.length (N.map (tlI I)) j) := hx
    obtain ⟨ha, hb⟩ := List.of_mem_zip hx'
    have hA : size a ≤ size I.2.2 := by
      obtain ⟨j', _, rfl⟩ := List.mem_map.1 ha
      exact (hX j').1
    have hB : size b ≤ size I.2.2 := by
      rcases B14_perm_mem _ _ _ _ hb with hb' | hb'
      · obtain ⟨j', _, rfl⟩ := List.mem_map.1 hb'
        exact (hX j').2
      · subst hb'
        have : size (0 : ℕ) = 1 := by simp
        omega
    have e : size (a, b) = size a + size b := rfl
    omega
  have := B14_size_list_le (rhoL I N j) (2 * size I.2.2 + 1) hel
  exact le_trans this (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)

theorem B14_foldl_or (v : ℕ → Bool) (k : ℕ) :
    (List.range k).foldl (fun c y => c || v y) false = (List.range k).any v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.any_append]
    simp

/-! ## The loop `badM` -/

theorem B14_badM (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) :
    ∃ T S, badM.Runs (I, N, ρL) T S (anyBad I N ρL) ∧ T ≤ 2 * mC I ∧
      S ≤ 7 * (size (I, N, ρL) + 1) := by
  obtain ⟨hK1, hK2⟩ := B14_hM_le I N ρL
  have hmC : mC I < 2 ^ (hM I + 1) := by
    have h1 : mC I ≤ 2 ^ hM I := Nat.choose_le_two_pow _ _
    have h2 : (2 : ℕ) ^ (hM I + 1) = 2 ^ hM I * 2 := pow_succ _ _
    have h3 : 0 < (2 : ℕ) ^ hM I := by positivity
    rw [h2]
    omega
  have hsmC : size (mC I) ≤ size (I, N, ρL) + 2 := by
    have h1 : (mC I).size ≤ hM I + 1 := Nat.size_le.2 hmC
    rw [size_nat]
    omega
  obtain ⟨Sm, hSm⟩ : ∃ Sm, Sm = size (I, N, ρL) + size (mC I) + 1 := ⟨_, rfl⟩
  have hsy : ∀ y < mC I, size y ≤ size (mC I) := fun y hy => by
    rw [size_nat, size_nat]
    have := Nat.size_le_size (Nat.le_of_lt hy)
    omega
  have hM1 : ∀ y < mC I,
      (Stepped.ofFun fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
        badB p.1.1 p.1.2.1 p.1.2.2 (candN p.1.1 p.2)).Runs ((I, N, ρL), y) 1 Sm
        (badB I N ρL (candN I y)) := by
    intro y hy
    refine (Stepped.ofFun_runs (fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      badB p.1.1 p.1.2.1 p.1.2.2 (candN p.1.1 p.2)) ((I, N, ρL), y)).mono le_rfl ?_
    have e1 : size ((I, N, ρL), y) = size (I, N, ρL) + size y := rfl
    have e2 : size (badB I N ρL (candN I y)) = 1 := rfl
    have := hsy y hy
    show max (size ((I, N, ρL), y)) (size (badB I N ρL (candN I y))) + 1 ≤ Sm
    rw [e1, e2, hSm]
    omega
  have hr := Stepped.foldRange_runs
    (N := fun a : HI × List ℕ × List (ℕ × ℕ) => mC a.1)
    (M := Stepped.ofFun fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      badB p.1.1 p.1.2.1 p.1.2.2 (candN p.1.1 p.2))
    (g := fun acc _ b => acc || b) (c₀ := fun _ => false) (a := (I, N, ρL))
    (fun _ => 1) (fun y => badB I N ρL (candN I y)) 1 Sm
    (fun y hy => hM1 y hy) (fun k _ => by simp)
  have e : (List.range (mC I)).foldl (fun c y => c || badB I N ρL (candN I y)) false
      = anyBad I N ρL := B14_foldl_or (fun y => badB I N ρL (candN I y)) (mC I)
  refine ⟨∑ y ∈ Finset.range (mC I), ((fun _ : ℕ => 1) y + 1),
    size (I, N, ρL) + size (mC I) + (1 + Sm) + 1, ?_, ?_, ?_⟩
  · rw [← e]
    unfold badM
    exact hr
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · omega

theorem badM_runs : ∃ c e : ℕ, ∀ (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)),
    ∃ T S, badM.Runs (I, N, ρL) T S (anyBad I N ρL) ∧ T ≤ 2 * mC I ∧
      S ≤ c * (size (I, N, ρL) + 1) ^ e := by
  refine ⟨7, 1, fun I N ρL => ?_⟩
  obtain ⟨T, S, h1, h2, h3⟩ := B14_badM I N ρL
  exact ⟨T, S, h1, h2, by rw [pow_one]; exact h3⟩

theorem B14_inFM (I : HI) (N : List ℕ) :
    ∃ T S, inFM.Runs (I, N) T S (inFB I N) ∧ T ≤ N.length.factorial * (2 * mC I + 2) ∧
      S ≤ 37 * (size (I, N) + 1) ^ 2 := by
  -- size facts
  have hX : size I.2.2 ≤ size (I, N) := by
    have e1 : size (I, N) = size I + size N := rfl
    rw [B14_size_HI] at e1
    omega
  have hNlen : N.length ≤ size (I, N) := by
    have e1 : size (I, N) = size I + size N := rfl
    have := B14_len_le N
    omega
  have hfac : (N.length.factorial).size ≤ N.length * N.length + 1 := by
    apply Nat.size_le.2
    have h1 := Nat.factorial_le_pow N.length
    have h2 : N.length ^ N.length ≤ (2 ^ N.length) ^ N.length :=
      Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := N.length)).le _
    have h3 : (2 ^ N.length) ^ N.length = 2 ^ (N.length * N.length) := (pow_mul 2 _ _).symm
    have h4 : 2 ^ (N.length * N.length) < 2 ^ (N.length * N.length + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt ((h1.trans h2).trans h3.le) h4
  have hsF : size (N.length.factorial) ≤ size (I, N) * size (I, N) + 2 := by
    rw [size_nat]
    have := Nat.mul_le_mul hNlen hNlen
    have := Nat.mul_le_mul hNlen hNlen
    omega
  have hsy : ∀ y < N.length.factorial, size y ≤ size (N.length.factorial) := fun y hy => by
    rw [size_nat, size_nat]
    have := Nat.size_le_size (Nat.le_of_lt hy)
    omega
  have hRho : ∀ y, size (rhoL I N y) ≤ size (I, N) * (2 * size (I, N) + 1) + 1 := fun y => by
    have h1 := B14_rho_size I N y
    have h2 : N.length * (2 * size I.2.2 + 1) ≤ size (I, N) * (2 * size (I, N) + 1) :=
      Nat.mul_le_mul hNlen (by omega)
    omega
  -- the bound constant of the body
  obtain ⟨Sm, hSm⟩ : ∃ Sm, Sm = 7 * (size (I, N) + (size (I, N) * (2 * size (I, N) + 1) + 1) + 1)
      + (size (I, N) + size (N.length.factorial)) + 3 := ⟨_, rfl⟩
  have hbody : ∀ y < N.length.factorial,
      (Stepped.ite (fun p : (HI × List ℕ) × ℕ => rtB p.1.1 p.1.2 p.2)
        (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
          (Stepped.mapOut badM not)) (Stepped.const false)).Runs ((I, N), y) (2 * mC I + 1) Sm
        (rtB I N y && !anyBad I N (rhoL I N y)) := by
    intro y hy
    cases h : rtB I N y
    · simp only [Bool.false_and]
      refine Stepped.Runs.mono (Stepped.ite_runs_false (a := ((I, N), y)) (by simp [h])
        (Stepped.const_runs false ((I, N), y))) (by omega) ?_
      have e1 : size ((I, N), y) = size (I, N) + size y := rfl
      have e2 : size (false : Bool) = 1 := rfl
      have := hsy y hy
      rw [e1, e2, hSm]
      omega
    · simp only [Bool.true_and]
      obtain ⟨T, S, hR, hT, hS⟩ := B14_badM I N (rhoL I N y)
      have hR' := Stepped.mapOut_runs (f := not) hR
      have hI := Stepped.mapIn_runs
        (f := fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
        (a := ((I, N), y)) hR'
      refine Stepped.Runs.mono (Stepped.ite_runs_true (a := ((I, N), y)) (by simp [h]) hI)
        (by omega) ?_
      have e1 : size (I, N, rhoL I N y) = size (I, N) + size (rhoL I N y) := by
        simp only [size_prod]; omega
      have := hRho y
      rw [hSm]
      omega
  have hr := Stepped.foldRange_runs
    (N := fun a : HI × List ℕ => a.2.length.factorial)
    (M := Stepped.ite (fun p : (HI × List ℕ) × ℕ => rtB p.1.1 p.1.2 p.2)
        (Stepped.mapIn (fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
          (Stepped.mapOut badM not)) (Stepped.const false))
    (g := fun acc _ b => acc || b) (c₀ := fun _ => false) (a := (I, N))
    (fun _ => 2 * mC I + 1) (fun y => rtB I N y && !anyBad I N (rhoL I N y)) 1 Sm
    (fun y hy => hbody y hy) (fun k _ => by simp)
  have e : (List.range N.length.factorial).foldl
      (fun c y => c || (rtB I N y && !anyBad I N (rhoL I N y))) false = inFB I N :=
    B14_foldl_or (fun y => rtB I N y && !anyBad I N (rhoL I N y)) _
  refine ⟨∑ y ∈ Finset.range N.length.factorial, ((fun _ : ℕ => 2 * mC I + 1) y + 1),
    size (I, N) + size (N.length.factorial) + (1 + Sm) + 1, ?_, ?_, ?_⟩
  · rw [← e]
    unfold inFM
    exact hr
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_of_eq (by ring)
  · rw [hSm]
    nlinarith [hsF, hX]

theorem inFM_runs : ∃ c e : ℕ, ∀ (I : HI) (N : List ℕ),
    ∃ T S, inFM.Runs (I, N) T S (inFB I N) ∧ T ≤ N.length.factorial * (2 * mC I + 2) ∧
      S ≤ c * (size (I, N) + 1) ^ e := by
  refine ⟨37, 2, fun I N => ?_⟩
  obtain ⟨T, S, h1, h2, h3⟩ := B14_inFM I N
  exact ⟨T, S, h1, h2, h3⟩

end RingCSP.HSM
