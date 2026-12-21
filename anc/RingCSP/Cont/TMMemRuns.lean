module

public import RingCSP.Cont.TMDefs

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSP.Cont Groundwork

private theorem foldl_or (f : ℕ → Bool) (l : List ℕ) (b : Bool) :
    l.foldl (fun c y => c || f y) b = (b || l.any f) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, Bool.or_assoc]

private theorem foldl_and (f : ℕ → Bool) (l : List ℕ) (b : Bool) :
    l.foldl (fun c y => c && f y) b = (b && l.all f) := by
  induction l generalizing b with
  | nil => simp
  | cons a t ih => simp [List.foldl, ih, Bool.and_assoc]

private theorem length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem size_le_of_lt_pow {n k : ℕ} (h : n ≤ 2 ^ k) : n.size ≤ k + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))

theorem memHM_runs : ∃ c : ℕ, ∀ (x : TC) (q : List ℕ), (toDig x.1).WellFormed →
    (∀ i ∈ q, i < x.1.2.2.length) →
    ∃ T S : ℕ, memHM.Runs (x, q) T S (memHB (toDig x.1) q.toFinset) ∧
      T ≤ c * (x.1.2.2.length + 2) ^ (2 * q.length + 2) ∧
      S ≤ c * (size x + size q + 2) ^ c := by
  refine ⟨40, fun x q _ hq => ?_⟩
  have hmx : x.1.2.2.length ≤ size x := by
    have := length_le_size x.1.2.2
    simp only [size_prod] at *
    omega
  have hQ : q.length ≤ size q := length_le_size q
  have hZ1 : 1 ≤ size x + size q + 2 := by omega
  have hZpow : (size x + size q + 2) ^ 2 ≤ (size x + size q + 2) ^ 40 :=
    Nat.pow_le_pow_right hZ1 (by norm_num)
  have hZsq : (size x + size q + 2) * (size x + size q + 2) = (size x + size q + 2) ^ 2 := by ring
  by_cases hsel : q.toFinset = ∅ ∨ isLinkB (toDig x.1) q.toFinset = false
  · have hval : memHB (toDig x.1) q.toFinset = decide (q.toFinset = ∅) := by
      unfold memHB
      rcases hsel with h | h
      · simp [h]
      · simp [h]
    rw [hval]
    have hr := Stepped.branch_runs_inl (M₂ := Stepped.foldRange (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) mMatchM
      (fun acc _ b => acc || b) (fun _ => false)) (x := (x, q)) (a := (x, q))
      (sel := fun q : MQ => if mS q = ∅ ∨ isLinkB (mG q) (mS q) = false then Sum.inl q else Sum.inr q)
      (by split_ifs with h
          · rfl
          · exact absurd hsel h)
      (Stepped.ofFun_runs (fun q : MQ => decide (mS q = ∅)) (x, q))
    refine ⟨1, _, hr, ?_, ?_⟩
    · have := Nat.one_le_pow (2 * q.length + 2) (x.1.2.2.length + 2) (by omega)
      omega
    · have h1 : max (size (x, q)) (size (decide (mS (x, q) = ∅))) ≤ size x + size q + 2 := by
        simp only [size_prod, size_bool]; omega
      generalize (size x + size q + 2) ^ 40 = P at hZpow
      generalize (size x + size q + 2) ^ 2 = P2 at hZpow hZsq
      have : size x + size q + 2 ≤ P2 := by rw [← hZsq]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
  · have hS0 : ¬ q.toFinset = ∅ ∧ isLinkB (toDig x.1) q.toFinset = true := by
      simpa using hsel
    -- counts
    have hSm : q.toFinset.card ≤ x.1.2.2.length := by
      have : q.toFinset ⊆ range x.1.2.2.length := fun i hi =>
        Finset.mem_range.2 (hq i (List.mem_toFinset.1 hi))
      simpa using Finset.card_le_card this
    have hSQ : q.toFinset.card ≤ q.length := List.toFinset_card_le q
    have hX : (lkX (toDig x.1) q.toFinset).card ≤ q.toFinset.card := by
      unfold lkX tailsOf
      exact (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le
    have hm2 : 1 ≤ x.1.2.2.length + 2 := by omega
    have hNO : (lkX (toDig x.1) q.toFinset).card.factorial ≤
        (x.1.2.2.length + 2) ^ q.length :=
      (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right hm2 (by omega)))
    have hNI : x.1.2.2.length.choose q.toFinset.card ≤ (x.1.2.2.length + 2) ^ q.length :=
      (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right hm2 hSQ))
    have hR2 : (x.1.2.2.length + 2) ^ q.length ≤ 2 ^ ((x.1.2.2.length + 2) * q.length) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    have hNOs := size_le_of_lt_pow (hNO.trans hR2)
    have hNIs := size_le_of_lt_pow (Nat.choose_le_two_pow x.1.2.2.length q.toFinset.card)
    have hPZ : (x.1.2.2.length + 2) * q.length ≤ (size x + size q + 2) ^ 2 := by
      rw [← hZsq]; exact Nat.mul_le_mul (by omega) (by omega)
    -- the inner loop
    have hinner : ∀ j < (lkX (toDig x.1) q.toFinset).card.factorial,
        mMatchM.Runs ((x, q), j) (∑ c ∈ range (x.1.2.2.length.choose q.toFinset.card), (1 + 1))
          (2 * (size x + size q) + 2 * ((x.1.2.2.length + 2) * q.length) +
            2 * x.1.2.2.length + 14)
          ((List.range (x.1.2.2.length.choose q.toFinset.card)).foldl
            (fun c y => c && innerOK (toDig x.1) q.toFinset j y)
            (eligB (toDig x.1) (hClassAt (toDig x.1) q.toFinset j) q.toFinset)) := by
      intro j hj
      have hjs : j.size ≤ (x.1.2.2.length + 2) * q.length + 1 :=
        (Nat.size_le_size hj.le).trans hNOs
      refine Stepped.Runs.mono (Stepped.foldRange_runs (a := ((x, q), j)) (fun _ => 1)
        (fun c => innerOK (toDig x.1) q.toFinset j c) 1
        (size x + size q + (x.1.2.2.length + 2) * q.length + x.1.2.2.length + 6) ?_ ?_) le_rfl ?_
      · intro y hy
        have hys : y.size ≤ x.1.2.2.length + 1 := (Nat.size_le_size hy.le).trans hNIs
        refine Stepped.Runs.mono (Stepped.ofFun_runs _ _) le_rfl ?_
        simp only [size_prod, size_nat, size_bool]
        omega
      · intro k _
        simp
      · change size x + size q + (j.size + 1) +
          ((x.1.2.2.length.choose q.toFinset.card).size + 1) + _ + 1 ≤ _
        omega
    have hr := Stepped.branch_runs_inr (M₁ := Stepped.ofFun fun q : MQ => decide (mS q = ∅))
      (M₂ := Stepped.foldRange (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) mMatchM
      (fun acc _ b => acc || b) (fun _ => false)) (y := (x, q)) (a := (x, q))
      (sel := fun q : MQ => if mS q = ∅ ∨ isLinkB (mG q) (mS q) = false then Sum.inl q else Sum.inr q)
      (by split_ifs with h
          · exact absurd h hsel
          · rfl)
      (Stepped.foldRange_runs (a := (x, q)) (M := mMatchM) (g := fun acc _ b => acc || b)
        (c₀ := fun _ => false) _ _ 1 _ hinner (fun _ _ => by simp))
    have hval : (List.range (lkX (toDig x.1) q.toFinset).card.factorial).foldl
        (fun c y => c || (List.range (x.1.2.2.length.choose q.toFinset.card)).foldl
            (fun c y' => c && innerOK (toDig x.1) q.toFinset y y')
            (eligB (toDig x.1) (hClassAt (toDig x.1) q.toFinset y) q.toFinset)) false =
        memHB (toDig x.1) q.toFinset := by
      simp only [foldl_or, foldl_and, memHB, hS0, decide_false, Bool.false_or, Bool.true_and]
      rfl
    simp only [mG, mS] at hr
    rw [← hval]
    refine ⟨_, _, hr, ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hRR : (x.1.2.2.length + 2) ^ q.length * (x.1.2.2.length + 2) ^ q.length ≤
          (x.1.2.2.length + 2) ^ (2 * q.length + 2) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right hm2 (by omega)
      have h1 := Nat.mul_le_mul hNO (show x.1.2.2.length.choose q.toFinset.card * (1 + 1) + 1 ≤
        3 * (x.1.2.2.length + 2) ^ q.length by
          have := Nat.one_le_pow q.length _ hm2; omega)
      generalize (x.1.2.2.length + 2) ^ (2 * q.length + 2) = A at hRR
      generalize (x.1.2.2.length + 2) ^ q.length = R at hRR h1
      refine h1.trans ?_
      rw [show R * (3 * R) = 3 * (R * R) by ring]
      omega
    · rw [size_prod, size_nat]
      dsimp only
      have hZ2 : 2 * 2 ≤ (size x + size q + 2) ^ 2 := by
        rw [← hZsq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hZle : size x + size q + 2 ≤ (size x + size q + 2) ^ 2 := by
        rw [← hZsq]; exact Nat.le_mul_of_pos_right _ (by omega)
      generalize (size x + size q + 2) ^ 40 = P at hZpow
      generalize (size x + size q + 2) ^ 2 = P2 at hZpow hZsq hPZ hZ2 hZle
      generalize (x.1.2.2.length + 2) * q.length = PQ at hPZ hNOs
      omega

end RingCSP.Cont.TM
