module

public import RingCSP.WFree.PtDefs
public import RingCSP.ContSp.WhileRuns

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

/-- **N5.** The least prime `≥ a` lies in `[a, 2a + 2]`. -/
theorem primeFrom_spec (a : ℕ) :
    (primeFrom a).Prime ∧ a ≤ primeFrom a ∧ primeFrom a ≤ 2 * a + 2 ∧
      ∀ p, a ≤ p → p.Prime → primeFrom a ≤ p := by
  have hex := Nat.exists_infinite_primes a
  unfold primeFrom
  refine ⟨(Nat.find_spec hex).2, (Nat.find_spec hex).1, ?_, fun p hap hp => Nat.find_min' hex ⟨hap, hp⟩⟩
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (a + 1) (by omega)
  have := Nat.find_min' hex ⟨by omega, hp⟩
  omega

/-- Helper: the fold of trial division. -/
theorem N5_fold (q : ℕ) (b : Bool) (n : ℕ) :
    (List.range n).foldl (fun c y => c && decide (y < 2 ∨ q % y ≠ 0)) b
      = (b && decide (∀ y < n, y < 2 ∨ q % y ≠ 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    have h : (∀ y < n + 1, y < 2 ∨ q % y ≠ 0) ↔
        (∀ y < n, y < 2 ∨ q % y ≠ 0) ∧ (n < 2 ∨ q % n ≠ 0) := by
      constructor
      · intro H; exact ⟨fun y hy => H y (by omega), H n (by omega)⟩
      · rintro ⟨H1, H2⟩ y hy
        rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | rfl
        · exact H1 y hy
        · exact H2
    have hC : decide (∀ y < n + 1, y < 2 ∨ q % y ≠ 0)
        = (decide (∀ y < n, y < 2 ∨ q % y ≠ 0) && decide (n < 2 ∨ q % n ≠ 0)) := by
      rw [← Bool.decide_and]
      exact decide_eq_decide.2 h
    rw [hC, Bool.and_assoc]

/-- Helper: the fold is the prime test. -/
theorem N5_prime_iff (q : ℕ) :
    (decide (2 ≤ q) && decide (∀ y < q, y < 2 ∨ q % y ≠ 0)) = decide q.Prime := by
  rw [← Bool.decide_and, decide_eq_decide]
  constructor
  · rintro ⟨h2, h⟩
    rw [Nat.prime_def_lt]
    refine ⟨h2, fun m hm hd => ?_⟩
    by_contra hne
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h' | h'
      · interval_cases m
        · simp at hd; omega
        · omega
      · exact h'
    rcases h m hm with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    refine ⟨hp.two_le, fun y hy => ?_⟩
    by_cases h2 : y < 2
    · exact Or.inl h2
    · right
      intro hm
      have := (Nat.prime_def_lt.1 hp).2 y hy (Nat.dvd_of_mod_eq_zero hm)
      omega

/-- **N5.** Trial division. -/
theorem isPrimeM_runs (q : ℕ) : isPrimeM.Runs q (2 * q + 2) (4 * size q + 8) (decide q.Prime) := by
  have hM : ∀ y < (fun q : ℕ => q) q,
      (Stepped.ofFun fun p : ℕ × ℕ => decide (p.2 < 2 ∨ p.1 % p.2 ≠ 0)).Runs (q, y) 1
        (2 * size q + 1) (decide (y < 2 ∨ q % y ≠ 0)) := by
    intro y hy
    have hyq : y.size ≤ q.size := Nat.size_le_size (by simp only at hy; omega)
    refine Stepped.Runs.mono (Stepped.ofFun_runs _ (q, y)) le_rfl ?_
    simp only [size_prod, size_nat, size_bool]
    omega
  have hc : ∀ k ≤ (fun q : ℕ => q) q,
      size ((List.range k).foldl (fun c y => c && decide (y < 2 ∨ q % y ≠ 0))
        (decide (2 ≤ q))) ≤ 1 := by
    intro k _
    rw [size_bool]
  have hrun := Stepped.foldRange_runs (N := fun q : ℕ => q)
    (M := Stepped.ofFun fun p : ℕ × ℕ => decide (p.2 < 2 ∨ p.1 % p.2 ≠ 0))
    (g := fun acc _ b => acc && b) (c₀ := fun q : ℕ => decide (2 ≤ q)) (a := q)
    (fun _ => 1) (fun y => decide (y < 2 ∨ q % y ≠ 0)) 1 (2 * size q + 1) hM hc
  have key : (List.range q).foldl (fun c y => c && decide (y < 2 ∨ q % y ≠ 0))
      (decide (2 ≤ q)) = decide q.Prime := by
    rw [N5_fold, N5_prime_iff]
  unfold isPrimeM
  rw [← key]
  refine Stepped.Runs.mono hrun ?_ ?_
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · omega

/-- Helper: `size (n + 1) ≤ size n + 1`. -/
theorem N5_size_succ (t : ℕ) : size (t + 1) ≤ size t + 1 := by
  have h1 := Nat.lt_size_self t
  have h2 : (t + 1).size ≤ t.size + 1 := Nat.size_le.2 (by rw [pow_succ]; omega)
  have e1 : size (t + 1) = (t + 1).size + 1 := rfl
  have e2 : size t = t.size + 1 := rfl
  omega

/-- Helper: `size` is monotone. -/
theorem N5_size_mono {t p : ℕ} (h : t ≤ p) : size t ≤ size p := by
  have := Nat.size_le_size h
  have e1 : size t = t.size + 1 := rfl
  have e2 : size p = p.size + 1 := rfl
  omega

/-- Helper: `size (2a + 2) ≤ size a + 2`. -/
theorem N5_size_double (a : ℕ) : size (2 * a + 2) ≤ size a + 2 := by
  have h1 := Nat.lt_size_self a
  have h2 : (2 * a + 2).size ≤ a.size + 2 := Nat.size_le.2 (by
    rw [show 2 ^ (a.size + 2) = 4 * 2 ^ a.size by rw [pow_add]; ring]; omega)
  have e1 : size (2 * a + 2) = (2 * a + 2).size + 1 := rfl
  have e2 : size a = a.size + 1 := rfl
  omega

/-- One round of the prime search: test `t`, then stop with `t` or go on with `t + 1`. -/
theorem N5_round (t : ℕ) :
    primeStepM.Runs t (2 * t + 4) (5 * size t + 9)
      (if decide t.Prime then Sum.inr t else Sum.inl (t + 1)) := by
  have hM := isPrimeM_runs t
  have hN := Stepped.ofFun_runs
    (fun p : ℕ × Bool => if p.2 then (Sum.inr p.1 : ℕ ⊕ ℕ) else Sum.inl (p.1 + 1)) (t, decide t.Prime)
  have hb := Stepped.bind_runs hM hN
  have hg : size (if decide t.Prime then (Sum.inr t : ℕ ⊕ ℕ) else Sum.inl (t + 1)) ≤ size t + 2 := by
    have := N5_size_succ t
    split_ifs
    · rw [size_inr]; omega
    · rw [size_inl]; omega
  unfold primeStepM
  refine Stepped.Runs.mono hb (by omega) ?_
  have hs1 : size (t, decide t.Prime) = size t + 1 := by rw [size_prod, size_bool]
  have hs2 : size ((fun p : ℕ × Bool => if p.2 then (Sum.inr p.1 : ℕ ⊕ ℕ) else Sum.inl (p.1 + 1))
      (t, decide t.Prime)) ≤ size t + 2 := hg
  dsimp only
  omega

/-- The walk along the candidates `t, t+1, …, p` (`p = primeFrom a`). -/
theorem N5_walk (a : ℕ) : ∀ d t, t + d = primeFrom a → a ≤ t →
    ∃ T S, (whileM primeStepM).Runs t T S (primeFrom a) ∧ T ≤ (d + 1) * (2 * primeFrom a + 5) ∧
      S ≤ 5 * size (primeFrom a) + 10 := by
  obtain ⟨hp1, -, -, hmin⟩ := primeFrom_spec a
  intro d
  induction d with
  | zero =>
    intro t ht hat
    have htp : t = primeFrom a := by omega
    subst htp
    have hd : decide (primeFrom a).Prime = true := decide_eq_true hp1
    have hr' : primeStepM.Runs (primeFrom a) (2 * primeFrom a + 4) (5 * size (primeFrom a) + 9)
        (Sum.inr (primeFrom a)) := by
      have := N5_round (primeFrom a)
      simpa [hd] using this
    refine ⟨_, _, whileM_stop primeStepM hr', ?_, ?_⟩
    · simp only [zero_add, one_mul]; omega
    · omega
  | succ d ih =>
    intro t ht hat
    have hnp : ¬ t.Prime := by
      intro h
      have := hmin t hat h
      omega
    have hr' : primeStepM.Runs t (2 * t + 4) (5 * size t + 9) (Sum.inl (t + 1)) := by
      simpa [hnp] using N5_round t
    obtain ⟨T', S', hR, hT', hS'⟩ := ih (t + 1) (by omega) (by omega)
    have hm := N5_size_mono (show t ≤ primeFrom a by omega)
    refine ⟨_, _, whileM_cont primeStepM hr' hR, ?_, ?_⟩
    · have e : (d + 1 + 1) * (2 * primeFrom a + 5) = (d + 1) * (2 * primeFrom a + 5) + (2 * primeFrom a + 5) := by ring
      have hlt : t + 1 ≤ primeFrom a := by omega
      linarith
    · omega

/-- **N5.** The prime search. -/
theorem primeFromM_runs (a : ℕ) :
    ∃ T S : ℕ, primeFromM.Runs a T S (primeFrom a) ∧ T ≤ 8 * (a + 2) ^ 2 ∧ S ≤ 8 * size a + 40 := by
  obtain ⟨-, hap, hle, -⟩ := primeFrom_spec a
  obtain ⟨d, hd⟩ : ∃ d, a + d = primeFrom a := ⟨primeFrom a - a, by omega⟩
  obtain ⟨T, S, hR, hT, hS⟩ := N5_walk a d a hd le_rfl
  refine ⟨T, S, ?_, ?_, ?_⟩
  · unfold primeFromM
    exact hR
  · have h1 : d + 1 ≤ a + 3 := by omega
    have h2 : 2 * primeFrom a + 5 ≤ 4 * a + 9 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    exact le_trans hT (le_trans h3 (by nlinarith))
  · have h4 := N5_size_mono hle
    have h5 := N5_size_double a
    omega

/-- **N5.** The prime search is `IsPolyT`. -/
theorem primeFromM_isPolyT : Nonempty (IsPolyT primeFromM) := by
  have hP : IsPolyT (Stepped.ofFun fun p : ℕ × ℕ => decide (p.2 < 2 ∨ p.1 % p.2 ≠ 0)) :=
    IsPolyT.ofFun (by fun_prop)
  have hF : IsPolyT isPrimeM :=
    IsPolyT.foldRange (N := fun q : ℕ => q) (by fun_prop) (by fun_prop) (by fun_prop)
  have hS : IsPolyT (Stepped.ofFun fun p : ℕ × Bool => if p.2 then Sum.inr p.1 else Sum.inl (p.1 + 1)) :=
    IsPolyT.ofFun (by fun_prop)
  have hB : IsPolyT primeStepM := IsPolyT.bind
  exact whileM_isPolyT primeStepM

end RingCSP.WFree
