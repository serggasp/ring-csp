module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LFold
public import RingCSP.Sparse2.LField
public import RingCSP.Sparse2.LLen
public import RingCSP.Sparse2.LSub
public import RingCSP.Sparse2.S2Basic
public import RingCSP.WFree.Prime

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LTopRuns_ok (N a c : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) (hac : a ≤ c) :
    LCtxOK (lcOfIn N a c) := by
  refine ⟨hN, ha, hac, ?_, rfl, rfl⟩
  show lPadLen N a ≤ (List.replicate (lPadLen N a) ()).length
  simp

theorem LTopRuns_orbitL_len {τ : Type} (nxt : τ → Option τ) :
    ∀ (k : ℕ) (o : Option τ), (orbitL nxt k o).length ≤ k
  | 0, _ => by simp [orbitL]
  | _ + 1, none => by simp [orbitL]
  | k + 1, some x => by
    simp only [orbitL, List.length_cons]
    have := LTopRuns_orbitL_len nxt k (nxt x)
    omega

theorem LTopRuns_comb_len (c a : ℕ) : (combList c a).length ≤ 2 ^ c + 1 :=
  LTopRuns_orbitL_len _ _ _

theorem LTopRuns_pick_fst : ∀ (l : List (List ℕ)) (acc : ℕ × ℕ × Option (List ℕ)),
    (l.foldl pickUpd acc).1 = acc.1
  | [], _ => rfl
  | b :: l, acc => by
    rw [List.foldl_cons, LTopRuns_pick_fst l]
    rfl

theorem LTopRuns_pick_cnt : ∀ (l : List (List ℕ)) (acc : ℕ × ℕ × Option (List ℕ)),
    (l.foldl pickUpd acc).2.1 = acc.2.1 + l.length
  | [], _ => by simp
  | b :: l, acc => by
    rw [List.foldl_cons, LTopRuns_pick_cnt l, List.length_cons]
    simp only [pickUpd]
    omega

theorem LTopRuns_pick_mem : ∀ (l : List (List ℕ)) (acc : ℕ × ℕ × Option (List ℕ)) (e : List ℕ),
    (l.foldl pickUpd acc).2.2 = some e → acc.2.2 = some e ∨ e ∈ l
  | [], _, _, h => Or.inl h
  | b :: l, acc, e, h => by
    rw [List.foldl_cons] at h
    rcases LTopRuns_pick_mem l _ e h with h1 | h1
    · simp only [pickUpd] at h1
      split_ifs at h1 with hk
      · right
        simp only [Option.some.injEq] at h1
        subst h1
        simp
      · left
        exact h1
    · right
      exact List.mem_cons_of_mem _ h1

theorem LTopRuns_pick_get (i : ℕ) : ∀ (l : List (List ℕ)) (k : ℕ) (o : Option (List ℕ)),
    (l.foldl pickUpd (i, k, o)).2.2 = if k ≤ i ∧ i < k + l.length then l[i - k]? else o
  | [], k, o => by
    simp
  | b :: l, k, o => by
    rw [List.foldl_cons]
    show (l.foldl pickUpd (i, k + 1, if k = i then some b else o)).2.2 = _
    rw [LTopRuns_pick_get i l (k + 1) (if k = i then some b else o)]
    simp only [List.length_cons]
    split_ifs <;> simp_all <;> first | omega | (rw [show i - k = (i - (k + 1)) + 1 by omega, List.getElem?_cons_succ])

theorem LTopRuns_pick_zero (i : ℕ) (l : List (List ℕ)) :
    (l.foldl pickUpd (i, 0, none)).2.2 = l[i]? := by
  rw [LTopRuns_pick_get i l 0 none]
  split_ifs with h
  · simp
  · rw [List.getElem?_eq_none]
    simp only [Nat.zero_add] at h
    omega

theorem LTopRuns_entry_size (N : ℕ) (e : List ℕ) (hp : e.Pairwise (· < ·))
    (hv : ∀ v ∈ e, 1 ≤ v ∧ v ≤ N) : size e ≤ N * (N + 2) + 1 := by
  have hnd : e.Nodup := hp.imp (fun hab => ne_of_lt hab)
  have hsub : e.toFinset ⊆ Finset.Icc 1 N := by
    intro v hv'
    rw [List.mem_toFinset] at hv'
    rw [Finset.mem_Icc]
    exact hv v hv'
  have hlen : e.length ≤ N := by
    rw [← List.toFinset_card_of_nodup hnd]
    have := Finset.card_le_card hsub
    simpa using this
  rw [size_list]
  have hsum : (e.map fun x => size x + 1).sum ≤ e.length * (N + 2) := by
    have := List.sum_le_length_nsmul (e.map fun x => size x + 1) (N + 2) (by
      intro y hy
      obtain ⟨v, hv1, rfl⟩ := List.mem_map.1 hy
      have h1 := (hv v hv1).2
      rw [size_nat]
      have h2 : v.size ≤ v := Nat.size_le.2 (Nat.lt_two_pow_self (n := v))
      omega)
    simpa [List.length_map, smul_eq_mul] using this
  have : e.length * (N + 2) ≤ N * (N + 2) := Nat.mul_le_mul_right _ hlen
  omega

theorem LTopRuns_size_le (n : ℕ) : size n ≤ n + 1 := by
  rw [size_nat]
  have h := Nat.size_le.2 (Nat.lt_two_pow_self (n := n))
  omega

theorem LTopRuns_size_ge (n : ℕ) : 1 ≤ size n := by
  rw [size_nat]
  omega

theorem LTopRuns_K (N a c : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) (hac : a ≤ c) :
    size (lopIdxList (lcOfIn N a c)).length ≤ 4 * N + 5 * c + 7 := by
  have hok := LTopRuns_ok N a c hN ha hac
  have h1 : lHL (lcOfIn N a c) < 4 * N ^ 2 := (LLen_HL _ hok).2
  have h2 : lQ (lcOfIn N a c) ≤ 4 * N ^ 2 * 16 ^ a := (LLen_Q _ hok).2
  have h3 : (combList c a).length ≤ 2 ^ c + 1 := LTopRuns_comb_len c a
  have hlen : (lopIdxList (lcOfIn N a c)).length
      = lHL (lcOfIn N a c) * (combList c a).length * lQ (lcOfIn N a c) :=
    LIdx_length _ ha hac
  have hNp : N ^ 2 < 2 ^ (2 * N) := by
    have e : (2 : ℕ) ^ (2 * N) = (2 ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [e]
    exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := N)) (by norm_num)
  have e4 : (2 : ℕ) ^ (2 * N + 2) = 4 * 2 ^ (2 * N) := by rw [pow_add]; ring
  have hA : 4 * N ^ 2 ≤ 2 ^ (2 * N + 2) := by omega
  have hK1 : lHL (lcOfIn N a c) ≤ 2 ^ (2 * N + 2) := by omega
  have hQ1 : lQ (lcOfIn N a c) ≤ 2 ^ (2 * N + 2) * 16 ^ a :=
    le_trans h2 (Nat.mul_le_mul_right _ hA)
  have h16 : (16 : ℕ) ^ a ≤ 2 ^ (4 * c) := by
    have e : (16 : ℕ) ^ c = 2 ^ (4 * c) := by rw [pow_mul]; norm_num
    rw [← e]
    exact Nat.pow_le_pow_right (by norm_num) hac
  have hQ2 : lQ (lcOfIn N a c) ≤ 2 ^ (2 * N + 2) * 2 ^ (4 * c) :=
    le_trans hQ1 (Nat.mul_le_mul_left _ h16)
  have hp : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hL2 : (combList c a).length ≤ 2 ^ (c + 1) := by
    rw [pow_succ]
    omega
  have hK : (lopIdxList (lcOfIn N a c)).length ≤ 2 ^ (4 * N + 5 * c + 5) := by
    rw [hlen]
    calc lHL (lcOfIn N a c) * (combList c a).length * lQ (lcOfIn N a c)
        ≤ 2 ^ (2 * N + 2) * 2 ^ (c + 1) * (2 ^ (2 * N + 2) * 2 ^ (4 * c)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hK1 hL2) hQ2
      _ = 2 ^ (4 * N + 5 * c + 5) := by ring
  have hlt : (lopIdxList (lcOfIn N a c)).length < 2 ^ (4 * N + 5 * c + 6) := by
    calc (lopIdxList (lcOfIn N a c)).length ≤ 2 ^ (4 * N + 5 * c + 5) := hK
      _ < 2 ^ (4 * N + 5 * c + 6) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hs := Nat.size_le.2 hlt
  rw [size_nat]
  omega

theorem LTopRuns_fold_sc (i : ℕ) (L : List (List ℕ)) (Ee K : ℕ)
    (hL : ∀ e ∈ L, size e ≤ Ee) (hK : L.length ≤ K) (l : List (List ℕ)) (hl : l <+: L) :
    size (l.foldl pickUpd (i, 0, none)) ≤ size i + size K + (Ee + 1) := by
  have hsub : ∀ e ∈ l, e ∈ L := fun e he => hl.subset he
  have hR : l.foldl pickUpd (i, 0, none)
      = (i, l.length, (l.foldl pickUpd (i, 0, none)).2.2) := by
    ext
    · rw [LTopRuns_pick_fst]
    · rw [LTopRuns_pick_cnt]; simp
    · rfl
  rw [hR]
  simp only [size_prod]
  have hk : size l.length ≤ size K := by
    rw [size_nat, size_nat]
    have := Nat.size_le_size (le_trans hl.length_le hK)
    omega
  have ho : size (l.foldl pickUpd (i, 0, none)).2.2 ≤ Ee + 1 := by
    rcases hc : (l.foldl pickUpd (i, 0, none)).2.2 with _ | e
    · simp
    · have hm := LTopRuns_pick_mem l (i, 0, none) e hc
      rcases hm with h1 | h1
      · simp at h1
      · rw [size_some]
        have := hL e (hsub e h1)
        omega
  omega

abbrev LTopRuns_X : Type := (((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool

abbrev LTopRuns_x0 (N a c i : ℕ) : LTopRuns_X :=
  ((((N, a, c, i), List.replicate (lPadLen N a) ()), leastPrimeAbove N), fieldOf (lMu N a))

theorem LTopRuns_transport {α β : Type} [HasSize α] {M : Stepped α β} {a : α} {t S : ℕ}
    {b b' : β} (h : M.Runs a t S b) (e : b = b') : M.Runs a t S b' := e ▸ h

theorem LTopRuns_timeB (N μ K T2 T3 T4 CF CL : ℕ) (hN : 1 ≤ N) (hμ : μ < 4 ^ μ)
    (hT2 : T2 ≤ 8 * (N + 1 + 2) ^ 2) (hT3 : T3 ≤ CF * (16 * 4 ^ μ + 16))
    (hT4 : T4 ≤ K * (1 + CL) + CL) :
    2 * (N + 2 * μ + 1) + 1 + (T2 + 1 + (T3 + 1 + T4)) ≤
      (200 + 50 * CL + 50 * CF + CF * 5 ^ CF) * (K + 4 ^ μ + (N + 2) ^ 2) := by
  have hX1 : N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have hX2 : 4 ^ μ ≤ K + 4 ^ μ + (N + 2) ^ 2 := by omega
  have hX3 : K ≤ K + 4 ^ μ + (N + 2) ^ 2 := by omega
  have hX4 : μ ≤ K + 4 ^ μ + (N + 2) ^ 2 := by omega
  have hX5 : (N + 2) ^ 2 ≤ K + 4 ^ μ + (N + 2) ^ 2 := by omega
  have h8 : 8 * (N + 1 + 2) ^ 2 ≤ 16 * (N + 2) ^ 2 := by nlinarith
  generalize K + 4 ^ μ + (N + 2) ^ 2 = X at *
  have hX1' : 1 ≤ X := by omega
  have f0 : T2 ≤ 16 * X := by omega
  have f1 : CF * (16 * 4 ^ μ + 16) ≤ CF * (32 * X) :=
    Nat.mul_le_mul_left _ (by omega)
  have f2 : K * (1 + CL) ≤ X * (1 + CL) := Nat.mul_le_mul_right _ hX3
  have f3 : CL ≤ CL * X := Nat.le_mul_of_pos_right _ hX1'
  have f4 : 0 ≤ CF * 5 ^ CF * X := Nat.zero_le _
  have f5 : T3 ≤ CF * (32 * X) := le_trans hT3 f1
  have f6 : T4 ≤ X * (1 + CL) + CL := le_trans hT4 (by omega)
  nlinarith

theorem LTopRuns_spaceFin (N c s A0 A2 A3 L pz S2 S3 S4 CF CL M : ℕ) (hM : M = N + c + s + 2)
    (hN : 1 ≤ N) (hc : 1 ≤ c) (hs : 1 ≤ s) (hA0 : A0 ≤ 2 * M) (hA2 : A2 = A0 + (2 * L + 1))
    (hA3 : A3 = A2 + pz) (hpz : pz ≤ 2 * N + 1) (hL : L ≤ 4 * M) (hS2 : S2 ≤ 8 * N + 56)
    (hS3 : S3 ≤ CF * (L + 2) ^ CF) (hS4 : S4 ≤ CL * (50 * (M * M))) :
    max (A0 + (2 * A0 + 4 * L + 6)) (max (A2 + S2) (max (A3 + S3) S4 + 1) + 1) + 1 ≤
      (200 + 50 * CL + 50 * CF + CF * 5 ^ CF) * M ^ (200 + 50 * CL + 50 * CF + CF * 5 ^ CF) := by
  have hMpos : 5 ≤ M := by omega
  have hNM : N ≤ M := by omega
  set C := 200 + 50 * CL + 50 * CF + CF * 5 ^ CF with hC
  have hC200 : 200 ≤ C := by omega
  have hPC : M ≤ M ^ C := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hQC : M * M ≤ M ^ C := by
    calc M * M = M ^ 2 := (sq M).symm
      _ ≤ M ^ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hRC : M ^ CF ≤ M ^ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hLS : (L + 2) ^ CF ≤ 5 ^ CF * M ^ CF := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hS3' : S3 ≤ CF * 5 ^ CF * M ^ C := by
    calc S3 ≤ CF * (L + 2) ^ CF := hS3
      _ ≤ CF * (5 ^ CF * M ^ CF) := Nat.mul_le_mul_left _ hLS
      _ ≤ CF * (5 ^ CF * M ^ C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRC)
      _ = CF * 5 ^ CF * M ^ C := by ring
  have hS4' : S4 ≤ 50 * (CL * M ^ C) := by
    calc S4 ≤ CL * (50 * (M * M)) := hS4
      _ ≤ CL * (50 * M ^ C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQC)
      _ = 50 * (CL * M ^ C) := by ring
  have hBexp : C * M ^ C = 200 * M ^ C + 50 * (CL * M ^ C) + 50 * (CF * M ^ C)
      + CF * 5 ^ CF * M ^ C := by
    rw [hC]
    ring
  have hMC : 5 ≤ M ^ C := le_trans hMpos hPC
  omega

theorem LTopRuns_core : ∃ C : ℕ, ∀ N a c i : ℕ, 1 ≤ N → 1 ≤ a → a ≤ c →
    ∃ T S : ℕ, lwCoreM.Runs (N, a, c, i) T S ((lopListC (lcOfIn N a c))[i]?) ∧
      T ≤ C * ((lopIdxList (lcOfIn N a c)).length + 4 ^ lMu N a + (N + 2) ^ 2) ∧
      S ≤ C * (N + c + size i + 2) ^ C := by
  obtain ⟨CF, hF⟩ := LField_runs
  obtain ⟨CL, hL⟩ := LFold_runs
  refine ⟨200 + 50 * CL + 50 * CF + CF * 5 ^ CF, fun N a c i hN ha hac => ?_⟩
  -- the unary pad
  have hU := S2Basic_unaryM_runs (fun z : ℕ × ℕ × ℕ × ℕ => lPadLen z.1 z.2.1) (N, a, c, i)
  dsimp only at hU
  -- the prime
  obtain ⟨T2, S2, hP0, hT2, hS2⟩ := primeFromM_runs (N + 1)
  rw [S2Basic_primeFrom] at hP0
  have hP := Stepped.mapIn_runs (f := fun q : (ℕ × ℕ × ℕ × ℕ) × List Unit => q.1.1 + 1)
    (M := primeFromM) (a := ((N, a, c, i), List.replicate (lPadLen N a) ())) hP0
  -- the field
  have hpadlen : 2 * lMu N a + 2 ≤ (List.replicate (lPadLen N a) ()).length := by
    rw [List.length_replicate]
    unfold lPadLen
    omega
  obtain ⟨T3, S3, hF0, hT3, hS3⟩ := hF (List.replicate (lPadLen N a) ()) (lMu N a) hpadlen
  have hF' := Stepped.mapIn_runs
    (f := fun q : ((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ => (q.1.2, lMu q.1.1.1 q.1.1.2.1))
    (M := fieldM) (a := (((N, a, c, i), List.replicate (lPadLen N a) ()), leastPrimeAbove N)) hF0
  -- the fold
  have hB : ∀ e ∈ lopIdxList (lcOfIn N a c),
      (Stepped.ofFun fun p : LTopRuns_X × List ℕ => p.2).Runs
        (LTopRuns_x0 N a c i, lopEntry (lcOfIn N a c) e) 1
        (size (LTopRuns_x0 N a c i) + (N * (N + 2) + 1) + 1)
        ((fun l => l) (lopEntry (lcOfIn N a c) e)) := by
    intro e _
    refine (Stepped.ofFun_runs (fun p : LTopRuns_X × List ℕ => p.2)
      (LTopRuns_x0 N a c i, lopEntry (lcOfIn N a c) e)).mono le_rfl ?_
    obtain ⟨hp, hv⟩ := LSub_entry (lcOfIn N a c) e
    have hs := LTopRuns_entry_size N _ hp (fun v hv' => hv v hv')
    simp only [size_prod]
    omega
  have hc : ∀ l, l <+: lopListC (lcOfIn N a c) →
      size (l.foldl (fun a e => pickUpd a ((fun l => l) e))
        ((fun q : LTopRuns_X => (q.1.1.1.2.2.2, 0, none)) (LTopRuns_x0 N a c i)))
        ≤ size i + size (lopIdxList (lcOfIn N a c)).length + (N * (N + 2) + 1 + 1) := by
    intro l hl
    have hL' : ∀ e ∈ lopListC (lcOfIn N a c), size e ≤ N * (N + 2) + 1 := by
      intro e he
      unfold lopListC at he
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
      obtain ⟨hp, hv⟩ := LSub_entry (lcOfIn N a c) y
      exact LTopRuns_entry_size N _ hp (fun v hv' => hv v hv')
    have hK' : (lopListC (lcOfIn N a c)).length ≤ (lopIdxList (lcOfIn N a c)).length := by
      unfold lopListC
      rw [List.length_map]
    exact LTopRuns_fold_sc i (lopListC (lcOfIn N a c)) (N * (N + 2) + 1)
      (lopIdxList (lcOfIn N a c)).length hL' hK' l hl
  obtain ⟨T4, S4, hR4, hT4, hS4⟩ := hL
    (lcOf := fun q : LTopRuns_X =>
      ((q.1.1.2, q.1.1.1.1, q.1.1.1.2.1, q.1.1.1.2.2.1, q.1.2, q.2) : LCtx))
    (B := Stepped.ofFun fun p : LTopRuns_X × List ℕ => p.2)
    (g := pickUpd)
    (c₀ := fun q : LTopRuns_X => (q.1.1.1.2.2.2, 0, none))
    (x := LTopRuns_x0 N a c i)
    (tB := 1)
    (SB := size (LTopRuns_x0 N a c i) + (N * (N + 2) + 1) + 1)
    (Sc := size i + size (lopIdxList (lcOfIn N a c)).length + (N * (N + 2) + 1 + 1))
    (vB := fun l => l) ha hac hB hc
  have hR5 := Stepped.mapOut_runs (f := fun r : ℕ × ℕ × Option (List ℕ) => r.2.2) hR4
  have hB3 := Stepped.bind_runs hF' hR5
  have hB2 := Stepped.bind_runs hP hB3
  have hRun := Stepped.bind_runs hU hB2
  have hRun' := LTopRuns_transport hRun (LTopRuns_pick_zero i _)
  have hμlt : lMu N a < 4 ^ lMu N a :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) _)
  refine ⟨_, _, hRun', ?_, ?_⟩
  · exact LTopRuns_timeB N (lMu N a) _ T2 T3 T4 CF CL hN hμlt hT2 hT3 hT4
  · obtain ⟨M, hM⟩ : ∃ M, M = N + c + size i + 2 := ⟨_, rfl⟩
    rw [← hM]
    have hok := LTopRuns_ok N a c hN ha hac
    have hμN : lMu N a ≤ N + 2 * c := by
      unfold lMu
      have : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := N)).le
      omega
    have hLP : lPadLen N a = N + 2 * lMu N a + 1 := rfl
    have hsi : 1 ≤ size i := LTopRuns_size_ge i
    have hA0 : size (N, a, c, i) ≤ 2 * M := by
      have h1 := LTopRuns_size_le N
      have h2 := LTopRuns_size_le a
      have h3 := LTopRuns_size_le c
      simp only [size_prod]
      omega
    have hA2 : size ((N, a, c, i), List.replicate (lPadLen N a) ())
        = size (N, a, c, i) + (2 * lPadLen N a + 1) := by
      rw [size_prod, S2Basic_size_replicate]
    have hA3 : size (((N, a, c, i), List.replicate (lPadLen N a) ()), leastPrimeAbove N)
        = size ((N, a, c, i), List.replicate (lPadLen N a) ()) + size (leastPrimeAbove N) :=
      size_prod _
    have hpz : size (leastPrimeAbove N) ≤ 2 * N + 1 := by
      have h1 := S2Basic_leastPrime_le N hN
      have h2 := LTopRuns_size_le (leastPrimeAbove N)
      omega
    have hL : lPadLen N a ≤ 4 * M := by
      rw [hLP]
      omega
    have hS2' : S2 ≤ 8 * N + 56 := by
      have h1 := LTopRuns_size_le (N + 1)
      omega
    rw [List.length_replicate] at hS3
    have hsx : size (LTopRuns_x0 N a c i)
        = size (((N, a, c, i), List.replicate (lPadLen N a) ()), leastPrimeAbove N)
          + (2 * lMu N a + 1) := by
      show size ((((N, a, c, i), List.replicate (lPadLen N a) ()), leastPrimeAbove N),
        fieldOf (lMu N a)) = _
      rw [size_prod, LField_size_fl, LField_fieldOf_len]
    have hK := LTopRuns_K N a c hN ha hac
    have hHL : size (lHL (lcOfIn N a c)) ≤ 4 * N ^ 2 + 1 := by
      have h : lHL (lcOfIn N a c) < 4 * N ^ 2 := (LLen_HL _ hok).2
      have := LTopRuns_size_le (lHL (lcOfIn N a c))
      omega
    have hQ : size (lQ (lcOfIn N a c)) ≤ 2 * lMu N a + 2 := by
      have hq : lQ (lcOfIn N a c) = 4 ^ lMu N a := (LLen_Q _ hok).1
      have hlt : 4 ^ lMu N a < 2 ^ (2 * lMu N a + 1) := by
        rw [show (4 : ℕ) ^ lMu N a = 2 ^ (2 * lMu N a) by rw [pow_mul]; norm_num]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h2 := Nat.size_le.2 (hq ▸ hlt)
      rw [size_nat]
      omega
    have hab : (a + 1) * (size c + 2) ≤ M * M := by
      have := LTopRuns_size_le c
      exact Nat.mul_le_mul (by omega) (by omega)
    have hNN : N * (N + 2) ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
    have hNN2 : N ^ 2 ≤ M * M := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hMM : 5 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
    have hY : size (LTopRuns_x0 N a c i)
        + (size i + size (lopIdxList (lcOfIn N a c)).length + (N * (N + 2) + 1 + 1))
        + (size (LTopRuns_x0 N a c i) + (N * (N + 2) + 1) + 1)
        + size (lHL (lcOfIn N a c)) + size (lQ (lcOfIn N a c)) + (a + 1) * (size c + 2) + 1
        ≤ 50 * (M * M) := by
      omega
    have hS4' : S4 ≤ CL * (50 * (M * M)) := le_trans hS4 (Nat.mul_le_mul_left CL hY)
    exact LTopRuns_spaceFin N c (size i) (size (N, a, c, i))
      (size ((N, a, c, i), List.replicate (lPadLen N a) ()))
      (size (((N, a, c, i), List.replicate (lPadLen N a) ()), leastPrimeAbove N))
      (lPadLen N a) (size (leastPrimeAbove N)) S2 S3 S4 CF CL M hM (by omega) (by omega) hsi
      hA0 hA2 hA3 hpz hL hS2' hS3 hS4'

end RingCSP.Sparse2
