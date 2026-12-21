module

public import RingCSP.TSPA.CoreRuns
public import RingCSP.WFree.WTop

@[expose] public section

namespace RingCSP.TSPA

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.Cont RingCSP.Cont.TM RingCSP.WFree

private theorem TopRuns_replicate_foldl (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) [] = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; simp [List.replicate_succ]

/-- The pad loop `wPadLoop`: `wPadLen t` steps of two. -/
private theorem TopRuns_padLoop_runs (t : DigT) :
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
    rw [TopRuns_replicate_foldl]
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

/-- Powers: `(A X)^e ≤ K^e (A Z)^(2e)` when `X ≤ K Z²`, `A ≥ 1`. -/
private theorem TopRuns_pow_absorb (A Z X K e : ℕ) (hA : 1 ≤ A) (hX : X ≤ K * Z ^ 2) :
    (A * X) ^ e ≤ K ^ e * (A * Z) ^ (2 * e) := by
  calc (A * X) ^ e ≤ (A * (K * Z ^ 2)) ^ e := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hX) e
    _ = K ^ e * A ^ e * (Z ^ 2) ^ e := by ring
    _ ≤ K ^ e * A ^ (2 * e) * (Z ^ 2) ^ e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (by omega)))
    _ = K ^ e * (A * Z) ^ (2 * e) := by ring

/-- `X^e ≤ K^e Z^(2e)` when `X ≤ K Z²`. -/
private theorem TopRuns_pow_le (Z X K e : ℕ) (hX : X ≤ K * Z ^ 2) :
    X ^ e ≤ K ^ e * Z ^ (2 * e) := by
  calc X ^ e ≤ (K * Z ^ 2) ^ e := Nat.pow_le_pow_left hX e
    _ = K ^ e * Z ^ (2 * e) := by ring

private theorem TopRuns_flat_len (L : List Bool) : (L.flatMap fun b => [true, b]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [List.flatMap_cons, ih]; omega

private theorem TopRuns_encNat_len (x : ℕ) : (encNat x).length = 2 * (Nat.bits x).length + 1 := by
  unfold encNat
  rw [List.length_append, TopRuns_flat_len]
  simp

private theorem TopRuns_size_le_enc (x : ℕ) : size x ≤ (encNat x).length := by
  rw [TopRuns_encNat_len, size_nat, Nat.size_eq_bits_len]
  omega

private theorem TopRuns_enc_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    (encNat x).length ≤ (encNats l).length := by
  unfold encNats
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)

private theorem TopRuns_size_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    size x ≤ (encNats l).length :=
  (TopRuns_size_le_enc x).trans (TopRuns_enc_mem l x hx)

private theorem TopRuns_len_le (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
    have h1 := TopRuns_encNat_len x
    have h2 : (encNats (x :: l)).length = (encNat x).length + (encNats l).length := by
      simp only [encNats, List.flatMap_cons, List.length_append]
    rw [h2]
    simp only [List.length_cons]
    omega

private theorem TopRuns_flat_triples (l : List (ℕ × ℕ × ℕ)) :
    ((l.map fun a => [a.1, a.2.1, a.2.2]).flatten).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih,
      List.length_cons, List.length_nil]; omega

/-- The decoded digraph has size at most quadratic in the input length. -/
private theorem TopRuns_size_t (G : Digraph) (t : DigT) (ht : toDig t = G) :
    size t ≤ 4 * ((encNats G.nats).length + 1) ^ 2 := by
  have hn : t.1 = G.n := congrArg Digraph.n ht
  have hW : t.2.1 = G.W := congrArg Digraph.W ht
  have ha : t.2.2 = G.arcs := congrArg Digraph.arcs ht
  have hst : size t = size t.1 + (size t.2.1 + size t.2.2) := by
    rw [size_prod t, size_prod t.2]
  have hmemn : G.n ∈ G.nats := by unfold Digraph.nats; simp
  have hmemW : G.W ∈ G.nats := by unfold Digraph.nats; simp
  have hmema : ∀ a ∈ G.arcs, a.1 ∈ G.nats ∧ a.2.1 ∈ G.nats ∧ a.2.2 ∈ G.nats := by
    intro a ha'
    unfold Digraph.nats
    refine ⟨?_, ?_, ?_⟩ <;> apply List.mem_append_right <;>
      exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨a, ha', rfl⟩, by simp⟩
  have hlen : G.arcs.length ≤ (encNats G.nats).length := by
    refine le_trans ?_ (TopRuns_len_le G.nats)
    have hnl : G.nats.length = 3 + 3 * G.arcs.length := by
      unfold Digraph.nats
      rw [List.length_append, TopRuns_flat_triples]
      simp
    omega
  have hsa : ∀ a ∈ G.arcs, size a ≤ 3 * (encNats G.nats).length := by
    intro a ha'
    obtain ⟨h1, h2, h3⟩ := hmema a ha'
    have e1 := TopRuns_size_mem _ _ h1
    have e2 := TopRuns_size_mem _ _ h2
    have e3 := TopRuns_size_mem _ _ h3
    rw [size_prod, size_prod]
    omega
  have hsarcs := size_list_le' G.arcs _ _ hlen hsa
  have hm := TopRuns_size_mem _ _ hmemn
  have hw := TopRuns_size_mem _ _ hmemW
  have h3 := Nat.mul_le_mul_right (3 * (encNats G.nats).length + 1) hlen
  rw [hst, hn, hW, ha]
  nlinarith

/-- `1 ≤ aLam`: the sum has the term of index `0` (`n ≥ 2`), and each term is at least `1`. -/
private theorem TopRuns_aLam_pos (c : ℝ) (G : Digraph) (hn : 2 ≤ G.n) : 1 ≤ aLam c G := by
  unfold aLam
  have hmem : (0 : ℕ) ∈ List.range ((G.n * G.n) ^ rA G.n) :=
    List.mem_range.2 (pow_pos (Nat.mul_pos (by omega) (by omega)) _)
  exact le_trans (Nat.le_add_left 1 _) (List.le_sum_of_mem (List.mem_map.2 ⟨0, hmem, rfl⟩))

/-- **U3.** `thm:tsp`, minimum through the ALSX sparsification: the machine `minTopA` outputs
`optWord (minRefA G)`, with time polynomial in `aLam · (n + W + |input| + 2)` and space
polynomial in `n + |input| + 2`. -/
theorem minTopA_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      ∃ T S : ℕ, (minTopA c1 cp x0).Runs (encNats G.nats) T S (optWord (minRefA G)) ∧
        T ≤ c * (aLam c' G * (G.n + G.W + (encNats G.nats).length + 2)) ^ e ∧
        S ≤ c * (G.n + (encNats G.nats).length + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', cc, ee, hT2⟩ := minCoreA_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', 300 * (cc * 6 ^ ee + 1), 2 * ee + 2, ?_⟩
  intro G hG hn
  obtain ⟨t, ht_def⟩ : ∃ t : DigT, t = decDig (encNats G.nats) := ⟨_, rfl⟩
  have ht : toDig t = G := by rw [ht_def]; exact decDig_enc G
  have hn1 : t.1 = G.n := congrArg Digraph.n ht
  have hW1 : t.2.1 = G.W := congrArg Digraph.W ht
  have hwf : (toDig t).WellFormed := by rw [ht]; exact hG
  have hn2 : 2 ≤ t.1 := by rw [hn1]; exact hn
  obtain ⟨T, S, hr, hT, hS⟩ := hT2 t hwf hn2
  rw [ht] at hr hT
  have hp := TopRuns_padLoop_runs t
  rw [TopRuns_replicate_foldl] at hp
  have hb := Stepped.bind_runs hp hr
  have hb2 : (Stepped.bind wPadLoop (minCoreA c1 cp x0)).Runs (decDig (encNats G.nats))
      (2 * wPadLen t + 1 + T) (max (size t + 4 * (size t + wPadLen t + 2)) S + 1)
      (minRefA G) := by
    rw [← ht_def]; exact hb
  have hsz := TopRuns_size_t G t ht
  refine ⟨2 * wPadLen t + 1 + T, max (size t + 4 * (size t + wPadLen t + 2)) S + 1, ?_, ?_, ?_⟩
  · unfold minTopA
    exact Stepped.mapOut_runs (Stepped.mapIn_runs hb2)
  · -- time
    obtain ⟨D, hDdef⟩ : ∃ D, D = G.n * G.W := ⟨_, rfl⟩
    have hnW0 : t.1 * t.2.1 = D := by rw [hn1, hW1, hDdef]
    set M := (encNats G.nats).length with hMdef
    clear_value M
    have hA1 : 1 ≤ aLam c' G := TopRuns_aLam_pos c' G hn
    set A := aLam c' G with hAdef
    clear_value A
    set Zt := G.n + G.W + M + 2 with hZt
    clear_value Zt
    have hMZt : M + 1 ≤ Zt := by omega
    have hnZt : G.n ≤ Zt := by omega
    have hWZt : G.W ≤ Zt := by omega
    have hZt2 : 2 ≤ Zt := by omega
    have hZtsq : Zt ≤ Zt ^ 2 := Nat.le_self_pow two_ne_zero Zt
    have hDZt : D ≤ Zt * Zt := by rw [hDdef]; exact Nat.mul_le_mul hnZt hWZt
    have hZZt : Zt * Zt = Zt ^ 2 := by ring
    have hYt : size t + t.1 * t.2.1 + 2 ≤ 6 * Zt ^ 2 := by
      have h1 : (M + 1) ^ 2 ≤ Zt ^ 2 := Nat.pow_le_pow_left hMZt 2
      rw [hnW0]
      linarith
    have hTm : cc * (A * (size t + t.1 * t.2.1 + 2)) ^ ee ≤ cc * 6 ^ ee * (A * Zt) ^ (2 * ee) := by
      have := TopRuns_pow_absorb A Zt _ 6 ee hA1 hYt
      calc cc * (A * (size t + t.1 * t.2.1 + 2)) ^ ee ≤ cc * (6 ^ ee * (A * Zt) ^ (2 * ee)) :=
            Nat.mul_le_mul_left _ this
        _ = cc * 6 ^ ee * (A * Zt) ^ (2 * ee) := by ring
    have hP : Zt ≤ A * Zt := Nat.le_mul_of_pos_left Zt hA1
    set P := A * Zt with hPdef
    clear_value P
    have hPE1 : 1 ≤ P ^ (2 * ee) := Nat.one_le_pow _ _ (by omega)
    have hT0 : T ≤ cc * (A * (size t + t.1 * t.2.1 + 2)) ^ ee := hT
    have hT' : T ≤ cc * 6 ^ ee * P ^ (2 * ee) := le_trans hT0 hTm
    have hPE : P ^ (2 * ee) ≤ P ^ (2 * ee + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpad : 2 * wPadLen t + 1 ≤ 9 * P := by
      have hPt : Zt ≤ P := hP
      unfold wPadLen; rw [hn1]; omega
    have hPP : P ≤ P ^ (2 * ee + 2) := Nat.le_self_pow (by omega) P
    calc 2 * wPadLen t + 1 + T ≤ 9 * P ^ (2 * ee + 2) + cc * 6 ^ ee * P ^ (2 * ee + 2) :=
          Nat.add_le_add (hpad.trans (Nat.mul_le_mul_left 9 hPP))
            (hT'.trans (Nat.mul_le_mul_left _ hPE))
      _ = (9 + cc * 6 ^ ee) * P ^ (2 * ee + 2) := by ring
      _ ≤ 300 * (cc * 6 ^ ee + 1) * P ^ (2 * ee + 2) :=
          Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (cc * 6 ^ ee)])
  · -- space
    set M := (encNats G.nats).length with hMdef
    clear_value M
    set Zs := G.n + M + 2 with hZs
    clear_value Zs
    have hMZs : M + 1 ≤ Zs := by omega
    have hnZs : G.n ≤ Zs := by omega
    have hZs2 : 2 ≤ Zs := by omega
    have hZZ : Zs ≤ Zs ^ 2 := Nat.le_self_pow two_ne_zero Zs
    have h1 : (M + 1) ^ 2 ≤ Zs ^ 2 := Nat.pow_le_pow_left hMZs 2
    have hX1 : size t + t.1 + 2 ≤ 6 * Zs ^ 2 := by
      rw [hn1]
      linarith
    have hsz_s : size t ≤ 4 * Zs ^ 2 := by linarith
    have hSm : cc * (size t + t.1 + 2) ^ ee ≤ cc * 6 ^ ee * Zs ^ (2 * ee) := by
      have := TopRuns_pow_le Zs _ 6 ee hX1
      calc cc * (size t + t.1 + 2) ^ ee ≤ cc * (6 ^ ee * Zs ^ (2 * ee)) := Nat.mul_le_mul_left _ this
        _ = cc * 6 ^ ee * Zs ^ (2 * ee) := by ring
    have hSpad : 4 * (size t + wPadLen t + 2) ≤ 40 * Zs ^ 2 := by
      unfold wPadLen; rw [hn1]; linarith
    have hE1 : Zs ^ (2 * ee) ≤ Zs ^ (2 * ee + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hE2 : Zs ^ 2 ≤ Zs ^ (2 * ee + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hE3 : 1 ≤ Zs ^ (2 * ee + 2) := Nat.one_le_pow _ _ (by omega)
    have hKE : cc * 6 ^ ee * Zs ^ (2 * ee) ≤ cc * 6 ^ ee * Zs ^ (2 * ee + 2) :=
      Nat.mul_le_mul_left _ hE1
    have hSb : S ≤ cc * 6 ^ ee * Zs ^ (2 * ee + 2) := hS.trans (hSm.trans hKE)
    have hfin : max (size t + 4 * (size t + wPadLen t + 2)) S + 1 ≤
        300 * (cc * 6 ^ ee + 1) * Zs ^ (2 * ee + 2) := by
      have e : 300 * (cc * 6 ^ ee + 1) * Zs ^ (2 * ee + 2) =
          300 * (cc * 6 ^ ee * Zs ^ (2 * ee + 2)) + 300 * Zs ^ (2 * ee + 2) := by ring
      rw [e]
      have hK0 := Nat.zero_le (cc * 6 ^ ee * Zs ^ (2 * ee + 2))
      have hmax : max (size t + 4 * (size t + wPadLen t + 2)) S ≤
          44 * Zs ^ (2 * ee + 2) + cc * 6 ^ ee * Zs ^ (2 * ee + 2) :=
        max_le (by linarith) (by linarith)
      linarith
    exact hfin

end RingCSP.TSPA
