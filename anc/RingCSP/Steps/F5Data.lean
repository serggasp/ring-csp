module

public import RingCSP.Steps.HamDefs
public import RingCSP.Cont.IODefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

private theorem FILE_arc (a : ℕ × ℕ × ℕ) (r : List ℕ) :
    parseArc ([a.1, a.2.1, a.2.2] ++ r) = (a, r) := by
  simp [parseArc]

private theorem FILE_fold (L : List (ℕ × ℕ × ℕ)) (acc : List (ℕ × ℕ × ℕ)) (rest : List ℕ) :
    (List.replicate L.length ()).foldl
      (fun (st : List (ℕ × ℕ × ℕ) × List ℕ) (_ : Unit) => (st.1 ++ [(parseArc st.2).1], (parseArc st.2).2))
      (acc, (L.map fun a => [a.1, a.2.1, a.2.2]).flatten ++ rest) = (acc ++ L, rest) := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [FILE_arc, ih]
    simp

private theorem FILE_len (M : List (ℕ × ℕ × ℕ)) :
    M.length ≤ (M.map fun a => [a.1, a.2.1, a.2.2]).flatten.length := by
  induction M with
  | nil => simp
  | cons c M ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil]
    omega

private theorem FILE_loop (L : List (ℕ × ℕ × ℕ)) (rest : List ℕ) :
    loopIO parseArc L.length ((L.map fun a => [a.1, a.2.1, a.2.2]).flatten ++ rest) = (L, rest) := by
  have hlen : L.length ≤ ((L.map fun a => [a.1, a.2.1, a.2.2]).flatten ++ rest).length := by
    rw [List.length_append]
    have := FILE_len L
    omega
  unfold loopIO
  rw [Nat.min_eq_left hlen, FILE_fold]
  simp

theorem parse_nats (G : Digraph) (hwf : G.WellFormed) (r : List ℕ) :
    toDig (parseDigRest (G.nats ++ r)).1 = G ∧ (parseDigRest (G.nats ++ r)).2 = r := by
  have h : parseDigRest (G.nats ++ r) = ((G.n, G.W, G.arcs), r) := by
    have h1 := FILE_loop G.arcs r
    simp only [parseDigRest, Digraph.nats, List.cons_append, List.nil_append,
      List.headD_cons, List.drop_succ_cons, List.drop_zero]
    rw [h1]
  rw [h]
  exact ⟨rfl, rfl⟩

theorem tDelta_pow (η : ℕ) (hη : 1 ≤ η) : tDelta (2 ^ η + 1) = η ∧ padN (2 ^ η + 1) = 2 ^ η + 1 := by
  have h : tDelta (2 ^ η + 1) = η := by
    unfold tDelta
    have h2 : 2 ^ η + 1 - 1 = 2 ^ η := Nat.add_sub_cancel _ _
    rw [h2, Nat.clog_pow 2 η (by norm_num)]
    omega
  refine ⟨h, ?_⟩
  unfold padN
  rw [h]

theorem outIdx_le (G : Digraph) (hwf : G.WellFormed) (hn : 1 ≤ G.n)
    (hdeg : ∀ v < G.n, ((List.range G.arcs.length).filter fun i =>
      (G.arcs.getD i (0, 0, 0)).1 = v).length ≤ ⌈Real.logb 2 G.n ^ 4⌉₊) :
    ∀ v, (outIdx G v).length ≤ tDeg G.n := by
  intro v
  by_cases hv : v < G.n
  · have h1 := hdeg v hv
    have h3 : (outIdx G v).length = ((List.range G.arcs.length).filter fun i =>
        (G.arcs.getD i (0, 0, 0)).1 = v).length := rfl
    have hn' : (1:ℝ) ≤ (G.n:ℝ) := by exact_mod_cast hn
    have hpos : (0:ℝ) < (G.n:ℝ) := by linarith
    have hx : G.n < 2 ^ (Nat.log 2 G.n).succ := Nat.lt_pow_succ_log_self (by norm_num) G.n
    have hx' : (G.n:ℝ) < (2:ℝ) ^ ((Nat.log 2 G.n).succ) := by exact_mod_cast hx
    have hl := Real.logb_lt_logb (b := 2) (by norm_num) hpos hx'
    have hl2 : Real.logb 2 ((2:ℝ) ^ ((Nat.log 2 G.n).succ)) = ((Nat.log 2 G.n : ℕ) : ℝ) + 1 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      push_cast; ring
    rw [hl2] at hl
    have h0 : 0 ≤ Real.logb 2 (G.n:ℝ) := Real.logb_nonneg (by norm_num) hn'
    have h2 : ⌈Real.logb 2 G.n ^ 4⌉₊ ≤ tDeg G.n := by
      unfold tDeg
      rw [Nat.ceil_le]
      push_cast
      gcongr
    rw [h3]
    exact h1.trans h2
  · have hz : outIdx G v = [] := by
      unfold outIdx
      rw [List.filter_eq_nil_iff]
      intro i hi heq
      rw [List.mem_range] at hi
      have ht : (arcAt G i).1 < G.n := by
        unfold arcAt
        rw [List.getD_eq_getElem _ _ hi]
        exact (hwf.1 _ (List.getElem_mem hi)).1
      simp only [decide_eq_true_eq] at heq
      omega
    rw [hz]
    exact Nat.zero_le _

end RingCSP.Steps
