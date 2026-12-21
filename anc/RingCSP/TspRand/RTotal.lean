module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RLayout

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- Helper: a variable of a constraint scope is below `rNv`. -/
theorem RTotal_scope_lt (P : Digraph) (r : List ℕ) (h : ℕ) (x : ℕ)
    (hx : x ∈ rScope P r h) : x < rNv P r := by
  unfold rScope at hx
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hbl : b ∈ rBList (tZ P.n) := (List.mem_filter.1 hb).1
  have h1 := rOff_add_le P r b hbl
  have h2 : i < rBits P r b := List.mem_range.1 hi
  omega

/-- Helper: a constraint scope has no repeated variable. -/
theorem RTotal_scope_nodup (P : Digraph) (r : List ℕ) (h : ℕ) : (rScope P r h).Nodup := by
  unfold rScope
  rw [List.nodup_flatMap]
  refine ⟨fun b _ => ?_, ?_⟩
  · exact List.Nodup.map (fun a b' hab => by simpa using hab) List.nodup_range
  · refine List.Pairwise.imp_of_mem ?_ ((List.Nodup.filter _ (rBList_nodup _)))
    intro b b' hb hb' hne
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hx'
    have hbl : b ∈ rBList (tZ P.n) := (List.mem_filter.1 hb).1
    have hbl' : b' ∈ rBList (tZ P.n) := (List.mem_filter.1 hb').1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, hj'⟩ := List.mem_map.1 hx'
    have hi' : i < rBits P r b := List.mem_range.1 hi
    have hj'' : j < rBits P r b' := List.mem_range.1 hj
    have hne' : b ≠ b' := fun e => hne (by rw [e])
    exact rOff_disj P r b b' hbl hbl' hne' i j hi' hj'' hj'.symm

/-- Helper: a finite sum over `range` as a list sum. -/
theorem RTotal_listSum (z : ℕ) (f : ℕ → ℝ) : ((List.range z).map f).sum = ∑ i ∈ range z, f i := by
  induction z with
  | zero => simp
  | succ z ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem rBCspD_wf (P : Digraph) (r : List ℕ) : (rBCspD P r).WF := by
  unfold BCsp.WF
  refine ⟨fun d hd => ?_, fun s hs => ?_⟩
  · simp only [rBCspD, BCsp.dom, List.mem_replicate] at hd
    omega
  · simp only [rBCspD, BCsp.sc, List.mem_map, List.mem_range] at hs
    obtain ⟨h, _, rfl⟩ := hs
    have hn : (rBCspD P r).n = rNv P r := by simp [rBCspD, BCsp.n, BCsp.dom]
    refine ⟨RTotal_scope_nodup P r h, fun x hx => ?_⟩
    rw [hn]
    exact RTotal_scope_lt P r h x hx

theorem rBCspD_m (P : Digraph) (r : List ℕ) : (rBCspD P r).m = tZ P.n := by
  simp [rBCspD, BCsp.m, BCsp.sc]

theorem bCw_rBCspD (P : Digraph) (r : List ℕ) (k : ℕ) (hk : k < tZ P.n) :
    bCw (rBCspD P r) k = (rScope P r k).length := by
  unfold bCw
  have hs : (rBCspD P r).scope k = rScope P r k := by
    simp [rBCspD, BCsp.scope, BCsp.sc, hk]
  rw [hs]
  have hcon : ∀ x ∈ rScope P r k, Real.logb 2 ((rBCspD P r).domAt x) = 1 := by
    intro x hx
    have hx' := RTotal_scope_lt P r k x hx
    have hd : (rBCspD P r).domAt x = 2 := by
      simp [rBCspD, BCsp.domAt, BCsp.dom, hx']
    rw [hd]
    norm_num [Real.logb_self_eq_one]
  rw [List.map_congr_left hcon]
  simp

theorem bTw_rBCspD_le (P : Digraph) (r : List ℕ) : bTw (rBCspD P r) ≤ 2 * (rNv P r : ℝ) := by
  unfold bTw
  rw [rBCspD_m, RTotal_listSum]
  rw [Finset.sum_congr rfl fun k hk => bCw_rBCspD P r k (Finset.mem_range.1 hk)]
  -- the combinatorial core, in `ℕ`
  have hlen : ∀ h, (rScope P r h).length = ((rScBlocks P h).map (rBits P r)).sum := by
    intro h
    simp [rScope, List.length_flatMap, List.length_map, List.length_range]
  have hset : ∀ h, (rScope P r h).length =
      ∑ b ∈ (rBList (tZ P.n)).toFinset.filter (fun b => b.1 = h ∨ b.2 = h), rBits P r b := by
    intro h
    have e : (rScBlocks P h).toFinset =
        (rBList (tZ P.n)).toFinset.filter (fun b => b.1 = h ∨ b.2 = h) := by
      ext b
      simp [rScBlocks]
    have hnd : (rScBlocks P h).Nodup := List.Nodup.filter _ (rBList_nodup _)
    rw [hlen h, ← List.sum_toFinset _ hnd, e]
  have hnv : rNv P r = ∑ b ∈ (rBList (tZ P.n)).toFinset, rBits P r b := by
    unfold rNv
    rw [List.sum_toFinset _ (rBList_nodup _)]
  have key : ∑ h ∈ range (tZ P.n),
      ∑ b ∈ (rBList (tZ P.n)).toFinset.filter (fun b => b.1 = h ∨ b.2 = h), rBits P r b ≤
        2 * ∑ b ∈ (rBList (tZ P.n)).toFinset, rBits P r b := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb' := (rBList_mem _ _).1 (List.mem_toFinset.1 hb)
    have h1 : ∀ h ∈ range (tZ P.n),
        (if b.1 = h ∨ b.2 = h then rBits P r b else 0) ≤
          (if b.1 = h then rBits P r b else 0) + (if b.2 = h then rBits P r b else 0) := by
      intro h _
      by_cases e1 : b.1 = h <;> by_cases e2 : b.2 = h <;> simp [e1, e2]
    calc _ ≤ ∑ h ∈ range (tZ P.n),
          ((if b.1 = h then rBits P r b else 0) + (if b.2 = h then rBits P r b else 0)) :=
          Finset.sum_le_sum h1
      _ = 2 * rBits P r b := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq, hb'.1, hb'.2]; ring
  have hnat : ∑ h ∈ range (tZ P.n), (rScope P r h).length ≤ 2 * rNv P r := by
    rw [hnv]
    simp only [hset]
    exact key
  exact_mod_cast hnat

end RingCSP.TspRand
