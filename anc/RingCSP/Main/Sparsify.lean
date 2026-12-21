module

public import RingCSP.Main.MainDefs
public import RingCSP.Front.Count
public import UniformInK.Tree.Tree
public import UniformInK.Spars.Main
public import UniformInK.Top.Leaves
public import UniformInK.Top.Budget
public import CountKSatRate.Leaf

@[expose] public section

namespace RingCSP.Main

open Groundwork Groundwork.Sparsify CountKSat UniformInK RingCSP.Front

/-- **K01a.** The two counting functions agree. -/
theorem numSat_eq_cntN (n : ℕ) (G : RCNF) : G.numSat n = CountKSat.cntN n G := by
  unfold RCNF.numSat CountKSat.cntN
  congr 1
  refine Finset.filter_congr fun a _ => ?_
  simp only [RCNF.eval, RCNF.clauseEval, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    CountKSat.ext]

/-- **K01a.** The leaves of the walk are the leaves of `stepC (thetaU τ) k`, tagged. -/
theorem leaves_spStep (k d : ℕ) (p : ℕ × List Unit) (x : CNode) :
    leaves (spStep k) d (p, x) = (leaves (stepC (thetaU p.1) k) d x).map (Prod.mk p) := by
  induction d generalizing x with
  | zero => simp [leaves]
  | succ d ih =>
    cases h : stepC (thetaU p.1) k x with
    | none =>
      have : spStep k (p, x) = none := by simp [spStep, h]
      simp [leaves, this, h]
    | some lh =>
      have : spStep k (p, x) = some ((p, lh.1), (p, lh.2)) := by simp [spStep, h]
      simp [leaves, this, h, ih, List.map_append]

/-- **K01a.** The rounds of the walk are the rounds of `stepC (thetaU τ) k`, tagged. -/
theorem round_spStep_iterate (k i : ℕ) (p : ℕ × List Unit) (st out : List CNode) :
    (round (spStep k))^[i] (st.map (Prod.mk p), out.map (Prod.mk p)) =
      Prod.map (List.map (Prod.mk p)) (List.map (Prod.mk p))
        ((round (stepC (thetaU p.1) k))^[i] (st, out)) := by
  induction i generalizing st out with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases st with
    | nil => simpa [Sparsify.round] using ih [] out
    | cons x r =>
      cases h : stepC (thetaU p.1) k x with
      | none =>
        have : spStep k (p, x) = none := by simp [spStep, h]
        simpa [Sparsify.round, this, h] using ih r (x :: out)
      | some lh =>
        have : spStep k (p, x) = some ((p, lh.1), (p, lh.2)) := by simp [spStep, h]
        simpa [Sparsify.round, this, h] using ih (lh.1 :: lh.2 :: r) out

/-- **K01a. The sparsification interface.** For `k ≥ 1`, `s ≥ s0U k` and a formula `ψ` on `n`
variables with nonempty clauses of width `≤ k`: at most `2^{⌊n/2^s⌋+1}` leaves; at every leaf the
walk stops, the tag is unchanged, and the leaf formula is on `n` variables with nonempty clauses
of width `≤ k` and at most `2^{betaU k s}·n` clauses; and the counts add up. -/
theorem spLeaves_spec (k s n : ℕ) (hk : 1 ≤ k) (hs : s0U k ≤ s) (ψ : RCNF)
    (hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) :
    (spLeaves k s n ψ).length ≤ 2 ^ (n / 2 ^ s + 1) ∧
    (∀ y ∈ spLeaves k s n ψ, spStep k y = none ∧ y.1 = (spIn s n ψ).1 ∧ (leafG y).WF n ∧
      (∀ cl ∈ leafG y, cl ≠ [] ∧ cl.length ≤ k) ∧ (leafG y).length ≤ 2 ^ betaU k s * n) ∧
    ψ.numSat n = ((spLeaves k s n ψ).map fun y => (leafG y).numSat n).sum := by
  obtain ⟨hk2, h8⟩ := (stParU k s hk).2 hs
  have hC := (stParU k s hk).1
  obtain ⟨T1, T2, T3, -⟩ := stTreeU stIfaceU k (PaddedDescent.tauOf s) n hk hk2 h8 ψ hψ
  set p : ℕ × List Unit := (PaddedDescent.tauOf s, List.replicate n ()) with hp
  have hL : spLeaves k s n ψ = (leaves (stepC (thetaU (PaddedDescent.tauOf s)) k)
      (bsumU (PaddedDescent.tauOf s) k * n) (rootC (List.replicate n (), ψ))).map (Prod.mk p) :=
    leaves_spStep k _ p _
  have hleaf : ∀ x ∈ leaves (stepC (thetaU (PaddedDescent.tauOf s)) k)
      (bsumU (PaddedDescent.tauOf s) k * n) (rootC (List.replicate n (), ψ)),
      (CountKSatRate.leafM x).length ≤ (UniformInK.leafCU (PaddedDescent.tauOf s) k + 2) * n ∧
      PaddedDescent.F.Mark.WfL k n [CountKSatRate.leafM x] ∧
      PaddedDescent.F.Mark.nSat n (CountKSatRate.leafM x) = cntN n (leafF x) := by
    intro x hx
    obtain ⟨_, hlen, h1, ho, hsd⟩ := T2 x hx
    obtain ⟨s1, s2, -, s4⟩ := CountKSatRate.Leaf.spec hk h1 ho hsd
    exact ⟨s1.trans hlen, s2, s4⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, List.length_map]
    exact T1.trans (stLeavesU k n s hk hs)
  · intro y hy
    rw [hL] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨l1, l2, -⟩ := hleaf x hx
    have hW := l2 _ (List.mem_singleton_self _)
    refine ⟨?_, rfl, fun cl hcl l hl => (hW cl hcl).2.2 l hl,
      fun cl hcl => ⟨(hW cl hcl).1, (hW cl hcl).2.1⟩, ?_⟩
    · simp [spStep, hp, (T2 x hx).1]
    · exact l1.trans (Nat.mul_le_mul_right n hC)
  · rw [numSat_eq_cntN, T3, hL, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [leafG, numSat_eq_cntN, ← (hleaf x hx).2.2]
    rfl

end RingCSP.Main
