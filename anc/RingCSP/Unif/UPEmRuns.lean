module

public import RingCSP.Unif.UPathDefs
public import RingCSP.Unif.UPEmBig

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

variable {Node : Type} (T : UTree Node UO) (need : Node → ℕ) (wr : OInstr UO → List ℕ)

/-- **P02.** -/
theorem emitM_runs [HasSize Node] (root : Node) (hh : ∀ m, T.Reach root m → T.HeightOK m)
    (N : ℕ) (hN : ∀ m, T.ReachE root m → need m ≤ N) (S : ℕ)
    (hS : ∀ i, size ((T.emitM need wr).step^[i] ((T.emitM need wr).init root)) ≤ S) :
    (T.emitM need wr).Runs root (2 * T.uwork (T.height root) root + N + 1) S
      (encNats ((T.emitF (T.height root) root 0).flatMap wr)) := by
  have hfun : (T.emitM need wr).next = (T.emitM need wr).step := by
    funext s
    rcases s with ⟨st, nums, b, pad, _ | _⟩ <;> rfl
  have hrun : ∀ n, (T.emitM need wr).run root n
      = (T.emitM need wr).step^[n] ((T.emitM need wr).init root) := by
    intro n
    unfold Stepped.run
    rw [hfun]
  have hhalt : ∀ (k : ℕ) (s : EmState Node), s.2.2.2.2 = true → (T.emStep need wr)^[k] s = s := by
    intro k s hs
    rcases s with ⟨a, b, c, d, e⟩
    simp only at hs
    subst hs
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  obtain ⟨t, ht, pad', -, -, he⟩ := emStep_big T need wr root hh N hN [] [] 0 []
  have hinit : (T.emitM need wr).init root = (([UTree.frame0 root], [], 0, [], false) : EmState Node) := rfl
  have hiter : (T.emitM need wr).step^[t] ((T.emitM need wr).init root)
      = T.deliverU wr (0 + T.ulen (T.height root) root - 1) [] ([] ++ (T.emitF (T.height root) root 0).flatMap wr)
        (0 + T.ulen (T.height root) root) pad' := he
  have hst : ((T.emitM need wr).step^[t] ((T.emitM need wr).init root)).2.2.2.2 = true := by
    rw [hiter]
    rfl
  have hout : (T.emitM need wr).out ((T.emitM need wr).step^[t] ((T.emitM need wr).init root))
      = some (encNats ((T.emitF (T.height root) root 0).flatMap wr)) := by
    rw [hiter]
    rfl
  have hT : t ≤ 2 * T.uwork (T.height root) root + N + 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, 2 * T.uwork (T.height root) root + N + 1 = k + t :=
    ⟨_, (Nat.sub_add_cancel hT).symm⟩
  have hrunT : (T.emitM need wr).run root (2 * T.uwork (T.height root) root + N + 1)
      = (T.emitM need wr).step^[t] ((T.emitM need wr).init root) := by
    rw [hrun, hk, Function.iterate_add_apply]
    exact hhalt k _ hst
  exact Stepped.runs_of_run (by rw [hrunT]; exact hout) (fun n => by rw [hrun]; exact hS n)

/- Old proof of `emitM_runs` (before the ReachE revision), for porting:

theorem emitM_runs [HasSize Node] (root : Node) (hh : ∀ m, T.Reach root m → T.HeightOK m)
    (N : ℕ) (hN : ∀ m, T.Reach root m → need m ≤ N) (S : ℕ)
    (hS : ∀ i, size ((T.emitM need wr).step^[i] ((T.emitM need wr).init root)) ≤ S) :
    (T.emitM need wr).Runs root (2 * T.uwork (T.height root) root + N + 1) S
      (encNats ((T.emitF (T.height root) root 0).flatMap wr)) := by
  have hfun : (T.emitM need wr).next = (T.emitM need wr).step := by
    funext s
    rcases s with ⟨st, nums, b, pad, _ | _⟩ <;> rfl
  have hrun : ∀ n, (T.emitM need wr).run root n
      = (T.emitM need wr).step^[n] ((T.emitM need wr).init root) := by
    intro n
    unfold Stepped.run
    rw [hfun]
  have hhalt : ∀ (k : ℕ) (s : EmState Node), s.2.2.2.2 = true → (T.emStep need wr)^[k] s = s := by
    intro k s hs
    rcases s with ⟨a, b, c, d, e⟩
    simp only at hs
    subst hs
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  obtain ⟨t, ht, pad', -, -, he⟩ := emStep_big T need wr root hh N hN [] [] 0 []
  have hinit : (T.emitM need wr).init root = (([UTree.frame0 root], [], 0, [], false) : EmState Node) := rfl
  have hiter : (T.emitM need wr).step^[t] ((T.emitM need wr).init root)
      = T.deliverU wr (0 + T.ulen (T.height root) root - 1) [] ([] ++ (T.emitF (T.height root) root 0).flatMap wr)
        (0 + T.ulen (T.height root) root) pad' := he
  have hst : ((T.emitM need wr).step^[t] ((T.emitM need wr).init root)).2.2.2.2 = true := by
    rw [hiter]
    rfl
  have hout : (T.emitM need wr).out ((T.emitM need wr).step^[t] ((T.emitM need wr).init root))
      = some (encNats ((T.emitF (T.height root) root 0).flatMap wr)) := by
    rw [hiter]
    rfl
  have hT : t ≤ 2 * T.uwork (T.height root) root + N + 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, 2 * T.uwork (T.height root) root + N + 1 = k + t :=
    ⟨_, (Nat.sub_add_cancel hT).symm⟩
  have hrunT : (T.emitM need wr).run root (2 * T.uwork (T.height root) root + N + 1)
      = (T.emitM need wr).step^[t] ((T.emitM need wr).init root) := by
    rw [hrun, hk, Function.iterate_add_apply]
    exact hhalt k _ hst
  exact Stepped.runs_of_run (by rw [hrunT]; exact hout) (fun n => by rw [hrun]; exact hS n)
-/

end RingCSP.Unif
