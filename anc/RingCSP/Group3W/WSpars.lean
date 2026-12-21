module

public import RingCSP.Group3W.WTreeDefs
public import RingCSP.Main.Sparsify
public import SparsificationLemma.One

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Main UniformInK

/-- Pointwise: the leaves below a node partition its satisfying assignments. -/
private theorem WSpars_leaves (θ : ℕ → ℕ) (k D : ℕ) (b : ℕ → Bool) (x : CountKSat.CNode) :
    ((Groundwork.Sparsify.leaves (CountKSat.stepC θ k) D x).map fun y =>
      if SparsificationLemma.Sat b (CountKSat.leafF y) then (1 : ℤ) else 0).sum =
      if SparsificationLemma.Sat b (CountKSat.leafF x) then 1 else 0 := by
  induction D generalizing x with
  | zero => simp [Groundwork.Sparsify.leaves]
  | succ D ih =>
    cases hp : WidthK.Prog.pickK θ k x.1 with
    | none =>
      have hst : CountKSat.stepC θ k x = none := by simp [CountKSat.stepC, hp]
      simp [Groundwork.Sparsify.leaves, hst]
    | some HP =>
      obtain ⟨H, P⟩ := HP
      simp only [Groundwork.Sparsify.leaves, SparsificationLemma.stepC_of_pickK hp,
        List.map_append, List.sum_append]
      rw [ih, ih]
      simp only [SparsificationLemma.sat_first, SparsificationLemma.sat_second hp]
      by_cases h1 : SparsificationLemma.Sat b (CountKSat.leafF x) <;>
        by_cases h2 : ∃ ω ∈ H, b ω.1 = ω.2 <;> simp [h1, h2]

private theorem WSpars_eval (G : RCNF) (b : ℕ → Bool) :
    G.eval b = true ↔ SparsificationLemma.Sat b G := by
  simp [RCNF.eval, RCNF.clauseEval, SparsificationLemma.Sat, List.all_eq_true,
    List.any_eq_true, beq_iff_eq]

private theorem WSpars_leafM {n : ℕ} {x : CountKSat.CNode}
    (hs : ∀ C ∈ x.2, C ∈ CountKSat.taut n ∨ ∃ l, C = [l]) (b : ℕ → Bool) :
    SparsificationLemma.Sat b (CountKSatRate.leafM x) ↔ SparsificationLemma.Sat b (CountKSat.leafF x) := by
  simp only [SparsificationLemma.Sat, CountKSatRate.leafM, CountKSat.leafF, List.mem_append,
    CountKSatRate.sideU, List.mem_dedup, List.mem_filter]
  constructor
  · intro h C hC
    rcases hC with hC | hC
    · rcases hs C hC with ht | ⟨l, rfl⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
        cases hb : b i
        · exact ⟨(i, false), by simp, hb⟩
        · exact ⟨(i, true), by simp, hb⟩
      · exact h _ (Or.inl ⟨hC, by simp⟩)
    · exact h C (Or.inr hC)
  · intro h C hC
    rcases hC with hC | hC
    · exact h C (Or.inl hC.1)
    · exact h C (Or.inr hC)

private theorem WSpars_swap {α β : Type} [Fintype β] (L : List α) (f : α → β → ℤ) :
    (L.map fun x => ∑ a : β, f x a).sum = ∑ a : β, (L.map fun x => f x a).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, Finset.sum_add_distrib]

/-- **Weighted sparsification.** -/
theorem wspars_sum (k s n : ℕ) (hk : 1 ≤ k) (hs : s0U k ≤ s) (ψ : RCNF)
    (hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) (W : (Fin n → Bool) → ℤ) :
    ∑ a : Fin n → Bool, (if ψ.eval (extB a) then W a else 0) =
      ((spLeaves k s n ψ).map fun y =>
        ∑ a : Fin n → Bool, if (leafG y).eval (extB a) then W a else 0).sum := by
  obtain ⟨hk2, h8⟩ := (stParU k s hk).2 hs
  obtain ⟨-, T2, -, -⟩ := stTreeU stIfaceU k (PaddedDescent.tauOf s) n hk hk2 h8 ψ hψ
  set p : ℕ × List Unit := (PaddedDescent.tauOf s, List.replicate n ()) with hp
  set L := Groundwork.Sparsify.leaves (CountKSat.stepC (thetaU (PaddedDescent.tauOf s)) k)
      (bsumU (PaddedDescent.tauOf s) k * n) (CountKSat.rootC (List.replicate n (), ψ)) with hLdef
  have hL : spLeaves k s n ψ = L.map (Prod.mk p) := leaves_spStep k _ p _
  rw [hL, List.map_map, Function.comp_def, WSpars_swap]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (L.map fun x => if (leafG (p, x)).eval (extB a) then W a else 0) =
      L.map fun x => W a * (if SparsificationLemma.Sat (extB a) (CountKSat.leafF x) then 1 else 0) := by
    refine List.map_congr_left fun x hx => ?_
    have hs : ∀ C ∈ x.2, C ∈ CountKSat.taut n ∨ ∃ l, C = [l] := fun C hC => ((T2 x hx).2.2.2.2 C hC).1
    have := WSpars_leafM hs (extB a)
    have e := WSpars_eval (leafG (p, x)) (extB a)
    simp only [leafG] at e ⊢
    by_cases h : SparsificationLemma.Sat (extB a) (CountKSat.leafF x)
    · simp [h, e.2 (this.2 h)]
    · have : ¬ RCNF.eval (CountKSatRate.leafM x) (extB a) = true := fun h' => h (this.1 (e.1 h'))
      simp [h, this]
  rw [h1, List.sum_map_mul_left, hLdef, WSpars_leaves]
  have hroot : SparsificationLemma.Sat (extB a) (CountKSat.leafF (CountKSat.rootC (List.replicate n (), ψ))) ↔
      SparsificationLemma.Sat (extB a) ψ := by
    simp only [CountKSat.leafF, CountKSat.rootC, SparsificationLemma.sat_append,
      SparsificationLemma.sat_rootP]
    refine ⟨fun h => h.2, fun h => ⟨fun C hC => ?_, h⟩⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hC
    cases hb : extB a i
    · exact ⟨(i, false), by simp, hb⟩
    · exact ⟨(i, true), by simp, hb⟩
  have e := WSpars_eval ψ (extB a)
  by_cases h : SparsificationLemma.Sat (extB a) ψ
  · simp [h, hroot.2 h, e.2 h]
  · have : ¬ ψ.eval (extB a) = true := fun h' => h (e.1 h')
    simp [h, this, hroot]

end RingCSP.Group3W
