module

public import RingCSP.Group3W.WMachDefs
public import RingCSP.Main.SpStack

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.Sparsify CountKSat UniformInK RingCSP.Front RingCSP.Main

/-- A list of nodes tagged with `X`: its size is at most the size of the list times `size X + 2`. -/
private theorem WWalk_size_map (l : List SNode) (X : WX) :
    size (l.map (·, X)) ≤ size l * (size X + 2) := by
  induction l with
  | nil => simp [size_list]
  | cons y l ih =>
    simp only [List.map_cons, size_list, List.sum_cons] at ih ⊢
    simp only [List.map_map, Function.comp_def, size_prod] at ih ⊢
    nlinarith [Nat.zero_le (size y), Nat.zero_le (size X), Nat.zero_le (size y * size X)]

theorem leaves_wStep (k d : ℕ) (x : SNode) (X : WX) :
    leaves (wStep k) d (x, X) = (leaves (spStep k) d x).map fun y => (y, X) := by
  induction d generalizing x with
  | zero => simp [leaves]
  | succ d ih =>
    cases h : spStep k x with
    | none =>
      have : wStep k (x, X) = none := by simp [wStep, h]
      simp [leaves, this, h]
    | some lh =>
      have : wStep k (x, X) = some ((lh.1, X), (lh.2, X)) := by simp [wStep, h]
      simp [leaves, this, h, ih, List.map_append]

theorem round_wStep_iterate (k i : ℕ) (X : WX) (st out : List SNode) :
    (round (wStep k))^[i] (st.map (·, X), out.map (·, X)) =
      Prod.map (List.map (·, X)) (List.map (·, X)) ((round (spStep k))^[i] (st, out)) := by
  induction i generalizing st out with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases st with
    | nil => simpa [Sparsify.round] using ih [] out
    | cons x r =>
      cases h : spStep k x with
      | none =>
        have : wStep k (x, X) = none := by simp [wStep, h]
        simpa [Sparsify.round, this, h] using ih r (x :: out)
      | some lh =>
        have : wStep k (x, X) = some ((lh.1, X), (lh.2, X)) := by simp [wStep, h]
        simpa [Sparsify.round, this, h] using ih (lh.1 :: lh.2 :: r) out

theorem wStack_size (k s n : ℕ) (hk : 1 ≤ k) (hs : s0U k ≤ s) (ψ : RCNF)
    (hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) (X : WX) (i : ℕ) :
    size ((round (wStep k))^[i] ([wRoot (spIn s n ψ, X)], [])).1 ≤
      stackSz k s n ψ.length * (size X + 2) := by
  have e : (([wRoot (spIn s n ψ, X)] : List WNd), ([] : List WNd)) =
      ([spRoot (spIn s n ψ)].map (·, X), ([] : List SNode).map (·, X)) := rfl
  rw [e, round_wStep_iterate]
  have hL := spStack_size k s n hk hs ψ hψ i
  have hm := WWalk_size_map ((round (spStep k))^[i] ([spRoot (spIn s n ψ)], [])).1 X
  have hmono : size ((round (spStep k))^[i] ([spRoot (spIn s n ψ)], [])).1 * (size X + 2) ≤
      stackSz k s n ψ.length * (size X + 2) := Nat.mul_le_mul_right _ hL
  simp only [Prod.map_fst]
  exact hm.trans hmono

theorem wLeaf_mem (k s n : ℕ) (hk : 1 ≤ k) (hs : s0U k ≤ s) (ψ : RCNF)
    (hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) (X : WX) :
    leaves (wStep k) (bsumU (PaddedDescent.tauOf s) k * n) (wRoot (spIn s n ψ, X)) =
      (spLeaves k s n ψ).map (·, X) ∧
    ∀ y ∈ spLeaves k s n ψ, size (y, X) ≤ stackSz k s n ψ.length + size X := by
  have e : wRoot (spIn s n ψ, X) = (spRoot (spIn s n ψ), X) := rfl
  refine ⟨?_, ?_⟩
  · rw [e, leaves_wStep]
    rfl
  · intro y hy
    rw [size_prod]
    have := spLeaf_size k s n hk hs ψ hψ y hy
    show size y + size X ≤ _
    omega

end RingCSP.Group3W
