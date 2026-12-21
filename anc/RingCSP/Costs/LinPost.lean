module

public import RingCSP.Costs.CostDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private theorem LinPost_length (l : List ℕ) :
    (l.flatMap fun N => [0, N]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

private theorem LinPost_getD (l : List ℕ) : ∀ r, r < l.length →
    (l.flatMap fun N => [0, N]).getD (2 * r + 1) 0 = l.getD r 0 := by
  induction l with
  | nil => intro r hr; simp at hr
  | cons a t ih =>
    intro r hr
    cases r with
    | zero => simp [List.flatMap_cons]
    | succ r =>
      have h2 : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      have hr' : r < t.length := by simp at hr; omega
      rw [h2, List.flatMap_cons]
      simp only [List.getD_eq_getElem?_getD] at ih ⊢
      simpa using ih r hr'

theorem postA_pairs (l : List ℕ) : postA (encNats (l.flatMap fun N => [0, N])) = encNats l := by
  unfold postA oddPos
  rw [RingCSP.Group3.decNats_encNats, LinPost_length]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < l.length := by simp at h1; omega
    rw [LinPost_getD l i hi]
    simp [List.getD_eq_getElem?_getD, hi]

end RingCSP.Costs
