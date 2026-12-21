module

public import RingCSP.Group3W.WMachDefs
public import RingCSP.Group3W.WCorrect
public import RingCSP.Group3W.WShape
public import RingCSP.Group3W.WSpace
public import RingCSP.Group3W.ItemSize
public import RingCSP.Alg.EvalStep

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Alg RingCSP.Main

private theorem LeafRun_size_nil {α : Type} [HasSize α] : size ([] : List α) = 1 := rfl

private theorem LeafRun_size_cons {α : Type} [HasSize α] (a : α) (l : List α) :
    size (a :: l) = size a + 1 + size l := by
  show ((a :: l).map fun x => size x + 1).sum + 1 = size a + 1 + ((l.map fun x => size x + 1).sum + 1)
  simp only [List.map_cons, List.sum_cons]
  omega

private theorem LeafRun_size_append {α : Type} [HasSize α] (l₁ l₂ : List α) :
    size (l₁ ++ l₂) + 1 = size l₁ + size l₂ := by
  induction l₁ with
  | nil => rw [List.nil_append, LeafRun_size_nil]; omega
  | cons a l ih => rw [List.cons_append, LeafRun_size_cons, LeafRun_size_cons]; omega

private theorem LeafRun_size_sublist {α : Type} [HasSize α] {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    size l₁ ≤ size l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [LeafRun_size_cons]; omega
  | cons_cons a _ ih => rw [LeafRun_size_cons, LeafRun_size_cons]; omega

private theorem LeafRun_size_leafG (y : SNode) : size (leafG y) ≤ size y := by
  obtain ⟨⟨τ, u⟩, A, B⟩ := y
  show size (CountKSatRate.sideU B ++ A) ≤ size τ + size u + (size A + size B)
  have h1 := LeafRun_size_append (CountKSatRate.sideU B) A
  have h2 : size (CountKSatRate.sideU B) ≤ size B :=
    LeafRun_size_sublist ((List.dedup_sublist _).trans List.filter_sublist)
  omega

/-- **The weighted leaf sub-machine** returns the weighted value of the leaf instance modulo
`M`, within `2 · tsz` steps and polynomial space. -/
theorem wLeafT_runs (k : ℕ) : ∃ c d : ℕ, ∀ y : WNd, 0 < y.2.2 →
    (wLeafT k).Runs y (2 * tsz (leafRoot (wLeafH k (leafG y.1) y.2.1))) (c * (size y + 2) ^ d)
      ((cgZ (wLeafH k (leafG y.1) y.2.1) : ZMod y.2.2).val) := by
  obtain ⟨c₀, d₀, hS⟩ := wEvalM_size
  obtain ⟨c₁, hH⟩ := wLeafH_size k
  refine ⟨c₀ * (c₁ + 1) ^ d₀, 2 * d₀, fun y hM => ?_⟩
  set H := wLeafH k (leafG y.1) y.2.1 with hHdef
  set M := y.2.2 with hMdef
  have : NeZero M := ⟨by omega⟩
  have hy : size y = size y.1 + size y.2.1 + size y.2.2 := by
    show size y.1 + (size y.2.1 + size y.2.2) = _; omega
  set X := size y with hX
  have hG := LeafRun_size_leafG y.1
  have hHs : size H ≤ c₁ * (size (leafG y.1) + size y.2.1 + 2) ^ 2 := hH (leafG y.1) y.2.1
  have hMs : size M = size y.2.2 := rfl
  have hXy : X = size y.1 + size y.2.1 + size y.2.2 := hy
  have hA : size H + size M + 2 ≤ (c₁ + 1) * (X + 2) ^ 2 := by
    have : c₁ * (size (leafG y.1) + size y.2.1 + 2) ^ 2 ≤ c₁ * (X + 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have : X + 2 ≤ (X + 2) ^ 2 := by nlinarith
    rw [Nat.add_mul, one_mul]
    omega
  have hbound : ∀ i, size ((wTree.evalM).step^[i] ((wTree.evalM).init (M, leafRoot H)))
      ≤ c₀ * (c₁ + 1) ^ d₀ * (X + 2) ^ (2 * d₀) := by
    intro i
    refine (hS H M i hM).trans ?_
    calc c₀ * (size H + size M + 2) ^ d₀ ≤ c₀ * ((c₁ + 1) * (X + 2) ^ 2) ^ d₀ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)
      _ = c₀ * (c₁ + 1) ^ d₀ * (X + 2) ^ (2 * d₀) := by rw [mul_pow, ← pow_mul]; ring
  have hr := wTree.evalM_runs M (leafRoot H) (fun m _ => wheightOK_all m) _ hbound
  rw [w_correct (R := ZMod M) H] at hr
  have hts : wTree.tsize (wTree.height (leafRoot H)) (leafRoot H) = tsz (leafRoot H) := by
    rw [wtsize_eq]; rfl
  rw [hts] at hr
  have h1 : wLeafM.Runs (M, H) (2 * tsz (leafRoot H)) (c₀ * (c₁ + 1) ^ d₀ * (X + 2) ^ (2 * d₀))
      ((cgZ H : ZMod M).val) := by
    have := Stepped.mapIn_runs (f := fun p : ℕ × RCNF => (p.1, leafRoot p.2))
      (M := wTree.evalM) (a := (M, H)) hr
    exact this
  exact Stepped.mapIn_runs (f := wLeafIn k) (M := wLeafM) (a := y) h1

end RingCSP.Group3W
