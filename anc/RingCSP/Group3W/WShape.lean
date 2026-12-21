module

public import RingCSP.Group3W.WTreeDefs
public import RingCSP.Alg.TreeSem

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Front RingCSP.Alg

/-- The weighted tree has the evaluated size of the tree of the algorithm. -/
theorem wtsize_eq (f : ℕ) (n : Node) : wTree.tsize f n = rcspTree.tsize f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    have hch : ∀ k, wTree.tsize f (wTree.child n k) = rcspTree.tsize f (rcspTree.child n k) := by
      intro k
      by_cases hr : ∃ G c w, n = Node.rtSum G c w
      · obtain ⟨G, c, w, rfl⟩ := hr
        rw [TreeSpec.tsize_leaf _ _ _ rfl, TreeSpec.tsize_leaf _ _ _ rfl]
      · push Not at hr
        show wTree.tsize f (wChild n k) = _
        rw [wChild_eq n k hr]
        exact ih _
    have hkind : wTree.kind n = rcspTree.kind n := rfl
    have harg : wTree.argminIdx n = rcspTree.argminIdx n := rfl
    have har : wTree.arity n = rcspTree.arity n := rfl
    cases hk : rcspTree.kind n with
    | sum =>
      simp only [TreeSpec.tsize, hkind, hk, har]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => hch k)
    | prod =>
      simp only [TreeSpec.tsize, hkind, hk, har]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => hch k)
    | leaf => simp only [TreeSpec.tsize, hkind, hk]
    | choose =>
      simp only [TreeSpec.tsize, hkind, hk, har, harg]
      rw [← harg, hch]

/-- The nodes reachable in the weighted tree: those of the tree of the algorithm, and the weighted leaves below
its `rtSum` nodes. -/
theorem wreach_cases (root m : Node) (h : wTree.Reach root m) :
    rcspTree.Reach root m ∨
      ∃ G c w y, rcspTree.Reach root (Node.rtSum G c w) ∧ m = Node.leaf (wLeaf G c w y) := by
  induction h with
  | refl => exact Or.inl TreeSpec.Reach.refl
  | @step n k _ hk hlt ih =>
    have hn : rcspTree.Reach root n := by
      rcases ih with ih | ⟨G, c, w, y, _, rfl⟩
      · exact ih
      · exact absurd rfl hk
    by_cases hr : ∃ G c w, n = Node.rtSum G c w
    · obtain ⟨G, c, w, rfl⟩ := hr
      exact Or.inr ⟨G, c, w, k, hn, rfl⟩
    · push Not at hr
      left
      show rcspTree.Reach root (wChild n k)
      rw [wChild_eq n k hr]
      exact TreeSpec.Reach.step k hn hk hlt

end RingCSP.Group3W
