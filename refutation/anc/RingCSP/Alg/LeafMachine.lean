module

public import RingCSP.Alg.SizeDefs
public import RingCSP.Alg.EvalStep
public import RingCSP.Alg.NodeCorrect
public import RingCSP.Alg.NodeBits
public import RingCSP.Alg.PolyTNode
public import ToTuring.Poly.Basic

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front Groundwork

/-- **The leaf machine counts, within `2·tsz` steps and polynomial space.** -/
theorem leafM_runs : ∃ c d : ℕ, ∀ (n : ℕ) (G : RCNF), G.WF n → G.Covers n →
    leafM.Runs (2 ^ (n + 1), G) (2 * tsz (leafRoot G)) (c * (size G + n + 2) ^ d)
      (G.numSat n) := by
  obtain ⟨c, d, hsz⟩ := evalM_size_leafRoot
  refine ⟨c * 4 ^ d, d, fun n G hwf hcov => ?_⟩
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  have hM : size (2 ^ (n + 1)) ≤ n + 3 := by
    show (2 ^ (n + 1)).size + 1 ≤ n + 3
    have : (2 ^ (n + 1)).size ≤ n + 2 := Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega))
    omega
  have hbound : ∀ i, size ((rcspTree.evalM).step^[i] ((rcspTree.evalM).init (2 ^ (n + 1), leafRoot G)))
      ≤ c * 4 ^ d * (size G + n + 2) ^ d := by
    intro i
    refine (hsz G (2 ^ (n + 1)) i (by positivity)).trans ?_
    have h4 : size G + size (2 ^ (n + 1)) + 2 ≤ 4 * (size G + n + 2) := by omega
    calc c * (size G + size (2 ^ (n + 1)) + 2) ^ d
        ≤ c * (4 * (size G + n + 2)) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)
      _ = c * 4 ^ d * (size G + n + 2) ^ d := by rw [mul_pow]; ring
  have hr := rcspTree.evalM_runs (2 ^ (n + 1)) (leafRoot G) (fun m _ => heightOK_all m) _ hbound
  have hval := rcsp_correct_val n G hwf hcov
  rw [hval] at hr
  exact Stepped.mapIn_runs (f := fun p : ℕ × RCNF => (p.1, leafRoot p.2))
    (M := rcspTree.evalM) (a := (2 ^ (n + 1), G)) hr

/-- **The leaf machine is `IsPolyT`.** -/
theorem leafM_isPolyT : Nonempty (IsPolyT leafM) := by
  obtain ⟨h⟩ := rcsp_evalM_isPolyT
  have := h
  have hf : PolyT (fun p : ℕ × RCNF => (p.1, leafRoot p.2)) :=
    PolyT.prodMk PolyT.id'.fst (PolyT.comp polyT_leafRoot PolyT.id'.snd)
  exact ⟨IsPolyT.mapIn hf⟩

end RingCSP.Alg
