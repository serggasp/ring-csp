module

public import RingCSP.Group3W.CGrtSum
public import RingCSP.Group3W.ItemSem
public import RingCSP.Group3W.ItemShape
public import RingCSP.Group3W.WSpars

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Front RingCSP.Alg RingCSP.Main UniformInK

/-- **The leaf values add up** to the weighted sum over the assignments satisfying `ψ`. -/
theorem wValue_sum (k s n : ℕ) (hk : 1 ≤ k) (hs : s0U k ≤ s) (ψ Ct : RCNF)
    (hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) (hC : CtOK k n Ct) :
    ((spLeaves k s n ψ).map fun y => cgZ (wLeafH k (leafG y) Ct)).sum =
      ∑ a : Fin n → Bool,
        if ψ.eval (extB a) then (Ct.map fun it => itemVal it (extB a)).prod else 0 := by
  rw [wspars_sum k s n hk hs ψ hψ fun a => (Ct.map fun it => itemVal it (extB a)).prod]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  obtain ⟨-, hy2, -⟩ := spLeaves_spec k s n hk hs ψ hψ
  obtain ⟨-, -, hwf, hGk, -⟩ := hy2 y hy
  obtain ⟨hH1, hH2, -⟩ := wLeafH_ok k n (leafG y) Ct hwf hGk hC
  unfold cgZ
  rw [CG_rt_Z_sum n _ (RCNF.scopesOK n _ hH1) (RCNF.covers_scopeL n _ hH2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCNF.scopes_length, prod_wfn, prod_wLeafH k _ Ct hGk]

end RingCSP.Group3W
