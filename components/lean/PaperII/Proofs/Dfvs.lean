/-
Paper II, `cor:dfvs`, reduction form: proof of `PaperII.Batch4.CorDfvsR`. Does not depend on
`TandonHyp`.

Informal proof (main.tex, tab:enc-directed): a variable `x_v` per vertex, no constraints;
thm:directed (i) with `t = 0` and lem:size-cost with `W = {x_v}`, `θ = 0`; `D_φ = H - Y` for
`Y = {v : φ(x_v) = 0}`, `S = 3n`.
-/
import PaperII.Proofs.DirSizeCost

namespace PaperII.Batch4.Proofs.Dfvs

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 PaperII.Batch4.DirSC Finset

/-- Sets of vertices as the assignments `x_v = 1[v ∉ Y]`. -/
def complEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun Y v := decide (v ∉ Y)
  invFun φ := univ.filter fun v => φ v = false
  left_inv Y := by ext; simp
  right_inv φ := by funext v; simp

lemma base_weight (X : DGraph) (r : Fin X.n) (φ : Fin X.n → Bool) : (Dfvs.base X r).D.weight φ = 1 := by
  simp only [Dfvs.base, cd0, ComponentRCSPInstance.weight, BoolInst.weight, List.map_nil, List.prod_nil,
    mul_one]
  exact if_pos (fun c hc => (List.not_mem_nil hc).elim)

lemma base_S (X : DGraph) (r : Fin X.n) : (Dfvs.base X r).S = 2 * X.n := by
  simp [Dfvs.base, cd0, DirData.S, ComponentRCSPInstance.S, BoolInst.totalWidth, ComponentRCSPInstance.n]; ring

/-- **cor:dfvs**, reduction. -/
theorem corDfvsR : CorDfvsR := by
  intro C hC
  refine ⟨2 * C + 3 + 40, fun X r hκ => ⟨fun s h => ?_, fun j j' hj => ?_⟩⟩
  · classical
    have hn : 1 ≤ X.n := Nat.one_le_iff_ne_zero.2 fun h0 => by have := r.isLt; omega
    rw [show Dfvs.inst X r = fun j j' => scDir (Dfvs.base X r) id false X.κ j j' from rfl,
      scSum_scDir (Dfvs.base X r) id false X.κ X.n C
        (Wset_card_le _ _ _ X.n (le_refl _)) (Wset_cost_le _ _ _ _ X.n C (le_refl _) hκ),
      constantCoeff_sum0]
    unfold Dfvs.count
    rw [ConnTools.card_filter_eq_sum]
    refine Fintype.sum_equiv (complEquiv X.n) _ _ fun Y => ?_
    have hW : Wset (Dfvs.base X r) id false (complEquiv X.n Y) = Y := by
      ext v; simp [Wset, complEquiv]; exact Iff.rfl
    have hsel : (Dfvs.base X r).sel (complEquiv X.n Y) = (↑Yᶜ : Set (Fin X.n)) := by
      ext v; simp [DirData.sel, complEquiv, Dfvs.base]; exact Iff.rfl
    symm
    rw [hW, base_weight]
    simp only [DirData.holds, hsel, costOf]
    exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨a, b, c⟩ => ⟨c, a, b⟩⟩ rfl rfl
  · obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
    have hn : 1 ≤ X.n := Nat.one_le_iff_ne_zero.2 fun h0 => by have := r.isLt; omega
    have hS : (Dfvs.inst X r j j').S = 3 * X.n := by
      have := scDir_S (Dfvs.base X r) (k := X.n) id false X.κ j j'
      rw [base_S] at this
      exact this.trans (by ring)
    refine ⟨⟨scDir_arity _ _ _ _ 1 le_rfl (fun c hc => (List.not_mem_nil hc).elim) j j', ?_⟩,
      hS.le⟩
    rw [hS]
    exact encLen_scDir0 (Dfvs.base X r) rfl id false X.κ X.n C (3 * X.n) hn le_rfl hκ j j' hj2 hj4
      (by omega) (by omega) (by simp [Dfvs.base, cd0]; omega) (by simp [Dfvs.base]; omega)
      (by simp [Dfvs.base, cd0])

end PaperII.Batch4.Proofs.Dfvs

#print axioms PaperII.Batch4.Proofs.Dfvs.corDfvsR
