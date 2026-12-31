import PaperII.Proofs.ConnCommon

namespace PaperII.VEWide.LinksVE

open PaperII PaperII.Batch2 PaperII.VEWide PaperII.Batch3.ConnCommon

lemma phi_ofVE {t : ℕ} (A : VEData t) (s h : ℤ) (a : Fin t → ℤ) :
    (ofVE A).Phi s h a = A.Phi s h a := by
  unfold WVEData.Phi VEData.Phi
  refine Finset.sum_congr rfl fun φ _ => ?_
  letI : Unique ((y : Fin (ofVE A).na) → Fin ((ofVE A).adom y)) :=
    haveI : IsEmpty (Fin (ofVE A).na) := Fin.isEmpty'
    Pi.uniqueOfIsEmpty _
  rw [Fintype.sum_unique]
  simp only [WVEData.weight, ComponentRCSPInstanceK.weight, ComponentRCSPInstance.weight, BoolInst.weight,
    WVEData.cval, ofVE, List.map_map, List.map_append, List.prod_append, mul_assoc]
  rfl

theorem ofVER : PaperII.VEWide.OfVER := by
  intro t B A hA hCk
  refine ⟨phi_ofVE A, fun _ _ _ _ _ y => y.elim0, fun y => y.elim0, ?_, ?_⟩
  · rw [L_ofVE, List.map_append, List.sum_append]
    simp [BoolInst.totalWidth, Function.comp_def]
  · apply Bw_ofVE_le
    intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact hA c h
    · exact hCk c h

end PaperII.VEWide.LinksVE

#print axioms PaperII.VEWide.LinksVE.ofVER
