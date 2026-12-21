module

public import RingCSP.RA.KOf
public import RingCSP.RA.PreEnc

@[expose] public section

namespace RingCSP.RA

open RingCSP.Front

theorem phiOf_length (F : RingCSPSpec.Formula) : (phiOf F).length = (ren F).length + 2 := by
  simp [phiOf, pad2]

theorem phiOf_isKCNF (F : RingCSPSpec.Formula) : SatK.IsKCNF (kOf (ren F)) (phiOf F) := by
  refine ⟨?_, ?_⟩
  · intro C hC
    simp only [phiOf, List.mem_map] at hC
    obtain ⟨D, hD, rfl⟩ := hC
    rw [List.length_map]
    simp only [pad2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with hD | rfl | rfl
    · exact le_kOf _ D hD
    · exact kOf_pos _
    · exact kOf_pos _
  · have h := toN_phiOf F
    have hN : (pad2 (nVars F) (ren F)).Nodup := by
      simp only [pad2]
      rw [List.nodup_append]
      refine ⟨List.nodup_dedup _, ?_, ?_⟩
      · simp
      · intro a ha b hb hab
        subst hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        have hW := ren_WF F a ha
        rcases hb with rfl | rfl
        · exact absurd (hW _ (List.mem_singleton_self _)) (by simp)
        · exact absurd (hW _ (List.mem_singleton_self _)) (by simp)
    rw [← h] at hN
    exact List.Nodup.of_map _ hN

theorem phiOf_allOccur (F : RingCSPSpec.Formula) : SatM.AllOccur (phiOf F) := by
  intro i
  have hi := i.isLt
  by_cases hlt : i.val < nVars F
  · obtain ⟨cl, hcl, l, hl, hle⟩ := ren_covers F i.val hlt
    refine ⟨cl.map fun l => (Fin.ofNat (nVars F + 2) l.1, l.2), ?_,
      (Fin.ofNat (nVars F + 2) l.1, l.2), List.mem_map_of_mem hl, ?_⟩
    · exact List.mem_map_of_mem (List.mem_append_left _ hcl)
    · apply Fin.ext
      simp only [Fin.val_ofNat]
      rw [hle, Nat.mod_eq_of_lt hi]
  · have h2 : i.val = nVars F ∨ i.val = nVars F + 1 := by omega
    rcases h2 with h2 | h2
    · refine ⟨[(Fin.ofNat (nVars F + 2) (nVars F), true)], ?_, _, List.mem_singleton_self _, ?_⟩
      · simp [phiOf, pad2]
      · apply Fin.ext
        simp only [Fin.val_ofNat]
        rw [h2, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨[(Fin.ofNat (nVars F + 2) (nVars F + 1), true)], ?_, _, List.mem_singleton_self _, ?_⟩
      · simp [phiOf, pad2]
      · apply Fin.ext
        simp only [Fin.val_ofNat]
        rw [h2, Nat.mod_eq_of_lt (by omega)]

end RingCSP.RA
