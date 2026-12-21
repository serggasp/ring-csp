module

public import RingCSP.RA.RADefs

@[expose] public section

namespace RingCSP.RA

open RingCSP.Front

theorem encK_map (k : ℕ) {N : ℕ} (ψ : Sat3.CNF N) :
    encK k N (ψ.map fun C => C.map fun l => (l.1.val, l.2)) = SatM.enc k ψ := by
  simp only [encK, SatM.enc, SatK.enc, List.flatMap_map, List.getElem?_map, Wrap.slotNat_map]

theorem toN_phiOf (F : RingCSPSpec.Formula) :
    (phiOf F).map (fun C => C.map fun l => (l.1.val, l.2)) = pad2 (nVars F) (ren F) := by
  have hWF : ∀ cl ∈ pad2 (nVars F) (ren F), ∀ l ∈ cl, l.1 < nVars F + 2 := by
    intro cl hcl l hl
    unfold pad2 at hcl
    rcases List.mem_append.1 hcl with h | h
    · have := ren_WF F cl h l hl
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp only [List.mem_singleton] at hl <;> subst hl <;> omega
  unfold phiOf
  rw [List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro cl hcl
  simp only [Function.comp_apply, id_eq]
  rw [List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro l hl
  have hlt := hWF cl hcl l hl
  have hval : (Fin.ofNat (nVars F + 2) l.1).val = l.1 := Nat.mod_eq_of_lt hlt
  simp only [Function.comp_apply, id_eq, hval]

theorem preRA_encWord (F : RingCSPSpec.Formula) :
    preRA (RingCSP.Main.encWord F) = SatM.enc (kOf (ren F)) (phiOf F) := by
  unfold preRA
  rw [RingCSP.Main.frontW_encWord]
  simp only [Option.elim, List.length_replicate]
  rw [← toN_phiOf F, encK_map]

end RingCSP.RA
