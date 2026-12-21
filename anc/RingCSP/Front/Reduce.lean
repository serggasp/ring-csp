module

public import RingCSP.Front.FrontDefs

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT

theorem mem_occ (F : RingCSPSpec.Formula) (v : Variable) :
    v ∈ occ F ↔ ∃ cl ∈ F, ∃ l ∈ cl, Literal.name l = v := by
  unfold occ
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_map]

theorem occ_nodup (F : RingCSPSpec.Formula) : (occ F).Nodup := by
  unfold occ
  exact List.nodup_dedup _

/-- The number of variables of `RingCSPSpec` (used in `timeBound`) is `nVars F`. -/
theorem vars_card (F : RingCSPSpec.Formula) : (RingCSPSpec.vars F).card = nVars F := by
  have h : RingCSPSpec.vars F = (occ F).toFinset := by
    ext v
    rw [List.mem_toFinset, mem_occ]
    simp [RingCSPSpec.vars]
  rw [h, List.toFinset_card_of_nodup (occ_nodup F)]
  rfl

theorem mem_ren (F : RingCSPSpec.Formula) (cl : List (ℕ × Bool)) :
    cl ∈ ren F ↔ ∃ cl' ∈ F, cl'.map (renLit (occ F)) = cl := by
  unfold ren
  rw [List.mem_dedup, List.mem_map]

theorem ren_WF (F : RingCSPSpec.Formula) : (ren F).WF (nVars F) := by
  intro cl hcl l hl
  obtain ⟨cl', hF, rfl⟩ := (mem_ren F cl).1 hcl
  rw [List.mem_map] at hl
  obtain ⟨x, hx, rfl⟩ := hl
  unfold nVars
  simp only [renLit]
  rw [List.idxOf_lt_length_iff, mem_occ]
  exact ⟨cl', hF, x, hx, rfl⟩

theorem ren_covers (F : RingCSPSpec.Formula) : (ren F).Covers (nVars F) := by
  intro v hv
  have hv' : v < (occ F).length := hv
  have hmem : (occ F)[v] ∈ occ F := List.getElem_mem hv'
  rw [mem_occ] at hmem
  obtain ⟨cl', hF, l, hl, hname⟩ := hmem
  refine ⟨cl'.map (renLit (occ F)), (mem_ren F _).2 ⟨cl', hF, rfl⟩, ?_⟩
  refine ⟨renLit (occ F) l, List.mem_map_of_mem hl, ?_⟩
  simp only [renLit, hname]
  exact (occ_nodup F).idxOf_getElem v hv'

theorem ren_length_le (F : RingCSPSpec.Formula) : (ren F).length ≤ F.length := by
  unfold ren
  exact ((List.dedup_sublist _).length_le).trans (by simp)

/-- `IsKCNF k` is preserved. -/
theorem ren_isKCNF (k : ℕ) (F : RingCSPSpec.Formula) (h : RingCSPSpec.IsKCNF k F) :
    ∀ cl ∈ ren F, cl.length ≤ k := by
  intro cl hcl
  obtain ⟨cl', hF, rfl⟩ := (mem_ren F cl).1 hcl
  rw [List.length_map]
  exact h cl' hF

theorem hasEmpty_iff (F : RingCSPSpec.Formula) : hasEmpty F = true ↔ [] ∈ F := by
  unfold hasEmpty
  constructor
  · intro h
    obtain ⟨cl, hF, hc⟩ := List.any_eq_true.1 h
    have hcl : cl = [] := List.isEmpty_iff.1 hc
    subst hcl
    exact hF
  · intro h
    exact List.any_eq_true.2 ⟨[], h, rfl⟩

theorem nil_mem_ren_iff (F : RingCSPSpec.Formula) : [] ∈ ren F ↔ hasEmpty F = true := by
  rw [mem_ren, hasEmpty_iff]
  constructor
  · rintro ⟨cl', hF, h⟩
    rw [List.map_eq_nil_iff] at h
    subst h
    exact hF
  · intro h
    exact ⟨[], h, rfl⟩

theorem ren_eq_nil_iff (F : RingCSPSpec.Formula) : ren F = [] ↔ F = [] := by
  unfold ren
  rw [List.dedup_eq_nil, List.map_eq_nil_iff]

end RingCSP.Front
