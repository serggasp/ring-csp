module

public import RingCSP.Unif.UOrun
public import RingCSP.Unif.ShapeDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp

/-- **S02.** The program of `S` runs as the emitted program with the oracle `envS S f`. -/
theorem runSLP_map_toInstr (S : Shape) {R : Type} [CommRing R] (f : Fns S R)
    (P : List (OInstr UO)) : runSLP S R f (P.map (toInstr S)) = orun (envS S f) P := by
  unfold runSLP orun
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins with
  | eval q =>
    by_cases h : q.1 < S.m <;> simp [toInstr, ostep, envS, h]
  | _ => rfl

/-- **S02.** With valid queries, the description of the program is the emitted numbers. -/
theorem progNats_map_toInstr (S : Shape) (P : List (OInstr UO)) (hP : ∀ i ∈ P, LeafOK S i) :
    progNats S (P.map (toInstr S)) = P.flatMap onats := by
  unfold progNats
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  have hL := hP i hi
  cases i with
  | eval q =>
    obtain ⟨hm, hF⟩ := hL
    simp only [toInstr, hm, dite_true, instrNats, onats]
    congr 1
    congr 1
    have hlen := hF.length_eq
    have hnd : (scopeList S ⟨q.1, hm⟩).Nodup := Finset.sort_nodup _ _
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_attach, assignOf]
      have hk : k < (scopeList S ⟨q.1, hm⟩).length := by simpa using hk1
      rw [List.Nodup.idxOf_getElem hnd k hk]
      have hk' : k < q.2.length := by rw [hlen]; exact hk
      rw [List.getD_eq_getElem _ _ hk']
      exact Nat.mod_eq_of_lt ((List.forall₂_iff_get.mp hF).2 k hk' hk)
  | _ => rfl

end RingCSP.Unif
