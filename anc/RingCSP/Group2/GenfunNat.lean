module

public import RingCSP.SpecGroup2

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpec

variable {S : Shape} {R R' : Type} [CommRing R] [CommRing R']

private lemma genfunNat_getD_map (φ : R →+* R') (l : List R) (i : ℕ) :
    (l.map φ).getD i 0 = φ (l.getD i 0) := by
  by_cases h : i < l.length
  · simp [h]
  · simp [h]

theorem map_partitionFn (φ : R →+* R') (f : Fns S R) :
    φ (partitionFn S R f) = partitionFn S R' (fun c y => φ (f c y)) := by
  simp [partitionFn, map_sum, map_prod]

private lemma genfunNat_foldl_map (φ : R →+* R') (f : Fns S R) (P : List (Instr S))
    (regs : List R) :
    List.foldl (fun regs ins => regs ++ [match ins with
      | .zero => 0
      | .one => 1
      | .neg i => -(regs.getD i 0)
      | .add i j => regs.getD i 0 + regs.getD j 0
      | .mul i j => regs.getD i 0 * regs.getD j 0
      | .eval c y => (fun c y => φ (f c y)) c y]) (regs.map φ) P
    = (List.foldl (fun regs ins => regs ++ [match ins with
      | .zero => 0
      | .one => 1
      | .neg i => -(regs.getD i 0)
      | .add i j => regs.getD i 0 + regs.getD j 0
      | .mul i j => regs.getD i 0 * regs.getD j 0
      | .eval c y => f c y]) regs P).map φ := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    cases ins <;> simp only [List.map_append, List.map_cons, List.map_nil,
      genfunNat_getD_map, map_neg, map_add, map_mul, map_zero, map_one]

theorem runSLP_map (φ : R →+* R') (f : Fns S R) (P : List (Instr S)) :
    runSLP S R' (fun c y => φ (f c y)) P = (runSLP S R f P).map φ := by
  unfold runSLP
  exact genfunNat_foldl_map φ f P []

end RingCSP.Group2
