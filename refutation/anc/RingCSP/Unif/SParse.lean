module

public import RingCSP.Unif.ShapeDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform

private theorem SParse_inner (acc : List (List ℕ)) :
    ∀ (l : List ℕ) (x : ℕ) (vs : List ℕ),
      (x :: l).foldl scStep (acc, some (vs, l.length + 1)) = (acc ++ [vs ++ x :: l], none) := by
  intro l
  induction l with
  | nil => intro x vs; simp [scStep]
  | cons y t ih =>
    intro x vs
    rw [List.foldl_cons]
    have : scStep (acc, some (vs, (y :: t).length + 1)) x = (acc, some (vs ++ [x], t.length + 1)) := by
      simp [scStep]
    rw [this, ih]
    simp

private theorem SParse_outer :
    ∀ (ls : List (List ℕ)) (acc : List (List ℕ)),
      (ls.map fun l => l.length :: l).flatten.foldl scStep (acc, none) = (acc ++ ls, none) := by
  intro ls
  induction ls with
  | nil => intro acc; simp
  | cons l ls ih =>
    intro acc
    rw [List.map_cons, List.flatten_cons, List.foldl_append]
    cases l with
    | nil => simp [scStep, ih]
    | cons x t =>
      rw [List.foldl_cons]
      have : scStep (acc, none) (x :: t).length = (acc, some ([], t.length + 1)) := by
        simp [scStep]
      rw [this, SParse_inner, ih]
      simp

private theorem SParse_parseScopes (ls : List (List ℕ)) :
    parseScopes (ls.map fun l => l.length :: l).flatten = ls := by
  simp [parseScopes, SParse_outer]

/-- **S01.** The parser inverts `shapeNats`. -/
theorem parseShape_shapeNats (S : Shape) : parseShape (shapeNats S) = sdata S := by
  have hsc : (List.ofFn fun c => (scopeList S c).length :: (scopeList S c).map Fin.val) =
      (List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l := by
    simp [List.map_ofFn, Function.comp_def]
  have hd : List.drop (2 + S.n) ([S.n, S.m] ++ (List.ofFn fun x => S.dom x) ++
      ((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten) =
      ((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten := by
    rw [List.append_assoc, ← List.drop_drop]
    show List.drop S.n ((List.ofFn fun x => S.dom x) ++ _) = _
    exact List.drop_left' (by simp)
  simp only [parseShape, shapeNats, sdata, hsc]
  rw [show ([S.n, S.m] ++ (List.ofFn fun x => S.dom x) ++
      ((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten).headD 0
      = S.n from rfl, hd, SParse_parseScopes]
  simp

/-- **S01.** The bit decoder inverts the description. -/
theorem decodeShape_enc (S : Shape) : decodeShape (encNats (shapeNats S)) = sdata S := by
  rw [decodeShape, RingCSP.Group3.decNats_encNats, parseShape_shapeNats]

end RingCSP.Unif
