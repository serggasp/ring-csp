module

public import RingCSP.Zamir.ZDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

private theorem ZParse_fold {α : Type} (p : List ℕ → α × List ℕ) (enc : α → List ℕ)
    (hp : ∀ a r', p (enc a ++ r') = (a, r')) (L : List α) (acc : List α) (rest : List ℕ) :
    (List.replicate L.length ()).foldl
      (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2))
      (acc, (L.map enc).flatten ++ rest) = (acc ++ L, rest) := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [hp, ih]
    simp

private theorem ZParse_loop {α : Type} (p : List ℕ → α × List ℕ) (enc : α → List ℕ)
    (hp : ∀ a r', p (enc a ++ r') = (a, r')) (hne : ∀ a, enc a ≠ []) (L : List α)
    (rest : List ℕ) : loopIO p L.length ((L.map enc).flatten ++ rest) = (L, rest) := by
  have hlen : L.length ≤ ((L.map enc).flatten ++ rest).length := by
    have : L.length ≤ ((L.map enc).flatten).length := by
      induction L with
      | nil => simp
      | cons c L ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have := List.length_pos_of_ne_nil (hne c)
        have ih' := ih
        omega
    simp only [List.length_append]; omega
  unfold loopIO
  rw [Nat.min_eq_left hlen, ZParse_fold p enc hp]
  simp

private theorem ZParse_pair (q : ℕ × ℕ) (r : List ℕ) : parsePair ([q.1, q.2] ++ r) = (q, r) := by
  simp [parsePair]

private theorem ZParse_edge (e : ℕ × ℕ × List (ℕ × ℕ)) (r : List ℕ) :
    parseEdge (([e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap fun p => [p.1, p.2]) ++ r) = (e, r) := by
  obtain ⟨u, v, L⟩ := e
  have h := ZParse_loop parsePair (fun p : ℕ × ℕ => [p.1, p.2]) ZParse_pair (fun _ => by simp)
    L r
  simp only [parseEdge, List.flatMap_def, List.cons_append, List.nil_append, List.headD_cons,
    List.drop_succ_cons, List.drop_zero]
  rw [h]

private theorem ZParse_edges (E : List (ℕ × ℕ × List (ℕ × ℕ))) :
    loopIO parseEdge E.length ((E.map fun e =>
      [e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap fun p => [p.1, p.2]).flatten) = (E, []) := by
  have h := ZParse_loop parseEdge
    (fun e : ℕ × ℕ × List (ℕ × ℕ) => [e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap fun p => [p.1, p.2])
    ZParse_edge (fun _ => by simp) E []
  rw [List.append_nil] at h
  exact h

/-- The parser inverts `LECInst.nats`. -/
theorem parseLEC_nats (I : LECInst) : parseLEC I.nats = ofLEC I := by
  have h := ZParse_edges I.edges
  simp only [parseLEC, LECInst.nats, ofLEC, List.flatMap_def, List.cons_append, List.nil_append,
    List.headD_cons, List.drop_succ_cons, List.drop_zero] at h ⊢
  rw [h]

/-- The decoder inverts the input word. -/
theorem decLEC_enc (I : LECInst) : decLEC (encNats I.nats) = ofLEC I := by
  simp only [decLEC, RingCSP.Group3.decNats_encNats]
  exact parseLEC_nats I

theorem toLEC_ofLEC (I : LECInst) : toLEC (ofLEC I) = I := by
  rfl

theorem ofLEC_toLEC (t : LECT) : ofLEC (toLEC t) = t := by
  rfl

end RingCSP.Zamir
