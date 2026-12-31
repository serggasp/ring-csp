module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem Parse_fold (L : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)) (rest : List ℕ) :
    (List.replicate L.length ()).foldl
      (fun (st : List (ℕ × ℕ) × List ℕ) (_ : Unit) => (st.1 ++ [(parsePair st.2).1], (parsePair st.2).2))
      (acc, (L.map fun e => [e.1, e.2]).flatten ++ rest) = (acc ++ L, rest) := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    have : parsePair ([c.1, c.2] ++ ((L.map fun e => [e.1, e.2]).flatten ++ rest)) =
        (c, (L.map fun e => [e.1, e.2]).flatten ++ rest) := by
      simp [parsePair]
    rw [this, ih]
    simp

private theorem Parse_len (L : List (ℕ × ℕ)) :
    2 * L.length = ((L.map fun e => [e.1, e.2]).flatten).length := by
  induction L with
  | nil => simp
  | cons c L ih => simp only [List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil] at *; omega

/-- **H01a.** -/
theorem parseG_nats (G : Graph) : parseG G.nats = (G.n, G.E) := by
  have h := Parse_fold G.E [] []
  rw [List.append_nil, List.nil_append] at h
  have hl := Parse_len G.E
  simp only [parseG, Graph.nats, List.cons_append, List.nil_append, List.headD_cons,
    List.drop_succ_cons, List.drop_zero, loopV]
  rw [Nat.min_eq_left (by omega), h]

/-- **H01b.** -/
theorem chSel_chInput (G : Graph) :
    chSel (chInput G) =
      if G.E = [] then .inl (natWord (min G.n 1)) else .inr (compact G.E) := by
  simp only [chSel, chInput, RingCSP.Group3.decNats_encNats, parseG_nats, List.isEmpty_iff]

/-- **H01c.** -/
theorem length_le_input (G : Graph) : G.E.length ≤ (chInput G).length := by
  have h1 : G.E.length ≤ G.nats.length := by
    have := Parse_len G.E
    simp only [Graph.nats, List.length_append, List.length_cons, List.length_nil] at *
    omega
  have h2 : ∀ l : List ℕ, l.length ≤ (encNats l).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at *
      have : 1 ≤ (encNat a).length := by simp [encNat]
      omega
  exact h1.trans (h2 _)

end RingCSP.Chrom
