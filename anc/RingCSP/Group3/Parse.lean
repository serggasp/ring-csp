module

public import RingCSP.Group3.G3Defs

@[expose] public section

namespace RingCSP.Group3

open RingCSPSpecGroup3

private theorem Parse_flat_len (c : CConstr) (h : ∀ t ∈ c.allowed, t.length = c.scope.length) :
    c.allowed.flatten.length = c.allowed.length * c.scope.length := by
  rw [List.length_flatten, List.map_congr_left h]
  simp

private theorem Parse_parseCon (c : CConstr) (h : ∀ t ∈ c.allowed, t.length = c.scope.length)
    (rest : List ℕ) :
    parseCon ((c.scope.length :: (c.scope ++ c.allowed.length :: c.allowed.flatten)) ++ rest) =
      ((c.scope, c.allowed.length, c.allowed.flatten), rest) := by
  have hf := Parse_flat_len c h
  simp only [parseCon, List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero,
    List.append_assoc]
  rw [List.take_left' rfl, List.drop_left' rfl, List.headD_cons, List.drop_succ_cons,
    List.drop_zero, List.take_left' hf, List.drop_left' hf]

private theorem Parse_fold (L : List CConstr)
    (hL : ∀ c ∈ L, ∀ t ∈ c.allowed, t.length = c.scope.length) (acc : List CCon) (rest : List ℕ) :
    (List.replicate L.length ()).foldl
      (fun (st : List CCon × List ℕ) (_ : Unit) => (st.1 ++ [(parseCon st.2).1], (parseCon st.2).2))
      (acc, (L.map fun c => c.scope.length :: (c.scope ++ c.allowed.length :: c.allowed.flatten)).flatten
        ++ rest) =
      (acc ++ L.map fun c => (c.scope, c.allowed.length, c.allowed.flatten), rest) := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [Parse_parseCon c (hL c (by simp))]
    rw [ih (fun c' hc' => hL c' (by simp [hc']))]
    simp

private theorem Parse_len (L : List CConstr) :
    L.length ≤ (L.map fun c => c.scope.length :: (c.scope ++ c.allowed.length :: c.allowed.flatten)).flatten.length := by
  induction L with
  | nil => simp
  | cons c L ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; omega

/-- **Group3-02.** The parser recovers the instance tuple. -/
theorem parseCT_nats (I : CSPInst) (hI : I.WellFormed) : parseCT I.nats = toCT I := by
  obtain ⟨hd, -, hC⟩ := hI
  have hL : ∀ c ∈ I.C, ∀ t ∈ c.allowed, t.length = c.scope.length := fun c hc => (hC c hc).2.2
  simp only [parseCT, CSPInst.nats, toCT, List.nil_append, List.cons_append,
    List.headD_cons, List.drop_succ_cons, List.drop_zero, List.append_assoc]
  rw [List.take_left' hd, List.drop_left' hd, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  congr 2
  unfold parseCons
  rw [Nat.min_eq_left (Parse_len I.C)]
  have := Parse_fold I.C hL [] []
  simp only [List.append_nil, List.nil_append] at this
  rw [this]

end RingCSP.Group3
