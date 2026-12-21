module

public import RingCSP.OS.Defs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem Parse_natLit_litNat' (v : ℕ) (b : Bool) :
    natLit (2 * v + if b then 1 else 0) = (v, b) := by
  cases b <;> simp [natLit]; omega

theorem natLit_litNat (l : Lit) : natLit (litNat l) = l := by
  obtain ⟨v, b⟩ := l
  exact Parse_natLit_litNat' v b

theorem Parse_parseCl (C : Clause) (rest : List ℕ) :
    parseCl ((C.length :: C.map litNat) ++ rest) = (C, rest) := by
  have h1 : (C.length :: C.map litNat) ++ rest = C.length :: (C.map litNat ++ rest) := rfl
  rw [h1]
  simp only [parseCl, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have h2 : (C.map litNat ++ rest).take C.length = C.map litNat := by
    rw [List.take_left' (by simp)]
  have h3 : (C.map litNat ++ rest).drop C.length = rest := by
    rw [List.drop_left' (by simp)]
  rw [h2, h3]
  simp [List.map_map, Function.comp_def, natLit_litNat]

theorem Parse_loop (G : CNF) : ∀ (acc : CNF) (rest : List ℕ),
    (List.replicate G.length ()).foldl
      (fun (st : CNF × List ℕ) (_ : Unit) => (st.1 ++ [(parseCl st.2).1], (parseCl st.2).2))
      (acc, (G.map fun C => C.length :: C.map litNat).flatten ++ rest)
      = (acc ++ G, rest) := by
  induction G with
  | nil => intro acc rest; simp
  | cons C G ih =>
    intro acc rest
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    rw [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [Parse_parseCl]
    have := ih (acc ++ [C]) rest
    simp only [List.append_assoc, List.singleton_append] at this ⊢
    exact this

theorem Parse_length_le (G : CNF) :
    G.length ≤ ((G.map fun C => C.length :: C.map litNat).flatten).length := by
  induction G with
  | nil => simp
  | cons C G ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem parseCNF_cnfNats (n : ℕ) (G : CNF) : parseCNF (cnfNats n G) = (n, G) := by
  have hlen := Parse_length_le G
  have hmin : min G.length ((G.map fun C => C.length :: C.map litNat).flatten).length
      = G.length := min_eq_left hlen
  have hloop : (List.replicate G.length ()).foldl
      (fun (st : CNF × List ℕ) (_ : Unit) => (st.1 ++ [(parseCl st.2).1], (parseCl st.2).2))
      ([], (G.map fun C => C.length :: C.map litNat).flatten) = (G, []) := by
    have := Parse_loop G [] []
    simpa using this
  have e1 : ([n, G.length] ++ (G.map fun C => C.length :: C.map litNat).flatten).headD 0 = n := rfl
  have e2 : (([n, G.length] ++ (G.map fun C => C.length :: C.map litNat).flatten).drop 1).headD 0
      = G.length := rfl
  have e3 : ([n, G.length] ++ (G.map fun C => C.length :: C.map litNat).flatten).drop 2
      = (G.map fun C => C.length :: C.map litNat).flatten := rfl
  unfold parseCNF cnfNats
  rw [e1, e2, e3, parseCls, hmin, hloop]

end RingCSP.OS
