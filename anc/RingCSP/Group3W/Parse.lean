module

public import RingCSP.Group3W.WMachDefs
public import RingCSP.Group3W.ItemDecode

@[expose] public section

namespace RingCSP.Group3W

open RingCSPSpecGroup3

private theorem Parse_fold {α β : Type} (p : List ℕ → α × List ℕ) (enc : β → List ℕ) (f : β → α)
    (L : List β) (hL : ∀ x ∈ L, ∀ rest, p (enc x ++ rest) = (f x, rest)) (acc : List α)
    (rest : List ℕ) :
    (List.replicate L.length ()).foldl
      (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2))
      (acc, (L.map enc).flatten ++ rest) = (acc ++ L.map f, rest) := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [hL c (by simp)]
    rw [ih (fun c' hc' => hL c' (by simp [hc']))]
    simp

private theorem Parse_len {β : Type} (enc : β → List ℕ) (L : List β) (h : ∀ x ∈ L, enc x ≠ [])
    (rest : List ℕ) : L.length ≤ ((L.map enc).flatten ++ rest).length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := h c (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    have : (enc c).length ≠ 0 := by simpa using h1
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at h2 ⊢
    omega

private theorem Parse_loop {α β : Type} (p : List ℕ → α × List ℕ) (enc : β → List ℕ) (f : β → α)
    (L : List β) (hL : ∀ x ∈ L, ∀ rest, p (enc x ++ rest) = (f x, rest))
    (h : ∀ x ∈ L, enc x ≠ []) (rest : List ℕ) :
    loopP p L.length ((L.map enc).flatten ++ rest) = (L.map f, rest) := by
  unfold loopP
  rw [Nat.min_eq_left (Parse_len enc L h rest)]
  simpa using Parse_fold p enc f L hL [] rest

private theorem Parse_litOf (l : ℕ × Bool) : litOf (2 * l.1 + if l.2 then 1 else 0) = l := by
  obtain ⟨x, b⟩ := l
  cases b
  · simp [litOf]
  · simp [litOf]; omega

private theorem Parse_parseCl (cl : List (ℕ × Bool)) (rest : List ℕ) :
    parseCl ((cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0) ++ rest) =
      (cl, rest) := by
  have hl : (cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).length = cl.length := by simp
  simp only [parseCl, List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  rw [List.take_left' hl, List.drop_left' hl, List.map_map]
  simp [Function.comp_def, Parse_litOf]

private theorem Parse_parseWCon (c : WConstr) (hc : c.table.length = 2 ^ c.scope.length)
    (rest : List ℕ) :
    parseWCon ((c.scope.length :: (c.scope ++
      (c.table.map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten)) ++ rest) =
      ((c.scope, c.table), rest) := by
  have hT : (c.table.map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten = tabNats c.table := by
    simp [tabNats, List.flatMap]
  rw [hT]
  have hTl : (tabNats c.table).length = 2 * 2 ^ c.scope.length := by
    simp [tabNats, List.length_flatMap, hc]
    ring
  have hlt : c.scope.length < 2 ^ c.scope.length := Nat.lt_two_pow_self
  simp only [parseWCon, List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero,
    List.append_assoc]
  rw [List.take_left' rfl, List.drop_left' rfl]
  have hmin : min c.scope.length (tabNats c.table ++ rest).length = c.scope.length := by
    simp only [List.length_append]; omega
  rw [hmin, List.take_left' hTl, List.drop_left' hTl, pairsZ_tabNats]

private theorem Parse_drop (n : ℕ) (r : List ℕ) :
    (List.replicate n 1 ++ 0 :: r).drop (n + 1) = r := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem Parse_takeWhile (n : ℕ) (r : List ℕ) :
    (List.replicate n 1 ++ 0 :: r).takeWhile (· == 1) = List.replicate n 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

/-- **The parser recovers the instance.** -/
theorem parseW_nats (I : WInst) (hI : I.WellFormed) : parseW I.nats = toWT I := by
  obtain ⟨-, hC⟩ := hI
  simp only [parseW, WInst.nats, List.append_assoc, List.cons_append, List.nil_append]
  rw [Parse_takeWhile, List.length_replicate]
  rw [Parse_drop, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have hF := Parse_loop parseCl (fun cl : List (ℕ × Bool) =>
    cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0) id I.F
    (fun x _ rest => Parse_parseCl x rest) (fun x _ => by simp)
    (I.C.length :: (I.C.map fun c => c.scope.length :: (c.scope ++
      (c.table.map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten)).flatten)
  rw [List.map_id] at hF
  rw [hF]
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have hW := Parse_loop parseWCon (fun c : WConstr => c.scope.length :: (c.scope ++
      (c.table.map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten))
    (fun c => (c.scope, c.table)) I.C
    (fun x hx rest => Parse_parseWCon x (hC x hx).2.2 rest) (fun x _ => by simp) []
  rw [List.append_nil] at hW
  rw [hW]
  rfl

end RingCSP.Group3W
