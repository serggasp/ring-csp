module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private theorem ParseP_fold {α β : Type} (p : List ℕ → α × List ℕ) (enc : β → List ℕ) (f : β → α)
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

private theorem ParseP_len {β : Type} (enc : β → List ℕ) (L : List β) (h : ∀ x ∈ L, enc x ≠ [])
    (rest : List ℕ) : L.length ≤ ((L.map enc).flatten ++ rest).length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := h c (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    have : (enc c).length ≠ 0 := by simpa using h1
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at h2 ⊢
    omega

private theorem ParseP_loop {α β : Type} (p : List ℕ → α × List ℕ) (enc : β → List ℕ) (f : β → α)
    (L : List β) (hL : ∀ x ∈ L, ∀ rest, p (enc x ++ rest) = (f x, rest))
    (h : ∀ x ∈ L, enc x ≠ []) (rest : List ℕ) :
    RingCSP.Group3W.loopP p L.length ((L.map enc).flatten ++ rest) = (L.map f, rest) := by
  unfold RingCSP.Group3W.loopP
  rw [Nat.min_eq_left (ParseP_len enc L h rest)]
  simpa using ParseP_fold p enc f L hL [] rest

private theorem ParseP_litOf (l : ℕ × Bool) :
    RingCSP.Group3W.litOf (2 * l.1 + if l.2 then 1 else 0) = l := by
  obtain ⟨x, b⟩ := l
  cases b
  · simp [RingCSP.Group3W.litOf]
  · simp [RingCSP.Group3W.litOf]; omega

private theorem ParseP_parseCl (cl : List (ℕ × Bool)) (rest : List ℕ) :
    RingCSP.Group3W.parseCl ((cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0) ++ rest) =
      (cl, rest) := by
  have hl : (cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).length = cl.length := by simp
  simp only [RingCSP.Group3W.parseCl, List.cons_append, List.headD_cons, List.drop_succ_cons,
    List.drop_zero]
  rw [List.take_left' hl, List.drop_left' hl, List.map_map]
  simp [Function.comp_def, ParseP_litOf]

private theorem ParseP_zOf (z : ℤ) : RingCSP.Group3W.zOf (if z < 0 then 1 else 0) z.natAbs = z := by
  unfold RingCSP.Group3W.zOf
  rcases lt_or_ge z 0 with h | h
  · simp [h, abs_of_neg h]
  · simp [not_lt.2 h, abs_of_nonneg h]

private theorem ParseP_parseTerm (s : ℕ) (tm : List ℕ × ℤ) (h : tm.1.length = s)
    (rest : List ℕ) :
    parseTerm s ((tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]) ++ rest) = (tm, rest) := by
  obtain ⟨e, z⟩ := tm
  simp only at h
  subst h
  simp only [parseTerm, List.append_assoc, List.cons_append, List.nil_append]
  rw [List.take_left' rfl]
  have h1 : (e ++ ((if z < 0 then 1 else 0) :: z.natAbs :: rest)).getD e.length 0 =
      (if z < 0 then 1 else 0) := by
    simp [List.getD_eq_getElem?_getD]
  have h2 : (e ++ ((if z < 0 then 1 else 0) :: z.natAbs :: rest)).getD (e.length + 1) 0 =
      z.natAbs := by
    simp [List.getD_eq_getElem?_getD]
  rw [h1, h2, ParseP_zOf]
  have h3 : (e ++ ((if z < 0 then 1 else 0) :: z.natAbs :: rest)).drop (e.length + 2) = rest := by
    simp [List.drop_append]
  rw [h3]

private theorem ParseP_parsePVal (s : ℕ) (p : PVal) (hp : ∀ tm ∈ p, tm.1.length = s)
    (rest : List ℕ) :
    parsePVal s ((p.length :: (p.map fun tm => tm.1 ++
      [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten) ++ rest) = (p, rest) := by
  simp only [parsePVal, List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have := ParseP_loop (parseTerm s) (fun tm : List ℕ × ℤ => tm.1 ++
      [if tm.2 < 0 then 1 else 0, tm.2.natAbs]) id p
    (fun x hx rest => ParseP_parseTerm s x (hp x hx) rest) (fun x _ => by simp) rest
  rw [List.map_id] at this
  exact this

private theorem ParseP_pvalNats_len (T : List PVal) :
    T.length ≤ (T.map fun p => p.length ::
      (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten.length :=
  by simpa using ParseP_len (fun p : PVal => p.length ::
      (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten) T
      (fun x _ => by simp) []

private theorem ParseP_parsePCon (s : ℕ) (c : PCon) (hc : c.2.length = 2 ^ c.1.length)
    (hp : ∀ p ∈ c.2, ∀ tm ∈ p, tm.1.length = s) (rest : List ℕ) :
    parsePCon s ((c.1.length :: (c.1 ++
      (c.2.map fun p => p.length ::
        (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten)) ++
        rest) = (c, rest) := by
  obtain ⟨sc, T⟩ := c
  simp only at hc hp ⊢
  simp only [parsePCon, List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero,
    List.append_assoc]
  rw [List.take_left' rfl, List.drop_left' rfl]
  have hlen := ParseP_pvalNats_len T
  have hlt : sc.length < 2 ^ sc.length := Nat.lt_two_pow_self
  have hmin : min sc.length ((T.map fun p => p.length ::
      (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten ++
        rest).length = sc.length := by
    simp only [List.length_append]; omega
  rw [hmin, ← hc]
  have := ParseP_loop (parsePVal s) (fun p : PVal => p.length ::
      (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten) id T
    (fun x hx rest => ParseP_parsePVal s x (hp x hx) rest) (fun x _ => by simp) rest
  rw [List.map_id] at this
  rw [this]

private theorem ParseP_drop (n : ℕ) (r : List ℕ) :
    (List.replicate n 1 ++ 0 :: r).drop (n + 1) = r := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem ParseP_takeWhile (n : ℕ) (r : List ℕ) :
    (List.replicate n 1 ++ 0 :: r).takeWhile (· == 1) = List.replicate n 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

theorem ptNats_toPT (I : PInst) : ptNats (toPT I) = I.nats := by
  simp [ptNats, toPT, PInst.nats, List.map_map, Function.comp_def]

theorem parseP_nats (s : ℕ) (I : PInst) (hI : I.WellFormed s) : parseP s I.nats = toPT I := by
  obtain ⟨-, hC⟩ := hI
  rw [← ptNats_toPT]
  simp only [parseP, ptNats, toPT, List.append_assoc, List.cons_append, List.nil_append]
  rw [ParseP_takeWhile, List.length_replicate, ParseP_drop]
  rw [ParseP_takeWhile, List.length_replicate, ParseP_drop]
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have hF := ParseP_loop RingCSP.Group3W.parseCl (fun cl : List (ℕ × Bool) =>
    cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0) id I.F
    (fun x _ rest => ParseP_parseCl x rest) (fun x _ => by simp)
    ((I.C.map fun c => (c.scope, c.table)).length ::
      ((I.C.map fun c => (c.scope, c.table)).map fun c => c.1.length :: (c.1 ++
      (c.2.map fun p => p.length ::
        (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten)).flatten)
  rw [List.map_id] at hF
  rw [hF]
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have hW := ParseP_loop (parsePCon s) (fun c : PCon => c.1.length :: (c.1 ++
      (c.2.map fun p => p.length ::
        (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten)) id
    (I.C.map fun c => (c.scope, c.table))
    (fun x hx rest => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact ParseP_parsePCon s _ (hC c hc).2.2.1
        (fun p hp tm htm => ((hC c hc).2.2.2 p hp).1 tm htm |>.1) rest)
    (fun x _ => by simp) []
  rw [List.append_nil, List.map_id] at hW
  rw [hW]

end RingCSP.Costs
