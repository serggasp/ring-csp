module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.ParseP
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private theorem LinParse_fold {α β : Type} (p : List ℕ → α × List ℕ) (enc : β → List ℕ) (f : β → α)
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

private theorem LinParse_len {β : Type} (enc : β → List ℕ) (L : List β) (h : ∀ x ∈ L, enc x ≠ [])
    (rest : List ℕ) : L.length ≤ ((L.map enc).flatten ++ rest).length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := h c (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    have : (enc c).length ≠ 0 := by simpa using h1
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at h2 ⊢
    omega

private theorem LinParse_loop {α β : Type} (p : List ℕ → α × List ℕ) (enc : β → List ℕ) (f : β → α)
    (L : List β) (hL : ∀ x ∈ L, ∀ rest, p (enc x ++ rest) = (f x, rest))
    (h : ∀ x ∈ L, enc x ≠ []) (rest : List ℕ) :
    RingCSP.Group3W.loopP p L.length ((L.map enc).flatten ++ rest) = (L.map f, rest) := by
  unfold RingCSP.Group3W.loopP
  rw [Nat.min_eq_left (LinParse_len enc L h rest)]
  simpa using LinParse_fold p enc f L hL [] rest

private theorem LinParse_litOf (l : ℕ × Bool) :
    RingCSP.Group3W.litOf (2 * l.1 + if l.2 then 1 else 0) = l := by
  obtain ⟨x, b⟩ := l
  cases b
  · simp [RingCSP.Group3W.litOf]
  · simp [RingCSP.Group3W.litOf]; omega

private theorem LinParse_parseCl (cl : List (ℕ × Bool)) (rest : List ℕ) :
    RingCSP.Group3W.parseCl ((cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0) ++ rest) =
      (cl, rest) := by
  have hl : (cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).length = cl.length := by simp
  simp only [RingCSP.Group3W.parseCl, List.cons_append, List.headD_cons, List.drop_succ_cons,
    List.drop_zero]
  rw [List.take_left' hl, List.drop_left' hl, List.map_map]
  simp [Function.comp_def, LinParse_litOf]

private theorem LinParse_drop (n : ℕ) (r : List ℕ) :
    (List.replicate n 1 ++ 0 :: r).drop (n + 1) = r := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem LinParse_takeWhile (n : ℕ) (r : List ℕ) :
    (List.replicate n 1 ++ 0 :: r).takeWhile (· == 1) = List.replicate n 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

private theorem LinParse_rows (n : ℕ) (a : List (List ℕ)) (h : ∀ row ∈ a, row.length = n)
    (j : ℕ) (hj : j < a.length) : (a.flatten.drop (j * n)).take n = a[j] := by
  induction a generalizing j with
  | nil => simp at hj
  | cons r a ih =>
    have hr : r.length = n := h r (by simp)
    cases j with
    | zero => simp [hr]
    | succ j =>
      have hj' : j < a.length := by simpa using hj
      have : (j + 1) * n = n + j * n := by ring
      rw [this, List.flatten_cons, List.drop_append, List.drop_eq_nil_of_le (by simp [hr]),
        hr]
      simp only [List.nil_append, Nat.sub_self, List.drop_zero]
      have := ih (fun row hrow => h row (by simp [hrow])) j hj'
      simpa [hr] using this

theorem parseL_nats (s : ℕ) (I : LInst) (hI : I.WellFormed s) :
    parseL s I.nats = (I.n, I.W, I.F, I.a) := by
  obtain ⟨-, hs, hrow⟩ := hI
  simp only [LInst.nats, parseL, List.append_assoc, List.cons_append, List.nil_append]
  rw [LinParse_takeWhile, List.length_replicate, LinParse_drop]
  rw [LinParse_takeWhile, List.length_replicate, LinParse_drop]
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have hF := LinParse_loop RingCSP.Group3W.parseCl (fun cl : List (ℕ × Bool) =>
    cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0) id I.F
    (fun x _ rest => LinParse_parseCl x rest) (fun x _ => by simp) I.a.flatten
  rw [List.map_id] at hF
  rw [hF]
  simp only
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  simp only
  apply List.ext_getElem
  · simp [hs]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact LinParse_rows I.n I.a (fun r hr => (hrow r hr).1) j h2

theorem linPT_eq (s : ℕ) (I : LInst) : linPT s (I.n, I.W, I.F, I.a) = toPT (toPInst s I) := by
  simp [linPT, toPT, toPInst, List.map_map, Function.comp_def]

theorem preA_eq (s : ℕ) (I : LInst) (hI : I.WellFormed s) :
    preA s (encNats I.nats) = encNats (toPInst s I).nats := by
  unfold preA
  rw [RingCSP.Group3.decNats_encNats, parseL_nats s I hI, linPT_eq, ptNats_toPT]

end RingCSP.Costs
