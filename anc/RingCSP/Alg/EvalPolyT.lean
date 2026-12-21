module

public import RingCSP.Alg.EvalDefs
public import ToTuring.PolyT
public import ToTuring.EncLemmas
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.Alg.TreeSpec

open Groundwork

variable {Node : Type} (T : TreeSpec Node)

private theorem evalPolyT_emod_toNat (a : ℤ) (M : ℕ) : (a % (M : ℤ)).toNat =
    if a < 0 then (if a.natAbs % M = 0 then 0 else M - a.natAbs % M) else a.natAbs % M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · split_ifs <;> simp <;> omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, a = m ∨ a = -(m : ℤ) := ⟨a.natAbs, Int.natAbs_eq a⟩
  have hd := Nat.div_add_mod m M
  rcases hm with rfl | rfl
  · simp only [show ((m:ℤ) < 0) = False from eq_false (by omega), ite_false]
    rw [Int.natAbs_natCast, ← Int.natCast_emod,
      Int.toNat_natCast]
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    simp only [show (-(m:ℤ) < 0) = True from eq_true (by omega), ite_true]
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have e : -(m : ℤ) = -((m % M : ℕ) : ℤ) + (M : ℤ) * (-(m / M : ℕ) : ℤ) := by
      have hz : (m : ℤ) = (M : ℤ) * ((m / M : ℕ) : ℤ) + ((m % M : ℕ) : ℤ) := by
        exact_mod_cast hd.symm
      linarith
    rw [e, Int.add_mul_emod_self_left]
    split_ifs with h
    · rw [h]; simp
    · have hr : m % M < M := Nat.mod_lt _ hM
      have e2 : -((m % M : ℕ) : ℤ) = ((M - m % M : ℕ) : ℤ) + (M : ℤ) * (-1) := by
        push_cast [hr.le]; ring
      rw [e2, Int.add_mul_emod_self_left, ← Int.natCast_emod, Int.toNat_natCast,
        Nat.mod_eq_of_lt (by omega)]

/-- The body of a step on a nonempty stack, with the kind as an index. -/
private def evalPolyT_body (M : ℕ) (fr : EvFrame Node) (rest : List (EvFrame Node)) : EvRun Node :=
  if (T.kind fr.1).idx = 2 then T.deliver M (T.leafMod M fr.1) rest
  else if (T.kind fr.1).idx = 3 then
    (if fr.2.1 < T.arity fr.1 then
        .inl ((fr.1, fr.2.1 + 1, fr.2.2.1,
          if T.score fr.1 fr.2.1 < T.score fr.1 fr.2.2.2 then fr.2.1 else fr.2.2.2) :: rest)
      else if fr.2.1 = T.arity fr.1 then .inl (T.frame0 M (T.child fr.1 fr.2.2.2) :: fr :: rest)
      else T.deliver M fr.2.2.1 rest)
  else if fr.2.1 < T.arity fr.1 then .inl (T.frame0 M (T.child fr.1 fr.2.1) :: fr :: rest)
  else T.deliver M fr.2.2.1 rest

/-- A step on a running stack. -/
private def evalPolyT_onStack (M : ℕ) : List (EvFrame Node) → EvRun Node
  | [] => .inl []
  | fr :: rest => evalPolyT_body T M fr rest

private theorem evalPolyT_step_eq (M : ℕ) (r : EvRun Node) :
    T.evStep M r = r.elim (evalPolyT_onStack T M) (fun v => .inr v) := by
  rcases r with (_ | ⟨⟨n, k, acc, best⟩, rest⟩) | v
  · rfl
  · simp only [Sum.elim_inl, evalPolyT_onStack, evalPolyT_body, evStep]
    cases T.kind n <;> simp [Kind.idx]
  · rfl

/-- **The evaluator is `IsPolyT`.** -/
theorem evalM_isPolyT [Enc Node] [HasSize Node] [Carried Node]
    (hkind : PolyT fun n : Node => (T.kind n).idx) (harity : PolyT T.arity)
    (hchild : PolyT fun p : Node × ℕ => T.child p.1 p.2) (hleaf : PolyT T.leaf)
    (hscore : PolyT fun p : Node × ℕ => T.score p.1 p.2) :
    Nonempty (IsPolyT T.evalM) := by
  open PolyT in
  -- the kind index, read on a node given by a polynomial-time function
  have hk : ∀ {α : Type} [Enc α] {f : α → Node}, PolyT f → PolyT fun x => (T.kind (f x)).idx :=
    fun hf => hkind.comp hf
  have hacc0 : PolyT fun p : ℕ × Node => T.acc0 p.1 p.2 := by
    have h : PolyT fun p : ℕ × Node => if (T.kind p.2).idx = 1 then 1 % p.1 else 0 :=
      ite' (decide_eq (hk (by fun_prop)) (by fun_prop)) (mod (by fun_prop) (by fun_prop))
        (by fun_prop)
    refine h.congr fun p => ?_
    simp only [acc0]
    cases T.kind p.2 <;> simp [Kind.idx]
  have hframe0 : PolyT fun p : ℕ × Node => T.frame0 p.1 p.2 := by
    unfold frame0
    exact prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hacc0 (by fun_prop)))
  have hleafMod : PolyT fun p : ℕ × Node => T.leafMod p.1 p.2 := by
    have hl : PolyT fun p : ℕ × Node => T.leaf p.2 :=
      hleaf.comp (g := fun p : ℕ × Node => p.2) (by fun_prop)
    have h : PolyT fun p : ℕ × Node =>
        if T.leaf p.2 < 0 then
          (if (T.leaf p.2).natAbs % p.1 = 0 then 0 else p.1 - (T.leaf p.2).natAbs % p.1)
        else (T.leaf p.2).natAbs % p.1 :=
      ite' (decide_ltZ hl (by fun_prop))
        (ite' (decide_eq (mod (natAbs hl) (by fun_prop)) (by fun_prop)) (by fun_prop)
          (sub (by fun_prop) (mod (natAbs hl) (by fun_prop))))
        (mod (natAbs hl) (by fun_prop))
    exact h.congr fun p => (evalPolyT_emod_toNat _ _).symm
  have habsorb : PolyT fun p : ℕ × EvFrame Node × ℕ => T.absorb p.1 p.2.1 p.2.2 := by
    have hki : PolyT fun p : ℕ × EvFrame Node × ℕ => (T.kind p.2.1.1).idx := hk (by fun_prop)
    have h : PolyT fun p : ℕ × EvFrame Node × ℕ =>
        (p.2.1.1, p.2.1.2.1 + 1,
          (if (T.kind p.2.1.1).idx = 0 then (p.2.1.2.2.1 + p.2.2) % p.1
          else if (T.kind p.2.1.1).idx = 1 then (p.2.1.2.2.1 * p.2.2) % p.1 else p.2.2),
          p.2.1.2.2.2) :=
      prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk
        (ite' (decide_eq hki (by fun_prop)) (mod (by fun_prop) (by fun_prop))
          (ite' (decide_eq hki (by fun_prop)) (mod (mul (by fun_prop) (by fun_prop)) (by fun_prop))
            (by fun_prop)))
        (by fun_prop)))
    refine h.congr fun p => ?_
    simp only [absorb]
    cases T.kind p.2.1.1 <;> simp [Kind.idx]
  have hdeliver : PolyT fun p : ℕ × ℕ × List (EvFrame Node) => T.deliver p.1 p.2.1 p.2.2 := by
    have h :=
      have hA1 : PolyT fun q : (ℕ × ℕ × List (EvFrame Node)) × EvFrame Node × List (EvFrame Node) =>
          T.absorb q.1.1 q.2.1 q.1.2.1 :=
        habsorb.comp (g := fun q : (ℕ × ℕ × List (EvFrame Node)) × EvFrame Node × List (EvFrame Node) =>
          (q.1.1, q.2.1, q.1.2.1)) (by fun_prop)
      have hA : PolyT fun q : (ℕ × ℕ × List (EvFrame Node)) × EvFrame Node × List (EvFrame Node) =>
          (Sum.inl (T.absorb q.1.1 q.2.1 q.1.2.1 :: q.2.2) : EvRun Node) :=
        inl' (cons' hA1 (by fun_prop))
      listCases (l := fun p : ℕ × ℕ × List (EvFrame Node) => p.2.2)
        (d := fun p => (Sum.inr p.2.1 : EvRun Node))
        (f := fun p fr rest => (Sum.inl (T.absorb p.1 fr p.2.1 :: rest) : EvRun Node))
        (by fun_prop) (by fun_prop) hA
    refine h.congr fun p => ?_
    rcases p with ⟨M, v, _ | ⟨fr, rest⟩⟩ <;> rfl
  have hbody : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
      evalPolyT_body T p.1 p.2.1 p.2.2 := by
    unfold evalPolyT_body
    have hki : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) => (T.kind p.2.1.1).idx :=
      hk (by fun_prop)
    have har : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) => T.arity p.2.1.1 :=
      harity.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) => p.2.1.1) (by fun_prop)
    have hsc1 : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
        T.score p.2.1.1 p.2.1.2.1 :=
      hscore.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) => (p.2.1.1, p.2.1.2.1))
        (by fun_prop)
    have hsc2 : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
        T.score p.2.1.1 p.2.1.2.2.2 :=
      hscore.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) => (p.2.1.1, p.2.1.2.2.2))
        (by fun_prop)
    have hch1 : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
        T.frame0 p.1 (T.child p.2.1.1 p.2.1.2.1) :=
      hframe0.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
          (p.1, T.child p.2.1.1 p.2.1.2.1)) (prodMk (by fun_prop)
        (hchild.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) => (p.2.1.1, p.2.1.2.1))
          (by fun_prop)))
    have hch2 : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
        T.frame0 p.1 (T.child p.2.1.1 p.2.1.2.2.2) :=
      hframe0.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
          (p.1, T.child p.2.1.1 p.2.1.2.2.2)) (prodMk (by fun_prop)
        (hchild.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
          (p.2.1.1, p.2.1.2.2.2)) (by fun_prop)))
    have hdacc : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
        T.deliver p.1 p.2.1.2.2.1 p.2.2 :=
      hdeliver.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) => (p.1, p.2.1.2.2.1, p.2.2))
        (by fun_prop)
    have hdleaf : PolyT fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
        T.deliver p.1 (T.leafMod p.1 p.2.1.1) p.2.2 :=
      hdeliver.comp (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) =>
          (p.1, T.leafMod p.1 p.2.1.1, p.2.2))
        (prodMk (by fun_prop) (prodMk (hleafMod.comp
          (g := fun p : ℕ × EvFrame Node × List (EvFrame Node) => (p.1, p.2.1.1)) (by fun_prop))
          (by fun_prop)))
    exact ite' (decide_eq hki (by fun_prop)) hdleaf
      (ite' (decide_eq hki (by fun_prop))
        (ite' (decide_lt (by fun_prop) har)
          (inl' (cons' (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop)
            (ite' (decide_lt hsc1 hsc2) (by fun_prop) (by fun_prop))))) (by fun_prop)))
          (ite' (decide_eq (by fun_prop) har) (inl' (cons' hch2 (by fun_prop))) hdacc))
        (ite' (decide_lt (by fun_prop) har) (inl' (cons' hch1 (by fun_prop))) hdacc))
  have hstep : PolyT fun s : EvState Node => T.evStep s.1 s.2 := by
    have hL := listCases (l := fun p : EvState Node × List (EvFrame Node) => p.2)
      (d := fun _ => (Sum.inl [] : EvRun Node))
      (f := fun p fr rest => evalPolyT_body T p.1.1 fr rest) (by fun_prop) (by fun_prop)
      (hbody.comp (g := fun q : (EvState Node × List (EvFrame Node)) × EvFrame Node × List (EvFrame Node) =>
        (q.1.1.1, q.2.1, q.2.2)) (by fun_prop))
    have hL' : PolyT fun p : EvState Node × List (EvFrame Node) => evalPolyT_onStack T p.1.1 p.2 :=
      hL.congr fun p => by rcases p with ⟨s, _ | ⟨e, r⟩⟩ <;> rfl
    have h := sumElim (s := fun s : EvState Node => s.2) (g := fun _ v => (Sum.inr v : EvRun Node))
      (f := fun s st => evalPolyT_onStack T s.1 st)
      (by fun_prop) hL' (by fun_prop)
    exact h.congr fun s => (evalPolyT_step_eq T s.1 s.2).symm
  refine ⟨@IsPolyT.mk _ _ _ _ T.evalM (inferInstanceAs (Enc (EvState Node)))
    (inferInstanceAs (Carried (EvState Node))) ?_ ?_ ?_⟩
  · show PolyT fun p : ℕ × Node => ((p.1, .inl [T.frame0 p.1 p.2]) : EvState Node)
    exact prodMk (by fun_prop) (inl' (cons' hframe0 (by fun_prop)))
  · show PolyT fun s : EvState Node => ((s.1, T.evStep s.1 s.2) : EvState Node)
    exact prodMk (by fun_prop) hstep
  · show PolyT fun s : EvState Node => (match s.2 with
      | .inr v => some v
      | .inl _ => none : Option ℕ)
    have h : PolyT fun s : EvState Node => s.2.elim (fun _ => (none : Option ℕ)) (fun v => some v) :=
      sumElim (f := fun _ _ => (none : Option ℕ)) (g := fun _ v => some v) (by fun_prop)
        (by fun_prop) (by fun_prop)
    refine h.congr fun s => ?_
    rcases s with ⟨M, _ | v⟩ <;> rfl

end RingCSP.Alg.TreeSpec
