module

public import RingCSP.Sparse3.CDefs
public import RingCSP.ContSp.WhileRuns
public import QueryMachines.Comb
public import QueryMachines.Poly

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork QueryMachines RingCSP.ContSp

theorem CQWhile_close {Q A τ γ : Type} [HasSize γ] (M : QueryMachine Q A τ (τ ⊕ γ))
    (O : Q → Option A) : (qWhile M).close O = whileM (M.close O) := by
  refine QueryMachine.stepped_eq (fun _ => rfl) (fun s => ?_) (fun s => by rcases s with _ | _ <;> rfl)
  rcases s with m | c
  · simp only [QueryMachine.close, qWhile, whileM]
    cases hO : M.out m with
    | some b => cases b <;> simp
    | none =>
      cases hA : M.ask m with
      | none => simp
      | some x => cases hv : O x <;> simp [hv]
  · rfl

theorem CQWhile_isPolyQ {Q A τ γ : Type} [Enc Q] [Enc A] [Enc τ] [Enc γ] [HasSize γ] [Carried γ]
    (M : QueryMachine Q A τ (τ ⊕ γ)) [QueryMachine.IsPolyQ M] :
    Nonempty (QueryMachine.IsPolyQ (qWhile M)) := by
  have hI : PolyT M.init := QueryMachine.IsPolyQ.init (M := M)
  have hS : PolyT M.step := QueryMachine.IsPolyQ.step (M := M)
  have hO : PolyT M.out := QueryMachine.IsPolyQ.out (M := M)
  have hA : PolyT M.ask := QueryMachine.IsPolyQ.ask (M := M)
  have hB : PolyT (fun b : τ ⊕ γ =>
      b.elim (fun t => (Sum.inl (M.init t) : M.σ ⊕ γ)) (fun c => (Sum.inr c : M.σ ⊕ γ))) := by
    fun_prop
  have hN : PolyT (fun m : M.σ => (M.out m).elim (Sum.inl (M.step m) : M.σ ⊕ γ)
      (fun b => b.elim (fun t => (Sum.inl (M.init t) : M.σ ⊕ γ)) (fun c => (Sum.inr c : M.σ ⊕ γ)))) := by
    fun_prop
  have hSt : PolyT (fun s : M.σ ⊕ γ => s.elim
      (fun m => (M.out m).elim (Sum.inl (M.step m) : M.σ ⊕ γ)
        (fun b => b.elim (fun t => (Sum.inl (M.init t) : M.σ ⊕ γ)) (fun c => (Sum.inr c : M.σ ⊕ γ))))
      (fun c => (Sum.inr c : M.σ ⊕ γ))) := by
    fun_prop
  have hInit : PolyT (fun a : τ => (Sum.inl (M.init a) : M.σ ⊕ γ)) := by
    fun_prop
  have hOut : PolyT (fun s : M.σ ⊕ γ => match s with | .inl _ => (none : Option γ) | .inr c => some c) :=
    (by fun_prop : PolyT fun s : M.σ ⊕ γ => s.elim (fun _ => none) fun c => some c).congr
      fun s => by cases s <;> rfl
  have h1 : PolyT fun q : ((M.σ ⊕ γ) × A) × M.σ => M.resume q.2 q.1.2 :=
    PolyT.comp (g := fun q : ((M.σ ⊕ γ) × A) × M.σ => (q.2, q.1.2))
      (QueryMachine.IsPolyQ.resume (M := M)) (by fun_prop)
  refine ⟨{
    enc := (inferInstance : Enc (M.σ ⊕ γ))
    carried := (inferInstance : Carried (M.σ ⊕ γ))
    init := hInit
    step := hSt.congr ?_
    out := hOut.congr fun s => by cases s <;> rfl
    ask := ?_
    resume := ?_ }⟩
  · intro s
    rcases s with m | c
    · change _ = (match M.out m with
        | some (.inl t) => (Sum.inl (M.init t) : M.σ ⊕ γ)
        | some (.inr c) => Sum.inr c
        | none => Sum.inl (M.step m))
      change (M.out m).elim (Sum.inl (M.step m) : M.σ ⊕ γ)
          (fun b => b.elim (fun t => (Sum.inl (M.init t) : M.σ ⊕ γ)) (fun c => (Sum.inr c : M.σ ⊕ γ))) = _
      rcases hm : M.out m with _ | ⟨_ | _⟩ <;> rfl
    · rfl
  · refine (by fun_prop : PolyT fun s : M.σ ⊕ γ =>
      s.elim (fun m => (M.out m).elim (M.ask m) fun _ => none) fun _ => none).congr fun s => ?_
    rcases s with m | c
    · change (M.out m).elim (M.ask m) (fun _ => none) =
        (match M.out m with | some _ => none | none => M.ask m)
      cases M.out m <;> rfl
    · rfl
  · refine (PolyT.sumElim (s := fun q : (M.σ ⊕ γ) × A => q.1)
      (f := fun q m => (.inl (M.resume m q.2) : M.σ ⊕ γ))
      (g := fun _ c => (.inr c : M.σ ⊕ γ)) (by fun_prop) (by fun_prop) (by fun_prop)).congr fun q => ?_
    rcases q with ⟨m | c, v⟩ <;> rfl

end RingCSP.Sparse3
