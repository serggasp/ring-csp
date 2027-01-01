module

public import RingCSP.ContSp.WhileDefs
public import ToTuring.Poly.IsPoly

@[expose] public section

namespace RingCSP.ContSp

open Groundwork

variable {τ γ : Type} [HasSize γ]

/-- Helper: a run of the body `M` that halts with `b` after `t` steps, followed by the loop's next
state `R` (the state reached by the halting step). -/
theorem W1_reaches {M : Stepped τ (τ ⊕ γ)} {b : τ ⊕ γ} {S t : ℕ} {s : M.σ}
    (h : M.Reaches S b s t) {R : (whileM M).σ} {S' T' : ℕ} {c : γ}
    (hR : (whileM M).Reaches S' c R T')
    (hstep : ∀ m, M.out m = some b → (whileM M).step (.inl m) = R) :
    (whileM M).Reaches (max (S + 1) S') c (.inl s) (t + 1 + T') := by
  induction h with
  | @halt s' t' ho hs =>
    have e : (whileM M).step (.inl s') = R := hstep s' ho
    have h1 : (whileM M).Reaches (max (S + 1) S') c (.inl s') (T' + 1) := by
      refine Stepped.Reaches.step rfl ?_ ?_
      · change size s' + 1 ≤ _
        omega
      · rw [e]
        exact hR.mono le_rfl (le_max_right _ _)
    exact h1.mono (by omega) le_rfl
  | @step s' t' ho hs _ ih =>
    have e : (whileM M).step (.inl s') = .inl (M.step s') := by
      simp only [whileM, ho]
    have h2 : (whileM M).Reaches (max (S + 1) S') c (.inl s') (t' + 1 + T' + 1) := by
      refine Stepped.Reaches.step rfl ?_ ?_
      · change size s' + 1 ≤ _
        omega
      · rw [e]
        exact ih
    exact h2.mono (by omega) le_rfl

/-- The last round: the body stops the loop. -/
theorem whileM_stop (M : Stepped τ (τ ⊕ γ)) {t : τ} {T S : ℕ} {c : γ}
    (h : M.Runs t T S (.inr c)) : (whileM M).Runs t (T + 1) (max S (size c) + 1) c := by
  have h0 : M.Reaches S (.inr c) (M.init t) T := h
  have hR : (whileM M).Reaches (size c + 1) c (.inr c) 0 :=
    Stepped.Reaches.halt rfl (by change size c + 1 ≤ _; omega)
  have h1 := W1_reaches (R := .inr c) (S' := size c + 1) (T' := 0) h0 hR
    (fun m hm => by simp only [whileM, hm])
  exact h1.mono (by omega) (by omega)

/-- A round that goes on from `t'`. -/
theorem whileM_cont (M : Stepped τ (τ ⊕ γ)) {t t' : τ} {T T' S S' : ℕ} {c : γ}
    (h : M.Runs t T S (.inl t')) (h' : (whileM M).Runs t' T' S' c) :
    (whileM M).Runs t (T + 1 + T') (max (S + 1) S') c := by
  have h0 : M.Reaches S (.inl t') (M.init t) T := h
  have hR : (whileM M).Reaches S' c ((whileM M).init t') T' := h'
  exact W1_reaches h0 hR (fun m hm => by simp only [whileM, hm])

/-- The loop is `IsPolyT` if its body is. -/
theorem whileM_isPolyT [Enc τ] [Enc γ] [Carried γ] (M : Stepped τ (τ ⊕ γ)) [IsPolyT M] :
    Nonempty (IsPolyT (whileM M)) := by
  have hI : PolyT M.init := IsPolyT.init (M := M)
  have hS : PolyT M.step := IsPolyT.step (M := M)
  have hO : PolyT M.out := IsPolyT.out (M := M)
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
  refine ⟨{ enc := (inferInstance : Enc (M.σ ⊕ γ)), carried := (inferInstance : Carried (M.σ ⊕ γ)), init := hInit, step := hSt.congr ?_, out := hOut }⟩
  intro s
  rcases s with m | c
  · change _ = (match M.out m with
      | some (.inl t) => (Sum.inl (M.init t) : M.σ ⊕ γ)
      | some (.inr c) => Sum.inr c
      | none => Sum.inl (M.step m))
    change (M.out m).elim (Sum.inl (M.step m) : M.σ ⊕ γ)
        (fun b => b.elim (fun t => (Sum.inl (M.init t) : M.σ ⊕ γ)) (fun c => (Sum.inr c : M.σ ⊕ γ))) = _
    rcases hm : M.out m with _ | ⟨_ | _⟩ <;> rfl
  · rfl

end RingCSP.ContSp
