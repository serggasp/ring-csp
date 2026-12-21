module

public import RingCSP.A3.A3Defs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

/-- The list of oracle indices queried on the run of `P` with oracle `h`. -/
def nlp_qs {Q R α : Type} [CommRing R] (h : Q → R) : Prog (OQ Q R) α → List Q
  | .pure _ => []
  | .liftBind op k =>
      (match op with
        | .query q => [q]
        | _ => []) ++ nlp_qs h (k ((oModel Q R h 1 1).evalQuery op))

private theorem nlp_time_eq {Q R α : Type} [CommRing R] (h : Q → R) (P : Prog (OQ Q R) α) :
    P.time (qCountModel Q R h) = (nlp_qs h P).length := by
  induction P with
  | pure a => simp [nlp_qs]
  | liftBind op k ih =>
    rw [Prog.time_liftBind, ih]
    cases op <;> simp [nlp_qs, qCountModel, oModel, Nat.add_comm]

private theorem nlp_eval_eq {Q R α : Type} [CommRing R] (h h' : Q → R) (cm co : ℕ)
    (P : Prog (OQ Q R) α) (hag : ∀ q ∈ nlp_qs h P, h q = h' q) :
    P.eval (oModel Q R h cm co) = P.eval (oModel Q R h' cm co) := by
  induction P with
  | pure a => rfl
  | liftBind op k ih =>
    cases op with
    | query q =>
      have hq : h q = h' q := hag q (by simp [nlp_qs])
      rw [Prog.eval_liftBind, Prog.eval_liftBind]
      show (k (h q)).eval _ = (k (h' q)).eval _
      rw [← hq]
      exact ih _ (fun q' hq' => hag q' (by simp [nlp_qs, oModel, hq']))
    | _ =>
      rw [Prog.eval_liftBind, Prog.eval_liftBind]
      exact ih _ (fun q' hq' => hag q' (by simpa [nlp_qs, oModel] using hq'))

theorem rem_necessary_lower_prog : RemNecessaryLowerProg := by
  classical
  intro R _ _ d hd P hP
  rw [nlp_time_eq]
  -- the restriction equivalence `FullAssign ≃ Assign (scope oneC)`
  let e : (oneVarShape d hd).FullAssign ≃ (oneVarShape d hd).Assign ((oneVarShape d hd).scope (oneC d hd)) :=
    { toFun := fun φ x => φ x
      invFun := fun a x => a ⟨x, Finset.mem_univ _⟩
      left_inv := fun φ => rfl
      right_inv := fun a => rfl }
  have hm : ∀ c : Fin (oneVarShape d hd).m, c = oneC d hd := fun c => Fin.ext (by
    have := c.isLt; simp [oneVarShape, oneC] at this ⊢; omega)
  by_cases hall : ∀ y : (oneVarShape d hd).Assign ((oneVarShape d hd).scope (oneC d hd)), (⟨oneC d hd, y⟩ : EvalIdx (oneVarShape d hd)) ∈ (nlp_qs (fun _ => (0 : R)) P)
  · have hcard : Fintype.card ((oneVarShape d hd).Assign ((oneVarShape d hd).scope (oneC d hd))) = d := by
      rw [← Fintype.card_congr e]; simp [oneVarShape]
    calc d = (Finset.univ : Finset ((oneVarShape d hd).Assign ((oneVarShape d hd).scope (oneC d hd)))).card := by
            rw [Finset.card_univ, hcard]
      _ ≤ (nlp_qs (fun _ => (0 : R)) P).toFinset.card := by
            apply Finset.card_le_card_of_injOn (fun y => (⟨oneC d hd, y⟩ : EvalIdx (oneVarShape d hd)))
            · intro y _; simpa using hall y
            · intro y _ y' _ h; simpa using h
      _ ≤ (nlp_qs (fun _ => (0 : R)) P).length := List.toFinset_card_le (nlp_qs (fun _ => (0 : R)) P)
  · exfalso
    push Not at hall
    obtain ⟨y₀, hy₀⟩ := hall
    let f' : Fns (oneVarShape d hd) R := fun _ y => if y = y₀ then 1 else 0
    have h1 := hP 0
    have h2 := hP f'
    have heq := nlp_eval_eq (fun _ => (0 : R)) (fun q => f' q.1 q.2) 1 1 P (by
      rintro ⟨c, y⟩ hq
      have hc := hm c
      subst hc
      have : y ≠ y₀ := by rintro rfl; exact hy₀ hq
      simp [f', this])
    have hz0 : partitionFn (oneVarShape d hd) R 0 = 0 := by
      unfold partitionFn
      apply Finset.sum_eq_zero
      intro φ _
      exact Finset.prod_eq_zero (Finset.mem_univ (oneC d hd)) rfl
    have hz1 : partitionFn (oneVarShape d hd) R f' = 1 := by
      unfold partitionFn
      have hp : ∀ φ : (oneVarShape d hd).FullAssign, ∏ c : Fin (oneVarShape d hd).m, f' c (fun x => φ x) = f' (oneC d hd) (e φ) := by
        intro φ
        rw [Fintype.prod_eq_single (oneC d hd) (fun c hc => absurd (hm c) hc)]
        rfl
      simp_rw [hp]
      rw [Fintype.sum_equiv e _ (fun a => f' (oneC d hd) a) (fun _ => rfl)]
      simp only [f']
      exact (Finset.sum_eq_single_of_mem y₀ (Finset.mem_univ _)
        (fun b _ hb => ite_eq_right_of_eq_false _ _ (eq_false hb))).trans (ite_eq_left_of_eq_true _ _ (eq_true rfl))
    have : (0 : R) = 1 := by
      rw [← hz0, ← hz1, ← h1, ← h2]
      exact heq
    exact zero_ne_one this

end RingCSP.A3
