module

public import RingCSP.ContSp.EngSegDefs
public import RingCSP.Unif.UDefs

@[expose] public section

namespace RingCSP.ContSp

open RingCSP.Alg RingCSP.Unif

variable {N O E : Type}

private theorem E1_leaf_iff (k : UKind) : toKind k = Kind.leaf ↔ (k = UKind.const ∨ k = UKind.eval) := by
  cases k <;> simp [toKind]

private theorem E1_choose_iff (k : UKind) : toKind k = Kind.choose ↔ k = UKind.choose := by
  cases k <;> simp [toKind]

private theorem E1_fold_lt (g : ℕ → ℕ → ℕ) (hg : ∀ b k, g b k = b ∨ g b k = k) (m : ℕ) :
    ∀ (l : List ℕ) (b : ℕ), b < m → (∀ x ∈ l, x < m) → l.foldl g b < m := by
  intro l
  induction l with
  | nil => intro b hb _; simpa using hb
  | cons x l ih =>
    intro b hb hl
    simp only [List.foldl_cons]
    apply ih
    · rcases hg b x with h | h <;> rw [h]
      · exact hb
      · exact hl x (by simp)
    · intro y hy; exact hl y (by simp [hy])

private theorem E1_argmin_lt (U : UTree N O) (n : N) (hpos : 0 < U.arity n) :
    U.argminIdx n < U.arity n := by
  unfold UTree.argminIdx
  exact E1_fold_lt (fun best k => if U.score n k < U.score n best then k else best)
    (by intro b k; by_cases h : U.score n k < U.score n b <;> simp [h]) (U.arity n) (List.range (U.arity n)) 0 hpos
    (fun x hx => List.mem_range.1 hx)

private theorem E1_emitNat_pos {O : Type} (k b : ℕ) : 1 ≤ (emitNat (O := O) k b).length := by
  unfold emitNat; split <;> simp

private theorem E1_emitConst_pos {O : Type} (z : ℤ) (b : ℕ) :
    1 ≤ (emitConst (O := O) z b).length := by
  unfold emitConst
  split
  · exact E1_emitNat_pos _ _
  · have := E1_emitNat_pos (O := O) z.natAbs b
    simp only [List.length_append, List.length_singleton]
    omega

/-- Reachable nodes of `toTS U lf` from `(e, r)` carry `e` and are reachable in `U` from `r`. -/
theorem toTS_reach (U : UTree N O) (lf : E → O → ℤ) (e : E) (r : N) (x : E × N)
    (h : (toTS U lf).Reach (e, r) x) : x.1 = e ∧ U.Reach r x.2 := by
  induction h with
  | refl => exact ⟨rfl, UTree.Reach.refl⟩
  | @step n k _ hnl hk ih =>
    have hnl' : ¬ U.IsLeaf n.2 := fun hl => hnl ((E1_leaf_iff _).2 hl)
    exact ⟨ih.1, UTree.Reach.step k ih.2 hnl' hk⟩

/-- `HeightOK` transfers. -/
theorem toTS_heightOK (U : UTree N O) (lf : E → O → ℤ) (x : E × N) (h : U.HeightOK x.2) :
    (toTS U lf).HeightOK x := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hnl => ?_, fun hc => ?_⟩
  · have hnl' : ¬ U.IsLeaf x.2 := fun hl => hnl ((E1_leaf_iff _).2 hl)
    exact h1 hnl'
  · exact h2 ((E1_choose_iff _).1 hc)

/-- The value of `toTS` is the value of the `UTree`, oracle `lf e` (fuel at least the height). -/
theorem toTS_valF {R : Type} [CommRing R] (U : UTree N O) (lf : E → O → ℤ) (e : E) (r : N)
    (hh : ∀ n, U.Reach r n → U.HeightOK n) :
    ∀ (f : ℕ) (n : N), U.Reach r n → U.height n ≤ f →
      ((toTS U lf).valF f (e, n) : R) = U.valU (fun o => ((lf e o : ℤ) : R)) f n := by
  intro f
  induction f with
  | zero =>
    intro n hr hht
    obtain ⟨h1, -⟩ := hh n hr
    by_cases hl : U.IsLeaf n
    · rcases hk : U.kind n with _|_|_|_|_
      · simp only [TreeSpec.valF, UTree.valU, toTS, toKind, hk]
        simp
      · simp [UTree.IsLeaf, hk] at hl
      · simp only [TreeSpec.valF, UTree.valU, toTS, toKind, hk]
        simp
      · simp only [TreeSpec.valF, UTree.valU, toTS, toKind, hk]
        simp
      · simp [UTree.IsLeaf, hk] at hl
    · have := (h1 hl).1
      omega
  | succ f ih =>
    intro n hr hht
    obtain ⟨h1, h2⟩ := hh n hr
    rcases hk : U.kind n with _|_|_|_|_
    · have hnl : ¬ U.IsLeaf n := by simp [UTree.IsLeaf, hk]
      simp only [TreeSpec.valF, UTree.valU, toTS, toKind, hk]
      apply Finset.sum_congr rfl
      intro k hk'
      have hk'' := Finset.mem_range.1 hk'
      have hlt := (h1 hnl).2 k hk''
      exact ih _ (UTree.Reach.step k hr hnl hk'') (by omega)
    · have hnl : ¬ U.IsLeaf n := by simp [UTree.IsLeaf, hk]
      simp only [TreeSpec.valF, UTree.valU, toTS, toKind, hk]
      apply Finset.prod_congr rfl
      intro k hk'
      have hk'' := Finset.mem_range.1 hk'
      have hlt := (h1 hnl).2 k hk''
      exact ih _ (UTree.Reach.step k hr hnl hk'') (by omega)
    · simp only [TreeSpec.valF, UTree.valU, toTS, toKind, hk]
      simp
    · simp only [TreeSpec.valF, UTree.valU, toTS, toKind, hk]
      simp
    · have hlt := E1_argmin_lt U n (h2 hk)
      have hnl : ¬ U.IsLeaf n := by simp [UTree.IsLeaf, hk]
      have hht' : U.height (U.child n (U.argminIdx n)) ≤ f := by
        have := (h1 hnl).2 _ hlt
        omega
      simp only [TreeSpec.valF, UTree.valU, toTS, toKind, hk]
      exact ih _ (UTree.Reach.step _ hr hnl hlt) hht'

/-- The evaluator's tree size is at most the work measure `uwork`. -/
theorem toTS_tsize_le (U : UTree N O) (lf : E → O → ℤ) :
    ∀ (f : ℕ) (x : E × N), (toTS U lf).tsize f x ≤ U.uwork f x.2 := by
  intro f
  induction f with
  | zero =>
    intro x
    show 1 ≤ U.uwork 0 x.2
    unfold UTree.uwork
    split
    · exact E1_emitConst_pos _ _
    · exact le_refl _
  | succ f ih =>
    intro x
    rcases hk : U.kind x.2 with _|_|_|_|_
    · simp only [TreeSpec.tsize, UTree.uwork, toTS, toKind, hk]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ => ih _) 1
    · simp only [TreeSpec.tsize, UTree.uwork, toTS, toKind, hk]
      exact Nat.add_le_add_left (Finset.sum_le_sum fun k _ => ih _) 1
    · simp only [TreeSpec.tsize, UTree.uwork, toTS, toKind, hk]
      exact E1_emitConst_pos _ _
    · simp only [TreeSpec.tsize, UTree.uwork, toTS, toKind, hk]
      exact le_refl _
    · simp only [TreeSpec.tsize, UTree.uwork, toTS, toKind, hk]
      exact Nat.add_le_add_left (ih _) _

/-- Variant of `valU_congr_reach` with the choose-arity hypothesis that the statement lacks. -/
private theorem E1_congr {R : Type} [CommRing R] (U : UTree N O) (env env' : O → R) (r : N)
    (h : ∀ n, U.Reach r n → U.kind n = .eval → env (U.ev n) = env' (U.ev n))
    (hc : ∀ n, U.Reach r n → U.kind n = .choose → 0 < U.arity n) :
    ∀ (f : ℕ) (n : N), U.Reach r n → U.valU env f n = U.valU env' f n := by
  intro f
  induction f with
  | zero =>
    intro n hr
    unfold UTree.valU
    rcases hk : U.kind n with _|_|_|_|_
    all_goals first | rfl | exact h n hr hk
  | succ f ih =>
    intro n hr
    unfold UTree.valU
    rcases hk : U.kind n with _|_|_|_|_
    · apply Finset.sum_congr rfl
      intro k hk'
      exact ih _ (UTree.Reach.step k hr (by simp [UTree.IsLeaf, hk]) (Finset.mem_range.1 hk'))
    · apply Finset.prod_congr rfl
      intro k hk'
      exact ih _ (UTree.Reach.step k hr (by simp [UTree.IsLeaf, hk]) (Finset.mem_range.1 hk'))
    · rfl
    · exact h n hr hk
    · exact ih _ (UTree.Reach.step _ hr (by simp [UTree.IsLeaf, hk])
        (E1_argmin_lt U n (hc n hr hk)))

/-- The value only depends on the oracle at the queries of reachable `eval` nodes. -/
theorem valU_congr_reach {R : Type} [CommRing R] (U : UTree N O) (env env' : O → R) (r : N)
    (h : ∀ n, U.Reach r n → U.kind n = .eval → env (U.ev n) = env' (U.ev n))
    (hh : ∀ n, U.Reach r n → U.HeightOK n) :
    ∀ (f : ℕ) (n : N), U.Reach r n → U.valU env f n = U.valU env' f n :=
  E1_congr U env env' r h (fun n hr => (hh n hr).2)

end RingCSP.ContSp
