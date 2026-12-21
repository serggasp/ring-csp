module

public import RingCSP.Alg.EvalDefs
public import RingCSP.Alg.TreeSem

@[expose] public section

namespace RingCSP.Alg.TreeSpec

open Groundwork

variable {Node : Type} (T : TreeSpec Node)

/-- Per-frame invariant. -/
private def EvalSpace_OK (M : ℕ) (root : Node) (fr : EvFrame Node) : Prop :=
  T.Reach root fr.1 ∧ fr.2.1 ≤ T.arity fr.1 + 1 ∧ fr.2.2.1 < M ∧ fr.2.2.2 < max 1 (T.arity fr.1)

/-- Chain invariant of the stack. -/
private def EvalSpace_Good (M : ℕ) (root : Node) : List (EvFrame Node) → Prop
  | [] => False
  | [fr] => fr.1 = root ∧ EvalSpace_OK T M root fr
  | fr :: fr' :: rest => EvalSpace_OK T M root fr ∧ T.kind fr'.1 ≠ Kind.leaf ∧
      fr'.2.1 ≤ T.arity fr'.1 ∧ (∃ k < T.arity fr'.1, fr.1 = T.child fr'.1 k) ∧
      EvalSpace_Good M root (fr' :: rest)

private def EvalSpace_RunInv (M : ℕ) (root : Node) : EvRun Node → Prop
  | .inr v => v < M
  | .inl l => EvalSpace_Good T M root l

private theorem EvalSpace_good_ok (M : ℕ) (root : Node) :
    ∀ (l : List (EvFrame Node)), EvalSpace_Good T M root l → ∀ fr ∈ l, EvalSpace_OK T M root fr
  | [], h, _, _ => h.elim
  | [a], h, fr, hfr => by
    simp only [List.mem_singleton] at hfr; subst hfr; exact h.2
  | a :: b :: rest, h, fr, hfr => by
    rcases List.mem_cons.mp hfr with rfl | hfr
    · exact h.1
    · exact EvalSpace_good_ok M root (b :: rest) h.2.2.2.2 fr hfr

private theorem EvalSpace_good_top (M : ℕ) (root : Node) {fr : EvFrame Node}
    {rest : List (EvFrame Node)} (h : EvalSpace_Good T M root (fr :: rest)) :
    EvalSpace_OK T M root fr :=
  EvalSpace_good_ok T M root _ h fr (by simp)

private theorem EvalSpace_good_len (M : ℕ) (root : Node)
    (hh : ∀ m, T.Reach root m → T.HeightOK m) :
    ∀ (fr : EvFrame Node) (rest : List (EvFrame Node)), EvalSpace_Good T M root (fr :: rest) →
      (fr :: rest).length + T.height fr.1 ≤ T.height root + 1
  | fr, [], h => by
    obtain ⟨h1, -⟩ := h; simp [h1]; omega
  | fr, b :: rest, h => by
    obtain ⟨-, hl, -, ⟨k, hk, he⟩, hg⟩ := h
    have ih := EvalSpace_good_len M root hh b rest hg
    have hr := (EvalSpace_good_top T M root hg).1
    have := ((hh _ hr).1 hl).2 k hk
    rw [← he] at this
    simp only [List.length_cons] at ih ⊢
    omega

private theorem EvalSpace_good_replace (M : ℕ) (root : Node) {fr fr2 : EvFrame Node}
    {rest : List (EvFrame Node)} (h : EvalSpace_Good T M root (fr :: rest))
    (hok : EvalSpace_OK T M root fr2) (he : fr2.1 = fr.1) :
    EvalSpace_Good T M root (fr2 :: rest) := by
  cases rest with
  | nil => exact ⟨he.trans h.1, hok⟩
  | cons b rest =>
    obtain ⟨-, h2, h3, ⟨k, hk, hke⟩, h5⟩ := h
    exact ⟨hok, h2, h3, ⟨k, hk, he.trans hke⟩, h5⟩

private theorem EvalSpace_good_push (M : ℕ) (hM : 0 < M) (root : Node) {fr : EvFrame Node}
    {rest : List (EvFrame Node)} (h : EvalSpace_Good T M root (fr :: rest))
    (hl : T.kind fr.1 ≠ Kind.leaf) (hka : fr.2.1 ≤ T.arity fr.1) {k : ℕ} (hk : k < T.arity fr.1) :
    EvalSpace_Good T M root (T.frame0 M (T.child fr.1 k) :: fr :: rest) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hl, hka, ⟨k, hk, rfl⟩, h⟩
  · exact Reach.step k (EvalSpace_good_top T M root h).1 hl hk
  · simp [frame0]
  · simp only [frame0, acc0]; split_ifs
    · exact Nat.mod_lt _ hM
    · exact hM
  · simp [frame0]

private theorem EvalSpace_deliver (M : ℕ) (hM : 0 < M) (root : Node) {fr : EvFrame Node}
    {rest : List (EvFrame Node)} (h : EvalSpace_Good T M root (fr :: rest)) {v : ℕ}
    (hv : v < M) : EvalSpace_RunInv T M root (T.deliver M v rest) := by
  cases rest with
  | nil => exact hv
  | cons b rest =>
    obtain ⟨-, hl, hka, -, hg⟩ := h
    show EvalSpace_Good T M root (T.absorb M b v :: rest)
    obtain ⟨r1, r2, r3, r4⟩ := EvalSpace_good_top T M root hg
    obtain ⟨n, k, acc, best⟩ := b
    simp only at hl hka r1 r2 r3 r4
    refine EvalSpace_good_replace T M root hg ?_ ?_
    · unfold absorb
      cases T.kind n <;> simp only <;> refine ⟨r1, ?_, ?_, r4⟩ <;> dsimp only <;>
        first | omega | exact Nat.mod_lt _ hM
    · unfold absorb; cases T.kind n <;> rfl

private theorem EvalSpace_step (M : ℕ) (hM : 0 < M) (root : Node)
    (hh : ∀ m, T.Reach root m → T.HeightOK m) (r : EvRun Node)
    (hr : EvalSpace_RunInv T M root r) : EvalSpace_RunInv T M root (T.evStep M r) := by
  rcases r with l | v
  · rcases l with _ | ⟨⟨n, k, acc, best⟩, rest⟩
    · exact hr.elim
    · have hr' : EvalSpace_Good T M root ((n, k, acc, best) :: rest) := hr
      obtain ⟨o1, o2, o3, o4⟩ := EvalSpace_good_top T M root hr'
      simp only at o1 o2 o3 o4
      unfold evStep
      cases hkd : T.kind n with
      | leaf =>
        simp only [hkd]
        refine EvalSpace_deliver T M hM root hr' ?_
        unfold leafMod
        have h1 := Int.emod_nonneg (T.leaf n) (b := (M : ℤ)) (by omega)
        have h2 := Int.emod_lt_of_pos (T.leaf n) (b := (M : ℤ)) (by omega)
        generalize T.leaf n % (M : ℤ) = y at h1 h2 ⊢
        omega
      | sum =>
        simp only [hkd]
        split_ifs with hk
        · exact EvalSpace_good_push T M hM root hr' (by simp [hkd]) (by simp; omega) hk
        · exact EvalSpace_deliver T M hM root hr' o3
      | prod =>
        simp only [hkd]
        split_ifs with hk
        · exact EvalSpace_good_push T M hM root hr' (by simp [hkd]) (by simp; omega) hk
        · exact EvalSpace_deliver T M hM root hr' o3
      | choose =>
        simp only [hkd]
        by_cases hk : k < T.arity n
        · rw [ite_eq_left hk]
          refine EvalSpace_good_replace T M root hr' ⟨o1, by simp; omega, o3, ?_⟩ rfl
          by_cases hs : T.score n k < T.score n best
          · simp only [ite_eq_left hs]; exact lt_of_lt_of_le hk (le_max_right _ _)
          · simp only [ite_eq_right hs]; exact o4
        · rw [ite_eq_right hk]
          by_cases hk2 : k = T.arity n
          · rw [ite_eq_left hk2]
            have hpos := (hh n o1).2 hkd
            have hb : best < T.arity n := by
              rw [max_eq_right (by omega)] at o4; exact o4
            exact EvalSpace_good_push T M hM root hr' (by simp [hkd]) (by simp; omega) hb
          · rw [ite_eq_right hk2]
            exact EvalSpace_deliver T M hM root hr' o3
  · exact hr

private theorem EvalSpace_iter (M : ℕ) (hM : 0 < M) (root : Node)
    (hh : ∀ m, T.Reach root m → T.HeightOK m) [HasSize Node] (i : ℕ) :
    ((T.evalM).step^[i] ((T.evalM).init (M, root))).1 = M ∧
      EvalSpace_RunInv T M root ((T.evalM).step^[i] ((T.evalM).init (M, root))).2 := by
  induction i with
  | zero =>
    refine ⟨rfl, ?_⟩
    show EvalSpace_Good T M root [T.frame0 M root]
    refine ⟨rfl, Reach.refl, by simp [frame0], ?_, by simp [frame0]⟩
    simp only [frame0, acc0]; split_ifs
    · exact Nat.mod_lt _ hM
    · exact hM
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    generalize (T.evalM).step^[i] ((T.evalM).init (M, root)) = s at h1 h2
    refine ⟨h1, ?_⟩
    show EvalSpace_RunInv T M root (T.evStep s.1 s.2)
    rw [h1]
    exact EvalSpace_step T M hM root hh _ h2

private theorem EvalSpace_size_nat (n : ℕ) : size n = n.size + 1 := rfl
private theorem EvalSpace_size_prod {α β : Type} [HasSize α] [HasSize β] (p : α × β) :
    size p = size p.1 + size p.2 := rfl
private theorem EvalSpace_size_inl {α β : Type} [HasSize α] [HasSize β] (a : α) :
    size (Sum.inl a : α ⊕ β) = size a + 1 := rfl
private theorem EvalSpace_size_inr {α β : Type} [HasSize α] [HasSize β] (b : β) :
    size (Sum.inr b : α ⊕ β) = size b + 1 := rfl
private theorem EvalSpace_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl

/-- **State size.** -/
theorem evalM_size_le [HasSize Node] (M : ℕ) (hM : 0 < M) (root : Node)
    (hh : ∀ m, T.Reach root m → T.HeightOK m) (S₀ A : ℕ)
    (hS : ∀ m, T.Reach root m → size m ≤ S₀) (hA : ∀ m, T.Reach root m → T.arity m ≤ A) (i : ℕ) :
    size ((T.evalM).step^[i] ((T.evalM).init (M, root))) ≤
      (T.height root + 2) * (S₀ + 2 * size (A + 1) + 2 * size M + 2) := by
  obtain ⟨h1, h2⟩ := EvalSpace_iter T M hM root hh i
  generalize (T.evalM).step^[i] ((T.evalM).init (M, root)) = s at h1 h2
  obtain ⟨M', r⟩ := s
  simp only at h1; subst h1
  have hsM : ∀ x, x ≤ M' → size x ≤ size M' := fun x hx => by
    simp only [EvalSpace_size_nat]; exact Nat.succ_le_succ (Nat.size_le_size hx)
  have hsA : ∀ x, x ≤ A + 1 → size x ≤ size (A + 1) := fun x hx => by
    simp only [EvalSpace_size_nat]; exact Nat.succ_le_succ (Nat.size_le_size hx)
  show size M' + size r ≤ _
  set H := T.height root
  set F := S₀ + 2 * size (A + 1) + size M' + 1 with hF
  rcases r with l | v
  · have hg : EvalSpace_Good T M' root l := h2
    have hfr : ∀ fr ∈ l, size fr + 1 ≤ F := by
      intro fr hfr
      obtain ⟨o1, o2, o3, o4⟩ := EvalSpace_good_ok T M' root l hg fr hfr
      have e1 := hS _ o1
      have e2 := hA _ o1
      have e3 := hsA fr.2.1 (by omega)
      have e4 := hsM fr.2.2.1 (by omega)
      have e5 := hsA fr.2.2.2 (by have := max_le (show 1 ≤ A + 1 by omega) (show T.arity fr.1 ≤ A + 1 by omega); omega)
      rw [EvalSpace_size_prod, EvalSpace_size_prod, EvalSpace_size_prod]
      omega
    have hlen : l.length ≤ H + 1 := by
      rcases l with _ | ⟨fr, rest⟩
      · exact hg.elim
      · have := EvalSpace_good_len T M' root hh fr rest hg; omega
    have hsum : (l.map fun x => size x + 1).sum ≤ l.length • F := by
      have := List.sum_le_length_nsmul (l.map fun x => size x + 1) F (by
        intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hfr y hy)
      simpa using this
    rw [smul_eq_mul] at hsum
    have hmul : l.length * F ≤ (H + 1) * F := Nat.mul_le_mul_right _ hlen
    rw [EvalSpace_size_inl, EvalSpace_size_list]
    have : (H + 2) * (S₀ + 2 * size (A + 1) + 2 * size M' + 2) = (H + 1) * F + F + (H + 1) * (size M' + 1) + size M' + 1 := by
      rw [hF]; ring
    rw [this]
    have : 1 ≤ F := by omega
    nlinarith
  · have hv : v < M' := h2
    have := hsM v hv.le
    rw [EvalSpace_size_inr]
    have : 2 * (S₀ + 2 * size (A + 1) + 2 * size M' + 2) ≤ (H + 2) * (S₀ + 2 * size (A + 1) + 2 * size M' + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end RingCSP.Alg.TreeSpec
