module

public import RingCSP.Unif.UPathDefs
public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.USem
public import RingCSP.Unif.UEmit

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

variable {Node : Type} (T : UTree Node UO) (need : Node → ℕ) (wr : OInstr UO → List ℕ)

private def UPEmBig_Good (N f : ℕ) (n : Node) : Prop :=
  ∀ (rest : List (EmFrame Node)) (nums : List ℕ) (b : ℕ) (pad : List Unit),
    ∃ t : ℕ, ∃ pad' : List Unit, pad.length ≤ pad'.length ∧ pad'.length ≤ max pad.length N ∧
      t + pad.length + 1 ≤ 2 * T.uwork f n + pad'.length ∧
      (T.emStep need wr)^[t] (UTree.frame0 n :: rest, nums, b, pad, false) =
        T.deliverU wr (b + T.ulen f n - 1) rest (nums ++ (T.emitF f n b).flatMap wr)
          (b + T.ulen f n) pad'

private theorem UPEmBig_pad (fr : EmFrame Node) (c : ℕ) (rest : List (EmFrame Node))
    (nums : List ℕ) (b : ℕ)
    (hstep : ∀ p : List Unit, T.emStep need wr (fr :: rest, nums, b, p, false) =
      T.pushU need fr c rest nums b p) :
    ∀ d (p : List Unit), need fr.1 - p.length = d → ∃ p' : List Unit,
      p'.length = max p.length (need fr.1) ∧
      (T.emStep need wr)^[p'.length - p.length + 1] (fr :: rest, nums, b, p, false) =
        (UTree.frame0 (T.child fr.1 c) :: fr :: rest, nums, b, p', false) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    refine ⟨p, by omega, ?_⟩
    simp only [Nat.sub_self, Nat.zero_add, Function.iterate_one]
    rw [hstep, UTree.pushU, if_pos (by omega)]
  | succ d ih =>
    intro p hp
    obtain ⟨p', hp', hit⟩ := ih (() :: p) (by simp only [List.length_cons]; omega)
    simp only [List.length_cons] at hp'
    refine ⟨p', by omega, ?_⟩
    have : p'.length - p.length + 1 = (p'.length - (() :: p).length + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [this, Function.iterate_succ_apply, hstep, UTree.pushU, if_neg (by omega)]
    exact hit

private theorem UPEmBig_step_push (n : Node) (k best r : ℕ) (rest : List (EmFrame Node))
    (nums : List ℕ) (b : ℕ) (p : List Unit)
    (hk : T.kind n = .sum ∨ T.kind n = .prod) (hlt : k < T.arity n) :
    T.emStep need wr ((n, k, best, r) :: rest, nums, b, p, false) =
      T.pushU need (n, k, best, r) k rest nums b p := by
  rcases hk with hk | hk <;> simp only [UTree.emStep, hk, if_pos hlt]

private theorem UPEmBig_deliver_sp (n : Node) (isMul : Bool)
    (hm : (T.kind n = .sum ∧ isMul = false) ∨ (T.kind n = .prod ∧ isMul = true))
    (v k best r : ℕ) (rest : List (EmFrame Node)) (nums : List ℕ) (b : ℕ) (p : List Unit) :
    T.deliverU wr v ((n, k, best, r) :: rest) nums b p =
      if k = 0 then ((n, 1, best, v) :: rest, nums, b, p, false)
      else ((n, k + 1, best, b) :: rest,
        nums ++ wr (if isMul then (OInstr.mul r v : OInstr UO) else OInstr.add r v), b + 1, p,
        false) := by
  rcases hm with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> simp only [UTree.deliverU, hk] <;> simp

private theorem UPEmBig_fold_some (E : ℕ → ℕ → List (OInstr UO)) (isMul : Bool) (b k : ℕ) :
    ((List.range (k + 1)).foldl (combStep E isMul b) ([], none)).2 =
      some (b + ((List.range (k + 1)).foldl (combStep E isMul b) ([], none)).1.length - 1) := by
  rw [List.range_succ, List.foldl_append]
  generalize (List.range k).foldl (combStep E isMul b) ([], none) = st
  obtain ⟨Q, o⟩ := st
  cases o <;> simp [combStep] <;> omega

private theorem UPEmBig_loop (N f : ℕ) (n : Node) (isMul : Bool)
    (hm : (T.kind n = .sum ∧ isMul = false) ∨ (T.kind n = .prod ∧ isMul = true))
    (hneed : need n ≤ N)
    (hch : ∀ k < T.arity n, UPEmBig_Good T need wr N f (T.child n k))
    (rest : List (EmFrame Node)) (nums : List ℕ) (b : ℕ) (pad : List Unit) :
    ∀ k ≤ T.arity n, ∃ t : ℕ, ∃ pad' : List Unit, pad.length ≤ pad'.length ∧
      pad'.length ≤ max pad.length N ∧
      t + pad.length ≤ 2 * (∑ i ∈ Finset.range k, T.uwork f (T.child n i)) + pad'.length ∧
      (T.emStep need wr)^[t] (UTree.frame0 n :: rest, nums, b, pad, false) =
        ((n, k, 0, ((List.range k).foldl (combStep (fun i b' => T.emitF f (T.child n i) b') isMul b)
            ([], none)).2.getD 0) :: rest,
          nums ++ ((List.range k).foldl (combStep (fun i b' => T.emitF f (T.child n i) b') isMul b)
            ([], none)).1.flatMap wr,
          b + ((List.range k).foldl (combStep (fun i b' => T.emitF f (T.child n i) b') isMul b)
            ([], none)).1.length, pad', false) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, pad, le_rfl, le_max_left _ _, by simp, by simp [UTree.frame0]⟩
  | succ k ih =>
    intro hk
    obtain ⟨t, p, hp1, hp2, ht, hrun⟩ := ih (by omega)
    have hsp : T.kind n = .sum ∨ T.kind n = .prod := by
      rcases hm with ⟨h, _⟩ | ⟨h, _⟩
      exacts [Or.inl h, Or.inr h]
    have hfold := UPEmBig_fold_some (fun i b' => T.emitF f (T.child n i) b') isMul b
    revert hrun
    rw [List.range_succ, List.foldl_append]
    have hk0 : k = 0 ∨ ∃ k', k = k' + 1 := by
      rcases k with _ | k'
      · exact Or.inl rfl
      · exact Or.inr ⟨k', rfl⟩
    have hG : (k = 0 ∧ (List.range k).foldl (combStep (fun i b' => T.emitF f (T.child n i) b') isMul b)
        ([], none) = ([], none)) ∨ (k ≠ 0 ∧ ((List.range k).foldl
          (combStep (fun i b' => T.emitF f (T.child n i) b') isMul b) ([], none)).2 =
          some (b + ((List.range k).foldl
          (combStep (fun i b' => T.emitF f (T.child n i) b') isMul b) ([], none)).1.length - 1)) := by
      rcases hk0 with rfl | ⟨k', rfl⟩
      · exact Or.inl ⟨rfl, by simp⟩
      · exact Or.inr ⟨by omega, hfold k'⟩
    generalize (List.range k).foldl (combStep (fun i b' => T.emitF f (T.child n i) b') isMul b)
        ([], none) = G at hG ⊢
    obtain ⟨Q, o⟩ := G
    intro hrun
    obtain ⟨p', hp', hpush⟩ := UPEmBig_pad T need wr (n, k, 0, o.getD 0) k rest
      (nums ++ Q.flatMap wr) (b + Q.length)
      (fun p => UPEmBig_step_push T need wr n k 0 _ rest _ _ p hsp (by omega)) _ p rfl
    obtain ⟨tc, p'', hc1, hc2, hct, hcrun⟩ := hch k (by omega) ((n, k, 0, o.getD 0) :: rest)
      (nums ++ Q.flatMap wr) (b + Q.length) p'
    simp only at hp' hpush
    have hn1 : p'.length ≤ max pad.length N := by
      rw [hp']; exact max_le hp2 (le_trans hneed (le_max_right _ _))
    have hn2 : p''.length ≤ max pad.length N := by
      refine le_trans hc2 (max_le hn1 (le_max_right _ _))
    have hn3 : p.length ≤ p'.length := by rw [hp']; exact le_max_left _ _
    refine ⟨tc + ((p'.length - p.length + 1) + t), p'', by omega, hn2, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; omega
    · rw [Function.iterate_add_apply, Function.iterate_add_apply, hrun, hpush, hcrun,
        UPEmBig_deliver_sp T wr n isMul hm, ← emitF_length T f (T.child n k) (b + Q.length)]
      rcases hG with ⟨rfl, hG⟩ | ⟨hk0, hG⟩
      · simp only [Prod.mk.injEq] at hG
        obtain ⟨rfl, rfl⟩ := hG
        simp [combStep]
      · simp only at hG
        subst hG
        simp [combStep, hk0]
        omega

private theorem UPEmBig_leaf (N f : ℕ) (n : Node) (hl : T.IsLeaf n) :
    UPEmBig_Good T need wr N f n := by
  intro rest nums b pad
  refine ⟨1, pad, le_rfl, le_max_left _ _, ?_, ?_⟩
  · have h1 : 1 ≤ T.uwork f n := by
      rcases hl with hk | hk
      · have := List.length_pos_iff.mpr (emitConst_ne_nil (O := UO) (T.cval n) 0)
        cases f <;> simp only [UTree.uwork, hk] <;> omega
      · cases f <;> simp only [UTree.uwork, hk] <;> omega
    omega
  · rw [Function.iterate_one, ← emitF_length T f n b]
    rcases hl with hk | hk
    · have he : T.emitF f n b = emitConst (T.cval n) b := by
        cases f <;> simp only [UTree.emitF, hk]
      rw [he]; simp only [UTree.frame0, UTree.emStep, hk]
    · have he : T.emitF f n b = [.eval (T.ev n)] := by
        cases f <;> simp only [UTree.emitF, hk]
      rw [he]; simp only [UTree.frame0, UTree.emStep, hk]; simp

private theorem UPEmBig_sp (N f : ℕ) (n : Node) (isMul : Bool)
    (hm : (T.kind n = .sum ∧ isMul = false) ∨ (T.kind n = .prod ∧ isMul = true))
    (hneed : need n ≤ N)
    (hch : ∀ k < T.arity n, UPEmBig_Good T need wr N f (T.child n k))
    (hemit : ∀ b, T.emitF (f + 1) n b =
      combine (fun k b' => T.emitF f (T.child n k) b') isMul (T.arity n) b)
    (hwork : T.uwork (f + 1) n = 1 + ∑ k ∈ Finset.range (T.arity n), T.uwork f (T.child n k)) :
    UPEmBig_Good T need wr N (f + 1) n := by
  intro rest nums b pad
  rw [← emitF_length T (f + 1) n b, hemit, hwork]
  rcases Nat.eq_zero_or_pos (T.arity n) with ha | ha
  · refine ⟨1, pad, le_rfl, le_max_left _ _, by omega, ?_⟩
    rw [Function.iterate_one, ha]
    rcases hm with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;>
      simp [UTree.frame0, UTree.emStep, hk, ha, combine]
  · obtain ⟨a, ha'⟩ : ∃ a, T.arity n = a + 1 := ⟨T.arity n - 1, by omega⟩
    obtain ⟨t, p, hp1, hp2, ht, hrun⟩ :=
      UPEmBig_loop T need wr N f n isMul hm hneed hch rest nums b pad (T.arity n) le_rfl
    refine ⟨1 + t, p, hp1, hp2, by omega, ?_⟩
    rw [Function.iterate_add_apply, hrun, Function.iterate_one]
    have hfold := UPEmBig_fold_some (fun i b' => T.emitF f (T.child n i) b') isMul b a
    rw [← ha'] at hfold
    have hcomb : combine (fun k b' => T.emitF f (T.child n k) b') isMul (T.arity n) b =
        ((List.range (T.arity n)).foldl (combStep (fun i b' => T.emitF f (T.child n i) b') isMul b)
          ([], none)).1 := by
      simp only [combine, hfold]
    rw [hcomb, hfold]
    have hlt : ¬ T.arity n < T.arity n := lt_irrefl _
    have hne : T.arity n ≠ 0 := by omega
    rcases hm with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;>
      simp only [UTree.emStep, hk, hlt, hne, if_false, Option.getD_some]

private theorem UPEmBig_scan (n : Node) (hk : T.kind n = .choose) (rest : List (EmFrame Node))
    (nums : List ℕ) (b : ℕ) (pad : List Unit) :
    ∀ k ≤ T.arity n, (T.emStep need wr)^[k] (UTree.frame0 n :: rest, nums, b, pad, false) =
      ((n, k, (List.range k).foldl
        (fun best k => if T.score n k < T.score n best then k else best) 0, 0) :: rest,
        nums, b, pad, false) := by
  intro k
  induction k with
  | zero => intro _; simp [UTree.frame0]
  | succ k ih =>
    intro hka
    rw [Function.iterate_succ_apply', ih (by omega), List.range_succ, List.foldl_append]
    have hlt : k < T.arity n := by omega
    simp only [UTree.emStep, hk, hlt, if_true, List.foldl_cons, List.foldl_nil]

private theorem UPEmBig_choose (N f : ℕ) (n : Node) (hk : T.kind n = .choose)
    (hneed : need n ≤ N)
    (hch : UPEmBig_Good T need wr N f (T.child n (T.argminIdx n))) :
    UPEmBig_Good T need wr N (f + 1) n := by
  intro rest nums b pad
  have hemit : T.emitF (f + 1) n b = T.emitF f (T.child n (T.argminIdx n)) b := by
    simp only [UTree.emitF, hk]
  have hlen : T.ulen (f + 1) n = T.ulen f (T.child n (T.argminIdx n)) := by
    simp only [UTree.ulen, hk]
  have hwork : T.uwork (f + 1) n = T.arity n + 1 + T.uwork f (T.child n (T.argminIdx n)) := by
    simp only [UTree.uwork, hk]
  rw [hemit, hlen, hwork]
  have hscan := UPEmBig_scan T need wr n hk rest nums b pad (T.arity n) le_rfl
  have hbest : (List.range (T.arity n)).foldl
      (fun best k => if T.score n k < T.score n best then k else best) 0 = T.argminIdx n := rfl
  rw [hbest] at hscan
  obtain ⟨p', hp', hpush⟩ := UPEmBig_pad T need wr (n, T.arity n, T.argminIdx n, 0)
    (T.argminIdx n) rest nums b
    (fun p => by simp only [UTree.emStep, hk, lt_irrefl, if_false, if_true]) _ pad rfl
  obtain ⟨tc, p'', hc1, hc2, hct, hcrun⟩ := hch ((n, T.arity n, T.argminIdx n, 0) :: rest)
    nums b p'
  simp only at hp' hpush
  have hn1 : p'.length ≤ max pad.length N := by
    rw [hp']; exact max_le (le_max_left _ _) (le_trans hneed (le_max_right _ _))
  have hn2 : p''.length ≤ max pad.length N := le_trans hc2 (max_le hn1 (le_max_right _ _))
  have hn3 : pad.length ≤ p'.length := by rw [hp']; exact le_max_left _ _
  refine ⟨1 + (tc + ((p'.length - pad.length + 1) + T.arity n)), p'', by omega, hn2, by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, hscan,
    hpush, hcrun, Function.iterate_one]
  have hlt : ¬ T.arity n + 1 < T.arity n := by omega
  have hne : T.arity n + 1 ≠ T.arity n := by omega
  simp only [UTree.deliverU, hk, UTree.emStep, hlt, hne, if_false]

private theorem UPEmBig_main (root : Node) (hh : ∀ m, T.Reach root m → T.HeightOK m) (N : ℕ)
    (hN : ∀ m, T.ReachE root m → need m ≤ N) :
    ∀ f n, T.Reach root n → T.ReachE root n → T.height n ≤ f → UPEmBig_Good T need wr N f n := by
  intro f
  induction f with
  | zero =>
    intro n hn _ hf
    have hleaf : T.IsLeaf n := by
      by_contra hne
      have := ((hh n hn).1 hne).1
      omega
    exact UPEmBig_leaf T need wr N 0 n hleaf
  | succ f ih =>
    intro n hn hnE hf
    have hchild : ¬ T.IsLeaf n → T.kind n ≠ .choose → ∀ k < T.arity n,
        UPEmBig_Good T need wr N f (T.child n k) :=
      fun hnl hnc k hk => ih _ (UTree.Reach.step k hn hnl hk) (UTree.ReachE.step k hnE hnl hnc hk)
        (by have := ((hh n hn).1 hnl).2 k hk; omega)
    rcases hkn : T.kind n with _ | _ | _ | _ | _
    · have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      exact UPEmBig_sp T need wr N f n false (Or.inl ⟨hkn, rfl⟩) (hN n hnE)
        (hchild hnl (by simp [hkn]))
        (fun b => by simp only [UTree.emitF, hkn]) (by simp only [UTree.uwork, hkn])
    · have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      exact UPEmBig_sp T need wr N f n true (Or.inr ⟨hkn, rfl⟩) (hN n hnE)
        (hchild hnl (by simp [hkn]))
        (fun b => by simp only [UTree.emitF, hkn]) (by simp only [UTree.uwork, hkn])
    · exact UPEmBig_leaf T need wr N _ n (Or.inl hkn)
    · exact UPEmBig_leaf T need wr N _ n (Or.inr hkn)
    · have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have ha := (hh n hn).2 hkn
      have hlt := T.argminIdx_lt n ha
      exact UPEmBig_choose T need wr N f n hkn (hN n hnE)
        (ih _ (UTree.Reach.step _ hn hnl hlt) (UTree.ReachE.choose hnE hkn ha)
          (by have := ((hh n hn).1 hnl).2 _ hlt; omega))

/-- **P01.** -/
theorem emStep_big (n : Node) (hh : ∀ m, T.Reach n m → T.HeightOK m) (N : ℕ)
    (hN : ∀ m, T.ReachE n m → need m ≤ N) (rest : List (EmFrame Node)) (nums : List ℕ) (b : ℕ)
    (pad : List Unit) :
    ∃ t ≤ 2 * T.uwork (T.height n) n + N, ∃ pad' : List Unit,
      pad.length ≤ pad'.length ∧ pad'.length ≤ max pad.length N ∧
      (T.emStep need wr)^[t] (UTree.frame0 n :: rest, nums, b, pad, false) =
        T.deliverU wr (b + T.ulen (T.height n) n - 1) rest
          (nums ++ (T.emitF (T.height n) n b).flatMap wr) (b + T.ulen (T.height n) n) pad' := by
  obtain ⟨t, pad', h1, h2, h3, h4⟩ :=
    UPEmBig_main T need wr n hh N hN (T.height n) n UTree.Reach.refl UTree.ReachE.refl le_rfl
      rest nums b pad
  have h5 : pad'.length ≤ pad.length + N := le_trans h2 (max_le (by omega) (by omega))
  exact ⟨t, by omega, pad', h1, h2, h4⟩

/- Old proof of `emStep_big` (before the ReachE revision), for porting:

theorem emStep_big (n : Node) (hh : ∀ m, T.Reach n m → T.HeightOK m) (N : ℕ)
    (hN : ∀ m, T.Reach n m → need m ≤ N) (rest : List (EmFrame Node)) (nums : List ℕ) (b : ℕ)
    (pad : List Unit) :
    ∃ t ≤ 2 * T.uwork (T.height n) n + N, ∃ pad' : List Unit,
      pad.length ≤ pad'.length ∧ pad'.length ≤ max pad.length N ∧
      (T.emStep need wr)^[t] (UTree.frame0 n :: rest, nums, b, pad, false) =
        T.deliverU wr (b + T.ulen (T.height n) n - 1) rest
          (nums ++ (T.emitF (T.height n) n b).flatMap wr) (b + T.ulen (T.height n) n) pad' := by
  obtain ⟨t, pad', h1, h2, h3, h4⟩ :=
    UPEmBig_main T need wr n hh N hN (T.height n) n UTree.Reach.refl le_rfl rest nums b pad
  have h5 : pad'.length ≤ pad.length + N := le_trans h2 (max_le (by omega) (by omega))
  exact ⟨t, by omega, pad', h1, h2, h4⟩
-/

end RingCSP.Unif
