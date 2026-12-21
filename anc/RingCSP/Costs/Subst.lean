module

public import RingCSP.Costs.LinBitDefs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

variable {Q Q' : Type}

open RingCSP.Prog in
private theorem Subst_oStep_eq {R : Type} [CommRing R] (h : Q → R) (regs : List R)
    (ins : OInstr Q) : oStep h regs ins = regs ++ [match ins with
    | .zero => 0
    | .one => 1
    | .neg i => -(regs.getD i 0)
    | .add i j => regs.getD i 0 + regs.getD j 0
    | .mul i j => regs.getD i 0 * regs.getD j 0
    | .query q => h q] := rfl

open RingCSP.Prog in
private theorem Subst_length_foldl {R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q))
    (regs : List R) : (P.foldl (oStep h) regs).length = regs.length + P.length := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    rw [List.foldl_cons, ih, Subst_oStep_eq]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

open RingCSP.Prog in
private theorem Subst_getD_foldl {R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q))
    (regs : List R) {i : ℕ} (hi : i < regs.length) :
    (P.foldl (oStep h) regs).getD i 0 = regs.getD i 0 := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    have hlen : i < (oStep h regs ins).length := by
      rw [Subst_oStep_eq]; simp only [List.length_append, List.length_singleton]; omega
    rw [List.foldl_cons, ih _ hlen, Subst_oStep_eq, List.getD_append _ _ _ _ hi]

private theorem Subst_length_runO {R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q)) :
    (runO R h P).length = P.length := by
  rw [RingCSP.Prog.runO_eq_foldl, Subst_length_foldl]; simp

private theorem Subst_runO_append {R : Type} [CommRing R] (h : Q → R) (A B : List (OInstr Q)) :
    runO R h (A ++ B) = B.foldl (RingCSP.Prog.oStep h) (runO R h A) := by
  rw [RingCSP.Prog.runO_eq_foldl, RingCSP.Prog.runO_eq_foldl, List.foldl_append]

private theorem Subst_getD_app_right {R : Type} [Zero R] (l₁ l₂ : List R) (j : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + j) 0 = l₂.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- Relocation: running the shifted subprogram after `regs` appends the local results. -/
private theorem Subst_reloc {R : Type} [CommRing R] (h : Q' → R) (regs : List R)
    (sub : List (OInstr Q')) (L : List R) :
    (sub.map (shiftI regs.length)).foldl (RingCSP.Prog.oStep h) (regs ++ L) =
      regs ++ sub.foldl (RingCSP.Prog.oStep h) L := by
  induction sub generalizing L with
  | nil => rfl
  | cons ins sub ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    cases ins <;> simp only [shiftI, Subst_oStep_eq, List.append_assoc, Subst_getD_app_right]

/-- The block of one source instruction. -/
private def Subst_blk (sub : Q → List (OInstr Q')) (st : List (OInstr Q') × List ℕ)
    (ins : OInstr Q) : List (OInstr Q') :=
  let o := st.1.length
  let rd : ℕ → ℕ := fun i => if i < st.2.length then st.2.getD i 0 else 0
  match ins with
    | .zero => [.zero]
    | .one => [.one]
    | .neg i => [.neg (rd i)]
    | .add i j => [.add (rd i) (rd j)]
    | .mul i j => [.mul (rd i) (rd j)]
    | .query q => if sub q = [] then [.zero] else (sub q).map (shiftI o)

private theorem Subst_step_eq (sub : Q → List (OInstr Q')) (st : List (OInstr Q') × List ℕ)
    (ins : OInstr Q) : substStep sub st ins =
      (st.1 ++ Subst_blk sub st ins, st.2 ++ [st.1.length + (Subst_blk sub st ins).length - 1]) :=
  rfl

private theorem Subst_snoc (sub : Q → List (OInstr Q')) (P : List (OInstr Q)) (ins : OInstr Q) :
    substP sub (P ++ [ins]) = substStep sub (substP sub P) ins := by
  simp [substP, List.foldl_append]

private theorem Subst_blk_ne (sub : Q → List (OInstr Q')) (st : List (OInstr Q') × List ℕ)
    (ins : OInstr Q) : Subst_blk sub st ins ≠ [] := by
  cases ins with
  | query q =>
    simp only [Subst_blk]
    split_ifs with hq
    · simp
    · simpa using hq
  | _ => simp [Subst_blk]

private theorem Subst_fst_ne (sub : Q → List (OInstr Q')) (P : List (OInstr Q)) :
    1 ≤ (substP sub P).1.length := by
  induction P using List.reverseRecOn with
  | nil => simp [substP]
  | append_singleton P ins ih =>
    rw [Subst_snoc, Subst_step_eq]; simp only [List.length_append]; omega

theorem length_substP_pos (sub : Q → List (OInstr Q')) (P : List (OInstr Q)) :
    (substP sub P).2.length = P.length := by
  induction P using List.reverseRecOn with
  | nil => simp [substP]
  | append_singleton P ins ih =>
    rw [Subst_snoc, Subst_step_eq]; simp [ih]

private theorem Subst_getD_last {R : Type} [Zero R] (l : List R) (x : R) :
    (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

open RingCSP.Prog in
private theorem Subst_blk_val {R : Type} [CommRing R] (h : Q → R) (h' : Q' → R)
    (sub : Q → List (OInstr Q')) (hsub : ∀ q, (runO R h' (sub q)).getLast? = some (h q))
    (st : List (OInstr Q') × List ℕ) (regs src : List R) (hlen : regs.length = st.1.length)
    (hrd : ∀ i, regs.getD (if i < st.2.length then st.2.getD i 0 else 0) 0 = src.getD i 0)
    (ins : OInstr Q) :
    ((Subst_blk sub st ins).foldl (oStep h') regs).getD
      (st.1.length + (Subst_blk sub st ins).length - 1) 0 = (oStep h src ins).getD src.length 0 := by
  cases ins with
  | query q =>
    have hne : sub q ≠ [] := by
      intro hq; have := hsub q; rw [hq] at this; simp [runO] at this
    simp only [Subst_blk, hne, ite_false, List.length_map]
    have hr := Subst_reloc h' regs (sub q) []
    rw [List.append_nil] at hr
    rw [← hlen, hr, Subst_oStep_eq,
      Subst_getD_last, ← RingCSP.Prog.runO_eq_foldl]
    have hl := Subst_length_runO h' (sub q)
    have hpos : 0 < (sub q).length := List.length_pos_iff.mpr hne
    have : regs.length + (sub q).length - 1 = regs.length + ((runO R h' (sub q)).length - 1) := by
      omega
    rw [this, Subst_getD_app_right]
    have hq := hsub q
    rw [List.getLast?_eq_getElem?] at hq
    simp [List.getD_eq_getElem?_getD, hq]
  | _ =>
    simp only [Subst_blk, List.length_singleton, List.foldl_cons, List.foldl_nil, Subst_oStep_eq,
      Nat.add_sub_cancel, ← hlen, Subst_getD_last, hrd]

private theorem Subst_inv {R : Type} [CommRing R] (h : Q → R) (h' : Q' → R)
    (sub : Q → List (OInstr Q')) (hsub : ∀ q, (runO R h' (sub q)).getLast? = some (h q))
    (P : List (OInstr Q)) :
    (∀ i < P.length, (substP sub P).2.getD i 0 < (substP sub P).1.length) ∧
    (runO R h' (substP sub P).1).getD 0 0 = 0 ∧
    ∀ i < P.length, (runO R h' (substP sub P).1).getD ((substP sub P).2.getD i 0) 0 =
      (runO R h P).getD i 0 := by
  induction P using List.reverseRecOn with
  | nil => simp [substP, runO]
  | append_singleton P ins ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hpl := length_substP_pos sub P
    have h1ne := Subst_fst_ne sub P
    have hbne := Subst_blk_ne sub (substP sub P) ins
    have hbpos : 0 < (Subst_blk sub (substP sub P) ins).length := List.length_pos_iff.mpr hbne
    have hlen : (runO R h' (substP sub P).1).length = (substP sub P).1.length :=
      Subst_length_runO h' _
    have hsrc : (runO R h P).length = P.length := Subst_length_runO h P
    have hrd : ∀ i, (runO R h' (substP sub P).1).getD
        (if i < (substP sub P).2.length then (substP sub P).2.getD i 0 else 0) 0 =
        (runO R h P).getD i 0 := by
      intro i
      split_ifs with hi
      · exact h3 i (hpl ▸ hi)
      · rw [h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [Subst_snoc, Subst_step_eq, Subst_runO_append, Subst_runO_append]
    simp only [List.length_append, List.length_singleton]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [List.getD_append _ _ _ _ (by omega)]; have := h1 i hi; omega
      · subst hi; rw [← hpl, Subst_getD_last]; omega
    · rw [Subst_getD_foldl _ _ _ (by omega), h2]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [List.getD_append _ _ _ _ (by omega), Subst_getD_foldl _ _ _ (by have := h1 i hi; omega),
          h3 i hi, List.foldl_cons, List.foldl_nil, Subst_oStep_eq,
          List.getD_append _ _ _ _ (by omega)]
      · subst hi
        rw [← hpl, Subst_getD_last, List.foldl_cons, List.foldl_nil, hpl, ← hsrc]
        exact Subst_blk_val h h' sub hsub _ _ _ hlen hrd ins

theorem runO_substP (R : Type) [CommRing R] (h : Q → R) (h' : Q' → R)
    (sub : Q → List (OInstr Q')) (hsub : ∀ q, (runO R h' (sub q)).getLast? = some (h q))
    (P : List (OInstr Q)) (i : ℕ) :
    (runO R h' (substP sub P).1).getD ((substP sub P).2.getD i 0) 0 = (runO R h P).getD i 0 := by
  obtain ⟨-, h2, h3⟩ := Subst_inv h h' sub hsub P
  by_cases hi : i < P.length
  · exact h3 i hi
  · have hpl := length_substP_pos sub P
    have hsrc := Subst_length_runO h P
    rw [List.getD_eq_getElem?_getD (l := (substP sub P).2), List.getElem?_eq_none (by omega),
      Option.getD_none, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

private theorem Subst_iCost_shift (cm co o : ℕ) (ins : OInstr Q') :
    RingCSP.Prog.iCost cm co (shiftI o ins) = RingCSP.Prog.iCost cm co ins := by
  cases ins <;> rfl

private theorem Subst_blk_cost (cm co κ : ℕ) (hκ : 1 ≤ κ) (sub : Q → List (OInstr Q'))
    (hsub : ∀ q, ((sub q).map (RingCSP.Prog.iCost cm co)).sum ≤ κ * co)
    (st : List (OInstr Q') × List ℕ) (ins : OInstr Q) :
    ((Subst_blk sub st ins).map (RingCSP.Prog.iCost cm co)).sum ≤
      κ * RingCSP.Prog.iCost cm co ins := by
  cases ins with
  | query q =>
    simp only [Subst_blk]
    split_ifs
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RingCSP.Prog.iCost]
      nlinarith
    · rw [List.map_map]
      have : (RingCSP.Prog.iCost cm co ∘ shiftI (Q' := Q') st.1.length) =
          RingCSP.Prog.iCost cm co := funext (Subst_iCost_shift cm co _)
      rw [this]; exact hsub q
  | _ =>
    simp only [Subst_blk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      RingCSP.Prog.iCost, add_zero]
    nlinarith

theorem cost_substP (cm co κ : ℕ) (hκ : 1 ≤ κ) (sub : Q → List (OInstr Q'))
    (hsub : ∀ q, ((sub q).map (RingCSP.Prog.iCost cm co)).sum ≤ κ * co) (P : List (OInstr Q)) :
    ((substP sub P).1.map (RingCSP.Prog.iCost cm co)).sum ≤
      co + κ * (P.map (RingCSP.Prog.iCost cm co)).sum := by
  induction P using List.reverseRecOn with
  | nil => simp [substP, RingCSP.Prog.iCost]
  | append_singleton P ins ih =>
    rw [Subst_snoc, Subst_step_eq]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have := Subst_blk_cost cm co κ hκ sub hsub (substP sub P) ins
    nlinarith

end RingCSP.Costs.Lin
