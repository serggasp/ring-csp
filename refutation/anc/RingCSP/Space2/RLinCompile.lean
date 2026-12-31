module

public import RingCSP.Space2.RSLP
public import RingCSP.Prog.CompileRun

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space RingCSP.Prog.Bit

variable {S : Shape} {s N D : ℕ}

/-! ### Helpers -/

private theorem L1_le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem L1_lt_rNumRegs {Q : Type} (P : List (RInstr Q)) (ins : RInstr Q) (hins : ins ∈ P)
    (i : ℕ) (hi : i ∈ ins.regs) : i < rNumRegs P := by
  unfold rNumRegs
  have : i + 1 ∈ (P.flatMap RInstr.regs).map (· + 1) :=
    List.mem_map.mpr ⟨i, List.mem_flatMap.mpr ⟨ins, hins, hi⟩, rfl⟩
  have := L1_le_foldr_max _ _ this
  omega

private theorem L1_eix_lt (s D : ℕ) (e : Exps s D) : (eix s D e : ℕ) < KK s D := (eix s D e).isLt

private theorem L1_rb_lt (s D d n : ℕ) (e : Exps s D) (hd : d < n) : rb s D d e < KK s D * n := by
  unfold rb
  have h1 := L1_eix_lt s D e
  have h2 : (d + 1) * KK s D ≤ n * KK s D := Nat.mul_le_mul_right _ hd
  rw [Nat.succ_mul] at h2
  rw [Nat.mul_comm (KK s D) n]
  omega

private theorem L1_rb_lt' (s D d : ℕ) (e : Exps s D) : rb s D d e < KK s D * (d + 1) :=
  L1_rb_lt s D d (d + 1) e (Nat.lt_succ_self d)

private theorem L1_rb_inj (s D d i : ℕ) (e e' : Exps s D) (h : rb s D d e = rb s D i e') :
    d = i ∧ e = e' := by
  have hde : d = i := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := L1_rb_lt s D d i e hlt
      have : KK s D * i ≤ rb s D i e' := by unfold rb; rw [Nat.mul_comm]; omega
      omega
    · have h1 := L1_rb_lt s D i d e' hlt
      have : KK s D * d ≤ rb s D d e := by unfold rb; rw [Nat.mul_comm]; omega
      omega
  subst hde
  refine ⟨rfl, ?_⟩
  unfold rb at h
  exact (eix s D).injective (Fin.ext (by omega))

private theorem L1_length_allE (s D : ℕ) : (allE s D).length = KK s D := by
  unfold allE
  rw [Finset.length_toList, Finset.card_univ]

private theorem L1_mem_allE (s D : ℕ) (e : Exps s D) : e ∈ allE s D := by
  unfold allE
  exact Finset.mem_toList.mpr (Finset.mem_univ _)

private theorem L1_nodup_allE (s D : ℕ) : (allE s D).Nodup := Finset.nodup_toList _

private def L1_cost {Q : Type} (cm co : ℕ) : RInstr Q → ℕ
  | .mul _ _ _ => cm
  | _ => co

private theorem L1_rBitCost_cons {Q : Type} (cm co : ℕ) (x : RInstr Q) (l : List (RInstr Q)) :
    rBitCost cm co (x :: l) = L1_cost cm co x + rBitCost cm co l := by
  cases x <;> simp [rBitCost, L1_cost]

private theorem L1_rBitCost_append {Q : Type} (cm co : ℕ) (l l' : List (RInstr Q)) :
    rBitCost cm co (l ++ l') = rBitCost cm co l + rBitCost cm co l' := by
  simp [rBitCost]

private theorem L1_rBitCost_flatMap {Q α : Type} (cm co : ℕ) (l : List α) (f : α → List (RInstr Q)) :
    rBitCost cm co (l.flatMap f) = (l.map fun x => rBitCost cm co (f x)).sum := by
  induction l with
  | nil => simp [rBitCost]
  | cons a l ih => rw [List.flatMap_cons, L1_rBitCost_append, ih, List.map_cons, List.sum_cons]

private theorem L1_sum_le {α : Type} (l : List α) (f : α → ℕ) (b : ℕ) (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    nlinarith

/-! ### The run -/

section Run

variable {Z : Type} [CommRing Z]

private theorem L1_blockRun {Q : Type} (env : Q → Z) (d : ℕ) (f : Exps s D → List (RInstr Q))
    (v : Exps s D → (ℕ → Z) → Z)
    (hf : ∀ e regs, rrunFrom env regs (f e) = Function.update regs (rb s D d e) (v e regs))
    (hv : ∀ e e' regs z, e' ≠ e → v e (Function.update regs (rb s D d e') z) = v e regs)
    (l : List (Exps s D)) (hl : l.Nodup) (regs : ℕ → Z) :
    (∀ e ∈ l, rrunFrom env regs (l.flatMap f) (rb s D d e) = v e regs) ∧
    (∀ x, (∀ e ∈ l, x ≠ rb s D d e) → rrunFrom env regs (l.flatMap f) x = regs x) := by
  induction l generalizing regs with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ih1, ih2⟩ := ih hl.2 (Function.update regs (rb s D d a) (v a regs))
    rw [List.flatMap_cons, rrunFrom_append, hf]
    refine ⟨fun e he => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · rw [ih2 _ (fun e' he' h => hl.1 ((L1_rb_inj s D d d e e' h).2 ▸ he'))]
        simp
      · rw [ih1 e he, hv e a regs _ (fun h => hl.1 (h ▸ he))]
    · rw [ih2 x (fun e he => hx e (List.mem_cons_of_mem _ he))]
      rw [Function.update_of_ne (hx a List.mem_cons_self)]

private theorem L1_inner {Q : Type} (env : Q → Z) (acc sc i j : ℕ) (e : Exps s D)
    (hr : ∀ a : Exps s D, rb s D i a ≠ acc ∧ rb s D i a ≠ sc ∧ rb s D j a ≠ acc ∧ rb s D j a ≠ sc)
    (hne : acc ≠ sc) (l : List (Exps s D)) (regs : ℕ → Z) :
    rrunFrom env regs (l.flatMap fun a =>
        [(RInstr.mul sc (rb s D i a) (rb s D j (subE e a)) : RInstr Q), RInstr.add acc acc sc]) acc
      = regs acc + (l.map fun a => regs (rb s D i a) * regs (rb s D j (subE e a))).sum ∧
    ∀ x, x ≠ acc → x ≠ sc → rrunFrom env regs (l.flatMap fun a =>
        [(RInstr.mul sc (rb s D i a) (rb s D j (subE e a)) : RInstr Q), RInstr.add acc acc sc]) x
      = regs x := by
  induction l generalizing regs with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, rrunFrom_append, rrunFrom_cons, rrunFrom_nil, rstep]
    set p := regs (rb s D i a) * regs (rb s D j (subE e a))
    set r1 := Function.update (Function.update regs sc p) acc
      (Function.update regs sc p acc + Function.update regs sc p sc)
    have hacc : r1 acc = regs acc + p := by
      simp [r1, Function.update_of_ne hne]
    have hx : ∀ x, x ≠ acc → x ≠ sc → r1 x = regs x := by
      intro x h1 h2; simp [r1, Function.update_of_ne h1, Function.update_of_ne h2]
    obtain ⟨ih1, ih2⟩ := ih r1
    refine ⟨?_, fun x h1 h2 => by rw [ih2 x h1 h2, hx x h1 h2]⟩
    rw [ih1, hacc, List.map_cons, List.sum_cons]
    have : (l.map fun a => r1 (rb s D i a) * r1 (rb s D j (subE e a))) =
        l.map fun a => regs (rb s D i a) * regs (rb s D j (subE e a)) := by
      apply List.map_congr_left
      intro a _
      rw [hx _ (hr a).1 (hr a).2.1, hx _ (hr _).2.2.1 (hr _).2.2.2]
    rw [this]; ring

private theorem L1_outer {Q : Type} (env : Q → Z) (tb i j : ℕ)
    (hi : KK s D * (i + 1) ≤ tb) (hj : KK s D * (j + 1) ≤ tb)
    (L : Exps s D → List (Exps s D)) (l : List (Exps s D)) (hl : l.Nodup) (regs : ℕ → Z) :
    (∀ e ∈ l, rrunFrom env regs (l.flatMap fun e =>
        (RInstr.zero (tb + KK s D) :: ((L e).flatMap fun a =>
          [(RInstr.mul (tb + KK s D + 1) (rb s D i a) (rb s D j (subE e a)) : RInstr Q),
            .add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1)]) ++
        [.neg (tb + eix s D e) (tb + KK s D), .neg (tb + eix s D e) (tb + eix s D e)]))
        (tb + eix s D e) =
        ((L e).map fun a => regs (rb s D i a) * regs (rb s D j (subE e a))).sum) ∧
    (∀ x, x < tb → rrunFrom env regs (l.flatMap fun e =>
        (RInstr.zero (tb + KK s D) :: ((L e).flatMap fun a =>
          [(RInstr.mul (tb + KK s D + 1) (rb s D i a) (rb s D j (subE e a)) : RInstr Q),
            .add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1)]) ++
        [.neg (tb + eix s D e) (tb + KK s D), .neg (tb + eix s D e) (tb + eix s D e)])) x =
        regs x) ∧
    (∀ x, x ≠ tb + KK s D → x ≠ tb + KK s D + 1 → (∀ e ∈ l, x ≠ tb + eix s D e) →
      rrunFrom env regs (l.flatMap fun e =>
        (RInstr.zero (tb + KK s D) :: ((L e).flatMap fun a =>
          [(RInstr.mul (tb + KK s D + 1) (rb s D i a) (rb s D j (subE e a)) : RInstr Q),
            .add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1)]) ++
        [.neg (tb + eix s D e) (tb + KK s D), .neg (tb + eix s D e) (tb + eix s D e)])) x =
        regs x) := by
  have hri : ∀ a, rb s D i a < tb := fun a => lt_of_lt_of_le (L1_rb_lt' s D i a) hi
  have hrj : ∀ a, rb s D j a < tb := fun a => lt_of_lt_of_le (L1_rb_lt' s D j a) hj
  have hT : ∀ e : Exps s D, (eix s D e : ℕ) < KK s D := L1_eix_lt s D
  have hr : ∀ a : Exps s D, rb s D i a ≠ tb + KK s D ∧ rb s D i a ≠ tb + KK s D + 1 ∧
      rb s D j a ≠ tb + KK s D ∧ rb s D j a ≠ tb + KK s D + 1 := fun a => by
    have := hri a; have := hrj a; omega
  -- one block
  have blk : ∀ (e : Exps s D) (regs : ℕ → Z),
      rrunFrom env regs (RInstr.zero (tb + KK s D) :: ((L e).flatMap fun a =>
          [(RInstr.mul (tb + KK s D + 1) (rb s D i a) (rb s D j (subE e a)) : RInstr Q),
            .add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1)]) ++
        [.neg (tb + eix s D e) (tb + KK s D), .neg (tb + eix s D e) (tb + eix s D e)])
        (tb + eix s D e) =
        ((L e).map fun a => regs (rb s D i a) * regs (rb s D j (subE e a))).sum ∧
      ∀ x, x ≠ tb + KK s D → x ≠ tb + KK s D + 1 → x ≠ tb + eix s D e →
      rrunFrom env regs (RInstr.zero (tb + KK s D) :: ((L e).flatMap fun a =>
          [(RInstr.mul (tb + KK s D + 1) (rb s D i a) (rb s D j (subE e a)) : RInstr Q),
            .add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1)]) ++
        [.neg (tb + eix s D e) (tb + KK s D), .neg (tb + eix s D e) (tb + eix s D e)]) x =
        regs x := by
    intro e regs
    rw [List.cons_append, rrunFrom_cons, rrunFrom_append]
    obtain ⟨h1, h2⟩ := L1_inner (Q := Q) env (tb + KK s D) (tb + KK s D + 1) i j e hr (by omega)
      (L e) (rstep env regs (.zero (tb + KK s D)))
    have hne : tb + (eix s D e : ℕ) ≠ tb + KK s D := by have := hT e; omega
    have hz : ∀ a, rstep env regs (.zero (tb + KK s D)) (rb s D i a) = regs (rb s D i a) ∧
        rstep env regs (.zero (tb + KK s D)) (rb s D j a) = regs (rb s D j a) := fun a => by
      simp only [rstep]
      exact ⟨Function.update_of_ne (hr a).1 _ _, Function.update_of_ne (hr a).2.2.1 _ _⟩
    refine ⟨?_, fun x hx1 hx2 hx3 => ?_⟩
    · simp only [rrunFrom_cons, rrunFrom_nil, rstep, Function.update_self, neg_neg]
      simp only [rstep] at h1 hz
      rw [h1, Function.update_self, zero_add]
      congr 1
      apply List.map_congr_left
      intro a _
      rw [(hz a).1, (hz _).2]
    · simp only [rrunFrom_cons, rrunFrom_nil, rstep]
      simp only [rstep] at h2
      rw [Function.update_of_ne hx3, Function.update_of_ne hx3, h2 x hx1 hx2]
      exact Function.update_of_ne hx1 _ _
  induction l generalizing regs with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨b1, b2⟩ := blk a regs
    obtain ⟨ih1, ih2, ih3⟩ := ih hl.2 (rrunFrom env regs _)
    simp only [List.flatMap_cons]
    rw [rrunFrom_append]
    have hlt : ∀ x, x < tb → rrunFrom env regs (RInstr.zero (tb + KK s D) :: ((L a).flatMap fun b =>
          [(RInstr.mul (tb + KK s D + 1) (rb s D i b) (rb s D j (subE a b)) : RInstr Q),
            .add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1)]) ++
        [.neg (tb + eix s D a) (tb + KK s D), .neg (tb + eix s D a) (tb + eix s D a)]) x =
        regs x := fun x hx => b2 x (by omega) (by omega) (by omega)
    refine ⟨fun e he => ?_, fun x hx => ?_, fun x hx1 hx2 hx3 => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · rw [ih3 _ (by have := hT e; omega) (by have := hT e; omega) (fun e' he' h => hl.1 ?_), b1]
        have : (eix s D e : ℕ) = eix s D e' := by omega
        exact ((eix s D).injective (Fin.ext this)) ▸ he'
      · rw [ih1 e he]
        apply congrArg List.sum
        apply List.map_congr_left
        intro b _
        rw [hlt _ (hri b), hlt _ (hrj _)]
    · rw [ih2 x hx, hlt x hx]
    · rw [ih3 x hx1 hx2 (fun e he => hx3 e (List.mem_cons_of_mem _ he)),
        b2 x hx1 hx2 (hx3 a List.mem_cons_self)]

end Run

private theorem L1_sum_filter (s N D : ℕ) (e : Exps s D) (dec : ∀ a, Decidable (leE a e))
    (F : Exps s D → ZMod (2 ^ N)) :
    (((allE s D).filter fun a => @decide (leE a e) (dec a)).map F).sum =
      ∑ t : Fin (KK s D), if leE ((eix s D).symm t) e then F ((eix s D).symm t) else 0 := by
  have h1 : ∀ l : List (Exps s D), ((l.filter fun a => @decide (leE a e) (dec a)).map F).sum =
      (l.map fun a => if leE a e then F a else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.filter_cons]
      by_cases ha : leE a e
      · simp [ha, ih]
      · simp [ha, ih]
  rw [h1, allE, Finset.sum_map_toList]
  exact ((eix s D).symm.sum_comp (fun a => if leE a e then F a else 0)).symm

private theorem L1_simple {Q : Type} (env : Q → ZMod (2 ^ N)) (tb d0 : ℕ)
    (f : Exps s D → List (RInstr Q)) (v : Exps s D → (ℕ → ZMod (2 ^ N)) → ZMod (2 ^ N))
    (hf : ∀ e regs, rrunFrom env regs (f e) = Function.update regs (rb s D d0 e) (v e regs))
    (hv : ∀ e e' regs z, e' ≠ e → v e (Function.update regs (rb s D d0 e') z) = v e regs)
    (regs : ℕ → ZMod (2 ^ N)) (src new : ℕ → TruncRing s N D)
    (hI : ∀ d, KK s D * (d + 1) ≤ tb → ∀ e, regs (rb s D d e) = tcoef (src d) e)
    (hval : ∀ e, v e regs = tcoef (new d0) e) (hnew : ∀ d, d ≠ d0 → new d = src d) :
    ∀ d, KK s D * (d + 1) ≤ tb → ∀ e,
      rrunFrom env regs ((allE s D).flatMap f) (rb s D d e) = tcoef (new d) e := by
  intro d hd e
  obtain ⟨h1, h2⟩ := L1_blockRun env d0 f v hf hv (allE s D) (L1_nodup_allE s D) regs
  by_cases hdd : d = d0
  · subst hdd
    rw [h1 e (L1_mem_allE s D e), hval]
  · rw [h2 _ (fun e' _ h => hdd (L1_rb_inj s D d d0 e e' h).1), hI d hd e, hnew d hdd]

private theorem L1_step (g : Fns S (TruncRing s N D)) (h : CoefIdx S s D → ZMod (2 ^ N))
    (hh : ∀ c y e, h ⟨c, y, e⟩ = tcoef (g c y) e) (tb : ℕ) (ins : RInstr (SQuery S))
    (hins : ∀ i ∈ ins.regs, KK s D * (i + 1) ≤ tb) (regs : ℕ → ZMod (2 ^ N))
    (src : ℕ → TruncRing s N D)
    (hI : ∀ d, KK s D * (d + 1) ≤ tb → ∀ e, regs (rb s D d e) = tcoef (src d) e) :
    ∀ d, KK s D * (d + 1) ≤ tb → ∀ e, rrunFrom h regs (rcompileI s D tb ins) (rb s D d e) =
      tcoef (rstep (fun q : SQuery S => g q.1 q.2) src ins d) e := by
  have hne : ∀ (i d : ℕ) (e e' : Exps s D), e' ≠ e → rb s D i e ≠ rb s D d e' :=
    fun i d e e' hne h => hne (L1_rb_inj s D i d e e' h).2.symm
  cases ins with
  | zero d0 =>
    simp only [rcompileI, List.map_eq_flatMap]
    refine L1_simple h tb d0 _ (fun _ _ => 0) (fun e r => by simp [rstep]) (fun _ _ _ _ _ => rfl)
      regs src _ hI (fun e => ?_) (fun d hd => ?_)
    · simp [rstep, tcoef_zero]
    · simp [rstep, Function.update_of_ne hd]
  | one d0 =>
    simp only [rcompileI, List.map_eq_flatMap]
    refine L1_simple h tb d0 _ (fun e _ => if e = 0 then 1 else 0) (fun e r => ?_)
      (fun _ _ _ _ _ => rfl) regs src _ hI (fun e => ?_) (fun d hd => ?_)
    · split_ifs <;> simp [rstep, *]
    · simp [rstep, tcoef_one]
    · simp [rstep, Function.update_of_ne hd]
  | neg d0 i =>
    simp only [rcompileI, List.map_eq_flatMap]
    have hi := hins i (by simp [RInstr.regs])
    refine L1_simple h tb d0 _ (fun e r => -r (rb s D i e)) (fun e r => by simp [rstep])
      (fun e e' r z h' => by simp [Function.update_of_ne (hne i d0 e e' h')]) regs src _ hI
      (fun e => ?_) (fun d hd => ?_)
    · simp [rstep, tcoef_neg, hI i hi e]
    · simp [rstep, Function.update_of_ne hd]
  | add d0 i j =>
    simp only [rcompileI, List.map_eq_flatMap]
    have hi := hins i (by simp [RInstr.regs])
    have hj := hins j (by simp [RInstr.regs])
    refine L1_simple h tb d0 _ (fun e r => r (rb s D i e) + r (rb s D j e))
      (fun e r => by simp [rstep])
      (fun e e' r z h' => by
        simp [Function.update_of_ne (hne i d0 e e' h'), Function.update_of_ne (hne j d0 e e' h')])
      regs src _ hI (fun e => ?_) (fun d hd => ?_)
    · simp [rstep, tcoef_add, hI i hi e, hI j hj e]
    · simp [rstep, Function.update_of_ne hd]
  | query d0 q =>
    simp only [rcompileI, List.map_eq_flatMap]
    refine L1_simple h tb d0 _ (fun e _ => h ⟨q.1, q.2, e⟩) (fun e r => by simp [rstep])
      (fun _ _ _ _ _ => rfl) regs src _ hI (fun e => ?_) (fun d hd => ?_)
    · simp [rstep, hh]
    · simp [rstep, Function.update_of_ne hd]
  | mul d0 i j =>
    have hi := hins i (by simp [RInstr.regs])
    have hj := hins j (by simp [RInstr.regs])
    have hd0 := hins d0 (by simp [RInstr.regs])
    intro d hd e
    simp only [rcompileI]
    rw [rrunFrom_append]
    obtain ⟨o1, o2, -⟩ := L1_outer h tb i j hi hj _ (allE s D) (L1_nodup_allE s D) regs
    set regs1 := rrunFrom h regs _ with hregs1
    have hI1 : ∀ d, KK s D * (d + 1) ≤ tb → ∀ e, regs1 (rb s D d e) = tcoef (src d) e :=
      fun d hd e => by rw [o2 _ (lt_of_lt_of_le (L1_rb_lt' s D d e) hd), hI d hd e]
    refine L1_simple h tb d0 _ (fun e r => r (tb + eix s D e)) (fun e r => ?_)
      (fun e e' r z h' => ?_) regs1 src _ hI1 (fun e => ?_) (fun d hd => ?_) d hd e
    · simp only [rrunFrom_cons, rrunFrom_nil, rstep, Function.update_self, neg_neg,
        Function.update_idem]
    · have : tb + (eix s D e : ℕ) ≠ rb s D d0 e' := by
        have := L1_rb_lt' s D d0 e'; omega
      rw [Function.update_of_ne this]
    · rw [o1 e (L1_mem_allE s D e), L1_sum_filter]
      simp only [rstep, Function.update_self, tcoef_mul]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs
      · rw [hI i hi, hI j hj]
      · rfl
    · simp [rstep, Function.update_of_ne hd]

private theorem L1_run_aux (g : Fns S (TruncRing s N D)) (h : CoefIdx S s D → ZMod (2 ^ N))
    (hh : ∀ c y e, h ⟨c, y, e⟩ = tcoef (g c y) e) (tb : ℕ) (P : List (RInstr (SQuery S)))
    (hP : ∀ ins ∈ P, ∀ i ∈ ins.regs, KK s D * (i + 1) ≤ tb) (regs : ℕ → ZMod (2 ^ N))
    (src : ℕ → TruncRing s N D)
    (hI : ∀ d, KK s D * (d + 1) ≤ tb → ∀ e, regs (rb s D d e) = tcoef (src d) e) :
    ∀ d, KK s D * (d + 1) ≤ tb → ∀ e, rrunFrom h regs (rcompile s D tb P) (rb s D d e) =
      tcoef (rrunFrom (fun q : SQuery S => g q.1 q.2) src P d) e := by
  induction P generalizing regs src with
  | nil => exact hI
  | cons ins P ih =>
    unfold rcompile at ih ⊢
    rw [List.flatMap_cons, rrunFrom_append, rrunFrom_cons]
    exact ih (fun x hx => hP x (List.mem_cons_of_mem _ hx)) _ _
      (L1_step g h hh tb ins (hP ins List.mem_cons_self) regs src hI)

/-- The corrected form of `rcompile_run`: with the extra hypothesis that the temporary block lies
above every block of a register of `P`. (`rcompile_run` as stated is false, see its comment.) -/
theorem L1_rcompile_run_of (g : Fns S (TruncRing s N D)) (P : List (RInstr (SQuery S)))
    (h : CoefIdx S s D → ZMod (2 ^ N)) (hh : ∀ c y e, h ⟨c, y, e⟩ = tcoef (g c y) e) (tb : ℕ)
    (htb : KK s D * rNumRegs P ≤ tb)
    (d : ℕ) (hd : KK s D * (d + 1) ≤ tb) (e : Exps s D) :
    rrun h (rcompile s D tb P) (rb s D d e) =
      tcoef (rrun (fun q : SQuery S => g q.1 q.2) P d) e := by
  rw [rrun_eq_rrunFrom, rrun_eq_rrunFrom]
  refine L1_run_aux g h hh tb P (fun ins hins i hi => ?_) _ _ (fun d _ e => ?_) d hd e
  · have := L1_lt_rNumRegs P ins hins i hi
    exact le_trans (Nat.mul_le_mul_left _ this) htb
  · simp [tcoef_zero]

/-- Every coefficient register of every source register below the temporary block holds the
coefficient of the source value.

Without the hypothesis `htb` this is false: a source register `i` with `K (i+1) > tb` may be READ,
and its block overlaps the temporary block. Counterexample: `s = 0`, `D = 0` (`K = 1`), `N = 1`,
`tb = 1`, `d = 0`, `P = [one 0, mul 2 0 0, neg 0 1]`: the product leaves `1` in register `1 = tb`,
so the compiled register `0` ends `-1`, the source register `0` ends `-0 = 0`. The proof uses
`L1_rcompile_run_of` above. -/
theorem rcompile_run (g : Fns S (TruncRing s N D)) (P : List (RInstr (SQuery S)))
    (h : CoefIdx S s D → ZMod (2 ^ N)) (hh : ∀ c y e, h ⟨c, y, e⟩ = tcoef (g c y) e) (tb : ℕ)
    (htb : KK s D * rNumRegs P ≤ tb)
    (d : ℕ) (hd : KK s D * (d + 1) ≤ tb) (e : Exps s D) :
    rrun h (rcompile s D tb P) (rb s D d e) =
      tcoef (rrun (fun q : SQuery S => g q.1 q.2) P d) e :=
  L1_rcompile_run_of g P h hh tb htb d hd e

theorem rcompile_regs (P : List (RInstr (SQuery S))) (tb : ℕ) :
    ∀ ins ∈ rcompile s D tb P, ∀ i ∈ ins.regs, i < KK s D * rNumRegs P + tb + KK s D + 2 := by
  intro ins hins i hi
  unfold rcompile at hins
  obtain ⟨c, hc, hins⟩ := List.mem_flatMap.mp hins
  have hr := fun j hj => L1_lt_rNumRegs P c hc j hj
  have hb : ∀ j e, j ∈ c.regs → rb s D j e < KK s D * rNumRegs P :=
    fun j e hj => L1_rb_lt s D j _ e (hr j hj)
  have ht : ∀ e : Exps s D, tb + (eix s D e : ℕ) < tb + KK s D := fun e => by
    have := L1_eix_lt s D e; omega
  cases c with
  | zero d =>
    simp only [rcompileI, List.mem_map] at hins
    obtain ⟨e, -, rfl⟩ := hins
    simp only [RInstr.regs, List.mem_singleton] at hi
    have := hb d e (by simp [RInstr.regs]); omega
  | one d =>
    simp only [rcompileI, List.mem_map] at hins
    obtain ⟨e, -, rfl⟩ := hins
    have := hb d e (by simp [RInstr.regs])
    split_ifs at hi <;> simp only [RInstr.regs, List.mem_singleton] at hi <;> omega
  | neg d j =>
    simp only [rcompileI, List.mem_map] at hins
    obtain ⟨e, -, rfl⟩ := hins
    have := hb d e (by simp [RInstr.regs])
    have := hb j e (by simp [RInstr.regs])
    simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  | add d j k =>
    simp only [rcompileI, List.mem_map] at hins
    obtain ⟨e, -, rfl⟩ := hins
    have := hb d e (by simp [RInstr.regs])
    have := hb j e (by simp [RInstr.regs])
    have := hb k e (by simp [RInstr.regs])
    simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  | query d q =>
    simp only [rcompileI, List.mem_map] at hins
    obtain ⟨e, -, rfl⟩ := hins
    simp only [RInstr.regs, List.mem_singleton] at hi
    have := hb d e (by simp [RInstr.regs]); omega
  | mul d j k =>
    have hd := fun e => hb d e (by simp [RInstr.regs])
    have hj := fun e => hb j e (by simp [RInstr.regs])
    have hk := fun e => hb k e (by simp [RInstr.regs])
    simp only [rcompileI, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_filter,
      List.not_mem_nil, or_false] at hins
    rcases hins with ⟨e, -, (rfl | ⟨a, -, rfl | rfl⟩) | rfl | rfl⟩ | ⟨e, -, rfl | rfl⟩ <;>
      simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false] at hi <;>
      (have := hd e; have := ht e; first
        | omega
        | (have := hj a; have := hk (subE e a); omega))

theorem rcompile_cost (cm co : ℕ) (P : List (RInstr (SQuery S))) (tb : ℕ) :
    rBitCost cm co (rcompile s D tb P) ≤ P.length * (KK s D * (KK s D + 5) * (cm + co)) := by
  unfold rcompile
  rw [L1_rBitCost_flatMap]
  have hK := L1_length_allE s D
  have key : ∀ c ∈ P, rBitCost cm co (rcompileI s D tb c) ≤ KK s D * (KK s D + 5) * (cm + co) := by
    intro c _
    have hnm : ∀ l : List (RInstr (CoefIdx S s D)), (∀ x ∈ l, ∀ a b c, x ≠ .mul a b c) →
        rBitCost cm co l ≤ l.length * co := by
      intro l hl
      induction l with
      | nil => simp [rBitCost]
      | cons x l ih =>
        rw [L1_rBitCost_cons, List.length_cons]
        have h1 := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        have h2 : L1_cost cm co x = co := by
          cases x <;> simp [L1_cost]
          exact (hl _ List.mem_cons_self _ _ _ rfl).elim
        rw [h2]; nlinarith
    have hbig : KK s D * co ≤ KK s D * (KK s D + 5) * (cm + co) := by
      have : co ≤ (KK s D + 5) * (cm + co) := by nlinarith
      calc KK s D * co ≤ KK s D * ((KK s D + 5) * (cm + co)) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    cases c with
    | zero d =>
      simp only [rcompileI]
      refine le_trans (hnm _ ?_) (by rw [List.length_map, hK]; exact hbig)
      simp
    | one d =>
      simp only [rcompileI]
      refine le_trans (hnm _ ?_) (by rw [List.length_map, hK]; exact hbig)
      simp only [List.mem_map]
      rintro x ⟨e, -, rfl⟩ a b c
      split_ifs <;> simp
    | neg d i =>
      simp only [rcompileI]
      refine le_trans (hnm _ ?_) (by rw [List.length_map, hK]; exact hbig)
      simp
    | add d i j =>
      simp only [rcompileI]
      refine le_trans (hnm _ ?_) (by rw [List.length_map, hK]; exact hbig)
      simp
    | query d q =>
      simp only [rcompileI]
      refine le_trans (hnm _ ?_) (by rw [List.length_map, hK]; exact hbig)
      simp
    | mul d i j =>
      simp only [rcompileI]
      rw [L1_rBitCost_append, L1_rBitCost_flatMap, L1_rBitCost_flatMap]
      have h2 : ∀ e ∈ allE s D, rBitCost cm co
          [RInstr.neg (rb s D d e) (tb + (eix s D e : ℕ)),
            (RInstr.neg (rb s D d e) (rb s D d e) : RInstr (CoefIdx S s D))] = 2 * co := by
        intro e _; simp [rBitCost]; ring
      have h1 : ∀ e ∈ allE s D, rBitCost cm co
          ((RInstr.zero (tb + KK s D) :: (((allE s D).filter fun a => decide (leE a e)).flatMap
            fun a => [RInstr.mul (tb + KK s D + 1) (rb s D i a) (rb s D j (subE e a)),
              (RInstr.add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1) :
                RInstr (CoefIdx S s D))]) ++
            [RInstr.neg (tb + (eix s D e : ℕ)) (tb + KK s D),
              RInstr.neg (tb + (eix s D e : ℕ)) (tb + (eix s D e : ℕ))])) ≤
            KK s D * (cm + co) + 3 * co := by
        intro e _
        rw [List.cons_append, L1_rBitCost_cons, L1_rBitCost_append, L1_rBitCost_flatMap]
        have hf := List.length_filter_le (fun a => decide (leE a e)) (allE s D)
        rw [hK] at hf
        have : ∀ a ∈ (allE s D).filter (fun a => decide (leE a e)), rBitCost cm co
            [RInstr.mul (tb + KK s D + 1) (rb s D i a) (rb s D j (subE e a)),
              (RInstr.add (tb + KK s D) (tb + KK s D) (tb + KK s D + 1) :
                RInstr (CoefIdx S s D))] = cm + co := by
          intro a _; simp [rBitCost]
        rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul]
        have hf' := Nat.mul_le_mul_right (cm + co) hf
        simp [L1_cost, rBitCost] at hf' ⊢
        omega
      rw [List.map_congr_left h2, List.map_const', List.sum_replicate, smul_eq_mul, hK]
      have := L1_sum_le _ _ _ h1
      rw [hK] at this
      nlinarith
  have := L1_sum_le _ _ _ key
  exact this

end RingCSP.Space2
