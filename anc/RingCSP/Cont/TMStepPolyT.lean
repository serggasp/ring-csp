module

public import RingCSP.Cont.TMDefs
public import RingCSP.Cont.TMEvPolyT
public import RingCSP.Cont.EExtract

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSP.Cont Groundwork Groundwork.PolyT

/-! ## Numbers -/

private theorem TMSt_log_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => Nat.log 2 (n x) :=
  (log2' hn).congr fun _ => Nat.log2_eq_log_two

private theorem TMSt_hLog_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => hLog (n x) := by
  unfold hLog; exact TMSt_log_polyT (by fun_prop)

private theorem TMSt_hEll_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => hEll (n x) := by
  have := TMSt_hLog_polyT hn
  unfold hEll; fun_prop

theorem pad_polyT : PolyT tPadLen ∧ PolyT tKPar := by
  refine ⟨by unfold tPadLen; fun_prop, ?_⟩
  have h1 := TMSt_hEll_polyT (n := fun t : DigT => t.1) (by fun_prop)
  unfold tKPar hD
  exact prodMk (by fun_prop) (prodMk h1 (mul (const 72) (pow_const (add (div (by fun_prop) h1)
    (const 1)) 2)))

/-! ## The body -/

private theorem TMSt_optMin_eq (a b : Option ℕ) :
    optMin a b = a.elim b fun x => b.elim (some x) fun y => some (min x y) := by
  cases a <;> cases b <;> rfl

private theorem TMSt_restrictG_polyT {α : Type} [Enc α] {T : α → DigT} {f : α → ℕ → Bool}
    (hT : PolyT T) (hf : PolyT fun p : α × ℕ => f p.1 p.2) :
    PolyT fun x => ofDig (restrictG (toDig (T x))
      ((List.range (T x).2.2.length).filter fun i => f x i).toFinset) := by
  have e : ∀ x, ofDig (restrictG (toDig (T x))
      ((List.range (T x).2.2.length).filter fun i => f x i).toFinset) =
      ((T x).1, (T x).2.1, ((List.range (T x).2.2.length).filter fun i => f x i).map fun i =>
        (T x).2.2.getD i (0, 0, 0)) := by
    intro x
    unfold ofDig restrictG toDig
    simp only [Prod.mk.injEq, true_and]
    congr 1
    refine List.filter_congr fun i hi => ?_
    simp [List.mem_range.1 hi]
  refine PolyT.congr ?_ fun x => (e x).symm
  have hr : PolyT fun x => List.range (T x).2.2.length :=
    PolyT.range (Unary.of_length (by fun_prop))
  fun_prop

theorem body_steps_polyT :
    PolyT restrictCtx ∧ PolyT (fun q : MQ => (mG q).arcs.length) ∧
      PolyT (fun p : Option ℕ × ℕ × Option ℕ => optMin p.1 p.2.2) := by
  refine ⟨?_, by unfold mG toDig; fun_prop, ?_⟩
  · have h := TMSt_restrictG_polyT (T := fun p : MQ × ℕ => p.1.1.1)
      (f := fun p i => decide (i = p.2) || decide (i ∈ p.1.2)) (by fun_prop) (by fun_prop)
    have h2 : PolyT fun p : MQ × ℕ => (ofDig (restrictG (toDig p.1.1.1)
        ((List.range p.1.1.1.2.2.length).filter fun i => decide (i = p.2) || decide (i ∈ p.1.2)).toFinset),
        p.1.1.2) := prodMk h (by fun_prop)
    refine h2.congr fun p => ?_
    unfold restrictCtx restrictG
    congr 4
    refine List.filter_congr fun i hi => ?_
    simp only [toDig, List.mem_range] at hi
    simp [hi]
  · refine PolyT.congr ?_ fun p => (TMSt_optMin_eq _ _).symm
    fun_prop

/-! ## The lexicographic successor -/

private def TMSt_pr : List ℕ → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | b :: bs, r => (b, r.headD 0) :: TMSt_pr bs r.tail

private theorem TMSt_pr_eq : ∀ (bs r : List ℕ) (k : ℕ), bs.length ≤ k →
    bs.zip (r ++ List.replicate k 0) = TMSt_pr bs r
  | [], _, _, _ => by simp [TMSt_pr]
  | b :: bs, [], k, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have := TMSt_pr_eq bs [] k (by simp at hk; omega)
    simp only [List.nil_append] at this
    simp [TMSt_pr, List.replicate_succ, this]
  | b :: bs, a :: r, k, hk => by
    have := TMSt_pr_eq bs r k (by simp at hk; omega)
    simp [TMSt_pr, this]

private def TMSt_F (e : ℕ × ℕ) (s : List ℕ ⊕ List ℕ) : List ℕ ⊕ List ℕ :=
  s.elim (fun zs => if e.2 < e.1 then Sum.inr ((e.2 + 1) :: zs) else Sum.inl (0 :: zs))
    fun t => Sum.inr (e.2 :: t)

private def TMSt_ofO (bs : List ℕ) : Option (List ℕ) → List ℕ ⊕ List ℕ
  | none => Sum.inl (bs.map fun _ => 0)
  | some t => Sum.inr t

private theorem TMSt_nextBL_fold : ∀ (bs r : List ℕ),
    (TMSt_pr bs r).foldr TMSt_F (Sum.inl []) = TMSt_ofO bs (SC.nextBL bs r)
  | [], _ => rfl
  | b :: bs, r => by
    rw [TMSt_pr, List.foldr_cons, TMSt_nextBL_fold bs r.tail, SC.nextBL]
    cases h : SC.nextBL bs r.tail with
    | none =>
      simp only [TMSt_ofO, TMSt_F, Sum.elim_inl]
      split_ifs <;> rfl
    | some t => rfl

private theorem TMSt_len_succ (a : ℕ) : len (a + 1) ≤ len a + 3 := by
  rw [len_nat, len_nat]
  have : Nat.size (a + 1) ≤ Nat.size a + 1 := by
    rw [Nat.size_le]
    have := Nat.lt_size_self a
    rw [pow_succ]; omega
  omega

theorem TMSt_nextBL_polyT {α : Type} [Enc α] {bs r : α → List ℕ} (hbs : PolyT bs) (hr : PolyT r) :
    PolyT fun x => SC.nextBL (bs x) (r x) := by
  have hl : PolyT fun x => (bs x).zip (r x ++ (bs x).map fun _ => 0) := by fun_prop
  obtain ⟨t, ht, -, hlt⟩ := len_bound hl
  have hF : PolyT fun p : α × (ℕ × ℕ) × (List ℕ ⊕ List ℕ) => TMSt_F p.2.1 p.2.2 := by
    unfold TMSt_F; fun_prop
  have h := foldr_add (l := fun x => (bs x).zip (r x ++ (bs x).map fun _ => 0))
    (a := fun _ => (Sum.inl [] : List ℕ ⊕ List ℕ)) (g := fun _ e s => TMSt_F e s) hl
    (by fun_prop) hF ⟨fun n => t n + 20, ht.add (PB.const 20), fun x c e he => ?_⟩
  · have h2 : PolyT fun x => ((bs x).zip (r x ++ (bs x).map fun _ => 0)).foldr TMSt_F
        (Sum.inl []) |>.elim (fun _ => none) some := sumElim h (by fun_prop) (by fun_prop)
    refine h2.congr fun x => ?_
    rw [List.map_const', TMSt_pr_eq _ _ _ le_rfl, TMSt_nextBL_fold]
    cases SC.nextBL (bs x) (r x) <;> rfl
  · have h1 : len e ≤ t (len x) := (len_le_of_mem he).trans (hlt x)
    obtain ⟨b, a⟩ := e
    have h2 := TMSt_len_succ a
    rw [len_pair] at h1
    have h0 : len (0 : ℕ) = 2 := rfl
    cases c with
    | inl zs =>
      simp only [TMSt_F, Sum.elim_inl]
      split_ifs <;> simp only [len_inl, len_inr, len_cons] <;> omega
    | inr u =>
      simp only [TMSt_F, Sum.elim_inr, len_inr, len_cons]
      omega

/-! ## Bounds, padding, start -/

section Count

variable {α : Type} [Enc α] {T : α → DigT}

private theorem TMSt_arcAt_polyT (hT : PolyT T) {i : α → ℕ} (hi : PolyT i) :
    PolyT fun x => arcAt (toDig (T x)) (i x) := by
  unfold arcAt toDig; fun_prop

private theorem TMSt_outIdx_polyT (hT : PolyT T) {v : α → ℕ} (hv : PolyT v) :
    PolyT fun x => outIdx (toDig (T x)) (v x) := by
  have hr : PolyT fun x => List.range (T x).2.2.length := PolyT.range (Unary.of_length (by fun_prop))
  have ha := TMSt_arcAt_polyT (T := fun y : α × ℕ => T y.1) (i := fun y => y.2) (by fun_prop)
    (by fun_prop)
  unfold outIdx
  exact PolyT.filter (decide_eq (by fun_prop) (by fun_prop)) hr

private theorem TMSt_tDeg_polyT {n : α → ℕ} (hn : PolyT n) : PolyT fun x => tDeg (n x) := by
  have := TMSt_log_polyT hn
  unfold tDeg; fun_prop

private theorem TMSt_highV_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) :
    PolyT fun x => highV (toDig (T x)) := by
  have ho := TMSt_outIdx_polyT (T := fun y : α × ℕ => T y.1) (v := fun y => y.2) (by fun_prop)
    (by fun_prop)
  have hd := TMSt_tDeg_polyT (n := fun y : α × ℕ => (T y.1).1) (by fun_prop)
  unfold highV
  exact PolyT.filter (decide_lt hd (by fun_prop)) (PolyT.range hn)

private theorem TMSt_replicate_polyT {β : Type} [Enc β] {k : α → ℕ} {b : α → β} (hk : Unary k)
    (hb : PolyT b) : PolyT fun x => List.replicate (k x) (b x) := by
  have h : PolyT fun x => (List.replicate (k x) ()).map fun _ => b x := PolyT.map (by fun_prop) hk
  exact h.congr fun x => by simp

private theorem TMSt_cBounds_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) :
    PolyT fun x => cBounds (toDig (T x)) := by
  have hh := TMSt_highV_polyT hT hn
  have ho := TMSt_outIdx_polyT (T := fun y : α × ℕ => T y.1) (v := fun y => y.2) (by fun_prop)
    (by fun_prop)
  have hd := TMEv_tDelta_unary hn
  have hz := TMEv_tZ_unary hn
  unfold cBounds
  simp only [show ∀ t : DigT, (toDig t).n = t.1 from fun _ => rfl]
  exact append (PolyT.map (by fun_prop) hh) (TMSt_replicate_polyT ((hd.mul hz).mul hz) (by fun_prop))

/-- The context with `n` cut to the pad length (equal to it under `nOK`). -/
private def TMSt_cl (x : TC) : DigT := (min x.1.1 x.2.length, x.1.2)

private theorem TMSt_cl_eq (x : TC) (h : nOK x = true) : TMSt_cl x = x.1 := by
  unfold nOK toDig at h
  simp only [decide_eq_true_eq] at h
  unfold TMSt_cl
  rw [min_eq_left h]

private theorem TMSt_cl_polyT {f : α → TC} (hf : PolyT f) : PolyT fun x => TMSt_cl (f x) := by
  unfold TMSt_cl; fun_prop

private theorem TMSt_cl_unary {f : α → TC} (hf : PolyT f) : Unary fun x => (TMSt_cl (f x)).1 :=
  unary_min_length (by fun_prop) (by fun_prop)

private theorem TMSt_nOK_polyT {f : α → TC} (hf : PolyT f) : PolyT fun x => nOK (f x) := by
  unfold nOK toDig; fun_prop

private theorem TMSt_cBoundsS_polyT {f : α → TC} (hf : PolyT f) : PolyT fun x => cBoundsS (f x) := by
  have h := ite' (c := fun x => nOK (f x) = true) (f := fun x => cBounds (toDig (TMSt_cl (f x))))
    (g := fun _ => []) (decide_eq_true (TMSt_nOK_polyT hf))
    (TMSt_cBounds_polyT (TMSt_cl_polyT hf) (TMSt_cl_unary hf)) (const [])
  refine h.congr fun x => ?_
  unfold cBoundsS
  split_ifs with h1
  · rw [TMSt_cl_eq _ h1]
  · rfl

private theorem TMSt_padN_unary {n : α → ℕ} (hn : Unary n) : Unary fun x => padN (n x) := by
  have h2 : PolyT fun x => 2 ^ tDelta (n x) := two_pow (TMEv_tDelta_unary hn)
  refine Unary.of_le (((Unary.const 2).mul hn).add (Unary.const 3)) (by unfold padN; fun_prop)
    fun x => ?_
  have := TMEv_pow_tDelta_le (n x)
  unfold padN; omega

private theorem TMSt_padG_polyT (hT : PolyT T) (hn : Unary fun x => (T x).1) :
    PolyT fun x => ofDig (padG (toDig (T x))) := by
  have hp := TMSt_padN_unary hn
  have hp1 : PolyT fun x => padN (T x).1 := hp.poly
  have hs : Unary fun x => padN (T x).1 - (T x).1 :=
    Unary.of_le hp (sub hp1 hn.poly) fun _ => Nat.sub_le _ _
  have hr : PolyT fun x => List.range (padN (T x).1 - (T x).1) := PolyT.range hs
  have hp2 : PolyT fun y : α × (ℕ × ℕ × ℕ) => padN (T y.1).1 :=
    hp1.comp (g := fun y : α × (ℕ × ℕ × ℕ) => y.1) (by fun_prop)
  have hp3 : PolyT fun y : α × ℕ => padN (T y.1).1 :=
    hp1.comp (g := fun y : α × ℕ => y.1) (by fun_prop)
  simp only [padG, ofDig, toDig]
  refine prodMk hp1 (prodMk (by fun_prop) (append (PolyT.map ?_ (by fun_prop)) (PolyT.map ?_ hr)))
  · refine prodMk (ite' (decide_and (decide_eq (by fun_prop) (by fun_prop))
      (decide_lt (by fun_prop) hp2)) (sub hp2 (const 1)) (by fun_prop)) (by fun_prop)
  · refine prodMk (ite' (decide_eq (by fun_prop) (by fun_prop)) (const 0) (by fun_prop))
      (by fun_prop)

theorem TMSt_cStart_polyT : PolyT cStart := by
  have hP : PolyT fun x : TC => ofDig (padG (toDig (TMSt_cl x))) :=
    TMSt_padG_polyT (TMSt_cl_polyT (f := fun x => x) (by fun_prop))
      (TMSt_cl_unary (f := fun x => x) (by fun_prop))
  have hB : PolyT fun x : TC => cBoundsS (ofDig (padG (toDig (TMSt_cl x))), x.2) :=
    TMSt_cBoundsS_polyT (by fun_prop)
  have h := ite' (c := fun x : TC => nOK x = true)
    (f := fun x => some ((ofDig (padG (toDig (TMSt_cl x))), x.2),
      (cBoundsS (ofDig (padG (toDig (TMSt_cl x))), x.2)).map fun _ => 0)) (g := fun _ => none)
    (decide_eq_true (TMSt_nOK_polyT (f := fun x => x) (by fun_prop))) (by fun_prop) (const none)
  refine h.congr fun x => ?_
  unfold cStart
  split_ifs with h1
  · rw [TMSt_cl_eq _ h1]
  · rfl

theorem TMSt_cNext_polyT : PolyT cNext := by
  have hB : PolyT fun s : CSt => cBoundsS s.1 := TMSt_cBoundsS_polyT (by fun_prop)
  have hN : PolyT fun s : CSt => SC.nextBL (cBoundsS s.1) s.2 := TMSt_nextBL_polyT hB (by fun_prop)
  unfold cNext
  fun_prop

private theorem TMSt_tDelta_le_size (n : ℕ) : tDelta n ≤ (Nat.bits n).length + 1 := by
  unfold tDelta
  rw [Nat.size_eq_bits_len]
  have h1 : Nat.clog 2 (n - 1) ≤ Nat.size (n - 1) :=
    Nat.clog_le_of_le_pow (Nat.lt_size_self _).le
  have h2 : Nat.size (n - 1) ≤ Nat.size n := Nat.size_le_size (Nat.sub_le _ _)
  omega

theorem TMSt_cZero_polyT : PolyT cZero := by
  have hd : Unary fun x : TC => tDelta x.1.1 :=
    Unary.of_le ((Unary.of_length (bits (f := fun x : TC => x.1.1) (by fun_prop))).add
      (Unary.const 1)) (by unfold tDelta; exact max' (const 1) (TMEv_clog_polyT (by fun_prop)))
      fun x => TMSt_tDelta_le_size _
  have hp : PolyT fun x : TC => padN x.1.1 := by
    have := two_pow hd
    unfold padN; fun_prop
  unfold cZero
  fun_prop

end Count

/-! ## Branch digraph, guess, `cOK`, instance -/

private theorem TMSt_sum_range (z : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ Finset.range z, f p = ((List.range z).map f).sum := by
  induction z with
  | zero => simp
  | succ z ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem TMSt_grpCard (n z h : ℕ) :
    grpCard n z h = ((List.range n).filter fun v => decide (v % z = h)).length := by
  unfold grpCard
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  simp

/-- `GuessOK` with lists (the exponent cut at `δ`). -/
private def TMSt_GB (n δ z : ℕ) (r : List ℕ) : Bool :=
  (List.range δ).all fun ℓ =>
    decide (((List.range z).map fun p => ((List.range z).map fun q => rAt z r ℓ p q).sum).sum =
      2 ^ min ℓ δ) &&
    (List.range z).all fun h => decide (((List.range z).map fun p => ((List.range z).map fun q =>
      if p = h ∨ q = h then rAt z r ℓ p q else 0).sum).sum ≤
        ((List.range n).filter fun v => decide (v % z = h)).length)

private theorem TMSt_GB_eq (n δ z : ℕ) (r : List ℕ) : decide (GuessOK n δ z r) = TMSt_GB n δ z r := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, GuessOK, TMSt_GB, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, TMSt_sum_range, TMSt_grpCard]
  constructor
  · intro h ℓ hℓ
    rw [min_eq_left hℓ.le]
    exact ⟨(h ℓ hℓ).1, fun k hk => (h ℓ hℓ).2 k hk⟩
  · intro h ℓ hℓ
    have := h ℓ hℓ
    rw [min_eq_left hℓ.le] at this
    exact ⟨this.1, fun k hk => this.2 k hk⟩

private theorem TMSt_GB_polyT {α : Type} [Enc α] {n δ z : α → ℕ} {r : α → List ℕ} (hn : Unary n)
    (hδ : Unary δ) (hz : Unary z) (hr : PolyT r) : PolyT fun x => TMSt_GB (n x) (δ x) (z x) (r x) := by
  have hz0 : PolyT fun x => List.range (z x) := PolyT.range hz
  have hz1 : PolyT fun y : α × ℕ => List.range (z y.1) :=
    PolyT.range (hz.comp (h := fun y : α × ℕ => y.1) (by fun_prop))
  have hz2 : PolyT fun y : (α × ℕ) × ℕ => List.range (z y.1.1) :=
    PolyT.range (hz.comp (h := fun y : (α × ℕ) × ℕ => y.1.1) (by fun_prop))
  have hz3 : PolyT fun y : ((α × ℕ) × ℕ) × ℕ => List.range (z y.1.1.1) :=
    PolyT.range (hz.comp (h := fun y : ((α × ℕ) × ℕ) × ℕ => y.1.1.1) (by fun_prop))
  have hn2 : PolyT fun y : (α × ℕ) × ℕ => List.range (n y.1.1) :=
    PolyT.range (hn.comp (h := fun y : (α × ℕ) × ℕ => y.1.1) (by fun_prop))
  have hpow : PolyT fun y : α × ℕ => 2 ^ min y.2 (δ y.1) :=
    two_pow (Unary.of_le (hδ.comp (h := fun y : α × ℕ => y.1) (by fun_prop))
      (min' (by fun_prop) (hδ.poly.comp (g := fun y : α × ℕ => y.1) (by fun_prop)))
      fun _ => min_le_right _ _)
  have hzp := hz.poly
  have hRa : PolyT fun y : ((α × ℕ) × ℕ) × ℕ => rAt (z y.1.1.1) (r y.1.1.1) y.1.1.2 y.1.2 y.2 :=
    TMEv_rAt_polyT (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hRb : PolyT fun y : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      rAt (z y.1.1.1.1) (r y.1.1.1.1) y.1.1.1.2 y.1.2 y.2 :=
    TMEv_rAt_polyT (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hz4 : PolyT fun y : (((α × ℕ) × ℕ) × ℕ) => List.range (z y.1.1.1) := hz3
  unfold TMSt_GB
  refine PolyT.all (and' (decide_eq (sum (PolyT.map (sum (PolyT.map hRa hz2)) hz1)) hpow) ?_) (PolyT.range hδ)
  refine PolyT.all (decide_le (sum (PolyT.map (sum (PolyT.map ?_ hz3)) hz2)) ?_) hz1
  · exact ite' (decide_or (decide_eq (by fun_prop) (by fun_prop)) (decide_eq (by fun_prop)
      (by fun_prop))) hRb (const 0)
  · exact PolyT.length (PolyT.filter (decide_eq (mod (by fun_prop)
      (hzp.comp (g := fun y : ((α × ℕ) × ℕ) × ℕ => y.1.1.1) (by fun_prop))) (by fun_prop)) hn2)

private theorem TMSt_toDig_ofDig (G : Digraph) : toDig (ofDig G) = G := by cases G; rfl

private theorem TMSt_restrict2 {α : Type} [Enc α] {T : α → DigT} {A : α → Finset ℕ}
    {f : α → ℕ → Bool} (hT : PolyT T) (hf : PolyT fun p : α × ℕ => f p.1 p.2)
    (hA : ∀ x i, i < (T x).2.2.length → decide (i ∈ A x) = f x i) :
    PolyT fun x => ofDig (restrictG (toDig (T x)) (A x)) := by
  have hr : PolyT fun x => List.range (T x).2.2.length := PolyT.range (Unary.of_length (by fun_prop))
  have h : PolyT fun x => ((T x).1, (T x).2.1, ((List.range (T x).2.2.length).filter fun i => f x i).map
      fun i => (T x).2.2.getD i (0, 0, 0)) := by fun_prop
  refine h.congr fun x => ?_
  unfold ofDig restrictG toDig
  simp only [Prod.mk.injEq, true_and]
  congr 1
  exact (List.filter_congr fun i hi => hA x i (List.mem_range.1 hi)).symm

private theorem TMSt_mem_branchSet (P : Digraph) (c : List ℕ) (i : ℕ) (hi : i < P.arcs.length) :
    decide (i ∈ branchSet P c) = (decide ((arcAt P i).1 ∉ highV P) ||
      ((highV P).zip c).any fun p => decide ((outIdx P p.1).getD p.2 0 = i)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp [branchSet, hi]

/-- The branch digraph as a tuple. -/
private def TMSt_cGT (s : CSt) : DigT :=
  if nOK s.1 then
    ofDig (restrictG (toDig s.1.1) (branchSet (toDig s.1.1) (s.2.take (highV (toDig s.1.1)).length)))
  else (0, 0, [])

private theorem TMSt_cGraph_eq (s : CSt) : cGraph s = toDig (TMSt_cGT s) := by
  unfold cGraph TMSt_cGT
  split_ifs
  · rw [TMSt_toDig_ofDig]
  · rfl

private theorem TMSt_cGT_polyT : PolyT TMSt_cGT := by
  have hT : PolyT fun s : CSt => TMSt_cl s.1 := TMSt_cl_polyT (by fun_prop)
  have hn : Unary fun s : CSt => (TMSt_cl s.1).1 := TMSt_cl_unary (by fun_prop)
  have hT1 : PolyT fun y : CSt × ℕ => TMSt_cl y.1.1 := TMSt_cl_polyT (by fun_prop)
  have hn1 : Unary fun y : CSt × ℕ => (TMSt_cl y.1.1).1 := TMSt_cl_unary (by fun_prop)
  have hH1 := TMSt_highV_polyT hT1 hn1
  have hA1 := TMSt_arcAt_polyT (T := fun y : CSt × ℕ => TMSt_cl y.1.1) (i := fun y => y.2) hT1
    (by fun_prop)
  have hO := TMSt_outIdx_polyT (T := fun y : (CSt × ℕ) × (ℕ × ℕ) => TMSt_cl y.1.1.1)
    (v := fun y => y.2.1) (TMSt_cl_polyT (f := fun y : (CSt × ℕ) × (ℕ × ℕ) => y.1.1.1) (by fun_prop))
    (by fun_prop)
  have hf : PolyT fun y : CSt × ℕ =>
      (decide ((arcAt (toDig (TMSt_cl y.1.1)) y.2).1 ∉ highV (toDig (TMSt_cl y.1.1))) ||
      ((highV (toDig (TMSt_cl y.1.1))).zip (y.1.2.take (highV (toDig (TMSt_cl y.1.1))).length)).any
        fun p => decide ((outIdx (toDig (TMSt_cl y.1.1)) p.1).getD p.2 0 = y.2)) := by
    refine or' (decide_not (decide_mem (by fun_prop) hH1)) (PolyT.any ?_ (by fun_prop))
    exact decide_eq (PolyT.getD hO (by fun_prop) (const 0)) (by fun_prop)
  have hR := TMSt_restrict2 (T := fun s : CSt => TMSt_cl s.1)
    (A := fun s => branchSet (toDig (TMSt_cl s.1)) (s.2.take (highV (toDig (TMSt_cl s.1))).length))
    hT hf fun s i hi => TMSt_mem_branchSet _ _ _ hi
  have h := ite' (c := fun s : CSt => nOK s.1 = true) (f := fun s => ofDig (restrictG
      (toDig (TMSt_cl s.1)) (branchSet (toDig (TMSt_cl s.1))
        (s.2.take (highV (toDig (TMSt_cl s.1))).length)))) (g := fun _ => ((0, 0, []) : DigT))
    (decide_eq_true (TMSt_nOK_polyT (by fun_prop))) hR (const _)
  refine h.congr fun s => ?_
  unfold TMSt_cGT
  split_ifs with h1
  · rw [TMSt_cl_eq _ h1]
  · rfl

private theorem TMSt_cGuess_polyT : PolyT cGuess := by
  have hn : Unary fun s : CSt => (TMSt_cl s.1).1 := TMSt_cl_unary (by fun_prop)
  have hH := TMSt_highV_polyT (TMSt_cl_polyT (f := fun s : CSt => s.1) (by fun_prop)) hn
  have h := ite' (c := fun s : CSt => nOK s.1 = true)
    (f := fun s => s.2.drop (highV (toDig (TMSt_cl s.1))).length) (g := fun _ => [])
    (decide_eq_true (TMSt_nOK_polyT (by fun_prop))) (by fun_prop) (const [])
  refine h.congr fun s => ?_
  unfold cGuess
  split_ifs with h1
  · rw [TMSt_cl_eq _ h1]
  · rfl

private theorem TMSt_cOK_polyT : PolyT cOK := by
  have hT : PolyT fun s : CSt => TMSt_cl s.1 := TMSt_cl_polyT (by fun_prop)
  have hn : Unary fun s : CSt => (TMSt_cl s.1).1 := TMSt_cl_unary (by fun_prop)
  have hG := TMSt_cGT_polyT
  have hB : PolyT fun s : CSt => TMSt_GB (TMSt_cl s.1).1 (tDelta (TMSt_cl s.1).1)
      (tZ (TMSt_cl s.1).1) (cGuess s) :=
    TMSt_GB_polyT hn (TMEv_tDelta_unary hn) (TMEv_tZ_unary hn) TMSt_cGuess_polyT
  have h := ite' (c := fun s : CSt => nOK s.1 = true)
    (f := fun s => decide ((TMSt_cGT s).1 ≤ (TMSt_cGT s).2.2.length) && TMSt_GB (TMSt_cl s.1).1
      (tDelta (TMSt_cl s.1).1) (tZ (TMSt_cl s.1).1) (cGuess s)) (g := fun _ => false)
    (decide_eq_true (TMSt_nOK_polyT (by fun_prop))) (and' (decide_le (by fun_prop) (by fun_prop)) hB)
    (const false)
  refine h.congr fun s => ?_
  unfold cOK
  split_ifs with h1
  · rw [TMSt_cl_eq _ h1, Bool.decide_and, TMSt_GB_eq, TMSt_cGraph_eq]
    rfl
  · rfl

private theorem TMSt_cOK_le (s : CSt) (h : cOK s = true) : (cGraph s).n ≤ (cGraph s).arcs.length := by
  unfold cOK at h
  split_ifs at h
  · simp only [decide_eq_true_eq] at h
    exact h.1

private theorem TMSt_nats_polyT {α : Type} [Enc α] {T : α → DigT} (hT : PolyT T) :
    PolyT fun x => (toDig (T x)).nats := by
  unfold Digraph.nats toDig
  fun_prop

private theorem TMSt_cInst_polyT : PolyT cInst := by
  -- the branch digraph with `n` cut to the number of arcs (equal to it under `cOK`)
  have hQ : PolyT fun s : CSt => ((min (TMSt_cGT s).1 (TMSt_cGT s).2.2.length, (TMSt_cGT s).2.1,
      (TMSt_cGT s).2.2) : DigT) := by
    have := TMSt_cGT_polyT; fun_prop
  have hn : Unary fun s : CSt => min (TMSt_cGT s).1 (TMSt_cGT s).2.2.length :=
    unary_min_length (by have := TMSt_cGT_polyT; fun_prop) (by have := TMSt_cGT_polyT; fun_prop)
  have hr := TMSt_cGuess_polyT
  have hS := TMEv_tScope_polyT (T := fun y : CSt × ℕ => ((min (TMSt_cGT y.1).1
      (TMSt_cGT y.1).2.2.length, (TMSt_cGT y.1).2.1, (TMSt_cGT y.1).2.2) : DigT))
    (R := fun y => cGuess y.1) (h := fun y => y.2)
    (hQ.comp (g := fun y : CSt × ℕ => y.1) (by fun_prop))
    (hn.comp (h := fun y : CSt × ℕ => y.1) (by fun_prop))
    (hr.comp (g := fun y : CSt × ℕ => y.1) (by fun_prop)) (by fun_prop)
  have hNv := TMEv_tNv_unary hQ hn hr
  have hz := TMEv_tZ_unary hn
  have hB : PolyT fun s : CSt => tBCspP (toDig ((min (TMSt_cGT s).1 (TMSt_cGT s).2.2.length,
      (TMSt_cGT s).2.1, (TMSt_cGT s).2.2) : DigT)) s.1.2 (cGuess s) := by
    unfold tBCspP
    refine prodMk (append (TMSt_nats_polyT hQ) hr) (prodMk (TMSt_replicate_polyT hNv (const 2))
      (prodMk (PolyT.map hS (PolyT.range hz)) ?_))
    simp only [toDig]
    exact take (mul hn.poly (by have := TMSt_cGT_polyT; fun_prop)) (by fun_prop)
  have h := ite' (c := fun s : CSt => cOK s = true) (f := fun s => tBCspP (toDig ((min
      (TMSt_cGT s).1 (TMSt_cGT s).2.2.length, (TMSt_cGT s).2.1, (TMSt_cGT s).2.2) : DigT))
      s.1.2 (cGuess s)) (g := fun _ => (([], [], [], []) : BCsp))
    (decide_eq_true TMSt_cOK_polyT) hB (const _)
  refine h.congr fun s => ?_
  unfold cInst
  split_ifs with h1
  · have h2 := TMSt_cOK_le s h1
    rw [TMSt_cGraph_eq] at h2 ⊢
    simp only [toDig] at h2 ⊢
    rw [min_eq_left h2]
  · rfl

theorem count_steps_polyT :
    PolyT cStart ∧ PolyT cNext ∧ PolyT cZero ∧
      PolyT (fun s : CSt => (if cOK s then Sum.inl s else Sum.inr s : CSt ⊕ CSt)) ∧
      PolyT cInst ∧
      PolyT (fun p : List ℕ × CSt × List ℕ => vecAdd p.1 p.2.2) ∧
      PolyT (fun p : TC × List ℕ => p.2.take (p.1.1.1 * p.1.1.2.1 + 1)) := by
  refine ⟨TMSt_cStart_polyT, TMSt_cNext_polyT, TMSt_cZero_polyT, ?_, TMSt_cInst_polyT, ?_,
    by fun_prop⟩
  · exact ite' (decide_eq_true TMSt_cOK_polyT) (by fun_prop) (by fun_prop)
  · exact vecAdd_polyT.comp (g := fun p : List ℕ × CSt × List ℕ => (p.1, p.2.2)) (by fun_prop)

/-! ## The membership machine: sorting and the sets of a linkage -/

private theorem TMSt_oi_polyT :
    PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p; rw [List.orderedInsert_eq_take_drop]; simp

private theorem TMSt_len_oi (c : List ℕ) (a : ℕ) :
    len (c.orderedInsert (· ≤ ·) a) = len (a :: c) := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) a c).map _).sum_eq]

private theorem TMSt_isort_eq (l : List ℕ) :
    l.insertionSort (· ≤ ·) = l.reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons a l ih => simp [ih]

private theorem TMSt_isort_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).insertionSort (· ≤ ·) := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
    refine PolyT.foldl_add (g := fun _ (c : List ℕ) (a : ℕ) => c.orderedInsert (· ≤ ·) a)
      (by fun_prop) (by fun_prop) ?_ ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    · exact PolyT.comp (g := fun p : α × List ℕ × ℕ => (p.2.1, p.2.2)) TMSt_oi_polyT (by fun_prop)
    intro x c e he
    rw [List.mem_reverse] at he
    have := (len_le_of_mem he).trans (hls x)
    rw [TMSt_len_oi, len_cons]
    dsimp only
    omega
  exact h.congr fun x => (TMSt_isort_eq _).symm

/-- Sorted, without repetitions. -/
private def TMSt_srt (l : List ℕ) : List ℕ := l.dedup.insertionSort (· ≤ ·)

private theorem TMSt_srt_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => TMSt_srt (l x) := by
  unfold TMSt_srt
  exact TMSt_isort_polyT (by fun_prop)

private theorem TMSt_srt_pw (l : List ℕ) : (TMSt_srt l).Pairwise (· < ·) := by
  have h1 := List.pairwise_insertionSort (· ≤ ·) l.dedup
  have h2 : (TMSt_srt l).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem TMSt_mem_srt {l : List ℕ} {a : ℕ} : a ∈ TMSt_srt l ↔ a ∈ l := by
  unfold TMSt_srt
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_dedup]

private theorem TMSt_sort_eq_srt (s : Finset ℕ) (l : List ℕ) (h : ∀ a, a ∈ s ↔ a ∈ l) :
    s.sort (· ≤ ·) = TMSt_srt l := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (TMSt_srt_pw l) fun a => ?_
  · exact ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s _)).imp
      fun h => lt_of_le_of_ne h.1 h.2
  · rw [Finset.mem_sort, TMSt_mem_srt, h]

private theorem TMSt_sortL (l : List ℕ) : sortL l.toFinset = TMSt_srt l :=
  TMSt_sort_eq_srt _ _ fun _ => List.mem_toFinset

private theorem TMSt_fin_eq (l l' : List ℕ) : (l.toFinset = l'.toFinset) ↔ TMSt_srt l = TMSt_srt l' := by
  constructor
  · intro h; rw [← TMSt_sortL, ← TMSt_sortL, h]
  · intro h; ext a; rw [List.mem_toFinset, List.mem_toFinset, ← TMSt_mem_srt, h, TMSt_mem_srt]

private theorem TMSt_setWt (w : ℕ → ℕ) (l : List ℕ) :
    setWt w l.toFinset = (l.dedup.map w).sum := by
  unfold setWt
  rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup l)]

private theorem TMSt_sup {β : Type} [DecidableEq β] (l : List β) (f : β → ℕ) :
    (l.toFinset).sup f = (l.map f).foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Tails, heads and the sets `X`, `I`, `Y` of a list of arcs. -/
private def TMSt_tl (G : Digraph) (L : List ℕ) : List ℕ := L.map fun i => (arcAt G i).1
private def TMSt_hd (G : Digraph) (L : List ℕ) : List ℕ := L.map fun i => (arcAt G i).2
private def TMSt_X (G : Digraph) (L : List ℕ) : List ℕ :=
  (TMSt_tl G L).filter fun v => decide (v ∉ TMSt_hd G L)
private def TMSt_I (G : Digraph) (L : List ℕ) : List ℕ :=
  (TMSt_tl G L).filter fun v => decide (v ∈ TMSt_hd G L)
private def TMSt_Y (G : Digraph) (L : List ℕ) : List ℕ :=
  (TMSt_hd G L).filter fun v => decide (v ∉ TMSt_tl G L)

private theorem TMSt_lkX (G : Digraph) (L : List ℕ) : lkX G L.toFinset = (TMSt_X G L).toFinset := by
  ext v; simp [lkX, tailsOf, headsOf, TMSt_X, TMSt_tl, TMSt_hd]

private theorem TMSt_lkI (G : Digraph) (L : List ℕ) : lkI G L.toFinset = (TMSt_I G L).toFinset := by
  ext v; simp [lkI, tailsOf, headsOf, TMSt_I, TMSt_tl, TMSt_hd]

private theorem TMSt_lkY (G : Digraph) (L : List ℕ) : lkY G L.toFinset = (TMSt_Y G L).toFinset := by
  ext v; simp [lkY, tailsOf, headsOf, TMSt_Y, TMSt_tl, TMSt_hd]

private theorem TMSt_verts (G : Digraph) (L : List ℕ) :
    vertsOf G L.toFinset = (TMSt_tl G L ++ TMSt_hd G L).toFinset := by
  ext v; simp [vertsOf, tailsOf, headsOf, TMSt_tl, TMSt_hd]

/-! ## The linkage test -/

private theorem TMSt_iter_foldl {β : Type} (f : β → β) : ∀ (k : ℕ) (a : β),
    f^[k] a = (List.range k).foldl (fun b _ => f b) a
  | 0, _ => rfl
  | k + 1, a => by
    rw [Function.iterate_succ_apply', List.range_succ, List.foldl_append, ← TMSt_iter_foldl f k a]
    rfl

/-- The next arc, with lists. -/
private def TMSt_nA (G : Digraph) (L : List ℕ) (i : ℕ) : Option ℕ :=
  (TMSt_srt L).find? fun j => (arcAt G j).1 = (arcAt G i).2

private def TMSt_walk (G : Digraph) (L : List ℕ) (i : ℕ) : Option ℕ :=
  (List.range L.dedup.length).foldl (fun o _ => o.bind (TMSt_nA G L)) (some i)

private abbrev TMSt_LP (G : Digraph) (L : List ℕ) : Prop :=
  (∀ i ∈ L, i < G.arcs.length) ∧ (∀ i ∈ L, ∀ j ∈ L, (arcAt G i).1 = (arcAt G j).1 → i = j) ∧
    (∀ i ∈ L, ∀ j ∈ L, (arcAt G i).2 = (arcAt G j).2 → i = j) ∧ ∀ i ∈ L, TMSt_walk G L i = none

private theorem TMSt_isLinkB_eq (G : Digraph) (L : List ℕ) :
    isLinkB G L.toFinset = decide (TMSt_LP G L) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, isLinkB, decide_eq_true_eq]
  have e : ∀ i, (fun o : Option ℕ => o.bind (nextArc G L.toFinset))^[L.toFinset.card] (some i) =
      TMSt_walk G L i := by
    intro i
    have e2 : nextArc G L.toFinset = TMSt_nA G L := by
      funext j; unfold nextArc TMSt_nA; rw [TMSt_sortL]
    rw [TMSt_iter_foldl, List.card_toFinset, e2]
    rfl
  simp only [Finset.subset_iff, List.mem_toFinset, Finset.mem_range, e, TMSt_LP]

private theorem TMSt_walk_polyT {α : Type} [Enc α] {T : α → DigT} {L : α → List ℕ} {i : α → ℕ}
    (hT : PolyT T) (hL : PolyT L) (hi : PolyT i) :
    PolyT fun x => TMSt_walk (toDig (T x)) (L x) (i x) := by
  have hS : PolyT fun x => TMSt_srt (L x) := TMSt_srt_polyT hL
  obtain ⟨b, hb, -, hlb⟩ := len_bound hS
  have hA : PolyT fun y : α × ℕ => arcAt (toDig (T y.1)) y.2 := TMSt_arcAt_polyT (by fun_prop) (by fun_prop)
  have hA2 : PolyT fun y : (α × ℕ) × ℕ => arcAt (toDig (T y.1.1)) y.2 :=
    TMSt_arcAt_polyT (by fun_prop) (by fun_prop)
  have hA3 : PolyT fun y : (α × ℕ) × ℕ => arcAt (toDig (T y.1.1)) y.1.2 :=
    TMSt_arcAt_polyT (by fun_prop) (by fun_prop)
  have hN : PolyT fun y : α × ℕ => TMSt_nA (toDig (T y.1)) (L y.1) y.2 := by
    unfold TMSt_nA
    exact PolyT.find? (decide_eq (by fun_prop) (by fun_prop))
      (hS.comp (g := fun y : α × ℕ => y.1) (by fun_prop))
  have hN2 : PolyT fun y : (α × Option ℕ × ℕ) × ℕ => TMSt_nA (toDig (T y.1.1)) (L y.1.1) y.2 :=
    hN.comp (g := fun y : (α × Option ℕ × ℕ) × ℕ => (y.1.1, y.2)) (by fun_prop)
  unfold TMSt_walk
  refine foldl_add (l := fun x => List.range (L x).dedup.length) (a := fun x => some (i x))
    (g := fun x o _ => o.bind (TMSt_nA (toDig (T x)) (L x)))
    (PolyT.range (Unary.of_length (by fun_prop))) (by fun_prop)
    (optionBind hN2 (by fun_prop)) ⟨fun n => b n + 4, hb.add (PB.const 4), fun x o e _ => ?_⟩
  cases o with
  | none => simp [len_none]
  | some v =>
    simp only [Option.bind_some]
    cases h : TMSt_nA (toDig (T x)) (L x) v with
    | none => simp only [len_none]; omega
    | some j =>
      have hj := List.mem_of_find?_eq_some h
      have := (len_le_of_mem hj).trans (hlb x)
      rw [len_some]; omega

private theorem TMSt_LP_polyT {α : Type} [Enc α] {T : α → DigT} {L : α → List ℕ}
    (hT : PolyT T) (hL : PolyT L) : PolyT fun x => decide (TMSt_LP (toDig (T x)) (L x)) := by
  have hA : PolyT fun y : (α × ℕ) × ℕ => arcAt (toDig (T y.1.1)) y.2 :=
    TMSt_arcAt_polyT (by fun_prop) (by fun_prop)
  have hA2 : PolyT fun y : (α × ℕ) × ℕ => arcAt (toDig (T y.1.1)) y.1.2 :=
    TMSt_arcAt_polyT (by fun_prop) (by fun_prop)
  have hW := TMSt_walk_polyT (T := fun y : α × ℕ => T y.1) (L := fun y => L y.1) (i := fun y => y.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  unfold TMSt_LP
  refine decide_and (TMEv_dforall hL (decide_lt (by fun_prop) (by unfold toDig; fun_prop)))
    (decide_and ?_ (decide_and ?_ (TMEv_dforall hL (decide_eq hW (const none)))))
  · exact TMEv_dforall hL (TMEv_dforall (by fun_prop) (TMEv_decide_imp
      (decide_eq (by fun_prop) (by fun_prop)) (decide_eq (by fun_prop) (by fun_prop))))
  · exact TMEv_dforall hL (TMEv_dforall (by fun_prop) (TMEv_decide_imp
      (decide_eq (by fun_prop) (by fun_prop)) (decide_eq (by fun_prop) (by fun_prop))))

/-! ## Permutations by unranking -/

private theorem TMSt_len_sub {β : Type} [Enc β] {l l' : List β} (h : l.Sublist l') : len l ≤ len l' := by
  rw [len_list, len_list]
  have := (h.map fun a : β => len a + 2).sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

private def TMSt_pStep (K Mx : ℕ) (s : List ℕ × ℕ × List ℕ) (i : ℕ) : List ℕ × ℕ × List ℕ :=
  (s.1.eraseIdx (s.2.1 / (min i K).factorial), s.2.1 % (min i K).factorial,
    s.2.2 ++ [min (s.1.getD (s.2.1 / (min i K).factorial) 0) Mx])

private theorem TMSt_pFold (K Mx : ℕ) : ∀ k (L : List ℕ) j acc, k ≤ K → (∀ a ∈ L, a ≤ Mx) →
    ((List.range k).reverse.foldl (TMSt_pStep K Mx) (L, j, acc)).2.2 = acc ++ permUnrank k L j
  | 0, _, _, _, _, _ => by simp [permUnrank]
  | k + 1, L, j, acc, hk, hL => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have hm : min k K = k := min_eq_left (by omega)
    have hg : min (L.getD (j / k.factorial) 0) Mx = L.getD (j / k.factorial) 0 := by
      refine min_eq_left ?_
      rw [List.getD_eq_getElem?_getD]
      cases h : L[j / k.factorial]? with
      | none => simp
      | some a => exact hL a (List.mem_of_getElem? h)
    have e : TMSt_pStep K Mx (L, j, acc) k = (L.eraseIdx (j / k.factorial), j % k.factorial,
        acc ++ [L.getD (j / k.factorial) 0]) := by
      simp only [TMSt_pStep, hm, hg]
    rw [e, TMSt_pFold K Mx k _ _ _ (by omega)
      (fun a ha => hL a ((List.eraseIdx_sublist _ _).subset ha)), permUnrank]
    simp

private theorem TMSt_permUnrank_polyT {α : Type} [Enc α] {k : α → ℕ} {L : α → List ℕ} {j : α → ℕ}
    (hk : Unary k) (hL : PolyT L) (hj : PolyT j) : PolyT fun x => permUnrank (k x) (L x) (j x) := by
  obtain ⟨b, hb, -, hlb⟩ := len_bound (f := fun x => (L x).sum) (by fun_prop)
  have hf : PolyT fun y : α × (List ℕ × ℕ × List ℕ) × ℕ => (min y.2.2 (k y.1)).factorial :=
    RingCSP.Unif.polyT_factorial (Unary.of_le (hk.comp (h := fun y : α × (List ℕ × ℕ × List ℕ) × ℕ =>
      y.1) (by fun_prop)) (min' (by fun_prop) (hk.poly.comp (g := fun y : α × (List ℕ × ℕ × List ℕ) × ℕ =>
        y.1) (by fun_prop))) fun _ => min_le_right _ _)
  have hstep : PolyT fun y : α × (List ℕ × ℕ × List ℕ) × ℕ =>
      TMSt_pStep (k y.1) (L y.1).sum y.2.1 y.2.2 := by
    unfold TMSt_pStep
    simp only [List.eraseIdx_eq_take_drop_succ]
    have ha : PolyT fun y : α × (List ℕ × ℕ × List ℕ) × ℕ => y.2.1.2.1 / (min y.2.2 (k y.1)).factorial :=
      div (by fun_prop) hf
    have hS : PolyT fun y : α × (List ℕ × ℕ × List ℕ) × ℕ => (L y.1).sum :=
      sum (hL.comp (g := fun y : α × (List ℕ × ℕ × List ℕ) × ℕ => y.1) (by fun_prop))
    exact prodMk (append (take ha (by fun_prop)) (drop (add ha (const 1)) (by fun_prop)))
      (prodMk (mod (by fun_prop) hf) (append (by fun_prop) (cons' (min' (PolyT.getD (by fun_prop)
        ha (const 0)) hS) (const []))))
  have h := foldl_add (l := fun x => (List.range (k x)).reverse)
    (a := fun x => (L x, j x, ([] : List ℕ))) (g := fun x s i => TMSt_pStep (k x) (L x).sum s i)
    (PolyT.reverse (PolyT.range hk)) (by fun_prop) hstep
    ⟨fun n => b n + 8, hb.add (PB.const 8), fun x s i _ => ?_⟩
  · refine (PolyT.snd (PolyT.snd h)).congr fun x => ?_
    rw [TMSt_pFold (k x) (L x).sum (k x) (L x) (j x) [] le_rfl fun a ha => List.le_sum_of_mem ha]
    rfl
  · obtain ⟨L', j', acc⟩ := s
    have h1 : len (L'.eraseIdx (j' / (min i (k x)).factorial)) ≤ len L' :=
      TMSt_len_sub (List.eraseIdx_sublist _ _)
    have h2 : len (j' % (min i (k x)).factorial) ≤ len j' := len_nat_mono (Nat.mod_le _ _)
    have h3 : len (min (L'.getD (j' / (min i (k x)).factorial) 0) (L x).sum) ≤ b (len x) :=
      (len_nat_mono (min_le_right _ _)).trans (hlb x)
    have h4 := len_append acc [min (L'.getD (j' / (min i (k x)).factorial) 0) (L x).sum]
    simp only [TMSt_pStep, len_pair, len_cons, len_nil] at *
    omega

/-! ## Perfect matchings, compatibility, eligibility -/

private abbrev TMSt_PMP (Xl Yl : List ℕ) (Ml : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ Ml, p.1 ∈ Yl ∧ p.2 ∈ Xl) ∧ (∀ y ∈ Yl, (Ml.filter fun p => decide (p.1 = y)).dedup.length = 1) ∧
    ∀ x ∈ Xl, (Ml.filter fun p => decide (p.2 = x)).dedup.length = 1

private theorem TMSt_isPM (Xl Yl : List ℕ) (Ml : List (ℕ × ℕ)) :
    IsPM Xl.toFinset Yl.toFinset Ml.toFinset ↔ TMSt_PMP Xl Yl Ml := by
  have e : ∀ P : ℕ × ℕ → Prop, ∀ [DecidablePred P], (Ml.toFinset.filter P).card =
      (Ml.filter fun p => decide (P p)).dedup.length := by
    intro P _
    rw [← List.card_toFinset, List.toFinset_filter]
    simp
  simp only [IsPM, Finset.subset_iff, Finset.mem_product, List.mem_toFinset, e]

/-- The successor map with lists. -/
private def TMSt_succ (G : Digraph) (L : List ℕ) (Ml : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if (L.filter fun i => decide ((arcAt G i).1 = v)).isEmpty then
    ((Ml.filter fun p => decide (p.1 = v)).map Prod.snd).foldr max 0
  else ((L.filter fun i => decide ((arcAt G i).1 = v)).map fun i => (arcAt G i).2).foldr max 0

private theorem TMSt_lkSucc (G : Digraph) (L : List ℕ) (Ml : List (ℕ × ℕ)) :
    lkSucc G L.toFinset Ml.toFinset = TMSt_succ G L Ml := by
  funext v
  unfold lkSucc TMSt_succ
  have e1 : (L.toFinset.filter fun i => (arcAt G i).1 = v) =
      (L.filter fun i => decide ((arcAt G i).1 = v)).toFinset := by
    rw [List.toFinset_filter]; simp
  have e2 : (Ml.toFinset.filter fun p => p.1 = v) = (Ml.filter fun p => decide (p.1 = v)).toFinset := by
    rw [List.toFinset_filter]; simp
  rw [e1, e2, TMSt_sup, TMSt_sup]
  by_cases h : (L.filter fun i => decide ((arcAt G i).1 = v)) = []
  · rw [h]; simp
  · have h' : (L.filter fun i => decide ((arcAt G i).1 = v)).toFinset.Nonempty :=
      List.toFinset_nonempty_iff _ |>.2 h
    simp only [h', ↓reduceIte, List.isEmpty_iff, h]

private abbrev TMSt_V (G : Digraph) (L : List ℕ) : List ℕ := TMSt_tl G L ++ TMSt_hd G L

private abbrev TMSt_CP (G : Digraph) (L : List ℕ) (Ml : List (ℕ × ℕ)) : Prop :=
  ∀ v ∈ TMSt_V G L, ∀ w ∈ TMSt_V G L, ∃ j ∈ List.range ((TMSt_V G L).dedup.length + 1),
    (List.range (min j (TMSt_V G L).dedup.length)).foldl (fun u _ => TMSt_succ G L Ml u) v = w

private theorem TMSt_compat (G : Digraph) (L : List ℕ) (Ml : List (ℕ × ℕ)) :
    Compat G L.toFinset Ml.toFinset ↔ TMSt_CP G L Ml := by
  unfold Compat TMSt_CP TMSt_V
  rw [TMSt_verts, TMSt_lkSucc, List.card_toFinset]
  simp only [List.mem_toFinset, List.mem_range, TMSt_iter_foldl]
  refine forall₂_congr fun v _ => forall₂_congr fun w _ => ?_
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, by rw [min_eq_left hj]; exact h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, by rw [min_eq_left (by omega)] at h; exact h⟩

/-- The matching of the `j`-th permutation, as a list. -/
private def TMSt_pm (G : Digraph) (L : List ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  (TMSt_srt (TMSt_Y G L)).zip (permUnrank (TMSt_X G L).dedup.length (TMSt_srt (TMSt_X G L)) j)

private theorem TMSt_hClassAt (G : Digraph) (L : List ℕ) (j : ℕ) :
    hClassAt G L.toFinset j = ((TMSt_X G L).toFinset, (TMSt_I G L).toFinset, (TMSt_Y G L).toFinset,
      (TMSt_pm G L j).toFinset) := by
  unfold hClassAt pmAt TMSt_pm
  rw [TMSt_lkX, TMSt_lkI, TMSt_lkY, TMSt_sortL, TMSt_sortL, List.card_toFinset]

private abbrev TMSt_EP (G : Digraph) (L : List ℕ) (Xl Il Yl : List ℕ) (Ml : List (ℕ × ℕ)) : Prop :=
  TMSt_srt (TMSt_X G L) = TMSt_srt Xl ∧ TMSt_srt (TMSt_I G L) = TMSt_srt Il ∧
    TMSt_srt (TMSt_Y G L) = TMSt_srt Yl ∧ TMSt_PMP Xl Yl Ml ∧ TMSt_CP G L Ml

private theorem TMSt_eligB (G : Digraph) (L : List ℕ) (Xl Il Yl : List ℕ) (Ml : List (ℕ × ℕ)) :
    eligB G (Xl.toFinset, Il.toFinset, Yl.toFinset, Ml.toFinset) L.toFinset =
      (decide (TMSt_LP G L) && decide (TMSt_EP G L Xl Il Yl Ml)) := by
  unfold eligB
  rw [TMSt_isLinkB_eq]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [TMSt_lkX, TMSt_lkI, TMSt_lkY, TMSt_fin_eq, TMSt_isPM, TMSt_compat]

/-! ## Polynomial time of the list forms -/

section Mem

variable {α : Type} [Enc α] {T : α → DigT} {L : α → List ℕ}

private theorem TMSt_tl_polyT (hT : PolyT T) (hL : PolyT L) :
    PolyT fun x => TMSt_tl (toDig (T x)) (L x) := by
  have := TMSt_arcAt_polyT (T := fun y : α × ℕ => T y.1) (i := fun y => y.2) (by fun_prop) (by fun_prop)
  unfold TMSt_tl; fun_prop

private theorem TMSt_hd_polyT (hT : PolyT T) (hL : PolyT L) :
    PolyT fun x => TMSt_hd (toDig (T x)) (L x) := by
  have := TMSt_arcAt_polyT (T := fun y : α × ℕ => T y.1) (i := fun y => y.2) (by fun_prop) (by fun_prop)
  unfold TMSt_hd; fun_prop

private theorem TMSt_XIY_polyT (hT : PolyT T) (hL : PolyT L) :
    PolyT (fun x => TMSt_X (toDig (T x)) (L x)) ∧ PolyT (fun x => TMSt_I (toDig (T x)) (L x)) ∧
      PolyT (fun x => TMSt_Y (toDig (T x)) (L x)) := by
  have h1 := TMSt_tl_polyT hT hL
  have h2 := TMSt_hd_polyT hT hL
  have h1' : PolyT fun y : α × ℕ => TMSt_tl (toDig (T y.1)) (L y.1) :=
    h1.comp (g := fun y : α × ℕ => y.1) (by fun_prop)
  have h2' : PolyT fun y : α × ℕ => TMSt_hd (toDig (T y.1)) (L y.1) :=
    h2.comp (g := fun y : α × ℕ => y.1) (by fun_prop)
  unfold TMSt_X TMSt_I TMSt_Y
  exact ⟨PolyT.filter (decide_not (decide_mem (by fun_prop) h2')) h1,
    PolyT.filter (decide_mem (by fun_prop) h2') h1, PolyT.filter (decide_not (decide_mem (by fun_prop) h1')) h2⟩

private theorem TMSt_pm_polyT (hT : PolyT T) (hL : PolyT L) {j : α → ℕ} (hj : PolyT j) :
    PolyT fun x => TMSt_pm (toDig (T x)) (L x) (j x) := by
  obtain ⟨hX, -, hY⟩ := TMSt_XIY_polyT hT hL
  unfold TMSt_pm
  exact zip (TMSt_srt_polyT hY) (TMSt_permUnrank_polyT (Unary.of_length (by fun_prop))
    (TMSt_srt_polyT hX) hj)

private theorem TMSt_PMP_polyT {Xl Yl : α → List ℕ} {Ml : α → List (ℕ × ℕ)} (hX : PolyT Xl)
    (hY : PolyT Yl) (hM : PolyT Ml) : PolyT fun x => decide (TMSt_PMP (Xl x) (Yl x) (Ml x)) := by
  unfold TMSt_PMP
  refine decide_and (TMEv_dforall hM (decide_and (decide_mem (by fun_prop) (by fun_prop))
    (decide_mem (by fun_prop) (by fun_prop)))) (decide_and ?_ ?_)
  · exact TMEv_dforall hY (decide_eq (PolyT.length (dedup (PolyT.filter
      (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)))) (const 1))
  · exact TMEv_dforall hX (decide_eq (PolyT.length (dedup (PolyT.filter
      (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)))) (const 1))

private theorem TMSt_foldr_max_le (B : ℕ) : ∀ l : List ℕ, (∀ a ∈ l, a ≤ B) → l.foldr max 0 ≤ B
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    rw [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (TMSt_foldr_max_le B l fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem TMSt_succ_le (G : Digraph) (L : List ℕ) (Ml : List (ℕ × ℕ)) (v : ℕ) :
    TMSt_succ G L Ml v ≤ (G.arcs.map fun a => a.2.1).sum + (Ml.map Prod.snd).sum := by
  unfold TMSt_succ
  split_ifs
  · refine (TMSt_foldr_max_le _ _ fun a ha => ?_).trans (Nat.le_add_left _ _)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact List.le_sum_of_mem (List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩)
  · refine (TMSt_foldr_max_le _ _ fun a ha => ?_).trans (Nat.le_add_right _ _)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    unfold arcAt
    rw [List.getD_eq_getElem?_getD]
    cases h : G.arcs[i]? with
    | none => simp
    | some e => exact List.le_sum_of_mem (List.mem_map.2 ⟨e, List.mem_of_getElem? h, rfl⟩)

private theorem TMSt_fmax_polyT {l : α → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).foldr max 0 := by
  obtain ⟨t, ht, -, hlt⟩ := len_bound hl
  refine foldr_add (g := fun _ a c => max a c) hl (const 0) (by fun_prop)
    ⟨t, ht, fun x c e he => ?_⟩
  have := (len_le_of_mem he).trans (hlt x)
  rcases le_total e c with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem TMSt_succ_polyT (hT : PolyT T) (hL : PolyT L) {Ml : α → List (ℕ × ℕ)} (hM : PolyT Ml)
    {v : α → ℕ} (hv : PolyT v) : PolyT fun x => TMSt_succ (toDig (T x)) (L x) (Ml x) (v x) := by
  have hA := TMSt_arcAt_polyT (T := fun y : α × ℕ => T y.1) (i := fun y => y.2) (by fun_prop) (by fun_prop)
  have hf1 : PolyT fun x => (L x).filter fun i => decide ((arcAt (toDig (T x)) i).1 = v x) :=
    PolyT.filter (decide_eq (by fun_prop) (by fun_prop)) hL
  have hA1 : PolyT fun y : α × ℕ => (arcAt (toDig (T y.1)) y.2).2 := by fun_prop
  unfold TMSt_succ
  exact ite' (decide_eq_true (isEmpty hf1))
    (TMSt_fmax_polyT (PolyT.map (by fun_prop) (PolyT.filter (decide_eq (by fun_prop) (by fun_prop)) hM)))
    (TMSt_fmax_polyT (PolyT.map hA1 hf1))

private theorem TMSt_CP_polyT (hT : PolyT T) (hL : PolyT L) {Ml : α → List (ℕ × ℕ)} (hM : PolyT Ml) :
    PolyT fun x => decide (TMSt_CP (toDig (T x)) (L x) (Ml x)) := by
  have hV : PolyT fun x => TMSt_V (toDig (T x)) (L x) :=
    append (TMSt_tl_polyT hT hL) (TMSt_hd_polyT hT hL)
  have hK : Unary fun x => (TMSt_V (toDig (T x)) (L x)).dedup.length := Unary.of_length (by fun_prop)
  -- the iterates, in the context `((x, v), w), j`
  have hI : PolyT fun y : ((α × ℕ) × ℕ) × ℕ =>
      (List.range (min y.2 (TMSt_V (toDig (T y.1.1.1)) (L y.1.1.1)).dedup.length)).foldl
        (fun u _ => TMSt_succ (toDig (T y.1.1.1)) (L y.1.1.1) (Ml y.1.1.1) u) y.1.1.2 := by
    have hK1 : Unary fun y : ((α × ℕ) × ℕ) × ℕ => (TMSt_V (toDig (T y.1.1.1)) (L y.1.1.1)).dedup.length :=
      hK.comp (h := fun y : ((α × ℕ) × ℕ) × ℕ => y.1.1.1) (by fun_prop)
    obtain ⟨b, hb, hbm, hlb⟩ := len_bound (f := fun x =>
      ((toDig (T x)).arcs.map fun a => a.2.1).sum + ((Ml x).map Prod.snd).sum) (by unfold toDig; fun_prop)
    refine foldl_add (l := fun y : ((α × ℕ) × ℕ) × ℕ =>
        List.range (min y.2 (TMSt_V (toDig (T y.1.1.1)) (L y.1.1.1)).dedup.length))
      (a := fun y => y.1.1.2) (g := fun y u _ => TMSt_succ (toDig (T y.1.1.1)) (L y.1.1.1) (Ml y.1.1.1) u)
      (PolyT.range (Unary.of_le hK1 (min' (by fun_prop) hK1.poly) fun _ => min_le_right _ _))
      (by fun_prop) (TMSt_succ_polyT (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
      ⟨b, hb, fun y u e _ => ?_⟩
    have h1 := len_nat_mono (TMSt_succ_le (toDig (T y.1.1.1)) (L y.1.1.1) (Ml y.1.1.1) u)
    have h2 := hlb y.1.1.1
    have h3 : len y.1.1.1 ≤ len y := by
      have a1 := len_pair y.1 y.2; have a2 := len_pair y.1.1 y.1.2; have a3 := len_pair y.1.1.1 y.1.1.2
      simp only [Prod.mk.eta] at a1 a2 a3
      omega
    have := hbm h3
    omega
  unfold TMSt_CP
  refine TMEv_dforall hV (TMEv_dforall (hV.comp (g := fun y : α × ℕ => y.1) (by fun_prop))
    (TMEv_dexists ?_ (decide_eq hI (by fun_prop))))
  exact PolyT.range ((hK.comp (h := fun y : (α × ℕ) × ℕ => y.1.1) (by fun_prop)).add (Unary.const 1))

end Mem

private theorem TMSt_EP_polyT {α : Type} [Enc α] {T : α → DigT} {L Xl Il Yl : α → List ℕ}
    {Ml : α → List (ℕ × ℕ)} (hT : PolyT T) (hL : PolyT L) (hX : PolyT Xl) (hI : PolyT Il)
    (hY : PolyT Yl) (hM : PolyT Ml) :
    PolyT fun x => decide (TMSt_EP (toDig (T x)) (L x) (Xl x) (Il x) (Yl x) (Ml x)) := by
  obtain ⟨hX', hI', hY'⟩ := TMSt_XIY_polyT hT hL
  unfold TMSt_EP
  exact decide_and (decide_eq (TMSt_srt_polyT hX') (TMSt_srt_polyT hX))
    (decide_and (decide_eq (TMSt_srt_polyT hI') (TMSt_srt_polyT hI))
      (decide_and (decide_eq (TMSt_srt_polyT hY') (TMSt_srt_polyT hY))
        (decide_and (TMSt_PMP_polyT hX hY hM) (TMSt_CP_polyT hT hL hM))))

/-- `eligB` on the class of `L` with its `j`-th matching, at the set `L'`, with lists. -/
private theorem TMSt_elig_polyT {α : Type} [Enc α] {T : α → DigT} {L L' : α → List ℕ} {j : α → ℕ}
    (hT : PolyT T) (hL : PolyT L) (hL' : PolyT L') (hj : PolyT j) :
    PolyT fun x => eligB (toDig (T x)) (hClassAt (toDig (T x)) (L x).toFinset (j x)) (L' x).toFinset := by
  obtain ⟨hX, hI, hY⟩ := TMSt_XIY_polyT hT hL
  have h := and' (TMSt_LP_polyT hT hL') (TMSt_EP_polyT hT hL' hX hI hY (TMSt_pm_polyT hT hL hj))
  refine h.congr fun x => ?_
  rw [TMSt_hClassAt, TMSt_eligB]

private theorem TMSt_hWt_polyT {α : Type} [Enc α] {T : α → DigT} {i : α → ℕ} (hT : PolyT T)
    (hi : PolyT i) : PolyT fun x => hWt (toDig (T x)) (i x) := by
  have hm : Unary fun x => (T x).2.2.length := Unary.of_length (by fun_prop)
  have h1 : PolyT fun x => 2 ^ (T x).2.2.length := two_pow hm
  have h2 : PolyT fun x => 2 ^ ((T x).2.2.length - 1 - i x) :=
    two_pow (Unary.of_le hm (by fun_prop) fun _ => by omega)
  unfold hWt lexWt arcC toDig
  fun_prop

theorem mem_steps_polyT :
    PolyT (fun q : MQ => (if mS q = ∅ ∨ isLinkB (mG q) (mS q) = false then Sum.inl q else Sum.inr q :
        MQ ⊕ MQ)) ∧
      PolyT (fun q : MQ => decide (mS q = ∅)) ∧
      PolyT (fun q : MQ => (lkX (mG q) (mS q)).card.factorial) ∧
      PolyT (fun p : MQ × ℕ => (mG p.1).arcs.length.choose (mS p.1).card) ∧
      PolyT (fun p : (MQ × ℕ) × ℕ => innerOK (mG p.1.1) (mS p.1.1) p.1.2 p.2) ∧
      PolyT (fun p : MQ × ℕ => eligB (mG p.1) (hClassAt (mG p.1) (mS p.1) p.2) (mS p.1)) := by
  have hE : PolyT fun q : MQ => decide (mS q = ∅) :=
    (decide_eq (f := fun q : MQ => q.2) (by fun_prop) (const [])).congr fun q => by
      unfold mS; simp [List.toFinset_eq_empty_iff]
  refine ⟨?_, hE, ?_, ?_, ?_, ?_⟩
  · have hLk : PolyT fun q : MQ => isLinkB (mG q) (mS q) :=
      (TMSt_LP_polyT (T := fun q : MQ => q.1.1) (L := fun q => q.2) (by fun_prop) (by fun_prop)).congr
        fun q => (TMSt_isLinkB_eq _ _).symm
    exact ite' (decide_or hE (decide_eq hLk (const false))) (by fun_prop) (by fun_prop)
  · obtain ⟨hX, -, -⟩ := TMSt_XIY_polyT (T := fun q : MQ => q.1.1) (L := fun q => q.2) (by fun_prop)
      (by fun_prop)
    refine (RingCSP.Unif.polyT_factorial (Unary.of_length (dedup hX))).congr fun q => ?_
    unfold mG mS
    rw [TMSt_lkX, List.card_toFinset]
  · refine (TMEv_choose_polyT (E := fun p : MQ × ℕ => p.1.1.1.2.2.length)
      (k := fun p => p.1.2.dedup.length) (Unary.of_length (by fun_prop)) (by fun_prop)).congr
        fun p => ?_
    unfold mG mS toDig
    rw [List.card_toFinset]
  · -- the `c`-th set of `|S|` arcs, as a list
    have hU : PolyT fun p : (MQ × ℕ) × ℕ =>
        unrankSub p.1.1.1.1.2.2.length p.1.1.2.dedup.length p.2 :=
      TMEv_unrank_polyT (Unary.of_length (by fun_prop)) (Unary.of_length (by fun_prop)).poly
        (Unary.of_length (by fun_prop)) (by fun_prop) fun _ => le_rfl
    have hW : PolyT fun y : ((MQ × ℕ) × ℕ) × ℕ => hWt (toDig y.1.1.1.1.1) y.2 :=
      TMSt_hWt_polyT (by fun_prop) (by fun_prop)
    have hS1 : PolyT fun p : (MQ × ℕ) × ℕ =>
        ((unrankSub p.1.1.1.1.2.2.length p.1.1.2.dedup.length p.2).dedup.map
          fun i => hWt (toDig p.1.1.1.1) i).sum :=
      sum (PolyT.map hW (dedup hU))
    have hS2 : PolyT fun p : (MQ × ℕ) × ℕ => (p.1.1.2.dedup.map fun i => hWt (toDig p.1.1.1.1) i).sum :=
      sum (PolyT.map hW (by fun_prop))
    have hEl := TMSt_elig_polyT (T := fun p : (MQ × ℕ) × ℕ => p.1.1.1.1)
        (L := fun p => p.1.1.2) (L' := fun p => unrankSub p.1.1.1.1.2.2.length p.1.1.2.dedup.length p.2)
        (j := fun p => p.1.2) (by fun_prop) (by fun_prop) hU (by fun_prop)
    have h := not' (and' hEl (decide_lt hS1 hS2))
    refine h.congr fun p => ?_
    unfold innerOK arcSetAt mG mS
    rw [TMSt_setWt, TMSt_setWt, List.card_toFinset]
    rfl
  · exact TMSt_elig_polyT (T := fun p : MQ × ℕ => p.1.1.1) (L := fun p => p.1.2)
      (L' := fun p => p.1.2) (j := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

end RingCSP.Cont.TM
