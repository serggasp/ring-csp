module

public import RingCSP.Sparse3.HMPolySet
public import RingCSP.Sparse3.HMDefs
public import RingCSP.OS.PolyNorm

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork Groundwork.PolyT RingCSP.Sparse2

/-! ### Generic helpers -/

@[fun_prop] theorem HMPolyEnum_hcN' {α : Type} [Enc α] {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcN (f x) := by unfold hcN; fun_prop
@[fun_prop] theorem HMPolyEnum_hcK' {α : Type} [Enc α] {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcK (f x) := by unfold hcK; fun_prop
@[fun_prop] theorem HMPolyEnum_hcD' {α : Type} [Enc α] {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcD (f x) := by unfold hcD; fun_prop
@[fun_prop] theorem HMPolyEnum_hcDl' {α : Type} [Enc α] {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcDl (f x) := by unfold hcDl; fun_prop
@[fun_prop] theorem HMPolyEnum_hcPad' {α : Type} [Enc α] {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcPad (f x) := by unfold hcPad; fun_prop
@[fun_prop] theorem HMPolyEnum_hcC' {α : Type} [Enc α] {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcC (f x) := by unfold hcC; fun_prop
@[fun_prop] theorem HMPolyEnum_hcM' {α : Type} [Enc α] {f : α → HCtx} (hf : PolyT f) :
    PolyT fun x => hcM (f x) := by
  have h1 : PolyT fun x => 8 * hcK (f x) ^ 2 * hcC (f x) :=
    mul (mul (const 8) (pow_const (HMPolyEnum_hcK' hf) 2)) (HMPolyEnum_hcC' hf)
  unfold hcM
  exact div h1 (HMPolyEnum_hcD' hf)

/-- Equality of lists of numbers, in polynomial time (through `EqT`). -/
@[fun_prop] theorem HMPolyEnum_eqL' {α : Type} [Enc α] {f g : α → List ℕ} (hf : PolyT f)
    (hg : PolyT g) : PolyT fun x => decide (f x = g x) :=
  (EqT.eq (β := List ℕ)).comp (prodMk hf hg) |>.congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_hsK' {α : Type} [Enc α] {a b : α → ℕ} (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => hsK (a x) (b x) := by unfold hsK; fun_prop

@[fun_prop] theorem HMPolyEnum_log' {α : Type} [Enc α] {f : α → ℕ} (hf : PolyT f) :
    PolyT fun x => Nat.log 2 (f x) :=
  (log2' hf).congr fun _ => Nat.log2_eq_log_two

@[fun_prop] theorem HMPolyEnum_hsD' {α : Type} [Enc α] {a b : α → ℕ} (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => hsD (a x) (b x) := by unfold hsD hsLs; fun_prop

@[fun_prop] theorem HMPolyEnum_powP' {α : Type} [Enc α] {a : α → List Unit} {b e : α → ℕ}
    (ha : PolyT a) (hb : PolyT b) (he : PolyT e) : PolyT fun x => powP (a x) (b x) (e x) :=
  (Groundwork.PolyT.comp HMPolySet_powP (prodMk ha (prodMk hb he))).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_rangeP' {α : Type} [Enc α] {a : α → List Unit} {n : α → ℕ}
    (ha : PolyT a) (hn : PolyT n) : PolyT fun x => rangeP (a x) (n x) :=
  (Groundwork.PolyT.comp HMPolySet_rangeP (prodMk ha hn)).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_canonL' {α : Type} [Enc α] {a : α → List ℕ} (ha : PolyT a) :
    PolyT fun x => canonL (a x) :=
  (Groundwork.PolyT.comp HMPolySet_canonL ha).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_candOfR' {α : Type} [Enc α] {a : α → List ℕ} (ha : PolyT a) :
    PolyT fun x => candOfR (a x) :=
  (Groundwork.PolyT.comp HMPolySet_candOfR ha).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_hmin' {α : Type} [Enc α] {a : α → List (List ℕ)}
    (ha : PolyT a) : PolyT fun x => hmin (a x) :=
  (Groundwork.PolyT.comp HMPolySet_hmin ha).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_vertsL' {α : Type} [Enc α] {a : α → List (List ℕ)}
    (ha : PolyT a) : PolyT fun x => vertsL (a x) :=
  (Groundwork.PolyT.comp HMPolySet_vertsL ha).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_degL' {α : Type} [Enc α] {a : α → ℕ}
    {b : α → List (List ℕ)} (ha : PolyT a) (hb : PolyT b) : PolyT fun x => degL (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_degL (prodMk ha hb)).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_subOfIdx' {α : Type} [Enc α] {a : α → List ℕ} {b : α → ℕ}
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => subOfIdx (a x) (b x) :=
  (Groundwork.PolyT.comp HMPolySet_subOfIdx (prodMk ha hb)).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_combNextR' {α : Type} [Enc α] {a b : α → ℕ}
    {c : α → List ℕ} (ha : PolyT a) (hb : PolyT b) (hc : PolyT c) :
    PolyT fun x => combNextR (a x) (b x) (c x) :=
  (Groundwork.PolyT.comp LPolyT_combNextR (prodMk (prodMk ha hb) hc)).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_pickUpd {β : Type} [Enc β] :
    PolyT fun p : (ℕ × ℕ × Option β) × β => pickUpd p.1 p.2 := by
  unfold pickUpd; fun_prop

/-! ### The list operations on the enumeration -/

theorem HMPolyEnum_padL : PolyT fun p : HCtx × List ℕ => padL p.1 p.2 := by
  unfold padL; fun_prop

@[fun_prop] theorem HMPolyEnum_padL' {α : Type} [Enc α] {a : α → HCtx} {b : α → List ℕ}
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => padL (a x) (b x) :=
  (HMPolyEnum_padL.comp (prodMk ha hb)).congr fun _ => rfl

theorem HMPolyEnum_hPlusL : PolyT fun p : HCtx × List (List ℕ) => hPlusL p.1 p.2 := by
  unfold hPlusL; fun_prop

@[fun_prop] theorem HMPolyEnum_hPlusL' {α : Type} [Enc α] {a : α → HCtx}
    {b : α → List (List ℕ)} (ha : PolyT a) (hb : PolyT b) : PolyT fun x => hPlusL (a x) (b x) :=
  (HMPolyEnum_hPlusL.comp (prodMk ha hb)).congr fun _ => rfl

theorem HMPolyEnum_hsGL :
    PolyT fun p : ℕ × (List ℕ × List (List ℕ)) × List ℕ => hsGL p.1 p.2.1 p.2.2 := by
  unfold hsGL; fun_prop

@[fun_prop] theorem HMPolyEnum_hsGL' {α : Type} [Enc α] {a : α → ℕ}
    {b : α → List ℕ × List (List ℕ)} {c : α → List ℕ} (ha : PolyT a) (hb : PolyT b)
    (hc : PolyT c) : PolyT fun x => hsGL (a x) (b x) (c x) :=
  (HMPolyEnum_hsGL.comp (prodMk ha (prodMk hb hc))).congr fun _ => rfl

theorem HMPolyEnum_hsHiL : PolyT fun p : ℕ × List (List ℕ) => hsHiL p.1 p.2 := by
  unfold hsHiL; fun_prop

@[fun_prop] theorem HMPolyEnum_hsHiL' {α : Type} [Enc α] {a : α → ℕ}
    {b : α → List (List ℕ)} (ha : PolyT a) (hb : PolyT b) : PolyT fun x => hsHiL (a x) (b x) :=
  (HMPolyEnum_hsHiL.comp (prodMk ha hb)).congr fun _ => rfl

theorem HMPolyEnum_outHL : PolyT fun p : (List ℕ × List (List ℕ)) × List ℕ => outHL p.1 p.2 := by
  unfold outHL; fun_prop

@[fun_prop] theorem HMPolyEnum_outHL' {α : Type} [Enc α]
    {a : α → List ℕ × List (List ℕ)} {b : α → List ℕ} (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => outHL (a x) (b x) :=
  (HMPolyEnum_outHL.comp (prodMk ha hb)).congr fun _ => rfl

@[fun_prop] theorem HMPolyEnum_hcMk' {α : Type} [Enc α] {a : α → List Unit} {b c d : α → ℕ}
    (ha : PolyT a) (hb : PolyT b) (hc : PolyT c) (hd : PolyT d) :
    PolyT fun x => hcMk (a x) (b x) (c x) (d x) := by
  have hK : PolyT fun x => hsK (b x) (c x) := HMPolyEnum_hsK' hb hc
  have hD : PolyT fun x => hsD (hsK (b x) (c x)) (d x) := HMPolyEnum_hsD' hK hd
  have hP : PolyT fun x => powP (a x) (hsD (hsK (b x) (c x)) (d x)) (hsK (b x) (c x) - 1) :=
    HMPolyEnum_powP' ha hD (sub hK (const 1))
  have h5 : PolyT fun x => 8 * hsK (b x) (c x) * d x *
      powP (a x) (hsD (hsK (b x) (c x)) (d x)) (hsK (b x) (c x) - 1) :=
    mul (mul (mul (const 8) hK) hd) hP
  exact (prodMk ha (prodMk hb (prodMk hK (prodMk hD h5)))).congr fun _ => rfl

theorem HMPolyEnum_hcMk : PolyT fun p : List Unit × ℕ × ℕ × ℕ => hcMk p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  HMPolyEnum_hcMk' (α := List Unit × ℕ × ℕ × ℕ) (a := fun p => p.1) (b := fun p => p.2.1)
    (c := fun p => p.2.2.1) (d := fun p => p.2.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-! ### The start, the tests and the updates of the enumeration -/

theorem HMPolyEnum_hsStart : PolyT hsStart := by
  unfold hsStart
  dsimp only
  fun_prop

theorem HMPolyEnum_row1Sel : PolyT row1Sel := by
  unfold row1Sel enS
  fun_prop

theorem HMPolyEnum_row1In : PolyT row1In := by
  unfold row1In enS
  fun_prop

theorem HMPolyEnum_row2In : PolyT row2In := by
  unfold row2In
  fun_prop

theorem HMPolyEnum_row2Fin : PolyT row2Fin := by
  unfold row2Fin enS
  dsimp only
  fun_prop

theorem HMPolyEnum_enSel : PolyT enSel := by
  unfold enSel enS
  fun_prop

theorem HMPolyEnum_enAdv : PolyT enAdv := by
  have h : PolyT fun p : EnSt × PickAcc =>
      (combNextR (hcC p.1.1) (max 1 (min (hcM p.1.1) (hcC p.1.1))) p.1.2.2.1).elim
        (Sum.inr p.2 : EnSt ⊕ PickAcc) fun R => Sum.inl (p.1.1, p.1.2.1, R, p.2) := by
    fun_prop
  refine h.congr fun p => ?_
  unfold enAdv
  rcases combNextR (hcC p.1.1) (max 1 (min (hcM p.1.1) (hcC p.1.1))) p.1.2.2.1 with _ | R <;> rfl

theorem HMPolyEnum_pickG :
    PolyT fun p : PickAcc × ℕ × Option (List ℕ × List (List ℕ)) => pickG p.1 p.2.1 p.2.2 := by
  have h : PolyT fun p : PickAcc × ℕ × Option (List ℕ × List (List ℕ)) =>
      p.2.2.elim p.1 fun e => pickUpd p.1 e :=
    optionElim (o := fun p : PickAcc × ℕ × Option (List ℕ × List (List ℕ)) => p.2.2)
      (d := fun p : PickAcc × ℕ × Option (List ℕ × List (List ℕ)) => p.1)
      (f := fun p e => pickUpd p.1 e) (by fun_prop) (by fun_prop) (by fun_prop)
  refine h.congr fun p => ?_
  unfold pickG
  rcases p with ⟨acc, j, _ | e⟩ <;> rfl

theorem HMPolyEnum_innerN :
    PolyT fun w : EnSt × List (List ℕ) => 2 ^ (hsHiL (hcDl w.1.1) w.2).length :=
  two_pow (Unary.of_length (w := fun w : EnSt × List (List ℕ) => hsHiL (hcDl w.1.1) w.2)
    (by fun_prop))

theorem HMPolyEnum_padLen : PolyT fun z : HsIn => hsPadLen z.1 := by
  unfold hsPadLen
  fun_prop

/-! ### The parser of the input -/

/-- One step of `parseHG` (the fold of its definition). -/
def HMPolyEnum_pstep (st : ℕ × List ℕ × List (List ℕ)) (x : ℕ) :
    ℕ × List ℕ × List (List ℕ) :=
  if st.1 = 0 then (if x = 0 then (0, [], st.2.2 ++ [[]]) else (x, [], st.2.2))
  else if st.1 = 1 then (0, [], st.2.2 ++ [st.2.1 ++ [x]])
  else (st.1 - 1, st.2.1 ++ [x], st.2.2)

theorem HMPolyEnum_len_tail (l : List ℕ) : len l.tail ≤ len l := by
  cases l with
  | nil => simp
  | cons a t => simp only [List.tail_cons]; rw [len_cons]; omega

theorem HMPolyEnum_pstep_len (c : ℕ × List ℕ × List (List ℕ)) (x : ℕ) :
    len (HMPolyEnum_pstep c x) ≤ len c + len x + 40 := by
  obtain ⟨a, b, d⟩ := c
  have hc : len (a, b, d) = len a + len b + len d + 4 := by
    rw [len_pair, len_pair]; omega
  have h0 : len (0 : ℕ) = 2 := by rw [len_nat]; simp
  have ha : len a ≤ len (a, b, d) := by rw [len_pair, len_pair]; omega
  have hb : len b ≤ len (a, b, d) := by rw [len_pair, len_pair]; omega
  have hd : len d ≤ len (a, b, d) := by rw [len_pair, len_pair]; omega
  have hsub : len (a - 1) ≤ len a := len_nat_mono (Nat.sub_le a 1)
  have hap1 := len_append d [[]]
  have hap2 := len_append b [x]
  have hap3 := len_append d [b ++ [x]]
  unfold HMPolyEnum_pstep
  split_ifs <;> simp only [len_pair, len_cons, len_nil, h0] at * <;> omega

theorem HMPolyEnum_parse_fold : PolyT fun l : List ℕ =>
    l.tail.foldl HMPolyEnum_pstep ((0 : ℕ), ([] : List ℕ), ([] : List (List ℕ))) := by
  have hg : PolyT fun p : List ℕ × (ℕ × List ℕ × List (List ℕ)) × ℕ =>
      HMPolyEnum_pstep p.2.1 p.2.2 := by
    unfold HMPolyEnum_pstep
    fun_prop
  exact foldl_add (l := fun l : List ℕ => l.tail)
    (a := fun _ : List ℕ => ((0 : ℕ), ([] : List ℕ), ([] : List (List ℕ))))
    (g := fun _ st x => HMPolyEnum_pstep st x) (by fun_prop) (const _) hg
    ⟨fun n => n + 40, PB.id'.add (PB.const 40), fun x c e he => by
      dsimp only
      have h1 := HMPolyEnum_pstep_len c e
      have h2 := len_le_of_mem he
      have h3 := HMPolyEnum_len_tail x
      omega⟩

theorem HMPolyEnum_parseHG : PolyT parseHG :=
  (snd (snd HMPolyEnum_parse_fold)).congr fun _ => rfl

theorem HMPolyEnum_hsDec : PolyT hsDec := by
  have hd : PolyT fun x : List Bool => RingCSP.Group3.decNats x := RingCSP.Group3.decNats_polyT
  exact (prodMk (headD hd (const 0)) (prodMk (getD hd (const 1) (const 0))
    (prodMk (getD hd (const 2) (const 0)) (prodMk (getD hd (const 3) (const 0))
      (HMPolyEnum_parseHG.comp (drop (const 4) hd)))))).congr fun _ => rfl

/-! ### The output -/

@[fun_prop] theorem HMPolyEnum_hgNats {α : Type} [Enc α] {f : α → List (List ℕ)}
    (hf : PolyT f) : PolyT fun x => RingCSPSpecSparsify2.hgNats (f x) := by
  unfold RingCSPSpecSparsify2.hgNats
  fun_prop

theorem HMPolyEnum_out :
    PolyT fun o : Option (List ℕ × List (List ℕ)) =>
      RingCSPSpecUniform.encNats (RingCSPSpecSparsify2.hsPairNats o) := by
  have hop : PolyT fun o : Option (List ℕ × List (List ℕ)) =>
      o.elim ([] : List ℕ) (fun x => (x.1.length :: x.1) ++ RingCSPSpecSparsify2.hgNats x.2) := by
    fun_prop
  exact (RingCSP.OS.encNats_polyT.comp hop).congr fun o => by cases o <;> rfl

end RingCSP.Sparse3
