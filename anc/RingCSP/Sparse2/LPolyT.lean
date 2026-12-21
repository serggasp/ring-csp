module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree
open Groundwork.PolyT

/-- `len n` of a natural number is at most `3 n + 2`. -/
private theorem LPolyT_len_nat_le (n : ℕ) : len n ≤ 3 * n + 2 := by
  rw [len_nat]
  have := Nat.size_le.2 n.lt_two_pow_self
  omega

/-- `len (2 * c) ≤ len c + 11`. -/
private theorem LPolyT_len_two_mul (c : ℕ) : len (2 * c) ≤ len c + 11 := by
  have h := len_mul_le 2 c
  have h2 := LPolyT_len_nat_le 2
  omega

/-- Dropping the last element is polynomial-time. -/
@[fun_prop] theorem LPolyT_dropLast {α β : Type} [Enc α] [Enc β] {l : α → List β} (hl : PolyT l) :
    PolyT (fun x => (l x).dropLast) :=
  (take (sub (length hl) (const 1)) hl).congr fun x => by
    rw [List.dropLast_eq_take]

@[fun_prop] theorem LPolyT_pow2P : PolyT fun p : List Unit × ℕ => pow2P p.1 p.2 := by
  have h : PolyT fun p : List Unit × ℕ => (p.1.take p.2).foldl (fun (a : ℕ) (_ : Unit) => 2 * a) 1 := by
    refine foldl_add (l := fun p : List Unit × ℕ => p.1.take p.2) (a := fun _ => 1)
      (g := fun _ (a : ℕ) (_ : Unit) => 2 * a) (by fun_prop) (const 1) (by fun_prop)
      ⟨fun _ => 11, PB.const 11, fun x c e _ => LPolyT_len_two_mul c⟩
  exact h

@[fun_prop] theorem LPolyT_candP : PolyT fun p : List Unit × ℕ × ℕ => candP p.1 p.2.1 p.2.2 := by
  unfold candP
  have h : PolyT fun p : List Unit × ℕ × ℕ => pow2P p.1 p.2.1 + p.2.2 := by fun_prop
  exact (LPolyT_dropLast (bits h)).congr fun _ => rfl

theorem LPolyT_divIdx : PolyT divIdx := by
  unfold divIdx
  exact LPolyT_dropLast (bits (add id' (const 2)))

theorem LPolyT_zipWith_eq {α β γ : Type} (f : α → β → γ) :
    ∀ (x : List α) (y : List β), List.zipWith f x y = (List.zip x y).map (fun q => f q.1 q.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: x, b :: y => by
    rw [List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, LPolyT_zipWith_eq f x y]

@[fun_prop] theorem LPolyT_gfAdd : PolyT fun p : List Bool × List Bool => gfAdd p.1 p.2 := by
  have h : PolyT fun p : List Bool × List Bool => (List.zip p.1 p.2).map (fun q : Bool × Bool => q.1 != q.2) :=
    map (f := fun _ (q : Bool × Bool) => q.1 != q.2) (by fun_prop) (zip (by fun_prop) (by fun_prop))
  exact h.congr fun p => (LPolyT_zipWith_eq (fun a b : Bool => a != b) p.1 p.2).symm

theorem LPolyT_gfAdd_len (x y : List Bool) : (gfAdd x y).length ≤ x.length := by
  unfold gfAdd
  simp only [List.length_zipWith]
  omega

theorem LPolyT_gfZ_len (fl x : List Bool) : (gfZ fl x).length ≤ x.length + 1 := by
  unfold gfZ
  split <;> simp only [gfAdd, List.length_zipWith, List.length_cons, List.length_dropLast] <;> omega

@[fun_prop] theorem LPolyT_getLastD : PolyT fun x : List Bool => x.getLastD false :=
  (optionGetD (getLast? id') (const false)).congr fun x => by
    rw [List.getLastD_eq_getLast?]

@[fun_prop] theorem LPolyT_gfZ : PolyT fun p : List Bool × List Bool => gfZ p.1 p.2 := by
  unfold gfZ
  exact ite' (c := fun p : List Bool × List Bool => p.2.getLastD false = true)
    (decide_eq_true (f := fun p : List Bool × List Bool => p.2.getLastD false) (by fun_prop))
    (LPolyT_gfAdd.comp (prodMk (cons' (const false) (LPolyT_dropLast (snd id'))) (fst id')))
    (cons' (const false) (LPolyT_dropLast (snd id')))

@[fun_prop] theorem LPolyT_gfZero : PolyT fun fl : List Bool => gfZero fl :=
  map (f := fun _ _ => false) (const false) id'

@[fun_prop] theorem LPolyT_gfOne : PolyT fun fl : List Bool => gfOne fl := by
  refine (cond' (isEmpty id') (const []) (cons' (const true) (map (f := fun _ _ => false) (const false) (tail id')))).congr
    fun fl => ?_
  cases fl <;> rfl

@[fun_prop] theorem LPolyT_gfMul : PolyT fun p : List Bool × List Bool × List Bool => gfMul p.1 p.2.1 p.2.2 := by
  have h : PolyT fun p : List Bool × List Bool × List Bool =>
      p.2.2.foldr (fun (b : Bool) (acc : List Bool) =>
        if b then gfAdd (gfZ p.1 acc) p.2.1 else gfZ p.1 acc) (gfZero p.1) := by
    refine foldr_add (l := fun p : List Bool × List Bool × List Bool => p.2.2)
      (a := fun p => gfZero p.1)
      (g := fun p (b : Bool) (acc : List Bool) => if b then gfAdd (gfZ p.1 acc) p.2.1 else gfZ p.1 acc)
      (by fun_prop) (by fun_prop) (by fun_prop) ⟨fun _ => 3, PB.const 3, fun x c e _ => ?_⟩
    · dsimp only
      rw [len_bools, len_bools]
      have h1 := LPolyT_gfZ_len x.1 c
      split
      · have h2 := LPolyT_gfAdd_len (gfZ x.1 c) x.2.1
        omega
      · omega
  exact h

theorem LPolyT_polyRem : PolyT fun p : List Bool × List Bool => polyRem p.1 p.2 := by
  have h : PolyT fun p : List Bool × List Bool =>
      p.2.foldr (fun (b : Bool) (r : List Bool) =>
        if b then gfAdd (gfZ p.1 r) (gfOne p.1) else gfZ p.1 r) (gfZero p.1) := by
    refine foldr_add (l := fun p : List Bool × List Bool => p.2)
      (a := fun p => gfZero p.1)
      (g := fun p (b : Bool) (r : List Bool) => if b then gfAdd (gfZ p.1 r) (gfOne p.1) else gfZ p.1 r)
      (by fun_prop) (by fun_prop) (by fun_prop) ⟨fun _ => 3, PB.const 3, fun x c e _ => ?_⟩
    dsimp only
    rw [len_bools, len_bools]
    have h1 := LPolyT_gfZ_len x.1 c
    split
    · have h2 := LPolyT_gfAdd_len (gfZ x.1 c) (gfOne x.1)
      omega
    · omega
  exact h

theorem LPolyT_divides : PolyT fun p : List Bool × List Bool => divides p.1 p.2 := by
  have hr : PolyT fun p : List Bool × List Bool => polyRem p.1 (p.2 ++ [true]) :=
    LPolyT_polyRem.comp (prodMk (fst id') (append (snd id') (const [true])))
  exact (not' (any (f := fun _ (b : Bool) => b) (by fun_prop) hr)).congr fun p => rfl

theorem LPolyT_start : PolyT lopStart := by
  unfold lopStart lHL lQ lcP lcPad lcFl
  exact ite' (c := fun lc : LCtx => 0 < ((lc.2.2.2.2.1) - 1) * lc.2.2.2.2.1 ∧
      0 < pow2P lc.1 (2 * lc.2.2.2.2.2.length))
    (decide_and (decide_lt (const 0) (by fun_prop)) (decide_lt (const 0) (by fun_prop)))
    (some' (const (0, ([] : List ℕ), 0))) (const none)

/-- `combUp` drops the maximal prefix and increments the first remaining element. -/
theorem LPolyT_combUp_eq (c : ℕ) : ∀ R : List ℕ,
    combUp c R = match R.dropWhile (fun x => !decide (x + 1 ≤ c)) with
      | [] => none
      | x :: R' => some ((x + 1) :: R')
  | [] => rfl
  | x :: R => by
    unfold combUp
    by_cases h : x + 1 ≤ c
    · rw [List.dropWhile_cons]
      simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · rw [List.dropWhile_cons, LPolyT_combUp_eq c R]
      simp only [h, decide_false, Bool.not_false, ↓reduceIte]

@[fun_prop] theorem LPolyT_combUp : PolyT fun p : ℕ × List ℕ => combUp p.1 p.2 := by
  have hd : PolyT fun p : ℕ × List ℕ => p.2.dropWhile (fun x => !decide (x + 1 ≤ p.1)) :=
    dropWhile (f := fun (p : ℕ × List ℕ) (x : ℕ) => !decide (x + 1 ≤ p.1))
      (by fun_prop) (snd id')
  have h := listCases (l := fun p : ℕ × List ℕ => p.2.dropWhile (fun x => !decide (x + 1 ≤ p.1)))
    (d := fun _ => (none : Option (List ℕ)))
    (f := fun _ (x : ℕ) (R' : List ℕ) => some ((x + 1) :: R')) hd (const none) (by fun_prop)
  exact h.congr fun p => by
    rw [LPolyT_combUp_eq p.1 p.2]
    generalize List.dropWhile (fun x => !decide (x + 1 ≤ p.1)) p.2 = l
    cases l <;> rfl

@[fun_prop] theorem LPolyT_combNextR : PolyT fun q : (ℕ × ℕ) × List ℕ => combNextR q.1.1 q.1.2 q.2 := by
  unfold combNextR
  exact ite' (c := fun q : (ℕ × ℕ) × List ℕ => q.2.length < q.1.2 ∧ q.2.headD 0 < q.1.1)
    (decide_and (decide_lt (length (snd id')) (snd (fst id'))) (decide_lt (headD (snd id') (const 0)) (fst (fst id'))))
    (some' (cons' (by fun_prop) (snd id')))
    (LPolyT_combUp.comp (prodMk (fst (fst id')) (snd id')))

theorem LPolyT_next : PolyT fun p : LCtx × LIdx => lopNext p.1 p.2 := by
  have hQ : PolyT fun p : LCtx × LIdx => lQ p.1 := by
    unfold lQ lcPad lcFl; fun_prop
  have hH : PolyT fun p : LCtx × LIdx => lHL p.1 := by
    unfold lHL lcP; fun_prop
  have hC : PolyT fun p : LCtx × LIdx => lcC p.1 := by
    unfold lcC; fun_prop
  have hA : PolyT fun p : LCtx × LIdx => lcA p.1 := by
    unfold lcA; fun_prop
  have hcomb : PolyT fun p : LCtx × LIdx => combNextR (lcC p.1) (lcA p.1) p.2.2.1 :=
    LPolyT_combNextR.comp (prodMk (prodMk hC hA) (fst (snd (snd id'))))
  have hd : PolyT fun p : LCtx × LIdx =>
      if p.2.1 + 1 < lHL p.1 then some (p.2.1 + 1, ([] : List ℕ), 0) else none :=
    ite' (c := fun p : LCtx × LIdx => p.2.1 + 1 < lHL p.1)
      (decide_lt (add (fst (snd id')) (const 1)) hH) (by fun_prop) (const none)
  have hf : PolyT fun q : (LCtx × LIdx) × List ℕ => some (q.1.2.1, q.2, 0) := by fun_prop
  have hs : PolyT fun p : LCtx × LIdx => some (p.2.1, p.2.2.1, p.2.2.2 + 1) := by fun_prop
  unfold lopNext
  refine (ite' (c := fun p : LCtx × LIdx => p.2.2.2 + 1 < lQ p.1)
    (f := fun p : LCtx × LIdx => some (p.2.1, p.2.2.1, p.2.2.2 + 1))
    (decide_lt (add (snd (snd (snd id'))) (const 1)) hQ) hs
    (optionElim (f := fun (p : LCtx × LIdx) (R : List ℕ) => some (p.2.1, R, 0)) hcomb hd hf)).congr fun p => ?_
  split_ifs <;> cases hc : combNextR (lcC p.1) (lcA p.1) p.2.2.1 <;> rfl

/-! ### `lopEntry` -/

theorem LPolyT_gfIp_eq (x y : List Bool) :
    gfIp x y = ((List.zip x y).map (fun q : Bool × Bool => q.1 && q.2)).foldr (fun a b => a != b) false := by
  unfold gfIp
  rw [LPolyT_zipWith_eq (fun a b : Bool => a && b) x y]

@[fun_prop] theorem LPolyT_gfIp : PolyT fun p : List Bool × List Bool => gfIp p.1 p.2 := by
  have h : PolyT fun p : List Bool × List Bool =>
      ((List.zip p.1 p.2).map (fun q : Bool × Bool => q.1 && q.2)).foldr (fun a b => a != b) false :=
    foldr_add (l := fun p : List Bool × List Bool => (List.zip p.1 p.2).map (fun q : Bool × Bool => q.1 && q.2))
      (a := fun _ => false) (g := fun _ (a b : Bool) => a != b)
      (map (f := fun _ (q : Bool × Bool) => q.1 && q.2) (by fun_prop) (zip (by fun_prop) (by fun_prop)))
      (const false) (by fun_prop)
      ⟨fun _ => 1, PB.const 1, fun x c e _ => by
        show len (e != c) ≤ len c + 1
        have h1 : len (e != c) = 1 := len_bool _
        have h2 : len c = 1 := len_bool c
        omega⟩
  exact h.congr fun p => (LPolyT_gfIp_eq p.1 p.2).symm

@[fun_prop] theorem LPolyT_hashP : PolyT fun q : ℕ × ℕ × ℕ × ℕ => hashP q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold hashP
  fun_prop

@[fun_prop] theorem LPolyT_lcPad : PolyT fun lc : LCtx => lcPad lc := by unfold lcPad; fun_prop
@[fun_prop] theorem LPolyT_lcN : PolyT fun lc : LCtx => lcN lc := by unfold lcN; fun_prop
@[fun_prop] theorem LPolyT_lcA : PolyT fun lc : LCtx => lcA lc := by unfold lcA; fun_prop
@[fun_prop] theorem LPolyT_lcC : PolyT fun lc : LCtx => lcC lc := by unfold lcC; fun_prop
@[fun_prop] theorem LPolyT_lcP : PolyT fun lc : LCtx => lcP lc := by unfold lcP; fun_prop
@[fun_prop] theorem LPolyT_lcFl : PolyT fun lc : LCtx => lcFl lc := by unfold lcFl; fun_prop

/-- The bit list `ξ` of the entry of `lopEntry` (the field element of `lopEntry`). -/
def LPolyT_xi (lc : LCtx) (x : LIdx) : List Bool :=
  (Nat.bits (pow2P (lcPad lc) (lcFl lc).length + x.2.2 / pow2P (lcPad lc) (lcFl lc).length)).dropLast

/-- The bit list `η` of the entry of `lopEntry`. -/
def LPolyT_eta (lc : LCtx) (x : LIdx) : List Bool :=
  (Nat.bits (pow2P (lcPad lc) (lcFl lc).length + x.2.2 % pow2P (lcPad lc) (lcFl lc).length)).dropLast

/-- The pad length `B = 2^{|fl|}` of the field, as a function of the context. -/
theorem LPolyT_B_poly : PolyT fun p : LCtx × LIdx => pow2P (lcPad p.1) (lcFl p.1).length := by
  fun_prop

@[fun_prop] theorem LPolyT_xi_poly : PolyT fun p : LCtx × LIdx => LPolyT_xi p.1 p.2 := by
  have hB := LPolyT_B_poly
  have h : PolyT fun p : LCtx × LIdx =>
      (Nat.bits (pow2P (lcPad p.1) (lcFl p.1).length + p.2.2.2 / pow2P (lcPad p.1) (lcFl p.1).length)) :=
    bits (add hB (div (snd (snd (snd id'))) hB))
  exact (LPolyT_dropLast h).congr fun _ => rfl

@[fun_prop] theorem LPolyT_eta_poly : PolyT fun p : LCtx × LIdx => LPolyT_eta p.1 p.2 := by
  have hB := LPolyT_B_poly
  have h : PolyT fun p : LCtx × LIdx =>
      (Nat.bits (pow2P (lcPad p.1) (lcFl p.1).length + p.2.2.2 % pow2P (lcPad p.1) (lcFl p.1).length)) :=
    bits (add hB (mod (snd (snd (snd id'))) hB))
  exact (LPolyT_dropLast h).congr fun _ => rfl

/-- One step of the fold of `lopEntry`. -/
def LPolyT_step (lc : LCtx) (x : LIdx) (st : List Bool × ℕ × List ℕ) : List Bool × ℕ × List ℕ :=
  (gfMul (lcFl lc) st.1 (LPolyT_xi lc x), st.2.1 + 1,
    if x.2.1.contains (hashP (lcP lc) (lcC lc) x.1 (st.2.1 + 1)) &&
        gfIp (gfMul (lcFl lc) st.1 (LPolyT_xi lc x)) (LPolyT_eta lc x)
      then st.2.2 ++ [st.2.1 + 1] else st.2.2)

theorem LPolyT_step_poly :
    PolyT fun q : (LCtx × LIdx) × (List Bool × ℕ × List ℕ) => LPolyT_step q.1.1 q.1.2 q.2 := by
  unfold LPolyT_step
  fun_prop

theorem LPolyT_gfZero_len (fl : List Bool) : (gfZero fl).length = fl.length := by
  simp [gfZero]

theorem LPolyT_gfOne_len (fl : List Bool) : (gfOne fl).length ≤ fl.length := by
  cases fl with
  | nil => simp [gfOne]
  | cons b t => simp [gfOne]

theorem LPolyT_gfMul_len (fl x y : List Bool) : (gfMul fl x y).length ≤ fl.length + y.length := by
  unfold gfMul
  induction y with
  | nil => simp [LPolyT_gfZero_len]
  | cons b y ih =>
    simp only [List.foldr_cons, List.length_cons]
    generalize List.foldr (fun (b : Bool) (acc : List Bool) =>
      if b then gfAdd (gfZ fl acc) x else gfZ fl acc) (gfZero fl) y = r at ih ⊢
    have h1 := LPolyT_gfZ_len fl r
    have h2 := LPolyT_gfAdd_len (gfZ fl r) x
    split <;> omega

theorem LPolyT_len_triple (s : List Bool × ℕ × List ℕ) :
    len s = len s.1 + len s.2.1 + len s.2.2 + 4 := by
  obtain ⟨a, b, c⟩ := s
  simp only [len_pair]
  omega

theorem LPolyT_len_natList (l : List ℕ) (M : ℕ) (h : ∀ e ∈ l, e ≤ M) :
    len l ≤ l.length * (3 * M + 4) + 2 := by
  induction l with
  | nil => simp [len_nil]
  | cons a l ih =>
    have ha : len a ≤ 3 * M + 2 := by
      have := LPolyT_len_nat_le a
      have := h a List.mem_cons_self
      omega
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    rw [len_cons, List.length_cons]
    nlinarith [ha, ih']

theorem LPolyT_pow2P_le (pad : List Unit) (k : ℕ) : pow2P pad k ≤ 2 ^ pad.length := by
  have key : ∀ (l : List Unit) (s : ℕ), l.foldl (fun a _ => 2 * a) s = s * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons e l ih => intro s; rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring
  unfold pow2P
  rw [key, one_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by simp)

theorem LPolyT_size_of_le (n m : ℕ) (h : n ≤ 2 ^ m) : Nat.size n ≤ m + 1 := by
  rw [Nat.size_le]
  calc n ≤ 2 ^ m := h
    _ < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem LPolyT_size_add (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ Nat.size a := Nat.lt_size_self a
  have hb : b < 2 ^ Nat.size b := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (Nat.size a + Nat.size b + 1) = 2 * 2 ^ (Nat.size a + Nat.size b) := by
    rw [pow_succ]; ring
  omega

theorem LPolyT_xi_len (lc : LCtx) (x : LIdx) :
    (LPolyT_xi lc x).length ≤ 2 * len (lc, x) + 4 := by
  unfold LPolyT_xi lcPad lcFl
  have hB := LPolyT_pow2P_le lc.1 (lc.2.2.2.2.2.length)
  have h1 : (Nat.bits (pow2P lc.1 lc.2.2.2.2.2.length + x.2.2 / pow2P lc.1 lc.2.2.2.2.2.length)).dropLast.length
      ≤ Nat.size (pow2P lc.1 lc.2.2.2.2.2.length + x.2.2 / pow2P lc.1 lc.2.2.2.2.2.length) := by
    rw [List.length_dropLast, Nat.size_eq_bits_len]
    omega
  have h2 := LPolyT_size_add (pow2P lc.1 lc.2.2.2.2.2.length) (x.2.2 / pow2P lc.1 lc.2.2.2.2.2.length)
  have h3 := LPolyT_size_of_le _ _ hB
  have h4 : Nat.size (x.2.2 / pow2P lc.1 lc.2.2.2.2.2.length) ≤ Nat.size x.2.2 :=
    Nat.size_le_size (Nat.div_le_self _ _)
  have hlc : len (lc, x) = len lc + len x + 2 := len_pair _ _
  have hlc1 : len lc = len lc.1 + len lc.2 + 2 := len_pair _ _
  have hx : len x = len x.1 + len x.2 + 2 := len_pair _ _
  have hx2 : len x.2 = len x.2.1 + len x.2.2 + 2 := len_pair _ _
  have hpad : lc.1.length ≤ len lc.1 := length_le_len _
  have hsz : len x.2.2 = 3 * Nat.size x.2.2 + 2 := len_nat _
  have hpad' : lc.1.length + 1 ≥ 0 := Nat.zero_le _
  omega

theorem LPolyT_step_inv (lc : LCtx) (x : LIdx) (n m : ℕ) (hfl : (lcFl lc).length ≤ n)
    (hξ : (LPolyT_xi lc x).length ≤ 2 * n + 4) (s : List Bool × ℕ × List ℕ)
    (hs : s.1.length ≤ 3 * n + 4 ∧ s.2.1 ≤ m ∧ s.2.2.length ≤ s.2.1 ∧ ∀ e ∈ s.2.2, e ≤ s.2.1)
    (hm : s.2.1 + 1 ≤ m) :
    (LPolyT_step lc x s).1.length ≤ 3 * n + 4 ∧ (LPolyT_step lc x s).2.1 ≤ m ∧
      (LPolyT_step lc x s).2.2.length ≤ (LPolyT_step lc x s).2.1 ∧
      ∀ e ∈ (LPolyT_step lc x s).2.2, e ≤ (LPolyT_step lc x s).2.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  obtain ⟨s1, k, l⟩ := s
  simp only at h1 h2 h3 h4 hm
  unfold LPolyT_step
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := LPolyT_gfMul_len (lcFl lc) s1 (LPolyT_xi lc x)
    omega
  · omega
  · split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · omega
  · intro e he
    split at he
    · simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · have := h4 e he
        omega
      · omega
    · have := h4 e he
      omega

theorem LPolyT_fold_inv (lc : LCtx) (x : LIdx) (n : ℕ) (hfl : (lcFl lc).length ≤ n)
    (hξ : (LPolyT_xi lc x).length ≤ 2 * n + 4) (ys : List Unit) :
    ∀ (s : List Bool × ℕ × List ℕ),
      (s.1.length ≤ 3 * n + 4 ∧ s.2.1 ≤ (lcPad lc).length ∧ s.2.2.length ≤ s.2.1 ∧ ∀ e ∈ s.2.2, e ≤ s.2.1) →
      s.2.1 + ys.length ≤ (lcPad lc).length →
      (((ys.foldl (fun st _ => LPolyT_step lc x st) s).1.length ≤ 3 * n + 4) ∧
        (ys.foldl (fun st _ => LPolyT_step lc x st) s).2.1 ≤ (lcPad lc).length ∧
        (ys.foldl (fun st _ => LPolyT_step lc x st) s).2.2.length ≤ (ys.foldl (fun st _ => LPolyT_step lc x st) s).2.1 ∧
        ∀ e ∈ (ys.foldl (fun st _ => LPolyT_step lc x st) s).2.2, e ≤ (ys.foldl (fun st _ => LPolyT_step lc x st) s).2.1) := by
  induction ys with
  | nil => intro s hs _; exact hs
  | cons e ys ih =>
    intro s hs hlen
    simp only [List.foldl_cons, List.length_cons] at hlen ⊢
    apply ih
    · exact LPolyT_step_inv lc x n _ hfl hξ s hs (by omega)
    · have : (LPolyT_step lc x s).2.1 = s.2.1 + 1 := rfl
      omega

theorem LPolyT_ctx_len (lc : LCtx) (x : LIdx) :
    (lcPad lc).length ≤ len (lc, x) ∧ (lcFl lc).length ≤ len (lc, x) := by
  unfold lcPad lcFl
  have e0 : len (lc, x) = len lc + len x + 2 := len_pair _ _
  have e1 : len lc = len lc.1 + len lc.2 + 2 := len_pair _ _
  have e2 : len lc.2 = len lc.2.1 + len lc.2.2 + 2 := len_pair _ _
  have e3 : len lc.2.2 = len lc.2.2.1 + len lc.2.2.2 + 2 := len_pair _ _
  have e4 : len lc.2.2.2 = len lc.2.2.2.1 + len lc.2.2.2.2 + 2 := len_pair _ _
  have e5 : len lc.2.2.2.2 = len lc.2.2.2.2.1 + len lc.2.2.2.2.2 + 2 := len_pair _ _
  have f1 := length_le_len lc.1
  have f2 := length_le_len lc.2.2.2.2.2
  constructor <;> omega

theorem LPolyT_poly_le (n : ℕ) : 3 * n * n + 16 * n + 22 ≤ 50 * (n + 1) ^ 50 := by
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 50 := Nat.pow_le_pow_right (by omega) (by norm_num)
  generalize hA : (n + 1) ^ 50 = A at h1 ⊢
  nlinarith [h1]

theorem LPolyT_entry_bound (lc : LCtx) (x : LIdx) (k : ℕ) :
    len ((((lcPad lc).take (lcN lc)).take k).foldl (fun st _ => LPolyT_step lc x st)
      (gfOne (lcFl lc), 0, [])) ≤ 3 * len (lc, x) * len (lc, x) + 16 * len (lc, x) + 22 := by
  obtain ⟨hp, hf⟩ := LPolyT_ctx_len lc x
  have hxi := LPolyT_xi_len lc x
  generalize len (lc, x) = n at hp hf hxi ⊢
  have hs0 : (gfOne (lcFl lc), (0 : ℕ), ([] : List ℕ)).1.length ≤ 3 * n + 4 ∧
      (gfOne (lcFl lc), (0 : ℕ), ([] : List ℕ)).2.1 ≤ (lcPad lc).length ∧
      (gfOne (lcFl lc), (0 : ℕ), ([] : List ℕ)).2.2.length ≤ (gfOne (lcFl lc), (0 : ℕ), ([] : List ℕ)).2.1 ∧
      ∀ e ∈ (gfOne (lcFl lc), (0 : ℕ), ([] : List ℕ)).2.2,
        e ≤ (gfOne (lcFl lc), (0 : ℕ), ([] : List ℕ)).2.1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := LPolyT_gfOne_len (lcFl lc)
      simp only
      omega
    · simp only
      omega
    · simp
    · simp
  have hlen0 : (0 : ℕ) + (((lcPad lc).take (lcN lc)).take k).length ≤ (lcPad lc).length := by
    simp
  have hI := LPolyT_fold_inv lc x n hf hxi (((lcPad lc).take (lcN lc)).take k) _ hs0 hlen0
  generalize (((lcPad lc).take (lcN lc)).take k).foldl (fun st _ => LPolyT_step lc x st)
    (gfOne (lcFl lc), (0 : ℕ), ([] : List ℕ)) = S at hI ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hI
  rw [LPolyT_len_triple]
  have a1 : len S.1 = 3 * S.1.length + 2 := len_bools _
  have a2 : len S.2.1 ≤ 3 * n + 2 := by
    have := LPolyT_len_nat_le S.2.1
    omega
  have a4 : S.2.2.length ≤ n := by omega
  have a3 : len S.2.2 ≤ S.2.2.length * (3 * n + 4) + 2 :=
    LPolyT_len_natList S.2.2 n (fun e he => (h4 e he).trans (by omega))
  have a5 : S.2.2.length * (3 * n + 4) ≤ n * (3 * n + 4) := Nat.mul_le_mul_right _ a4
  nlinarith [a1, a2, a3, a5, h1]

theorem LPolyT_entry : PolyT fun p : LCtx × LIdx => lopEntry p.1 p.2 := by
  have hstep : PolyT fun q : (LCtx × LIdx) × (List Bool × ℕ × List ℕ) × Unit =>
      LPolyT_step q.1.1 q.1.2 q.2.1 := by
    have h0 := LPolyT_step_poly
    exact PolyT.comp (f := fun r : (LCtx × LIdx) × (List Bool × ℕ × List ℕ) => LPolyT_step r.1.1 r.1.2 r.2)
      (g := fun q : (LCtx × LIdx) × (List Bool × ℕ × List ℕ) × Unit => (q.1, q.2.1)) h0 (by fun_prop)
  have hF : PolyT fun p : LCtx × LIdx =>
      ((lcPad p.1).take (lcN p.1)).foldl (fun st _ => LPolyT_step p.1 p.2 st) (gfOne (lcFl p.1), 0, []) :=
    PolyT.foldl (l := fun p : LCtx × LIdx => (lcPad p.1).take (lcN p.1))
      (a := fun p : LCtx × LIdx => (gfOne (lcFl p.1), (0 : ℕ), ([] : List ℕ)))
      (g := fun (p : LCtx × LIdx) (st : List Bool × ℕ × List ℕ) (_ : Unit) => LPolyT_step p.1 p.2 st)
      (by fun_prop) (by fun_prop) hstep
      ⟨fun n => 3 * n * n + 16 * n + 22, ⟨50, fun n => LPolyT_poly_le n⟩,
        fun x k => LPolyT_entry_bound x.1 x.2 k⟩
  exact (snd (snd hF)).congr fun p => rfl

theorem LPolyT_lwPre : PolyT lwPre := by
  have h : PolyT fun x : List Bool => RingCSP.Group3.decNats x := RingCSP.Group3.decNats_polyT
  unfold lwPre
  exact (prodMk (headD h (const 0)) (prodMk (getD h (const 1) (const 0))
    (prodMk (getD h (const 2) (const 0)) (getD h (const 3) (const 0))))).congr fun _ => rfl

theorem LPolyT_pickUpd : PolyT fun p : (ℕ × ℕ × Option (List ℕ)) × List ℕ => pickUpd p.1 p.2 := by
  unfold pickUpd
  fun_prop

end RingCSP.Sparse2
