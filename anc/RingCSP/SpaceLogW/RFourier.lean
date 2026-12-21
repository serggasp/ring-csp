module

public import RingCSP.SpaceLogW.RHom

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpace RingCSPSpecSpace2

variable {Q : Type}

/-- The value of a list of bits, most significant first, starting from `a`. -/
private def RFourier_bval (a : ℕ) (L : List Bool) : ℕ :=
  L.foldl (fun a b => 2 * a + b.toNat) a

private theorem RFourier_bval_bits (k : ℕ) : RFourier_bval 0 (Nat.bits k).reverse = k := by
  induction k using Nat.binaryRec' with
  | zero => simp [RFourier_bval]
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.reverse_cons]
    unfold RFourier_bval at ih ⊢
    rw [List.foldl_append, ih, Nat.bit_val]
    simp

private theorem RFourier_powLoop {G : Type} [CommRing G] (env : Q → G) (d i : ℕ) (hdi : d ≠ i)
    (L : List Bool) : ∀ (a : ℕ) (regs : ℕ → G), regs d = regs i ^ a →
      (L.flatMap fun b => if b then [RInstr.mul d d d, .mul d d i] else [.mul d d d]).foldl
        (rstep env) regs = Function.update regs d (regs i ^ RFourier_bval a L) := by
  induction L with
  | nil =>
    intro a regs h
    simp [RFourier_bval, ← h]
  | cons b L ih =>
    intro a regs h
    rw [List.flatMap_cons, List.foldl_append]
    have hi : ∀ v : G, Function.update regs d v i = regs i := fun v => by
      rw [Function.update_of_ne (Ne.symm hdi)]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, rstep]
      rw [ih (2 * a) _ (by rw [Function.update_self, hi, h, ← pow_add]; ring_nf)]
      rw [hi, Function.update_idem]
      simp [RFourier_bval]
    | true =>
      simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, rstep]
      rw [Function.update_self, hi, Function.update_idem]
      rw [ih (2 * a + 1) _ (by rw [Function.update_self, hi, h, ← pow_add, ← pow_succ]; ring_nf)]
      rw [hi, Function.update_idem]
      simp [RFourier_bval]

private theorem RFourier_pow {G : Type} [CommRing G] (env : Q → G) (d i k : ℕ) (hdi : d ≠ i)
    (regs : ℕ → G) :
    (rPowInto d i k : List (RInstr Q)).foldl (rstep env) regs =
      Function.update regs d (regs i ^ k) := by
  unfold rPowInto
  rw [List.foldl_cons]
  simp only [rstep]
  have hi : Function.update regs d (1 : G) i = regs i := by
    rw [Function.update_of_ne (Ne.symm hdi)]
  rw [RFourier_powLoop env d i hdi _ 0 _ (by rw [Function.update_self, hi, pow_zero]), hi,
    Function.update_idem, RFourier_bval_bits]

private theorem RFourier_natLoop {G : Type} [CommRing G] (env : Q → G) (d t : ℕ) (hdt : d ≠ t)
    (L : List Bool) : ∀ (a : ℕ) (regs : ℕ → G), regs t = 1 → regs d = (a : G) →
      (L.flatMap fun b => if b then [RInstr.add d d d, .add d d t] else [.add d d d]).foldl
        (rstep env) regs = Function.update regs d ((RFourier_bval a L : ℕ) : G) := by
  induction L with
  | nil =>
    intro a regs _ h
    simp [RFourier_bval, ← h]
  | cons b L ih =>
    intro a regs ht h
    rw [List.flatMap_cons, List.foldl_append]
    have hi : ∀ v : G, Function.update regs d v t = regs t := fun v => by
      rw [Function.update_of_ne (Ne.symm hdt)]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, rstep]
      rw [ih (2 * a) _ (by rw [hi, ht]) (by rw [Function.update_self, h]; push_cast; ring)]
      rw [Function.update_idem]
      simp [RFourier_bval]
    | true =>
      simp only [↓reduceIte, List.foldl_cons, List.foldl_nil, rstep]
      rw [Function.update_self, hi, Function.update_idem]
      rw [ih (2 * a + 1) _ (by rw [hi, ht]) (by rw [Function.update_self, h, ht]; push_cast; ring)]
      rw [Function.update_idem]
      simp [RFourier_bval]

private theorem RFourier_nat {G : Type} [CommRing G] (env : Q → G) (d t k : ℕ) (hdt : d ≠ t)
    (regs : ℕ → G) :
    ((rNatInto d t k : List (RInstr Q)).foldl (rstep env) regs) d = (k : G) ∧
      ∀ j, j ≠ d → j ≠ t → (rNatInto d t k : List (RInstr Q)).foldl (rstep env) regs j =
        regs j := by
  unfold rNatInto
  rw [List.foldl_cons, List.foldl_cons]
  simp only [rstep]
  rw [RFourier_natLoop env d t hdt _ 0 _
    (by rw [Function.update_of_ne (Ne.symm hdt), Function.update_self])
    (by rw [Function.update_self, Nat.cast_zero]), RFourier_bval_bits]
  refine ⟨by rw [Function.update_self], fun j hjd hjt => ?_⟩
  rw [Function.update_of_ne hjd, Function.update_of_ne hjd, Function.update_of_ne hjt]

/-- Clearing the registers of a list. -/
private theorem RFourier_zeros {G : Type} [CommRing G] (env : Q → G) (l : List ℕ) :
    ∀ regs : ℕ → G, (l.map (RInstr.zero (Q := Q))).foldl (rstep env) regs =
      fun j => if j ∈ l then 0 else regs j := by
  induction l with
  | nil => intro regs; simp
  | cons a l ih =>
    intro regs
    rw [List.map_cons, List.foldl_cons, ih]
    funext j
    simp only [rstep, Function.update_apply, List.mem_cons]
    by_cases h1 : j ∈ l <;> by_cases h2 : j = a <;> simp [h1, h2]

/-- A program naming only registers `< R`: frame and locality. -/
private theorem RFourier_local {G : Type} [CommRing G] (env : Q → G) (R : ℕ)
    (P : List (RInstr Q)) (hP : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < R) :
    ∀ regs regs' : ℕ → G, (∀ j < R, regs j = regs' j) →
      (∀ j < R, P.foldl (rstep env) regs j = P.foldl (rstep env) regs' j) ∧
      (∀ j, R ≤ j → P.foldl (rstep env) regs j = regs j) := by
  induction P with
  | nil => intro regs regs' h; exact ⟨h, fun _ _ => rfl⟩
  | cons ins P ih =>
    intro regs regs' h
    have hP' : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < R := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hins : ∀ i ∈ ins.regs, i < R := hP ins List.mem_cons_self
    have h1 : ∀ j < R, rstep env regs ins j = rstep env regs' ins j := by
      intro j hj
      cases ins <;> simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hins <;>
        simp only [rstep, Function.update_apply] <;> split_ifs <;>
        simp_all
    have h2 : ∀ j, R ≤ j → rstep env regs ins j = regs j := by
      intro j hj
      cases ins <;> simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hins <;>
        simp only [rstep] <;> rw [Function.update_of_ne (by omega)]
    obtain ⟨ih1, ih2⟩ := ih hP' _ _ h1
    refine ⟨ih1, fun j hj => ?_⟩
    rw [List.foldl_cons, ih2 j hj, h2 j hj]

private theorem RFourier_foldr_max_le (l : List ℕ) (N : ℕ) :
    l.foldr max 0 ≤ N ↔ ∀ x ∈ l, x ≤ N := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem RFourier_numRegs_le (P : List (RInstr Q)) (N : ℕ) :
    rNumRegs P ≤ N ↔ ∀ ins ∈ P, ∀ i ∈ ins.regs, i < N := by
  unfold rNumRegs
  rw [RFourier_foldr_max_le]
  simp only [List.mem_map, List.mem_flatMap]
  constructor
  · intro h ins hins i hi
    exact h (i + 1) ⟨i, ⟨ins, hins, hi⟩, rfl⟩
  · rintro h _ ⟨i, ⟨ins, hins, hi⟩, rfl⟩
    exact h ins hins i hi

/-- One block of the Fourier loop adds `y_p^{r−e} · (value of P p)` to register `R`. -/
private theorem RFourier_block {G : Type} [CommRing G] (env : Q → G) (R r e : ℕ)
    (P : List (RInstr Q)) (q : Q) (hR : 1 ≤ R) (hP : rNumRegs P ≤ R) (regs : ℕ → G) :
    ((List.range R).map RInstr.zero ++ P ++ [RInstr.query (R + 1) q] ++
        rPowInto (R + 2) (R + 1) (r - e) ++
          [RInstr.mul (R + 2) (R + 2) 0, RInstr.add R R (R + 2)]).foldl
      (rstep env) regs R = regs R + env q ^ (r - e) * rrun env P 0 := by
  rw [RFourier_numRegs_le] at hP
  simp only [List.foldl_append]
  rw [RFourier_zeros]
  set regs1 : ℕ → G := fun j => if j ∈ List.range R then 0 else regs j with hregs1
  obtain ⟨hl1, hl2⟩ := RFourier_local env R P hP regs1 (fun _ => 0)
    (fun j hj => by simp [hregs1, List.mem_range, hj])
  have h0 : P.foldl (rstep env) regs1 0 = rrun env P 0 := hl1 0 (by omega)
  have hRR : P.foldl (rstep env) regs1 R = regs R := by
    rw [hl2 R le_rfl]; simp [hregs1, List.mem_range]
  set regs2 := P.foldl (rstep env) regs1
  simp only [List.foldl_cons, List.foldl_nil]
  rw [RFourier_pow env _ _ _ (by omega)]
  simp only [rstep, Function.update_apply]
  simp only [show R ≠ R + 2 by omega, show R ≠ R + 1 by omega, show (0 : ℕ) ≠ R + 2 by omega,
    show (0 : ℕ) ≠ R + 1 by omega, ite_true, ite_false, h0, hRR]

private theorem RFourier_loop {G : Type} [CommRing G] (env : Q → G) (R r e : ℕ)
    (P : ℕ → List (RInstr Q)) (pt : ℕ → Q) (hR : 1 ≤ R) (hP : ∀ p < r, rNumRegs (P p) ≤ R) :
    ∀ n ≤ r, ∀ regs : ℕ → G,
      ((List.range n).flatMap fun p =>
        (List.range R).map RInstr.zero ++ P p ++ [.query (R + 1) (pt p)] ++
          rPowInto (R + 2) (R + 1) (r - e) ++ [.mul (R + 2) (R + 2) 0, .add R R (R + 2)]).foldl
        (rstep env) regs R =
      regs R + ∑ p ∈ Finset.range n, env (pt p) ^ (r - e) * rrun env (P p) 0 := by
  intro n
  induction n with
  | zero => intro _ regs; simp
  | succ n ih =>
    intro hn regs
    rw [List.range_succ, List.flatMap_append, List.foldl_append, List.flatMap_singleton,
      RFourier_block env R r e (P n) (pt n) hR (hP n (by omega)), ih (by omega),
      Finset.sum_range_succ, add_assoc]

private theorem RFourier_tail {G : Type} [CommRing G] (env : Q → G) (R u : ℕ) (hR : 1 ≤ R)
    {S : G} (regs : ℕ → G) (h : regs R = S) :
    ([RInstr.mul R R (R + 1), RInstr.zero 0, RInstr.add 0 0 R] : List (RInstr Q)).foldl
      (rstep env) ((rNatInto (R + 1) (R + 3) u : List (RInstr Q)).foldl (rstep env) regs) 0 =
      (u : G) * S := by
  obtain ⟨hn1, hn2⟩ := RFourier_nat env (R + 1) (R + 3) u (by omega) regs
  have hnR := hn2 R (by omega) (by omega)
  generalize (rNatInto (R + 1) (R + 3) u : List (RInstr Q)).foldl (rstep env) regs = regsB
    at hn1 hnR ⊢
  simp only [List.foldl_cons, List.foldl_nil, rstep, Function.update_apply]
  simp only [ite_true, show R ≠ 0 by omega, ite_false, hn1, hnR, h, zero_add]
  ring

private theorem RFourier_powRegs (d i k : ℕ) (ins : RInstr Q) (h : ins ∈ rPowInto d i k) :
    ∀ j ∈ ins.regs, j ≤ max d i := by
  intro j hj
  simp only [rPowInto, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨b, _, hb⟩
  · simp [RInstr.regs] at hj; omega
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    · subst hb; simp [RInstr.regs] at hj; omega
    · rcases hb with rfl | rfl <;> simp [RInstr.regs] at hj <;> omega

private theorem RFourier_natRegs (d t k : ℕ) (ins : RInstr Q) (h : ins ∈ rNatInto d t k) :
    ∀ j ∈ ins.regs, j ≤ max d t := by
  intro j hj
  simp only [rNatInto, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | rfl | ⟨b, _, hb⟩
  · simp [RInstr.regs] at hj; omega
  · simp [RInstr.regs] at hj; omega
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    · subst hb; simp [RInstr.regs] at hj; omega
    · rcases hb with rfl | rfl <;> simp [RInstr.regs] at hj <;> omega

private theorem RFourier_bitsLen (x y z : RInstr Q) (L : List Bool) :
    (L.flatMap fun b => if b then [x, y] else [z]).length ≤ 2 * L.length := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] <;> omega

private theorem RFourier_powLen (d i k : ℕ) :
    (rPowInto (Q := Q) d i k).length ≤ 1 + 2 * Nat.size k := by
  unfold rPowInto
  rw [List.length_cons]
  have := RFourier_bitsLen (RInstr.mul (Q := Q) d d d) (.mul d d i) (.mul d d d)
    (Nat.bits k).reverse
  rw [List.length_reverse, Nat.size_eq_bits_len] at this
  omega

private theorem RFourier_natLen (d t k : ℕ) :
    (rNatInto (Q := Q) d t k).length ≤ 2 + 2 * Nat.size k := by
  unfold rNatInto
  rw [List.length_cons, List.length_cons]
  have := RFourier_bitsLen (RInstr.add (Q := Q) d d d) (.add d d t) (.add d d d)
    (Nat.bits k).reverse
  rw [List.length_reverse, Nat.size_eq_bits_len] at this
  omega

private theorem RFourier_cost_le (cm co : ℕ) (L : List (RInstr Q)) :
    rBitCost cm co L ≤ L.length * (cm + co) := by
  induction L with
  | nil => simp [rBitCost]
  | cons ins L ih =>
    rw [← List.singleton_append, rBitCost_append, List.length_append, List.length_singleton]
    have : rBitCost cm co [ins] ≤ cm + co := by
      cases ins <;> simp [rBitCost]
    nlinarith

private theorem RFourier_loopCost (cm co R r e : ℕ) (P : ℕ → List (RInstr Q)) (pt : ℕ → Q)
    (n : ℕ) (hblock : ∀ p, rBitCost cm co ((List.range R).map RInstr.zero ++ P p ++
      [RInstr.query (R + 1) (pt p)] ++ rPowInto (R + 2) (R + 1) (r - e) ++
        [RInstr.mul (R + 2) (R + 2) 0, RInstr.add R R (R + 2)]) ≤
      rBitCost cm co (P p) + (R + 2 * Nat.size r + 4) * (cm + co)) :
    rBitCost cm co ((List.range n).flatMap fun p =>
      (List.range R).map RInstr.zero ++ P p ++ [RInstr.query (R + 1) (pt p)] ++
        rPowInto (R + 2) (R + 1) (r - e) ++
          [RInstr.mul (R + 2) (R + 2) 0, RInstr.add R R (R + 2)]) ≤
      ∑ p ∈ Finset.range n, rBitCost cm co (P p) +
        n * ((R + 2 * Nat.size r + 4) * (cm + co)) := by
  induction n with
  | zero => simp [rBitCost]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, rBitCost_append, List.flatMap_singleton,
      Finset.sum_range_succ]
    have := hblock n
    nlinarith

/-- **R1.** The value of the Fourier program: `u · Σ_{p<r} y_p^{r−e} · (value of P p)`. -/
theorem rFourier_run {G : Type} [CommRing G] (env : Q → G) (R r e u : ℕ)
    (P : ℕ → List (RInstr Q)) (pt : ℕ → Q) (hR : 1 ≤ R) (hP : ∀ p < r, rNumRegs (P p) ≤ R) :
    rrun env (rFourier R r e u P pt) 0 =
      (u : G) * ∑ p ∈ Finset.range r, env (pt p) ^ (r - e) * rrun env (P p) 0 := by
  rw [rrun, rFourier, List.foldl_append, List.foldl_append]
  apply RFourier_tail env R u hR
  rw [List.foldl_cons, RFourier_loop env R r e P pt hR hP r le_rfl]
  simp [rstep]

/-- **R1.** The registers of the Fourier program. -/
theorem rFourier_regs (R r e u : ℕ) (P : ℕ → List (RInstr Q)) (pt : ℕ → Q)
    (hP : ∀ p < r, rNumRegs (P p) ≤ R) :
    rNumRegs (rFourier R r e u P pt) ≤ R + 4 := by
  rw [RFourier_numRegs_le]
  intro ins hins j hj
  simp only [rFourier, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_map, List.not_mem_nil, or_false] at hins
  rcases hins with ((rfl | ⟨p, hp, h⟩) | h) | (rfl | rfl | rfl)
  · simp [RInstr.regs] at hj; omega
  · rcases h with (((⟨k, hk, rfl⟩ | h) | rfl) | h) | (rfl | rfl)
    · simp [RInstr.regs] at hj; omega
    · have := (RFourier_numRegs_le (P p) R).1 (hP p hp) ins h j hj; omega
    · simp [RInstr.regs] at hj; omega
    · have := RFourier_powRegs _ _ _ _ h j hj; omega
    · simp [RInstr.regs] at hj; omega
    · simp [RInstr.regs] at hj; omega
  · have := RFourier_natRegs _ _ _ _ h j hj; omega
  · simp [RInstr.regs] at hj; omega
  · simp [RInstr.regs] at hj; omega
  · simp [RInstr.regs] at hj; omega

/-- **R1.** The cost of the Fourier program. -/
theorem rFourier_cost (cm co R r e u : ℕ) (P : ℕ → List (RInstr Q)) (pt : ℕ → Q) :
    rBitCost cm co (rFourier R r e u P pt) ≤
      ∑ p ∈ Finset.range r, rBitCost cm co (P p) +
        (r + 1) * (R + 2 * Nat.size r + 2 * Nat.size u + 10) * (cm + co) := by
  have hloop := RFourier_loopCost (Q := Q) cm co R r e P pt r
  have hpow : (rPowInto (Q := Q) (R + 2) (R + 1) (r - e)).length ≤ 1 + 2 * Nat.size r :=
    (RFourier_powLen _ _ _).trans (by
      have := Nat.size_le_size (Nat.sub_le r e); omega)
  have hblock : ∀ p, rBitCost cm co ((List.range R).map RInstr.zero ++ P p ++
      [RInstr.query (R + 1) (pt p)] ++ rPowInto (R + 2) (R + 1) (r - e) ++
        [RInstr.mul (R + 2) (R + 2) 0, RInstr.add R R (R + 2)]) ≤
      rBitCost cm co (P p) + (R + 2 * Nat.size r + 4) * (cm + co) := by
    intro p
    simp only [rBitCost_append]
    have h1 := RFourier_cost_le cm co ((List.range R).map (RInstr.zero (Q := Q)))
    have h2 := RFourier_cost_le cm co [RInstr.query (R + 1) (pt p)]
    have h3 := RFourier_cost_le cm co (rPowInto (Q := Q) (R + 2) (R + 1) (r - e))
    have h4 := RFourier_cost_le cm co
      [RInstr.mul (Q := Q) (R + 2) (R + 2) 0, RInstr.add R R (R + 2)]
    simp only [List.length_map, List.length_range, List.length_cons,
      List.length_nil] at h1 h2 h4
    have h3' : rBitCost cm co (rPowInto (Q := Q) (R + 2) (R + 1) (r - e)) ≤
        (1 + 2 * Nat.size r) * (cm + co) := h3.trans (Nat.mul_le_mul_right _ hpow)
    nlinarith
  have hL := hloop hblock
  rw [rFourier, rBitCost_append, rBitCost_append]
  have h0 : ∀ L : List (RInstr Q), rBitCost cm co (RInstr.zero R :: L) ≤
      (cm + co) + rBitCost cm co L := by
    intro L
    rw [← List.singleton_append, rBitCost_append]
    have := RFourier_cost_le cm co [RInstr.zero (Q := Q) R]
    simp only [List.length_singleton, one_mul] at this
    omega
  have h0' := h0 ((List.range r).flatMap fun p =>
      (List.range R).map RInstr.zero ++ P p ++ [RInstr.query (R + 1) (pt p)] ++
        rPowInto (R + 2) (R + 1) (r - e) ++
          [RInstr.mul (R + 2) (R + 2) 0, RInstr.add R R (R + 2)])
  have hnat := (RFourier_cost_le cm co (rNatInto (Q := Q) (R + 1) (R + 3) u)).trans
    (Nat.mul_le_mul_right _ (RFourier_natLen (Q := Q) (R + 1) (R + 3) u))
  have hfin := RFourier_cost_le cm co
    [RInstr.mul (Q := Q) R R (R + 1), RInstr.zero 0, RInstr.add 0 0 R]
  simp only [List.length_cons, List.length_nil] at hfin
  have key : r * (R + 2 * Nat.size r + 4) + (1 + (2 + 2 * Nat.size u) + 3) ≤
      (r + 1) * (R + 2 * Nat.size r + 2 * Nat.size u + 10) := by nlinarith
  have key' := Nat.mul_le_mul_right (cm + co) key
  nlinarith

end RingCSP.SpaceLogW
