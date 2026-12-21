module

public import RingCSP.Circ.MDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Encodings of the circuit (private to this file) -/

instance P1_encGate {α : Type} [Enc α] : Enc (Gate α) :=
  ⟨fun g => Enc.toV (g.qubits, g.mat)⟩

instance P1_encCirc {α : Type} [Enc α] : Enc (Circ α) :=
  ⟨fun C => Enc.toV (C.n, C.x, C.y, C.gates)⟩

theorem P1_gate_qubits {α : Type} [Enc α] : PolyT fun g : Gate α => g.qubits :=
  PolyT.of_wd (f := fun t : List ℕ × List α => t.1) (by fun_prop) (fun g => (g.qubits, g.mat))
    (fun _ => rfl) (fun _ => rfl)

theorem P1_circ_n {α : Type} [Enc α] : PolyT fun C : Circ α => C.n :=
  PolyT.of_wd (f := fun t : ℕ × List Bool × List Bool × List (Gate α) => t.1) (by fun_prop)
    (fun C => (C.n, C.x, C.y, C.gates)) (fun _ => rfl) (fun _ => rfl)

theorem P1_circ_x {α : Type} [Enc α] : PolyT fun C : Circ α => C.x :=
  PolyT.of_wd (f := fun t : ℕ × List Bool × List Bool × List (Gate α) => t.2.1) (by fun_prop)
    (fun C => (C.n, C.x, C.y, C.gates)) (fun _ => rfl) (fun _ => rfl)

theorem P1_circ_y {α : Type} [Enc α] : PolyT fun C : Circ α => C.y :=
  PolyT.of_wd (f := fun t : ℕ × List Bool × List Bool × List (Gate α) => t.2.2.1) (by fun_prop)
    (fun C => (C.n, C.x, C.y, C.gates)) (fun _ => rfl) (fun _ => rfl)

theorem P1_circ_gates {α : Type} [Enc α] : PolyT fun C : Circ α => C.gates :=
  PolyT.of_wd (f := fun t : ℕ × List Bool × List Bool × List (Gate α) => t.2.2.2) (by fun_prop)
    (fun C => (C.n, C.x, C.y, C.gates)) (fun _ => rfl) (fun _ => rfl)

/-! ### Sorting (the insertion sort of `Cont/PMStepPolyT.lean`, copied) -/

private theorem P1_len_perm {β : Type} [Enc β] {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    len l₁ = len l₂ := by
  rw [len_list, len_list, (h.map _).sum_eq]

private theorem P1_oi_polyT {α β : Type} [Enc α] [Enc β] {r : α → β → β → Prop}
    [∀ x, DecidableRel (r x)] (hr : PolyT fun p : α × β × β => decide (r p.1 p.2.1 p.2.2)) :
    PolyT fun p : α × β × List β => p.2.2.orderedInsert (r p.1) p.2.1 := by
  have hf : PolyT fun q : (α × β × List β) × β => decide ¬ r q.1.1 q.1.2.1 q.2 :=
    PolyT.decide_not (hr.comp (g := fun q : (α × β × List β) × β => (q.1.1, q.1.2.1, q.2))
      (by fun_prop))
  have h : PolyT fun p : α × β × List β =>
      p.2.2.takeWhile (fun b => decide ¬ r p.1 p.2.1 b) ++
        p.2.1 :: p.2.2.dropWhile (fun b => decide ¬ r p.1 p.2.1 b) :=
    PolyT.append (PolyT.takeWhile hf (by fun_prop))
      (PolyT.cons' (by fun_prop) (PolyT.dropWhile hf (by fun_prop)))
  exact h.congr fun p => (List.orderedInsert_eq_take_drop _ _ _).symm

private theorem P1_isort_eq {β : Type} (r : β → β → Prop) [DecidableRel r] (l : List β) :
    l.insertionSort r = l.foldr (fun a c => c.orderedInsert r a) [] := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem P1_isort_polyT {α β : Type} [Enc α] [Enc β] {r : α → β → β → Prop}
    [∀ x, DecidableRel (r x)] (hr : PolyT fun p : α × β × β => decide (r p.1 p.2.1 p.2.2))
    {l : α → List β} (hl : PolyT l) : PolyT fun x => (l x).insertionSort (r x) := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).foldr (fun a c => c.orderedInsert (r x) a) [] := by
    refine PolyT.foldr (g := fun x a c => c.orderedInsert (r x) a) hl (PolyT.const []) (P1_oi_polyT hr)
      ⟨s, hs, fun x k => ?_⟩
    rw [← P1_isort_eq, P1_len_perm (List.perm_insertionSort _ _)]
    exact (len_drop_le _ _).trans (hls x)
  exact h.congr fun x => (P1_isort_eq _ _).symm

theorem P1_gate_mat {α : Type} [Enc α] : PolyT fun g : Gate α => g.mat :=
  PolyT.of_wd (f := fun t : List ℕ × List α => t.2) (by fun_prop)
    (fun g => (g.qubits, g.mat)) (fun _ => rfl) (fun _ => rfl)

/-- The product of a polynomial-time list of numbers is polynomial-time: its length is at most
the sum of the lengths of the factors, up to a constant. -/
theorem P1_prod_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).prod := by
  obtain ⟨t, ht, -, hlt⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).foldl (fun c e => c * e) 1 :=
    PolyT.foldl_add (l := l) (a := fun _ => 1) (g := fun _ c e => c * e) hl (PolyT.const 1)
      (by fun_prop) ⟨t, ht, fun x c e he => ?_⟩
  · refine h.congr fun x => ?_
    rw [List.prod_eq_foldl]
  · show len (c * e) ≤ len c + t (len x)
    exact (PolyT.len_mul_le c e).trans (Nat.add_le_add_left ((len_le_of_mem he).trans (hlt x)) _)

/-- `qden` is polynomial-time. -/
theorem P1_qden_polyT : PolyT fun g : Gate (List (ℤ × ℕ)) => qden g := by
  have hl : PolyT fun g : Gate (List (ℤ × ℕ)) => g.mat.flatMap fun e => e.map Prod.snd :=
    PolyT.flatMap (f := fun (_ : Gate (List (ℤ × ℕ))) (e : List (ℤ × ℕ)) => e.map Prod.snd)
      (by fun_prop) P1_gate_mat
  unfold qden
  exact PolyT.max' (PolyT.const 1) (P1_prod_polyT hl)

/-- `gateAt` is polynomial-time. -/
theorem P1_gateAt_polyT {α : Type} [Enc α] : PolyT fun p : Circ α × ℕ => gateAt p.1 p.2 := by
  unfold gateAt
  exact PolyT.getD (P1_circ_gates.comp (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')
    (PolyT.const (⟨[], []⟩ : Gate α))

/-! ### The active qubits and the idle test -/

/-- `actQ` is polynomial-time. -/
theorem P1_actQ_polyT {α : Type} [Enc α] : PolyT fun C : Circ α => actQ C := by
  have hq : PolyT fun C : Circ α => C.gates.flatMap fun g => g.qubits :=
    PolyT.flatMap (f := fun (_ : Circ α) (g : Gate α) => g.qubits)
      (P1_gate_qubits.comp (g := fun p : Circ α × Gate α => p.2) (by fun_prop))
      P1_circ_gates
  have hd : PolyT fun C : Circ α => (C.gates.flatMap fun g => g.qubits).dedup :=
    PolyT.dedup hq
  have hs : PolyT fun C : Circ α =>
      (C.gates.flatMap fun g => g.qubits).dedup.insertionSort (fun a b : ℕ => a ≤ b) :=
    P1_isort_polyT (r := fun (_ : Circ α) (a b : ℕ) => a ≤ b)
      (PolyT.decide_le (by fun_prop) (by fun_prop)) hd
  refine hs.congr fun C => ?_
  unfold actQ
  rw [List.mergeSort_eq_insertionSort]

/-- `idleOK` is polynomial-time. -/
theorem P1_idleOK_polyT {α : Type} [Enc α] : PolyT fun C : Circ α => idleOK C := by
  have hA : PolyT fun p : Circ α × ℕ => (actQ p.1).contains p.2 :=
    PolyT.contains (b := fun p : Circ α × ℕ => p.2) (l := fun p : Circ α × ℕ => actQ p.1)
      (PolyT.snd PolyT.id') (P1_actQ_polyT.comp (PolyT.fst PolyT.id'))
  have hB : PolyT fun p : Circ α × ℕ => (p.1.x.getD p.2 false == p.1.y.getD p.2 false) :=
    PolyT.beq' (PolyT.getD (P1_circ_x.comp (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')
        (PolyT.const false))
      (PolyT.getD (P1_circ_y.comp (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id') (PolyT.const false))
  have hf : PolyT fun p : Circ α × ℕ =>
      (actQ p.1).contains p.2 || (p.1.x.getD p.2 false == p.1.y.getD p.2 false) :=
    PolyT.or' hA hB
  have hsum : Unary fun C : Circ α => C.x.length + C.y.length :=
    Unary.add (Unary.of_length P1_circ_x) (Unary.of_length P1_circ_y)
  have hn : Unary fun C : Circ α => max C.x.length C.y.length :=
    Unary.of_le hsum (PolyT.max' (PolyT.length P1_circ_x) (PolyT.length P1_circ_y))
      fun C => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hr : PolyT fun C : Circ α => List.range (max C.x.length C.y.length) := PolyT.range hn
  unfold idleOK
  exact PolyT.all (f := fun (C : Circ α) (i : ℕ) =>
      (actQ C).contains i || (C.x.getD i false == C.y.getD i false)) hf hr

/-! ### Integer coordinate lists: size bounds -/

private theorem P1_size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b) (Nat.zero_le _) (Nat.zero_le _)

private theorem P1_size_add (c e : ℕ) : Nat.size (c + e) ≤ Nat.size c + Nat.size e + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self c
  have h2 := Nat.lt_size_self e
  have h3 : 2 ^ Nat.size c ≤ 2 ^ (Nat.size c + Nat.size e) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ Nat.size e ≤ 2 ^ (Nat.size c + Nat.size e) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

private theorem P1_len_addZ (a b : ℤ) : len (a + b) ≤ len a + len b := by
  rw [len_int, len_int, len_int]
  have := Nat.size_le_size (Int.natAbs_add_le a b)
  have := P1_size_add a.natAbs b.natAbs
  omega

theorem P1_sumZ_polyT {α : Type} [Enc α] {l : α → List ℤ} (hl : PolyT l) :
    PolyT fun x => (l x).sum := by
  obtain ⟨b, hb, hfb⟩ := PolyT.len_bound_mem (f := fun _ (e : ℤ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e + c) 0 :=
    PolyT.foldr_add (g := fun _ e c => e + c) hl (by fun_prop)
      (PolyT.addZ (by fun_prop) (by fun_prop))
      ⟨b, hb, fun x c e he => (P1_len_addZ e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.sum_eq_foldr]

/-- Every coordinate is at most `M` in absolute value. -/
def P1_B (l : List ℤ) (M : ℕ) : Prop := ∀ z ∈ l, z.natAbs ≤ M

private theorem P1_B_mono {l : List ℤ} {M M' : ℕ} (h : P1_B l M) (hM : M ≤ M') : P1_B l M' :=
  fun z hz => (h z hz).trans hM

private theorem P1_B_of_len (l : List ℤ) : P1_B l (2 ^ len l) := by
  intro z hz
  have h1 := len_le_of_mem hz
  rw [len_int] at h1
  have h2 := Nat.lt_size_self z.natAbs
  have h3 : 2 ^ Nat.size z.natAbs ≤ 2 ^ len l := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem P1_len_of_B (l : List ℤ) (E : ℕ) (h : P1_B l (2 ^ E)) :
    len l ≤ l.length * (3 * E + 10) + 2 := by
  rw [len_list]
  have hz : ∀ x ∈ l.map (fun a => len a + 2), x ≤ 3 * E + 10 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [len_int]
    have : Nat.size z.natAbs ≤ E + 1 := by
      rw [Nat.size_le]
      have := h z hz
      have : 2 ^ E < 2 ^ (E + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    omega
  have := List.sum_le_length_nsmul _ _ hz
  simp only [List.length_map, smul_eq_mul] at this
  omega

private theorem P1_getD_B {l : List ℤ} {M : ℕ} (h : P1_B l M) (i : ℕ) :
    (l.getD i 0).natAbs ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some z => simpa using h z (List.mem_of_getElem? hi)

private theorem P1_sum_B (l : List ℤ) (M : ℕ) (h : P1_B l M) : l.sum.natAbs ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have := Int.natAbs_add_le a l.sum
    nlinarith

private theorem P1_convZ_B (a b : List ℤ) (A Bb : ℕ) (ha : P1_B a A) (hb : P1_B b Bb) :
    P1_B (convZ a b) ((a.length + b.length) * (A * Bb)) := by
  intro z hz
  unfold convZ at hz
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨e, he, rfl⟩ := hz
  refine (P1_sum_B _ (A * Bb) ?_).trans ?_
  · intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨i, -, rfl⟩ := hw
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (P1_getD_B ha i) (P1_getD_B hb _)
  · simp only [List.length_map, List.length_range]
    exact Nat.mul_le_mul_right _ he

private theorem P1_getLast_eq (l : List ℤ) : (l.getLast?).getD 0 = l.getD (l.length - 1) 0 := by
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

private theorem P1_redStep_B (d : ℕ) (red l : List ℤ) (R M : ℕ) (hr : P1_B red R)
    (hl : P1_B l M) : P1_B (redStep d red l) (M * (1 + R)) := by
  intro z hz
  unfold redStep at hz
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨e, -, rfl⟩ := hz
  have h1 : P1_B l.dropLast M := fun w hw => hl w (List.dropLast_subset _ hw)
  have h2 : ((l.getLast?).getD 0).natAbs ≤ M := by rw [P1_getLast_eq]; exact P1_getD_B hl _
  refine (Int.natAbs_add_le _ _).trans ?_
  have h3 := P1_getD_B h1 e
  split_ifs
  · rw [Int.natAbs_mul]
    have := Nat.mul_le_mul h2 (P1_getD_B hr (e - (l.dropLast.length - d)))
    nlinarith
  · simp only [Int.natAbs_zero, add_zero]
    nlinarith

private theorem P1_padTo_B (d : ℕ) (l : List ℤ) (M : ℕ) (h : P1_B l M) : P1_B (padTo d l) M := by
  intro z hz
  unfold padTo at hz
  rcases List.mem_append.1 (List.mem_of_mem_take hz) with hz | hz
  · exact h z hz
  · rw [List.eq_of_mem_replicate hz]; simp

private theorem P1_padTo_length (d : ℕ) (l : List ℤ) : (padTo d l).length = d := by
  unfold padTo
  simp only [List.length_take, List.length_append, List.length_replicate]
  omega

/-! ### The reduction modulo `φ` as a fold -/

/-- One round of `redPoly` (the identity once the list is short). -/
def P1_rs (d : ℕ) (red l : List ℤ) : List ℤ := if l.length ≤ d then l else redStep d red l

/-- `n` rounds. -/
def P1_rsn (d : ℕ) (red : List ℤ) (n : ℕ) (l : List ℤ) : List ℤ :=
  (List.replicate n ()).foldl (fun c _ => P1_rs d red c) l

private theorem P1_rsn_fix (d : ℕ) (red l : List ℤ) (h : l.length ≤ d) :
    ∀ n, P1_rsn d red n l = l := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [P1_rsn, List.replicate_succ, List.foldl_cons]
    have : P1_rs d red l = l := by simp [P1_rs, h]
    rw [this]
    exact ih

private theorem P1_redPoly_eq (d : ℕ) (red : List ℤ) :
    ∀ (f : ℕ) (l : List ℤ), redPoly d red f l = padTo d (P1_rsn d red f l) := by
  intro f
  induction f with
  | zero => intro l; rfl
  | succ f ih =>
    intro l
    by_cases h : l.length ≤ d
    · simp only [redPoly, h, ↓reduceIte]
      rw [P1_rsn_fix d red l h]
    · simp only [redPoly, h, ↓reduceIte]
      rw [ih]
      have : P1_rs d red l = redStep d red l := by simp [P1_rs, h]
      congr 1
      rw [P1_rsn, P1_rsn, List.replicate_succ, List.foldl_cons, this]

private theorem P1_rsn_B (d : ℕ) (red : List ℤ) (R : ℕ) (hr : P1_B red R) :
    ∀ (n : ℕ) (l : List ℤ) (M : ℕ), P1_B l M →
      (P1_rsn d red n l).length ≤ l.length ∧ P1_B (P1_rsn d red n l) (M * (1 + R) ^ n) := by
  intro n
  induction n with
  | zero => intro l M h; simpa [P1_rsn] using h
  | succ n ih =>
    intro l M h
    have hs : P1_rsn d red (n + 1) l = P1_rsn d red n (P1_rs d red l) := by
      rw [P1_rsn, List.replicate_succ, List.foldl_cons]; rfl
    have h1 : (P1_rs d red l).length ≤ l.length ∧ P1_B (P1_rs d red l) (M * (1 + R)) := by
      unfold P1_rs
      split_ifs
      · exact ⟨le_rfl, P1_B_mono h (Nat.le_mul_of_pos_right _ (by omega))⟩
      · refine ⟨?_, P1_redStep_B d red l R M hr h⟩
        simp [redStep]
    obtain ⟨h2, h3⟩ := ih _ _ h1.2
    rw [hs]
    refine ⟨h2.trans h1.1, ?_⟩
    rw [pow_succ', ← mul_assoc]
    exact h3

/-- The bound of the reduction list. -/
def P1_R (red : List ℤ) : ℕ := (red.map Int.natAbs).sum

private theorem P1_R_B (red : List ℤ) : P1_B red (P1_R red) := by
  intro z hz
  exact List.le_sum_of_mem (List.mem_map_of_mem hz)

private theorem P1_pow_le (R n : ℕ) : (1 + R) ^ n ≤ 2 ^ (n * Nat.size (1 + R)) := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_size_self _).le n

/-- The rounds of the reduction are polynomial-time. -/
def P1_rsx (d : ℕ) (red l : List ℤ) : List ℤ :=
  (List.range (l.length - 1)).map fun e => (l.take (l.length - 1)).getD e 0 +
    (if (l.length - 1) - d ≤ e then l.getD (l.length - 1) 0 * red.getD (e - ((l.length - 1) - d)) 0
      else 0)

private theorem P1_rsx_eq (d : ℕ) (red l : List ℤ) : redStep d red l = P1_rsx d red l := by
  unfold redStep P1_rsx
  simp only [List.dropLast_eq_take, List.length_take, P1_getLast_eq]
  have : min (l.length - 1) l.length = l.length - 1 := by omega
  rw [this]

theorem P1_rs_polyT (d : ℕ) (red : List ℤ) : PolyT (P1_rs d red) := by
  have hn : PolyT fun l : List ℤ => l.length - 1 := PolyT.sub (PolyT.length PolyT.id') (PolyT.const 1)
  have hf : PolyT fun p : List ℤ × ℕ => (p.1.take (p.1.length - 1)).getD p.2 0 +
      (if (p.1.length - 1) - d ≤ p.2 then p.1.getD (p.1.length - 1) 0 *
        red.getD (p.2 - ((p.1.length - 1) - d)) 0 else 0) := by
    have h1 : PolyT fun p : List ℤ × ℕ => p.1.length - 1 := hn.comp (PolyT.fst PolyT.id')
    refine PolyT.addZ (PolyT.getD (PolyT.take h1 (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')
      (PolyT.const 0)) ?_
    exact PolyT.ite' (PolyT.decide_le (PolyT.sub h1 (PolyT.const d)) (PolyT.snd PolyT.id'))
      (PolyT.mulZ (PolyT.getD (PolyT.fst PolyT.id') h1 (PolyT.const 0))
        (PolyT.getD (PolyT.const red) (PolyT.sub (PolyT.snd PolyT.id')
          (PolyT.sub h1 (PolyT.const d))) (PolyT.const 0)))
      (PolyT.const 0)
  have hx : PolyT (P1_rsx d red) := by
    unfold P1_rsx
    exact PolyT.map (f := fun (l : List ℤ) (e : ℕ) => (l.take (l.length - 1)).getD e 0 +
      (if (l.length - 1) - d ≤ e then l.getD (l.length - 1) 0 *
        red.getD (e - ((l.length - 1) - d)) 0 else 0)) hf
      (PolyT.range (Unary.of_le (Unary.of_length PolyT.id') hn fun _ => Nat.sub_le _ _))
  have h : PolyT fun l : List ℤ => if l.length ≤ d then l else P1_rsx d red l :=
    PolyT.ite' (PolyT.decide_le (PolyT.length PolyT.id') (PolyT.const d)) PolyT.id' hx
  exact h.congr fun l => by rw [P1_rs, P1_rsx_eq]

/-- `redPolyF` is polynomial-time. -/
theorem P1_redPolyF_polyT (d : ℕ) (red : List ℤ) : PolyT (redPolyF d red) := by
  have hrun : PolyT fun l : List ℤ => P1_rsn d red (l.length + 1) l := by
    unfold P1_rsn
    refine PolyT.foldl (l := fun l : List ℤ => List.replicate (l.length + 1) ()) (a := fun l => l)
      (g := fun _ c _ => P1_rs d red c)
      (Unary.add (Unary.of_length PolyT.id') (Unary.const 1)) PolyT.id'
      ((P1_rs_polyT d red).comp (PolyT.fst (PolyT.snd PolyT.id'))) ⟨fun n =>
        n * (3 * (n + (n + 1) * Nat.size (1 + P1_R red)) + 10) + 2, ?_, fun l k => ?_⟩
    · exact (PB.id'.mul (((PB.const 3).mul (PB.id'.add ((PB.id'.add (PB.const 1)).mul
        (PB.const _)))).add (PB.const 10))).add (PB.const 2)
    · rw [List.take_replicate]
      obtain ⟨h1, h2⟩ := P1_rsn_B d red _ (P1_R_B red) (min k (l.length + 1)) l _ (P1_B_of_len l)
      have hm : min k (l.length + 1) ≤ len l + 1 := by have := length_le_len l; omega
      have h3 : P1_B (P1_rsn d red (min k (l.length + 1)) l)
          (2 ^ (len l + (len l + 1) * Nat.size (1 + P1_R red))) := by
        refine P1_B_mono h2 ?_
        rw [pow_add]
        refine Nat.mul_le_mul le_rfl ((P1_pow_le _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_))
        exact Nat.mul_le_mul_right _ hm
      have h4 := P1_len_of_B _ _ h3
      have h5 := length_le_len l
      have h6 : (P1_rsn d red (min k (l.length + 1)) l).length *
          (3 * (len l + (len l + 1) * Nat.size (1 + P1_R red)) + 10) ≤
          len l * (3 * (len l + (len l + 1) * Nat.size (1 + P1_R red)) + 10) :=
        Nat.mul_le_mul_right _ (h1.trans h5)
      unfold P1_rsn at h4 h6
      dsimp only
      omega
  have hpad : PolyT (padTo d) := by
    unfold padTo
    exact PolyT.take (PolyT.const d) (PolyT.append PolyT.id' (PolyT.const _))
  exact (hpad.comp hrun).congr fun l => by rw [redPolyF, P1_redPoly_eq]

/-! ### The parser as a fold -/

/-- `chunks` with the fuel cut by the length of the list (equal to `chunks` when `0 < s` or the
list is empty, `P1_chunks_eq`). -/
def P1_chk (s f : ℕ) (l : List ℕ) : List (List ℕ) :=
  ((List.range (min f l.length)).filter fun i => !(l.drop (i * s)).isEmpty).map
    fun i => (l.drop (i * s)).take s

private theorem P1_chunks_gen (s : ℕ) : ∀ (f : ℕ) (l : List ℕ), chunks s f l =
    ((List.range f).filter fun i => !(l.drop (i * s)).isEmpty).map
      fun i => (l.drop (i * s)).take s := by
  intro f
  induction f with
  | zero => intro l; simp [chunks]
  | succ f ih =>
    intro l
    rcases l with _ | ⟨a, t⟩
    · simp [chunks]
    · rw [chunks, ih, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have e : ∀ i, (a :: t).drop ((i + 1) * s) = ((a :: t).drop s).drop (i * s) := by
        intro i; rw [List.drop_drop]; congr 1; ring
      simp only [zero_mul, List.drop_zero, List.isEmpty_cons, Bool.not_false, ite_true,
        List.map_cons, List.map_map]
      congr 1
      simp only [Function.comp_def, e, Nat.succ_eq_add_one]
      exact fun h => List.cons_ne_nil _ _ h

private theorem P1_chunks_eq (s f : ℕ) (l : List ℕ) (h : 0 < s ∨ l = []) :
    chunks s f l = P1_chk s f l := by
  rcases h with h | rfl
  · rw [P1_chunks_gen, P1_chk]
    congr 1
    rcases le_total f l.length with hf | hf
    · rw [Nat.min_eq_left hf]
    · rw [Nat.min_eq_right hf]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hf
      rw [List.range_add, List.filter_append]
      have : (((List.range e).map (l.length + ·)).filter
          fun i => !(l.drop (i * s)).isEmpty) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        simp only [List.mem_map, List.mem_range] at hi
        obtain ⟨j, -, rfl⟩ := hi
        have : l.length ≤ (l.length + j) * s := by nlinarith
        simp [List.drop_eq_nil_of_le this]
      rw [this, List.append_nil]
  · cases f <;> simp [chunks, P1_chk]

private theorem P1_chk_min (s f M : ℕ) (l : List ℕ) (h : l.length ≤ M) :
    P1_chk s (min f M) l = P1_chk s f l := by
  unfold P1_chk
  congr 3
  omega

/-- One entry, through `P1_chk`. -/
def P1_dec (d : ℕ) (l : List ℕ) : List (ℤ × ℕ) :=
  (P1_chk 2 d l).map fun p => (zdecC (p.getD 0 0), p.getD 1 1)

private theorem P1_dec_eq (d : ℕ) : decEntry d = P1_dec d := by
  funext l
  rw [decEntry, P1_dec, P1_chunks_eq 2 d l (Or.inl two_pos)]

/-- The number of numbers of the gate at the head of `r`, its arity included. -/
def P1_cnt (d : ℕ) (r : List ℕ) : ℕ :=
  entCnt d (r.headD 0) (r.drop (1 + r.headD 0)).length

/-- The gate at the head of `r`, with the fuel `f` of its `chunks`. -/
def P1_gate (d f : ℕ) (r : List ℕ) : Gate (List (ℤ × ℕ)) :=
  ⟨(r.drop 1).take (r.headD 0),
    (P1_chk (2 * d) f ((r.drop (1 + r.headD 0)).take (P1_cnt d r))).map (P1_dec d)⟩

/-- The position of the next gate (clamped by the length). -/
def P1_next (d : ℕ) (l : List ℕ) (pos : ℕ) : ℕ :=
  min (pos + (1 + (l.drop pos).headD 0) + P1_cnt d (l.drop pos)) l.length

/-- The parser state: fuel, gates left, position, the list of (clamped fuel, position). -/
abbrev P1_St : Type := ℕ × ℕ × ℕ × List (ℕ × ℕ)

/-- One round of the parser. -/
def P1_step (d : ℕ) (l : List ℕ) (s : P1_St) : P1_St :=
  if s.1 = 0 ∨ s.2.1 = 0 then s
  else (s.1 - 1, s.2.1 - 1, P1_next d l s.2.2.1,
    s.2.2.2 ++ [(min s.1 (l.length + 1), min s.2.2.1 l.length)])

private theorem P1_drop_min (l : List ℕ) (p : ℕ) : l.drop (min p l.length) = l.drop p := by
  rcases le_total p l.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le le_rfl]

private theorem P1_stuck (d : ℕ) (l : List ℕ) (f pos : ℕ) (acc : List (ℕ × ℕ)) :
    ∀ n : ℕ, (List.replicate n ()).foldl (fun s _ => P1_step d l s) (f, 0, pos, acc) =
      (f, 0, pos, acc) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have : P1_step d l (f, 0, pos, acc) = (f, 0, pos, acc) := by simp [P1_step]
    rw [this, ih]

private theorem P1_fold (d : ℕ) (l : List ℕ) : ∀ (f g pos : ℕ) (acc : List (ℕ × ℕ)),
    ((List.replicate f ()).foldl (fun s _ => P1_step d l s) (f, g, pos, acc)).2.2.2.map
      (fun q => P1_gate d q.1 (l.drop q.2)) =
    acc.map (fun q => P1_gate d q.1 (l.drop q.2)) ++ parseGates d f g (l.drop pos) := by
  intro f
  induction f with
  | zero => intro g pos acc; simp [parseGates]
  | succ f ih =>
    intro g pos acc
    cases g with
    | zero =>
      rw [List.replicate_succ, List.foldl_cons]
      have : P1_step d l (f + 1, 0, pos, acc) = (f + 1, 0, pos, acc) := by simp [P1_step]
      rw [this, P1_stuck]
      simp [parseGates]
    | succ g =>
      rw [List.replicate_succ, List.foldl_cons]
      have hs : P1_step d l (f + 1, g + 1, pos, acc) = (f, g, P1_next d l pos,
          acc ++ [(min (f + 1) (l.length + 1), min pos l.length)]) := by simp [P1_step]
      rw [hs, ih, List.map_append, List.append_assoc]
      congr 1
      simp only [List.map_cons, List.map_nil, List.singleton_append, parseGates]
      have hn : l.drop (P1_next d l pos) =
          ((l.drop pos).drop (1 + (l.drop pos).headD 0)).drop (P1_cnt d (l.drop pos)) := by
        rw [P1_next, P1_drop_min, List.drop_drop, List.drop_drop, Nat.add_assoc]
      rw [hn, P1_drop_min]
      congr 1
      simp only [P1_gate, P1_cnt, P1_dec_eq]
      congr 2
      have hle : (((l.drop pos).drop (1 + (l.drop pos).headD 0)).take
          (entCnt d ((l.drop pos).headD 0)
            ((l.drop pos).drop (1 + (l.drop pos).headD 0)).length)).length ≤ l.length := by
        simp only [List.length_take, List.length_drop]; omega
      rw [P1_chk_min _ _ _ _ (by omega), P1_chunks_eq]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · right; simp [entCnt]
      · left; omega

/-! ### The parser is polynomial-time -/

theorem P1_chk_polyT {α : Type} [Enc α] (s : ℕ) {f : α → ℕ} {l : α → List ℕ} (hf : PolyT f)
    (hl : PolyT l) : PolyT fun x => P1_chk s (f x) (l x) := by
  have hd : PolyT fun p : α × ℕ => (l p.1).drop (p.2 * s) :=
    PolyT.drop (PolyT.mul (PolyT.snd PolyT.id') (PolyT.const s)) (hl.comp (PolyT.fst PolyT.id'))
  have hr : PolyT fun x => List.range (min (f x) (l x).length) :=
    PolyT.range (PolyT.unary_min_length hf hl)
  have hfl : PolyT fun x => (List.range (min (f x) (l x).length)).filter
      fun i => !((l x).drop (i * s)).isEmpty :=
    PolyT.filter (f := fun x i => !((l x).drop (i * s)).isEmpty) (PolyT.not' (PolyT.isEmpty hd)) hr
  unfold P1_chk
  exact PolyT.map (f := fun x i => ((l x).drop (i * s)).take s)
    (PolyT.take (PolyT.const s) hd) hfl

theorem P1_zdecC_polyT : PolyT zdecC := by
  unfold zdecC
  exact PolyT.ite' (c := fun a : ℕ => a % 2 = 0)
    (PolyT.decide_eq (PolyT.mod PolyT.id' (PolyT.const 2)) (PolyT.const 0))
    (PolyT.natCast (PolyT.div PolyT.id' (PolyT.const 2)))
    (PolyT.negZ (PolyT.natCast (PolyT.div (PolyT.add PolyT.id' (PolyT.const 1)) (PolyT.const 2))))

theorem P1_dec_polyT (d : ℕ) : PolyT (P1_dec d) := by
  have hp : PolyT fun p : List ℕ => (zdecC (p.getD 0 0), p.getD 1 1) :=
    PolyT.prodMk (P1_zdecC_polyT.comp (PolyT.getD PolyT.id' (PolyT.const 0) (PolyT.const 0)))
      (PolyT.getD PolyT.id' (PolyT.const 1) (PolyT.const 1))
  unfold P1_dec
  exact PolyT.map (f := fun (_ : List ℕ) (p : List ℕ) => (zdecC (p.getD 0 0), p.getD 1 1))
    (hp.comp (PolyT.snd PolyT.id')) (P1_chk_polyT 2 (PolyT.const d) PolyT.id')

theorem P1_entCnt_polyT {α : Type} [Enc α] (d : ℕ) {k : α → ℕ} {r : α → List ℕ} (hk : PolyT k)
    (hr : PolyT r) : PolyT fun x => entCnt d (k x) (r x).length := by
  have hL : PolyT fun x => Nat.log 2 (r x).length :=
    (PolyT.log2' (PolyT.length hr)).congr fun _ => Nat.log2_eq_log_two
  have he : Unary fun x => min (k x) (Nat.log 2 (r x).length + 1) :=
    Unary.of_le (Unary.add (Unary.of_length hr) (Unary.const 1))
      (PolyT.min' hk (PolyT.add hL (PolyT.const 1)))
      fun x => (min_le_right _ _).trans (Nat.add_le_add_right (Nat.log_le_self _ _) 1)
  unfold entCnt
  exact PolyT.mul (PolyT.pow_unary (PolyT.const 4) he) (PolyT.const _)

theorem P1_cnt_polyT (d : ℕ) : PolyT (P1_cnt d) := by
  unfold P1_cnt
  exact P1_entCnt_polyT d (PolyT.headD PolyT.id' (PolyT.const 0))
    (PolyT.drop (PolyT.add (PolyT.const 1) (PolyT.headD PolyT.id' (PolyT.const 0))) PolyT.id')

theorem P1_gate_polyT (d : ℕ) : PolyT fun p : ℕ × List ℕ => P1_gate d p.1 p.2 := by
  have hk : PolyT fun p : ℕ × List ℕ => p.2.headD 0 :=
    PolyT.headD (PolyT.snd PolyT.id') (PolyT.const 0)
  have hq : PolyT fun p : ℕ × List ℕ => (p.2.drop 1).take (p.2.headD 0) :=
    PolyT.take hk (PolyT.drop (PolyT.const 1) (PolyT.snd PolyT.id'))
  have hpc : PolyT fun p : ℕ × List ℕ => (p.2.drop (1 + p.2.headD 0)).take (P1_cnt d p.2) :=
    PolyT.take ((P1_cnt_polyT d).comp (PolyT.snd PolyT.id'))
      (PolyT.drop (PolyT.add (PolyT.const 1) hk) (PolyT.snd PolyT.id'))
  have hm : PolyT fun p : ℕ × List ℕ =>
      (P1_chk (2 * d) p.1 ((p.2.drop (1 + p.2.headD 0)).take (P1_cnt d p.2))).map (P1_dec d) :=
    PolyT.map (f := fun (_ : ℕ × List ℕ) e => P1_dec d e)
      ((P1_dec_polyT d).comp (PolyT.snd PolyT.id'))
      (P1_chk_polyT (2 * d) (PolyT.fst PolyT.id') hpc)
  exact PolyT.of_wd (f := fun p : ℕ × List ℕ => ((p.2.drop 1).take (p.2.headD 0),
      (P1_chk (2 * d) p.1 ((p.2.drop (1 + p.2.headD 0)).take (P1_cnt d p.2))).map (P1_dec d)))
    (PolyT.prodMk hq hm) id (fun _ => rfl) (fun _ => rfl)

theorem P1_next_polyT (d : ℕ) : PolyT fun p : List ℕ × ℕ => P1_next d p.1 p.2 := by
  have hr : PolyT fun p : List ℕ × ℕ => p.1.drop p.2 :=
    PolyT.drop (PolyT.snd PolyT.id') (PolyT.fst PolyT.id')
  unfold P1_next
  exact PolyT.min' (PolyT.add (PolyT.add (PolyT.snd PolyT.id')
      (PolyT.add (PolyT.const 1) (PolyT.headD hr (PolyT.const 0))))
      ((P1_cnt_polyT d).comp hr)) (PolyT.length (PolyT.fst PolyT.id'))

theorem P1_step_polyT (d : ℕ) : PolyT fun p : List ℕ × P1_St × Unit => P1_step d p.1 p.2.1 := by
  have hs : PolyT fun p : List ℕ × P1_St × Unit => p.2.1 := PolyT.fst (PolyT.snd PolyT.id')
  have hl : PolyT fun p : List ℕ × P1_St × Unit => p.1 := PolyT.fst PolyT.id'
  have hf : PolyT fun p : List ℕ × P1_St × Unit => p.2.1.1 := PolyT.fst hs
  have hg : PolyT fun p : List ℕ × P1_St × Unit => p.2.1.2.1 := PolyT.fst (PolyT.snd hs)
  have hpos : PolyT fun p : List ℕ × P1_St × Unit => p.2.1.2.2.1 :=
    PolyT.fst (PolyT.snd (PolyT.snd hs))
  have hacc : PolyT fun p : List ℕ × P1_St × Unit => p.2.1.2.2.2 :=
    PolyT.snd (PolyT.snd (PolyT.snd hs))
  have hnx : PolyT fun p : List ℕ × P1_St × Unit => P1_next d p.1 p.2.1.2.2.1 :=
    (P1_next_polyT d).comp (g := fun p : List ℕ × P1_St × Unit => (p.1, p.2.1.2.2.1))
      (PolyT.prodMk hl hpos)
  have hlen : PolyT fun p : List ℕ × P1_St × Unit => p.1.length := PolyT.length hl
  have hnew : PolyT fun p : List ℕ × P1_St × Unit => ((p.2.1.1 - 1, p.2.1.2.1 - 1,
      P1_next d p.1 p.2.1.2.2.1, p.2.1.2.2.2 ++ [(min p.2.1.1 (p.1.length + 1),
        min p.2.1.2.2.1 p.1.length)]) : P1_St) :=
    PolyT.prodMk (PolyT.sub hf (PolyT.const 1)) (PolyT.prodMk (PolyT.sub hg (PolyT.const 1))
      (PolyT.prodMk hnx (PolyT.append hacc (PolyT.cons' (PolyT.prodMk
        (PolyT.min' hf (PolyT.add hlen (PolyT.const 1))) (PolyT.min' hpos hlen))
        (PolyT.const [])))))
  unfold P1_step
  exact PolyT.ite' (c := fun p : List ℕ × P1_St × Unit => p.2.1.1 = 0 ∨ p.2.1.2.1 = 0)
    (PolyT.decide_or (PolyT.decide_eq hf (PolyT.const 0)) (PolyT.decide_eq hg (PolyT.const 0)))
    hs hnew

private theorem P1_len_le_len (l : List ℕ) {a : ℕ} (h : a ≤ l.length + 1) :
    len a ≤ 3 * len l + 5 := by
  have h1 := len_nat_mono h
  have h2 := length_le_len l
  have h3 : len (l.length + 1) ≤ 3 * (l.length + 1) + 2 := by
    rw [len_nat]
    have : Nat.size (l.length + 1) ≤ l.length + 1 := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  omega

private theorem P1_len_step (d : ℕ) (l : List ℕ) (s : P1_St) :
    len (P1_step d l s) ≤ len s + (12 * len l + 30) := by
  obtain ⟨f, g, pos, acc⟩ := s
  unfold P1_step
  split
  · omega
  · dsimp only
    have e := len_append acc [(min f (l.length + 1), min pos l.length)]
    have h1 := len_nat_mono (Nat.sub_le f 1)
    have h2 := len_nat_mono (Nat.sub_le g 1)
    have h3 := P1_len_le_len l (a := P1_next d l pos) (by unfold P1_next; omega)
    have h4 := P1_len_le_len l (a := min f (l.length + 1)) (by omega)
    have h5 := P1_len_le_len l (a := min pos l.length) (by omega)
    simp only [len_pair, len_cons, len_nil] at e ⊢
    omega

/-- The run of the parser on the number list. -/
def P1_run (d : ℕ) (l : List ℕ) : P1_St :=
  (List.replicate (l.length + 1) ()).foldl (fun s _ => P1_step d l s)
    ((l.length + 1, (l.drop 1).headD 0, 2 + 2 * l.headD 0, []) : P1_St)

/-- The gates, as a fold followed by a map. -/
theorem P1_gates_polyT (d : ℕ) : PolyT fun l : List ℕ =>
    parseGates d (l.length + 1) ((l.drop 1).headD 0) (l.drop (2 + 2 * l.headD 0)) := by
  have hfold : PolyT fun l : List ℕ => P1_run d l := by
    unfold P1_run
    refine PolyT.foldl_add (l := fun l : List ℕ => List.replicate (l.length + 1) ())
      (a := fun l : List ℕ => ((l.length + 1, (l.drop 1).headD 0, 2 + 2 * l.headD 0, []) : P1_St))
      (g := fun l s _ => P1_step d l s)
      (Unary.add (Unary.of_length PolyT.id') (Unary.const 1))
      (PolyT.prodMk (PolyT.add (PolyT.length PolyT.id') (PolyT.const 1))
        (PolyT.prodMk (PolyT.headD (PolyT.drop (PolyT.const 1) PolyT.id') (PolyT.const 0))
          (PolyT.prodMk (PolyT.add (PolyT.const 2) (PolyT.mul (PolyT.const 2)
            (PolyT.headD PolyT.id' (PolyT.const 0)))) (PolyT.const []))))
      (P1_step_polyT d)
      ⟨fun n => 12 * n + 30, (PB.mul (PB.const 12) PB.id').add (PB.const 30),
        fun x c _ _ => P1_len_step d x c⟩
  have hacc : PolyT fun l : List ℕ => (P1_run d l).2.2.2 :=
    PolyT.snd (PolyT.snd (PolyT.snd (f := fun l : List ℕ => P1_run d l) hfold))
  have hG : PolyT fun p : List ℕ × (ℕ × ℕ) => P1_gate d p.2.1 (p.1.drop p.2.2) :=
    PolyT.comp (f := fun p : ℕ × List ℕ => P1_gate d p.1 p.2)
      (g := fun p : List ℕ × (ℕ × ℕ) => (p.2.1, p.1.drop p.2.2)) (P1_gate_polyT d)
      (PolyT.prodMk (PolyT.fst (PolyT.snd PolyT.id'))
          (PolyT.drop (PolyT.snd (PolyT.snd PolyT.id')) (PolyT.fst PolyT.id')))
  have hmap : PolyT fun l : List ℕ => (P1_run d l).2.2.2.map
        (fun q => P1_gate d q.1 (l.drop q.2)) :=
    PolyT.map (f := fun (l : List ℕ) (q : ℕ × ℕ) => P1_gate d q.1 (l.drop q.2))
      (l := fun l : List ℕ => (P1_run d l).2.2.2) hG hacc
  refine hmap.congr fun l => ?_
  rw [P1_run, P1_fold, List.map_nil, List.nil_append]

/-! ### The parser -/

/-- The parser `cParse d` is polynomial-time (fuel recursion over the gates; see the plan). -/
theorem P1_cParse_polyT (d : ℕ) : PolyT (cParse d) := by
  have hb : PolyT fun p : List ℕ × ℕ => p.2 == 1 :=
    PolyT.beq' (PolyT.snd PolyT.id') (PolyT.const 1)
  have hn : PolyT fun l : List ℕ => l.headD 0 := PolyT.headD PolyT.id' (PolyT.const 0)
  have hx : PolyT fun l : List ℕ => ((l.drop 2).take (l.headD 0)).map fun b => b == 1 :=
    PolyT.map (f := fun (_ : List ℕ) (b : ℕ) => b == 1) hb
      (PolyT.take hn (PolyT.drop (PolyT.const 2) PolyT.id'))
  have hy : PolyT fun l : List ℕ =>
      ((l.drop (2 + l.headD 0)).take (l.headD 0)).map fun b => b == 1 :=
    PolyT.map (f := fun (_ : List ℕ) (b : ℕ) => b == 1) hb
      (PolyT.take hn (PolyT.drop (PolyT.add (PolyT.const 2) hn) PolyT.id'))
  have hL : PolyT (cParseL d) :=
    PolyT.of_wd (f := fun l : List ℕ => (l.headD 0,
        ((l.drop 2).take (l.headD 0)).map (fun b => b == 1),
        ((l.drop (2 + l.headD 0)).take (l.headD 0)).map (fun b => b == 1),
        parseGates d (l.length + 1) ((l.drop 1).headD 0) (l.drop (2 + 2 * l.headD 0))))
      (PolyT.prodMk hn (PolyT.prodMk hx (PolyT.prodMk hy (P1_gates_polyT d))))
      id (fun _ => rfl) (fun _ => rfl)
  exact PolyT.comp (f := cParseL d) (g := RingCSP.Group3.decNats) hL RingCSP.Group3.decNats_polyT

/-! ### The scaled entries, the parameters and the tables (heavy; see the plan) -/

/-! ### The product in `ℤ[t]/(φ)` and the folded scalars -/

/-- `convZ` with the inner range clamped by the lengths (equal on the range of the map). -/
theorem P1_convZ_polyT : PolyT fun p : List ℤ × List ℤ => convZ p.1 p.2 := by
  have hu : Unary fun q : (List ℤ × List ℤ) × ℕ => min (q.2 + 1) (q.1.1 ++ q.1.2).length :=
    PolyT.unary_min_length (PolyT.add (PolyT.snd PolyT.id') (PolyT.const 1))
      (PolyT.append (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd (PolyT.fst PolyT.id')))
  have hi : PolyT fun r : ((List ℤ × List ℤ) × ℕ) × ℕ => r.1.1.1.getD r.2 0 * r.1.1.2.getD (r.1.2 - r.2) 0 :=
    PolyT.mulZ (PolyT.getD (PolyT.fst (PolyT.fst (PolyT.fst PolyT.id'))) (PolyT.snd PolyT.id')
        (PolyT.const 0))
      (PolyT.getD (PolyT.snd (PolyT.fst (PolyT.fst PolyT.id')))
        (PolyT.sub (PolyT.snd (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')) (PolyT.const 0))
  have hs : PolyT fun q : (List ℤ × List ℤ) × ℕ =>
      ((List.range (min (q.2 + 1) (q.1.1 ++ q.1.2).length)).map fun i =>
        q.1.1.getD i 0 * q.1.2.getD (q.2 - i) 0).sum :=
    P1_sumZ_polyT (PolyT.map (f := fun (q : (List ℤ × List ℤ) × ℕ) (i : ℕ) =>
      q.1.1.getD i 0 * q.1.2.getD (q.2 - i) 0) hi (PolyT.range hu))
  have hm : PolyT fun p : List ℤ × List ℤ => (List.range (p.1.length + p.2.length)).map fun e =>
      ((List.range (min (e + 1) (p.1 ++ p.2).length)).map fun i =>
        p.1.getD i 0 * p.2.getD (e - i) 0).sum :=
    PolyT.map (f := fun (p : List ℤ × List ℤ) (e : ℕ) =>
      ((List.range (min (e + 1) (p.1 ++ p.2).length)).map fun i =>
        p.1.getD i 0 * p.2.getD (e - i) 0).sum) hs
      (PolyT.range (Unary.add (Unary.of_length (PolyT.fst PolyT.id'))
        (Unary.of_length (PolyT.snd PolyT.id'))))
  refine hm.congr fun p => ?_
  unfold convZ
  refine List.map_congr_left fun e he => ?_
  rw [List.mem_range] at he
  rw [List.length_append, Nat.min_eq_left (by omega)]

theorem P1_mulRed_polyT (d : ℕ) (red : List ℤ) :
    PolyT fun p : List ℤ × List ℤ => mulRed d red p.1 p.2 :=
  ((P1_redPolyF_polyT d red).comp P1_convZ_polyT).congr fun _ => rfl

private theorem P1_mulRed_B (d : ℕ) (red a b : List ℤ) (E T : ℕ) (ha : a.length = d)
    (hb : b.length = d) (hA : P1_B a (2 ^ E)) (hB : P1_B b (2 ^ T)) :
    (mulRed d red a b).length = d ∧
      P1_B (mulRed d red a b) (2 ^ (E + T + Nat.size (2 * d * (1 + P1_R red) ^ (2 * d + 1)))) := by
  unfold mulRed redPolyF
  rw [P1_redPoly_eq]
  refine ⟨P1_padTo_length _ _, P1_padTo_B _ _ _ ?_⟩
  have hc := P1_convZ_B a b _ _ hA hB
  have hl : (convZ a b).length = 2 * d := by unfold convZ; simp [ha, hb]; ring
  obtain ⟨-, h2⟩ := P1_rsn_B d red _ (P1_R_B red) ((convZ a b).length + 1) _ _ hc
  refine P1_B_mono h2 ?_
  rw [hl, ha, hb]
  have := Nat.lt_size_self (2 * d * (1 + P1_R red) ^ (2 * d + 1))
  calc (d + d) * (2 ^ E * 2 ^ T) * (1 + P1_R red) ^ (2 * d + 1)
      = 2 ^ E * 2 ^ T * (2 * d * (1 + P1_R red) ^ (2 * d + 1)) := by ring
    _ ≤ 2 ^ E * 2 ^ T * 2 ^ Nat.size (2 * d * (1 + P1_R red) ^ (2 * d + 1)) :=
        Nat.mul_le_mul_left _ this.le
    _ = _ := by rw [← pow_add, ← pow_add]

/-- The factor of gate `j` in `gNumOf`. -/
def P1_V (d : ℕ) (C : Circ (List (ℤ × ℕ))) (j : ℕ) : List ℤ :=
  padTo d (scaleE (qden (gateAt C j)) ((gateAt C j).mat.getD 0 []))

theorem P1_V_polyT (d : ℕ) : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => P1_V d p.1 p.2 := by
  have hg : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => gateAt p.1 p.2 := P1_gateAt_polyT
  have hq : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => qden (gateAt p.1 p.2) := P1_qden_polyT.comp hg
  have he : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => (gateAt p.1 p.2).mat.getD 0 [] :=
    PolyT.getD (P1_gate_mat.comp hg) (PolyT.const 0) (PolyT.const [])
  have hz : PolyT fun r : (Circ (List (ℤ × ℕ)) × ℕ) × (ℤ × ℕ) =>
      r.2.1 * ((qden (gateAt r.1.1 r.1.2) / max 1 r.2.2 : ℕ) : ℤ) :=
    PolyT.mulZ (PolyT.fst (PolyT.snd PolyT.id'))
      (PolyT.natCast (PolyT.div (hq.comp (PolyT.fst PolyT.id'))
        (PolyT.max' (PolyT.const 1) (PolyT.snd (PolyT.snd PolyT.id')))))
  have hs : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ =>
      scaleE (qden (gateAt p.1 p.2)) ((gateAt p.1 p.2).mat.getD 0 []) := by
    unfold scaleE
    exact PolyT.map (f := fun (p : Circ (List (ℤ × ℕ)) × ℕ) (q : ℤ × ℕ) =>
      q.1 * ((qden (gateAt p.1 p.2) / max 1 q.2 : ℕ) : ℤ)) hz he
  unfold P1_V padTo
  exact PolyT.take (PolyT.const d) (PolyT.append hs (PolyT.const _))

private theorem P1_oneCoords (d : ℕ) : (oneCoords d).length = d ∧ P1_B (oneCoords d) (2 ^ 0) := by
  unfold oneCoords
  split_ifs with h
  · subst h; exact ⟨rfl, fun z hz => by simp at hz⟩
  · refine ⟨by simp; omega, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · simp
    · rw [List.eq_of_mem_replicate hz]; simp

private theorem P1_gfold_B (d : ℕ) (red : List ℤ) (C : Circ (List (ℤ × ℕ))) (T : ℕ) :
    ∀ (js : List ℕ) (acc : List ℤ) (E : ℕ), (∀ j ∈ js, P1_B (P1_V d C j) (2 ^ T)) →
      acc.length = d → P1_B acc (2 ^ E) →
      P1_B (js.foldl (fun acc j => mulRed d red acc (P1_V d C j)) acc)
        (2 ^ (E + js.length * (T + Nat.size (2 * d * (1 + P1_R red) ^ (2 * d + 1))))) := by
  intro js
  induction js with
  | nil => intro acc E _ _ h; simpa using h
  | cons j js ih =>
    intro acc E hV hl hA
    obtain ⟨h1, h2⟩ := P1_mulRed_B d red acc (P1_V d C j) E T hl (P1_padTo_length _ _) hA
      (hV j List.mem_cons_self)
    have := ih _ _ (fun j' hj' => hV j' (List.mem_cons_of_mem _ hj')) h1 h2
    rw [List.foldl_cons]
    refine P1_B_mono this (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [List.length_cons]
    nlinarith

theorem P1_gNumOf_polyT' (d : ℕ) (red : List ℤ) :
    PolyT fun C : Circ (List (ℤ × ℕ)) => gNumOf d red C := by
  have hjs : PolyT fun C : Circ (List (ℤ × ℕ)) =>
      (List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty :=
    PolyT.filter (f := fun (C : Circ (List (ℤ × ℕ))) (j : ℕ) => (gateAt C j).qubits.isEmpty)
      (PolyT.isEmpty (P1_gate_qubits.comp P1_gateAt_polyT))
      (PolyT.range (Unary.of_length P1_circ_gates))
  obtain ⟨tl, htl, -, hltl⟩ := PolyT.len_bound hjs
  obtain ⟨b, hb, hbV⟩ := PolyT.len_bound_mem (f := fun (C : Circ (List (ℤ × ℕ))) (j : ℕ) => P1_V d C j)
    (l := fun C : Circ (List (ℤ × ℕ)) =>
      (List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty) (P1_V_polyT d) hjs
  have hg : PolyT fun p : Circ (List (ℤ × ℕ)) × List ℤ × ℕ => mulRed d red p.2.1 (P1_V d p.1 p.2.2) :=
    PolyT.comp (f := fun p : List ℤ × List ℤ => mulRed d red p.1 p.2)
      (g := fun p : Circ (List (ℤ × ℕ)) × List ℤ × ℕ => (p.2.1, P1_V d p.1 p.2.2))
      (P1_mulRed_polyT d red) (PolyT.prodMk (PolyT.fst (PolyT.snd PolyT.id'))
        (PolyT.comp (f := fun p : Circ (List (ℤ × ℕ)) × ℕ => P1_V d p.1 p.2)
          (g := fun p : Circ (List (ℤ × ℕ)) × List ℤ × ℕ => (p.1, p.2.2)) (P1_V_polyT d)
          (PolyT.prodMk (PolyT.fst PolyT.id') (PolyT.snd (PolyT.snd PolyT.id')))))
  have h : PolyT fun C : Circ (List (ℤ × ℕ)) =>
      ((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).foldl
        (fun acc j => mulRed d red acc (P1_V d C j)) (oneCoords d) := by
    refine PolyT.foldl (l := fun C : Circ (List (ℤ × ℕ)) =>
        (List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty)
      (a := fun _ => oneCoords d)
      (g := fun C acc j => mulRed d red acc (P1_V d C j)) hjs (PolyT.const _) hg
      ⟨fun n => d * (3 * (0 + tl n * (b n + Nat.size (2 * d * (1 + P1_R red) ^ (2 * d + 1)))) + 10) + 2,
        ?_, fun C k => ?_⟩
    · exact ((PB.const d).mul (((PB.const 3).mul ((PB.const 0).add (htl.mul (hb.add (PB.const _))))).add
        (PB.const 10))).add (PB.const 2)
    · set js := ((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).take k
      have hV : ∀ j ∈ js, P1_B (P1_V d C j) (2 ^ b (len C)) := by
        intro j hj
        exact P1_B_mono (P1_B_of_len _) (Nat.pow_le_pow_right (by norm_num)
          (hbV C j (List.mem_of_mem_take hj)))
      have hB := P1_gfold_B d red C (b (len C)) js (oneCoords d) 0 hV (P1_oneCoords d).1
        (P1_oneCoords d).2
      have hlen : (js.foldl (fun acc j => mulRed d red acc (P1_V d C j)) (oneCoords d)).length = d := by
        have : ∀ (js : List ℕ) (acc : List ℤ), acc.length = d →
            (js.foldl (fun acc j => mulRed d red acc (P1_V d C j)) acc).length = d := by
          intro js
          induction js with
          | nil => intro acc h; exact h
          | cons j js ih =>
            intro acc _
            rw [List.foldl_cons]
            exact ih _ (by unfold mulRed redPolyF; rw [P1_redPoly_eq]; exact P1_padTo_length _ _)
        exact this js _ (P1_oneCoords d).1
      have h1 := P1_len_of_B _ _ hB
      rw [hlen] at h1
      have h2 : js.length ≤ tl (len C) := by
        have := length_le_len (((List.range C.gates.length).filter
          fun j => (gateAt C j).qubits.isEmpty))
        have := hltl C
        have : js.length ≤ ((List.range C.gates.length).filter
          fun j => (gateAt C j).qubits.isEmpty).length := List.length_take_le' _ _
        omega
      refine h1.trans ?_
      dsimp only
      have : js.length * (b (len C) + Nat.size (2 * d * (1 + P1_R red) ^ (2 * d + 1))) ≤
          tl (len C) * (b (len C) + Nat.size (2 * d * (1 + P1_R red) ^ (2 * d + 1))) :=
        Nat.mul_le_mul_right _ h2
      have := Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.mul_le_mul_left 3
        (Nat.add_le_add_left this 0)) 10)
      omega
  exact h.congr fun C => rfl

theorem P1_gNumOf_polyT (d : ℕ) (red : List ℤ) :
    PolyT fun C : Circ (List (ℤ × ℕ)) => (gNumOf d red C) :=
  P1_gNumOf_polyT' d red

theorem P1_Dden_polyT :
    PolyT fun C : Circ (List (ℤ × ℕ)) => Dden C := by
  have hq : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => qden (gateAt p.1 p.2) :=
    P1_qden_polyT.comp P1_gateAt_polyT
  have hl : PolyT fun C : Circ (List (ℤ × ℕ)) =>
      (List.range C.gates.length).map fun j => qden (gateAt C j) :=
    PolyT.map (f := fun (C : Circ (List (ℤ × ℕ))) (j : ℕ) => qden (gateAt C j)) hq
      (PolyT.range (Unary.of_length P1_circ_gates))
  unfold Dden
  exact P1_prod_polyT hl

/-- `occList` is polynomial-time. -/
theorem P1_occList_polyT :
    PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => occList p.1 p.2 := by
  have hq : PolyT fun q : (Circ (List (ℤ × ℕ)) × ℕ) × ℕ =>
      (gateAt q.1.1 q.2).qubits.contains q.1.2 :=
    PolyT.contains (b := fun q : (Circ (List (ℤ × ℕ)) × ℕ) × ℕ => q.1.2)
      (l := fun q : (Circ (List (ℤ × ℕ)) × ℕ) × ℕ => (gateAt q.1.1 q.2).qubits)
      (PolyT.snd (PolyT.fst PolyT.id'))
      (P1_gate_qubits.comp (P1_gateAt_polyT.comp (g := fun q : (Circ (List (ℤ × ℕ)) × ℕ) × ℕ =>
        (q.1.1, q.2)) (PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id'))))
  have hr : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => List.range p.1.gates.length :=
    PolyT.range (Unary.of_length (P1_circ_gates.comp (PolyT.fst PolyT.id')))
  unfold occList
  exact PolyT.filter (f := fun (p : Circ (List (ℤ × ℕ)) × ℕ) (j : ℕ) =>
      (gateAt p.1 j).qubits.contains p.2) hq hr

/-- `nSeg` is polynomial-time. -/
theorem P1_nSeg_polyT :
    PolyT fun C : Circ (List (ℤ × ℕ)) => nSeg C := by
  have hi : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => tcnt p.1 p.2 + 1 := by
    unfold tcnt
    exact PolyT.add (PolyT.length P1_occList_polyT) (PolyT.const 1)
  have hm : PolyT fun C : Circ (List (ℤ × ℕ)) => (actQ C).map fun i => tcnt C i + 1 :=
    PolyT.map (f := fun (C : Circ (List (ℤ × ℕ))) (i : ℕ) => tcnt C i + 1) hi
      P1_actQ_polyT
  unfold nSeg
  exact PolyT.sum hm

/-- The size of one parsed number pair (the summand of `Apar`). -/
def P1_entSize (p : ℤ × ℕ) : ℕ := Nat.size p.1.natAbs + Nat.size p.2

theorem P1_entSize_polyT : PolyT P1_entSize := by
  unfold P1_entSize
  fun_prop

/-- `Apar` is polynomial-time. -/
theorem P1_Apar_polyT :
    PolyT fun C : Circ (List (ℤ × ℕ)) => Apar C := by
  have he : PolyT fun q : (Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ))) × List (ℤ × ℕ) =>
      q.2.map P1_entSize :=
    PolyT.map (f := fun (_ : (Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ))) × List (ℤ × ℕ))
        (p : ℤ × ℕ) => P1_entSize p)
      (P1_entSize_polyT.comp (g := fun r : ((Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ))) ×
        List (ℤ × ℕ)) × (ℤ × ℕ) => r.2) (PolyT.snd PolyT.id'))
      (PolyT.snd PolyT.id')
  have hg : PolyT fun q : Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ)) =>
      q.2.mat.flatMap fun e => e.map P1_entSize :=
    PolyT.flatMap (f := fun (_ : Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ))) (e : List (ℤ × ℕ)) =>
        e.map P1_entSize) he
      (PolyT.comp (f := fun g : Gate (List (ℤ × ℕ)) => g.mat)
        (g := fun q : Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ)) => q.2) P1_gate_mat
        (PolyT.snd PolyT.id'))
  have hc : PolyT fun C : Circ (List (ℤ × ℕ)) =>
      C.gates.flatMap fun g => g.mat.flatMap fun e => e.map P1_entSize :=
    PolyT.flatMap (f := fun (C : Circ (List (ℤ × ℕ))) (g : Gate (List (ℤ × ℕ))) =>
        g.mat.flatMap fun e => e.map P1_entSize) hg P1_circ_gates
  unfold Apar
  exact PolyT.sum hc

/-- `Kpar` is polynomial-time. -/
theorem P1_Kpar_polyT' (d : ℕ) :
    PolyT fun C : Circ (List (ℤ × ℕ)) => Kpar d C := by
  unfold Kpar
  exact PolyT.add (PolyT.add (PolyT.mul (PolyT.const 2) P1_nSeg_polyT)
      (PolyT.mul (PolyT.length P1_circ_gates) (PolyT.add P1_Apar_polyT (PolyT.const _))))
    (PolyT.const 4)

/-- `Dpar` is polynomial-time. -/
theorem P1_Dpar_polyT' (d : ℕ) :
    PolyT fun C : Circ (List (ℤ × ℕ)) => Dpar d C := by
  unfold Dpar
  exact PolyT.mul (PolyT.length P1_circ_gates) (PolyT.const _)

theorem P1_Kpar_polyT (d : ℕ) :
    PolyT fun C : Circ (List (ℤ × ℕ)) => Kpar d C :=
  P1_Kpar_polyT' d

theorem P1_Dpar_polyT (d : ℕ) :
    PolyT fun C : Circ (List (ℤ × ℕ)) => Dpar d C :=
  P1_Dpar_polyT' d

/-! ### `Kpar` in unary -/

/-- The unary digits of one parsed number pair. -/
def P1_u (p : ℤ × ℕ) : List Unit := (Nat.bits p.1.natAbs ++ Nat.bits p.2).map fun _ => ()

/-- `Apar` as the length of a list. -/
def P1_aparL (C : Circ (List (ℤ × ℕ))) : List Unit :=
  C.gates.flatMap fun g => g.mat.flatMap fun e => e.flatMap P1_u

private theorem P1_apar_eq (C : Circ (List (ℤ × ℕ))) : Apar C = (P1_aparL C).length := by
  have hu : ∀ p : ℤ × ℕ, (P1_u p).length = Nat.size p.1.natAbs + Nat.size p.2 := by
    intro p
    simp [P1_u, Nat.size_eq_bits_len]
  have h3 : ∀ e : List (ℤ × ℕ), (e.map fun p => Nat.size p.1.natAbs + Nat.size p.2).sum =
      (e.flatMap P1_u).length := by
    intro e
    induction e with
    | nil => rfl
    | cons p e ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih, hu]
  have h2 : ∀ m : List (List (ℤ × ℕ)),
      (m.flatMap fun e => e.map fun p => Nat.size p.1.natAbs + Nat.size p.2).sum =
      (m.flatMap fun e => e.flatMap P1_u).length := by
    intro m
    induction m with
    | nil => rfl
    | cons e m ih => simp only [List.flatMap_cons, List.sum_append, List.length_append, ih, h3]
  have h1 : ∀ gs : List (Gate (List (ℤ × ℕ))),
      (gs.flatMap fun g => g.mat.flatMap fun e =>
        e.map fun p => Nat.size p.1.natAbs + Nat.size p.2).sum =
      (gs.flatMap fun g => g.mat.flatMap fun e => e.flatMap P1_u).length := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih => simp only [List.flatMap_cons, List.sum_append, List.length_append, ih, h2]
  exact h1 C.gates

theorem P1_aparL_polyT : PolyT P1_aparL := by
  have hu : PolyT P1_u := by
    unfold P1_u
    exact PolyT.map (f := fun (_ : ℤ × ℕ) (_ : Bool) => ()) (PolyT.const ())
      (PolyT.append (PolyT.bits (PolyT.natAbs (PolyT.fst PolyT.id'))) (PolyT.bits (PolyT.snd PolyT.id')))
  have he : PolyT fun q : (Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ))) × List (ℤ × ℕ) =>
      q.2.flatMap P1_u :=
    PolyT.flatMap (f := fun (_ : (Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ))) × List (ℤ × ℕ))
        (p : ℤ × ℕ) => P1_u p)
      (hu.comp (g := fun r : ((Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ))) ×
        List (ℤ × ℕ)) × (ℤ × ℕ) => r.2) (PolyT.snd PolyT.id'))
      (PolyT.snd PolyT.id')
  have hg : PolyT fun q : Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ)) =>
      q.2.mat.flatMap fun e => e.flatMap P1_u :=
    PolyT.flatMap (f := fun (_ : Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ))) (e : List (ℤ × ℕ)) =>
        e.flatMap P1_u) he
      (PolyT.comp (f := fun g : Gate (List (ℤ × ℕ)) => g.mat)
        (g := fun q : Circ (List (ℤ × ℕ)) × Gate (List (ℤ × ℕ)) => q.2) P1_gate_mat
        (PolyT.snd PolyT.id'))
  unfold P1_aparL
  exact PolyT.flatMap (f := fun (C : Circ (List (ℤ × ℕ))) (g : Gate (List (ℤ × ℕ))) =>
        g.mat.flatMap fun e => e.flatMap P1_u) hg P1_circ_gates

private theorem P1_tcnt_le (C : Circ (List (ℤ × ℕ))) (i : ℕ) : tcnt C i ≤ C.gates.length := by
  unfold tcnt occList
  exact (List.length_filter_le _ _).trans (by simp)

private theorem P1_nSeg_le (C : Circ (List (ℤ × ℕ))) :
    nSeg C ≤ (actQ C).length * (C.gates.length + 1) := by
  unfold nSeg
  have := List.sum_le_length_nsmul ((actQ C).map fun i => tcnt C i + 1) (C.gates.length + 1)
    (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      have := P1_tcnt_le C i
      omega)
  simpa using this

theorem P1_nSeg_unary : Unary fun C : Circ (List (ℤ × ℕ)) => nSeg C :=
  Unary.of_le (Unary.mul (Unary.of_length P1_actQ_polyT)
    (Unary.add (Unary.of_length P1_circ_gates) (Unary.const 1))) P1_nSeg_polyT P1_nSeg_le

theorem P1_Kpar_unaryC (d : ℕ) : Unary fun C : Circ (List (ℤ × ℕ)) => Kpar d C := by
  have hA : Unary fun C : Circ (List (ℤ × ℕ)) => Apar C :=
    (Unary.of_length P1_aparL_polyT).congr fun C => by dsimp only; rw [P1_apar_eq]
  unfold Kpar
  exact Unary.add (Unary.add (Unary.mul (Unary.const 2) P1_nSeg_unary)
    (Unary.mul (Unary.of_length P1_circ_gates) (Unary.add hA (Unary.const _)))) (Unary.const 4)

/-! ### The shape data -/

/-- `sdata (shapeOfSD sd)` for arbitrary data, computably. -/
def P1_sdx (sd : SData) : SData :=
  ⟨sd.n, sd.m, (List.range sd.n).map fun x => max 1 (sd.d x),
    (List.range sd.m).map fun c => (List.range sd.n).filter fun x => (sd.scope c).contains x⟩

private theorem P1_sdata_eq (sd : SData) : sdata (shapeOfSD sd) = P1_sdx sd := by
  unfold sdata P1_sdx
  congr 1
  · apply List.ext_get
    · simp [shapeOfSD]
    · intro i h1 h2
      simp [shapeOfSD]
  · apply List.ext_get
    · simp [shapeOfSD]
    · intro c h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hfp : ((List.finRange (shapeOfSD sd).n).filter
          fun x => (sd.scope c).contains x.val).Pairwise (· < ·) :=
        (List.pairwise_lt_finRange (shapeOfSD sd).n).filter _
      have hs : scopeList (shapeOfSD sd) ⟨c, by simpa using h1⟩ =
          (List.finRange (shapeOfSD sd).n).filter fun x => (sd.scope c).contains x.val := by
        unfold scopeList
        simp only [shapeOfSD]
        rw [List.toFinset_sort]
        · exact hfp.imp (fun h => le_of_lt h)
        · exact hfp.imp (fun h => ne_of_lt h)
      have hr : List.range sd.n = (List.finRange sd.n).map Fin.val :=
        List.ext_getElem (by simp) (fun i h1 h2 => by simp)
      rw [hs, hr, List.filter_map]
      rfl

theorem P1_tcnt_polyT : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => tcnt p.1 p.2 := by
  unfold tcnt
  exact PolyT.length P1_occList_polyT

theorem P1_segBase_polyT : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => segBase p.1 p.2 := by
  have hf : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => (actQ p.1).filter fun i' => decide (i' < p.2) :=
    PolyT.filter (f := fun (p : Circ (List (ℤ × ℕ)) × ℕ) (i' : ℕ) => decide (i' < p.2))
      (PolyT.decide_lt (PolyT.snd PolyT.id') (PolyT.snd (PolyT.fst PolyT.id')))
      (P1_actQ_polyT.comp (PolyT.fst PolyT.id'))
  have hm : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ =>
      ((actQ p.1).filter fun i' => decide (i' < p.2)).map fun i' => tcnt p.1 i' + 1 :=
    PolyT.map (f := fun (p : Circ (List (ℤ × ℕ)) × ℕ) (i' : ℕ) => tcnt p.1 i' + 1)
      (PolyT.add (P1_tcnt_polyT.comp (g := fun r : (Circ (List (ℤ × ℕ)) × ℕ) × ℕ => (r.1.1, r.2))
        (PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id'))) (PolyT.const 1)) hf
  unfold segBase
  exact PolyT.sum hm

theorem P1_inSeg_polyT : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ × ℕ => inSeg p.1 p.2.1 p.2.2 := by
  unfold inSeg
  exact PolyT.add (P1_segBase_polyT.comp (g := fun p : Circ (List (ℤ × ℕ)) × ℕ × ℕ => (p.1, p.2.2))
      (PolyT.prodMk (PolyT.fst PolyT.id') (PolyT.snd (PolyT.snd PolyT.id'))))
    (PolyT.idxOf (PolyT.fst (PolyT.snd PolyT.id'))
      (P1_occList_polyT.comp (g := fun p : Circ (List (ℤ × ℕ)) × ℕ × ℕ => (p.1, p.2.2))
        (PolyT.prodMk (PolyT.fst PolyT.id') (PolyT.snd (PolyT.snd PolyT.id')))))

theorem P1_gateScope_polyT : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => gateScope p.1 p.2 := by
  have hq : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => (gateAt p.1 p.2).qubits :=
    P1_gate_qubits.comp P1_gateAt_polyT
  have hi : PolyT fun r : (Circ (List (ℤ × ℕ)) × ℕ) × ℕ => inSeg r.1.1 r.1.2 r.2 :=
    P1_inSeg_polyT.comp (g := fun r : (Circ (List (ℤ × ℕ)) × ℕ) × ℕ => (r.1.1, r.1.2, r.2))
      (PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id'))
        (PolyT.prodMk (PolyT.snd (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')))
  unfold gateScope outSeg
  exact PolyT.append
    (PolyT.map (f := fun (p : Circ (List (ℤ × ℕ)) × ℕ) (q : ℕ) => inSeg p.1 p.2 q) hi hq)
    (PolyT.map (f := fun (p : Circ (List (ℤ × ℕ)) × ℕ) (q : ℕ) => inSeg p.1 p.2 q + 1)
      (PolyT.add hi (PolyT.const 1)) hq)

theorem P1_keptG_polyT : PolyT fun C : Circ (List (ℤ × ℕ)) => keptG C := by
  unfold keptG
  exact PolyT.filter (f := fun (C : Circ (List (ℤ × ℕ))) (j : ℕ) => !(gateAt C j).qubits.isEmpty)
    (PolyT.not' (PolyT.isEmpty (P1_gate_qubits.comp P1_gateAt_polyT)))
    (PolyT.range (Unary.of_length P1_circ_gates))

theorem P1_cScopes_polyT : PolyT fun C : Circ (List (ℤ × ℕ)) => cScopes C := by
  have hsb : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => [segBase p.1 p.2] :=
    PolyT.cons' P1_segBase_polyT (PolyT.const [])
  have hse : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ => [segBase p.1 p.2 + tcnt p.1 p.2] :=
    PolyT.cons' (PolyT.add P1_segBase_polyT P1_tcnt_polyT) (PolyT.const [])
  unfold cScopes
  exact PolyT.append (PolyT.append
    (PolyT.map (f := fun (C : Circ (List (ℤ × ℕ))) (j : ℕ) => gateScope C j) P1_gateScope_polyT
      P1_keptG_polyT)
    (PolyT.map (f := fun (C : Circ (List (ℤ × ℕ))) (i : ℕ) => [segBase C i]) hsb P1_actQ_polyT))
    (PolyT.map (f := fun (C : Circ (List (ℤ × ℕ))) (i : ℕ) => [segBase C i + tcnt C i]) hse
      P1_actQ_polyT)

theorem P1_cSDn_polyT' : PolyT fun C : Circ (List (ℤ × ℕ)) => cSDn C := by
  have hn : PolyT fun C : Circ (List (ℤ × ℕ)) => List.range (nSeg C) := PolyT.range P1_nSeg_unary
  have hsc : PolyT fun C : Circ (List (ℤ × ℕ)) => cScopes C := P1_cScopes_polyT
  have hrep : PolyT fun C : Circ (List (ℤ × ℕ)) => List.replicate (nSeg C) 2 :=
    (PolyT.map (f := fun (_ : Circ (List (ℤ × ℕ))) (_ : Unit) => 2) (PolyT.const 2)
      P1_nSeg_unary).congr fun C => by simp
  have hdom : PolyT fun C : Circ (List (ℤ × ℕ)) =>
      (List.range (nSeg C)).map fun x => max 1 ((List.replicate (nSeg C) 2).getD x 1) :=
    PolyT.map (f := fun (C : Circ (List (ℤ × ℕ))) (x : ℕ) =>
        max 1 ((List.replicate (nSeg C) 2).getD x 1))
      (PolyT.max' (PolyT.const 1) (PolyT.getD (hrep.comp (PolyT.fst PolyT.id'))
        (PolyT.snd PolyT.id') (PolyT.const 1))) hn
  have hfil : PolyT fun p : Circ (List (ℤ × ℕ)) × ℕ =>
      (List.range (nSeg p.1)).filter fun x => ((cScopes p.1).getD p.2 []).contains x :=
    PolyT.filter (f := fun (p : Circ (List (ℤ × ℕ)) × ℕ) (x : ℕ) =>
        ((cScopes p.1).getD p.2 []).contains x)
      (PolyT.contains (PolyT.snd PolyT.id')
        (PolyT.getD (hsc.comp (PolyT.fst (PolyT.fst PolyT.id'))) (PolyT.snd (PolyT.fst PolyT.id'))
          (PolyT.const [])))
      (hn.comp (PolyT.fst PolyT.id'))
  have hscs : PolyT fun C : Circ (List (ℤ × ℕ)) => (List.range (cScopes C).length).map fun c =>
      (List.range (nSeg C)).filter fun x => ((cScopes C).getD c []).contains x :=
    PolyT.map (f := fun (C : Circ (List (ℤ × ℕ))) (c : ℕ) =>
        (List.range (nSeg C)).filter fun x => ((cScopes C).getD c []).contains x) hfil
      (PolyT.range (Unary.of_length hsc))
  have h : PolyT fun C : Circ (List (ℤ × ℕ)) => P1_sdx (cSD C) :=
    PolyT.of_wd (f := fun C : Circ (List (ℤ × ℕ)) => (nSeg C, (cScopes C).length,
        (List.range (nSeg C)).map (fun x => max 1 ((List.replicate (nSeg C) 2).getD x 1)),
        (List.range (cScopes C).length).map fun c =>
          (List.range (nSeg C)).filter fun x => ((cScopes C).getD c []).contains x))
      (PolyT.prodMk P1_nSeg_polyT (PolyT.prodMk (PolyT.length hsc) (PolyT.prodMk hdom hscs)))
      id (fun _ => rfl) (fun _ => rfl)
  exact h.congr fun C => by rw [cSDn, cShape, P1_sdata_eq]

theorem P1_cSDn_polyT :
    PolyT fun C : Circ (List (ℤ × ℕ)) => cSDn C :=
  P1_cSDn_polyT'

/-! ### Length bounds of the parser (used for the unary bounds) -/

/-- The decoder state after `K` letters: at most `K` finished numbers, each of at most `K` bits. -/
private def P1_decInv (K : ℕ) (st : List (List Bool) × List Bool × Bool) : Prop :=
  st.1.length ≤ K ∧ (∀ bs ∈ st.1, bs.length ≤ K) ∧ st.2.1.length ≤ K

private theorem P1_decInv_step (K : ℕ) (st : List (List Bool) × List Bool × Bool) (x : Bool)
    (h : P1_decInv K st) : P1_decInv (K + 1) (RingCSP.Group3.decStep st x) := by
  obtain ⟨f, c, e⟩ := st
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  cases e
  · cases x
    · show P1_decInv (K + 1) (f ++ [c], [], false)
      simp only [P1_decInv, List.length_append, List.length_singleton, List.length_nil,
        List.mem_append, List.mem_singleton]
      refine ⟨by omega, ?_, by omega⟩
      intro bs hbs
      rcases hbs with hbs | rfl
      · have := h2 bs hbs; omega
      · omega
    · show P1_decInv (K + 1) (f, c, true)
      simp only [P1_decInv]
      exact ⟨by omega, fun bs hbs => by have := h2 bs hbs; omega, by omega⟩
  · show P1_decInv (K + 1) (f, c ++ [x], false)
    simp only [P1_decInv, List.length_append, List.length_singleton]
    exact ⟨by omega, fun bs hbs => by have := h2 bs hbs; omega, by omega⟩

private theorem P1_decInv_run (u : List Bool) : ∀ (K : ℕ) (st : List (List Bool) × List Bool × Bool),
    P1_decInv K st → P1_decInv (K + u.length) (u.foldl RingCSP.Group3.decStep st) := by
  induction u with
  | nil => intro K st h; simpa using h
  | cons x u ih =>
    intro K st h
    have h' := ih (K + 1) _ (P1_decInv_step K st x h)
    have e : K + (x :: u).length = K + 1 + u.length := by simp; omega
    rw [List.foldl_cons, e]
    exact h'

/-- The number of numbers of the input word is at most its length. -/
theorem P1_decNats_length (w : List Bool) : (RingCSP.Group3.decNats w).length ≤ w.length := by
  have h := P1_decInv_run w 0 ([], [], false) (by simp [P1_decInv])
  unfold RingCSP.Group3.decNats
  rw [List.length_map]
  have := h.1
  simpa using this

private theorem P1_parseGates_length (d : ℕ) (f : ℕ) : ∀ (g : ℕ) (l : List ℕ),
    (parseGates d f g l).length ≤ f := by
  induction f with
  | zero => intro g l; simp [parseGates]
  | succ f ih =>
    intro g l
    cases g with
    | zero => simp [parseGates]
    | succ g =>
      simp only [parseGates, List.length_cons]
      exact Nat.succ_le_succ (ih g _)

/-- The parsed circuit has at most `|w| + 1` gates. -/
theorem P1_gates_length_le (d : ℕ) (w : List Bool) : (cParse d w).gates.length ≤ w.length + 1 := by
  have h2 := P1_decNats_length w
  have h1 := P1_parseGates_length d ((RingCSP.Group3.decNats w).length + 1)
    (((RingCSP.Group3.decNats w).drop 1).headD 0) ((RingCSP.Group3.decNats w).drop (2 + 2 * (RingCSP.Group3.decNats w).headD 0))
  unfold cParse cParseL
  simp only
  omega

/-- The width of the digits and the degree bound are unary: their replicates have polynomial
length (`K ≤ (|w|+1)^3`, `D ≤ (|w|+1)^3` on every input). -/
theorem P1_Kpar_unary (d : ℕ) :
    Unary fun w : List Bool => Kpar d (cParse d w) :=
  (P1_Kpar_unaryC d).comp (P1_cParse_polyT d)

theorem P1_Dpar_unary (d : ℕ) :
    Unary fun w : List Bool => Dpar d (cParse d w) := by
  have hf : PolyT fun w : List Bool => Dpar d (cParse d w) :=
    (P1_Dpar_polyT d).comp (P1_cParse_polyT d)
  have hg : Unary fun w : List Bool => (w.length + 1) * (d - 1) :=
    Unary.mul (Unary.add (Unary.of_length (PolyT.id' (α := List Bool))) (Unary.const 1))
      (Unary.const (d - 1))
  exact Unary.of_le hg hf fun w => Nat.mul_le_mul_right _ (P1_gates_length_le d w)

/-! ### The tables -/

/-- The context of a table entry: the circuit, the constraint, its scope and the assignment. -/
abbrev P1_Q : Type := Circ (List (ℤ × ℕ)) × ℕ × List ℕ × ℕ

private theorem P1_ofDigits_eq (l : List ℕ) : Nat.ofDigits 2 l = l.foldr (fun e c => e + 2 * c) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Nat.ofDigits_cons, List.foldr_cons, ih]

theorem P1_ofDigits_polyT {β : Type} [Enc β] {l : β → List ℕ} (hl : PolyT l) :
    PolyT fun y => Nat.ofDigits 2 (l y) := by
  obtain ⟨b, hb, hfb⟩ := PolyT.len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun y => (l y).foldr (fun e c => e + 2 * c) 0 := by
    refine PolyT.foldr_add (g := fun _ e c => e + 2 * c) hl (PolyT.const 0)
      (PolyT.add (PolyT.fst (PolyT.snd PolyT.id'))
        (PolyT.mul (PolyT.const 2) (PolyT.snd (PolyT.snd PolyT.id'))))
      ⟨fun n => b n + 12, hb.add (PB.const 12), fun y c e he => ?_⟩
    have h1 := hfb y e he
    simp only [len_nat] at h1 ⊢
    have h2 := P1_size_add e (2 * c)
    have h3 := P1_size_mul 2 c
    have h4 : Nat.size 2 = 2 := by decide
    omega
  exact h.congr fun y => (P1_ofDigits_eq _).symm

theorem P1_scaleE_polyT {β : Type} [Enc β] {q : β → ℕ} {e : β → List (ℤ × ℕ)} (hq : PolyT q)
    (he : PolyT e) : PolyT fun y => scaleE (q y) (e y) := by
  unfold scaleE
  exact PolyT.map (f := fun (y : β) (p : ℤ × ℕ) => p.1 * ((q y / max 1 p.2 : ℕ) : ℤ))
    (PolyT.mulZ (PolyT.fst (PolyT.snd PolyT.id'))
      (PolyT.natCast (PolyT.div (hq.comp (PolyT.fst PolyT.id'))
        (PolyT.max' (PolyT.const 1) (PolyT.snd (PolyT.snd PolyT.id')))))) he

theorem P1_asgV_polyT : PolyT fun r : (List ℕ × ℕ) × ℕ => asgV r.1.1 r.1.2 r.2 := by
  unfold asgV
  exact PolyT.decide_eq (PolyT.mod (PolyT.div_pow (PolyT.snd (PolyT.fst PolyT.id')) (PolyT.const 2)
    (PolyT.idxOf (PolyT.snd PolyT.id') (PolyT.fst (PolyT.fst PolyT.id')))) (PolyT.const 2))
    (PolyT.const 1)

/-- The local index of gate `j` at the segments `inSeg + o`. -/
def P1_loc (C : Circ (List (ℤ × ℕ))) (j o : ℕ) (vs : List ℕ) (v : ℕ) : ℕ :=
  Nat.ofDigits 2 ((gateAt C j).qubits.map fun q => if asgV vs v (inSeg C j q + o) then 1 else 0)

theorem P1_loc_polyT (o : ℕ) : PolyT fun r : P1_Q × ℕ => P1_loc r.1.1 r.2 o r.1.2.2.1 r.1.2.2.2 := by
  have hs : PolyT fun t : (P1_Q × ℕ) × ℕ => asgV t.1.1.2.2.1 t.1.1.2.2.2 (inSeg t.1.1.1 t.1.2 t.2 + o) :=
    PolyT.comp (f := fun r : (List ℕ × ℕ) × ℕ => asgV r.1.1 r.1.2 r.2)
      (g := fun t : (P1_Q × ℕ) × ℕ => ((t.1.1.2.2.1, t.1.1.2.2.2), inSeg t.1.1.1 t.1.2 t.2 + o))
      P1_asgV_polyT (PolyT.prodMk (PolyT.prodMk
        (PolyT.fst (PolyT.snd (PolyT.snd (PolyT.fst (PolyT.fst PolyT.id')))))
        (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.fst (PolyT.fst PolyT.id'))))))
        (PolyT.add (PolyT.comp (f := fun p : Circ (List (ℤ × ℕ)) × ℕ × ℕ => inSeg p.1 p.2.1 p.2.2)
          (g := fun t : (P1_Q × ℕ) × ℕ => (t.1.1.1, t.1.2, t.2)) P1_inSeg_polyT
          (PolyT.prodMk (PolyT.fst (PolyT.fst (PolyT.fst PolyT.id')))
            (PolyT.prodMk (PolyT.snd (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id'))))
          (PolyT.const o)))
  have hm : PolyT fun r : P1_Q × ℕ => (gateAt r.1.1 r.2).qubits.map fun q =>
      if asgV r.1.2.2.1 r.1.2.2.2 (inSeg r.1.1 r.2 q + o) then 1 else 0 :=
    PolyT.map (f := fun (r : P1_Q × ℕ) (q : ℕ) =>
        if asgV r.1.2.2.1 r.1.2.2.2 (inSeg r.1.1 r.2 q + o) then 1 else 0)
      (PolyT.ite' (PolyT.decide_eq_true hs) (PolyT.const 1) (PolyT.const 0))
      (PolyT.comp (f := fun p : Circ (List (ℤ × ℕ)) × ℕ => (gateAt p.1 p.2).qubits)
        (g := fun r : P1_Q × ℕ => (r.1.1, r.2)) (P1_gate_qubits.comp P1_gateAt_polyT)
        (PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')))
  unfold P1_loc
  exact P1_ofDigits_polyT hm

/-- The scaled gate entry of constraint `c` (the first branch of `cValZ`). -/
def P1_gval (C : Circ (List (ℤ × ℕ))) (j : ℕ) (vs : List ℕ) (v : ℕ) : List ℤ :=
  scaleE (qden (gateAt C j)) ((gateAt C j).mat.getD
    (P1_loc C j 1 vs v * 2 ^ (gateAt C j).qubits.length + P1_loc C j 0 vs v) [])

theorem P1_gval_polyT : PolyT fun r : P1_Q × ℕ => P1_gval r.1.1 r.2 r.1.2.2.1 r.1.2.2.2 := by
  have hg : PolyT fun r : P1_Q × ℕ => gateAt r.1.1 r.2 :=
    PolyT.comp (f := fun p : Circ (List (ℤ × ℕ)) × ℕ => gateAt p.1 p.2)
      (g := fun r : P1_Q × ℕ => (r.1.1, r.2)) P1_gateAt_polyT
      (PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id'))
  have hidx : PolyT fun r : P1_Q × ℕ => P1_loc r.1.1 r.2 1 r.1.2.2.1 r.1.2.2.2 *
      2 ^ (gateAt r.1.1 r.2).qubits.length + P1_loc r.1.1 r.2 0 r.1.2.2.1 r.1.2.2.2 :=
    PolyT.add (PolyT.mul (P1_loc_polyT 1)
      (PolyT.two_pow (Unary.of_length (P1_gate_qubits.comp hg)))) (P1_loc_polyT 0)
  unfold P1_gval
  exact P1_scaleE_polyT (P1_qden_polyT.comp hg)
    (PolyT.getD (P1_gate_mat.comp hg) hidx (PolyT.const []))

/-- The boundary value: the coordinates of `1` or of `0`. -/
def P1_bval (d : ℕ) (b c : Bool) : List ℤ := if b = c then oneCoords d else List.replicate d 0

private theorem P1_cValZ_eq (d : ℕ) (r : P1_Q) : cValZ d r.1 r.2.1 (asgV r.2.2.1 r.2.2.2) =
    if r.2.1 < (keptG r.1).length then P1_gval r.1 ((keptG r.1).getD r.2.1 0) r.2.2.1 r.2.2.2
    else if r.2.1 < (keptG r.1).length + (actQ r.1).length then
      P1_bval d (asgV r.2.2.1 r.2.2.2 (segBase r.1 ((actQ r.1).getD (r.2.1 - (keptG r.1).length) 0)))
        (r.1.x.getD ((actQ r.1).getD (r.2.1 - (keptG r.1).length) 0) false)
    else
      P1_bval d (asgV r.2.2.1 r.2.2.2
          (segBase r.1 ((actQ r.1).getD (r.2.1 - (keptG r.1).length - (actQ r.1).length) 0) +
            tcnt r.1 ((actQ r.1).getD (r.2.1 - (keptG r.1).length - (actQ r.1).length) 0)))
        (r.1.y.getD ((actQ r.1).getD (r.2.1 - (keptG r.1).length - (actQ r.1).length) 0) false) := by
  unfold cValZ P1_gval P1_bval P1_loc locOut locIn outSeg Gate.dim Gate.arity
  simp only [Nat.add_zero]

theorem P1_cValZ_polyT (d : ℕ) :
    PolyT fun r : P1_Q => cValZ d r.1 r.2.1 (asgV r.2.2.1 r.2.2.2) := by
  have hC : PolyT fun r : P1_Q => r.1 := PolyT.fst PolyT.id'
  have hc : PolyT fun r : P1_Q => r.2.1 := PolyT.fst (PolyT.snd PolyT.id')
  have hk : PolyT fun r : P1_Q => (keptG r.1).length := PolyT.length (P1_keptG_polyT.comp hC)
  have ha : PolyT fun r : P1_Q => actQ r.1 := P1_actQ_polyT.comp hC
  have hσ : ∀ {s : P1_Q → ℕ}, PolyT s → PolyT fun r : P1_Q => asgV r.2.2.1 r.2.2.2 (s r) :=
    fun hs => PolyT.comp (f := fun r : (List ℕ × ℕ) × ℕ => asgV r.1.1 r.1.2 r.2)
      (g := fun r : P1_Q => ((r.2.2.1, r.2.2.2), _)) P1_asgV_polyT
      (PolyT.prodMk (PolyT.prodMk (PolyT.fst (PolyT.snd (PolyT.snd PolyT.id')))
        (PolyT.snd (PolyT.snd (PolyT.snd PolyT.id')))) hs)
  have hbv : ∀ {b c : P1_Q → Bool}, PolyT b → PolyT c → PolyT fun r : P1_Q => P1_bval d (b r) (c r) :=
    fun hb hc' => by
      unfold P1_bval
      exact PolyT.ite' (PolyT.decide_eq hb hc') (PolyT.const _) (PolyT.const _)
  have hseg : ∀ {i : P1_Q → ℕ}, PolyT i → PolyT fun r : P1_Q => segBase r.1 (i r) :=
    fun hi => PolyT.comp (f := fun p : Circ (List (ℤ × ℕ)) × ℕ => segBase p.1 p.2)
      (g := fun r : P1_Q => (r.1, _)) P1_segBase_polyT (PolyT.prodMk hC hi)
  have htc : ∀ {i : P1_Q → ℕ}, PolyT i → PolyT fun r : P1_Q => tcnt r.1 (i r) :=
    fun hi => PolyT.comp (f := fun p : Circ (List (ℤ × ℕ)) × ℕ => tcnt p.1 p.2)
      (g := fun r : P1_Q => (r.1, _)) P1_tcnt_polyT (PolyT.prodMk hC hi)
  have hi1 : PolyT fun r : P1_Q => (actQ r.1).getD (r.2.1 - (keptG r.1).length) 0 :=
    PolyT.getD ha (PolyT.sub hc hk) (PolyT.const 0)
  have hi2 : PolyT fun r : P1_Q =>
      (actQ r.1).getD (r.2.1 - (keptG r.1).length - (actQ r.1).length) 0 :=
    PolyT.getD ha (PolyT.sub (PolyT.sub hc hk) (PolyT.length ha)) (PolyT.const 0)
  have hA : PolyT fun r : P1_Q => P1_gval r.1 ((keptG r.1).getD r.2.1 0) r.2.2.1 r.2.2.2 :=
    PolyT.comp (f := fun r : P1_Q × ℕ => P1_gval r.1.1 r.2 r.1.2.2.1 r.1.2.2.2)
      (g := fun r : P1_Q => (r, (keptG r.1).getD r.2.1 0)) P1_gval_polyT
      (PolyT.prodMk PolyT.id' (PolyT.getD (P1_keptG_polyT.comp hC) hc (PolyT.const 0)))
  have hB := hbv (hσ (hseg hi1)) (PolyT.getD (P1_circ_x.comp hC) hi1 (PolyT.const false))
  have hD := hbv (hσ (PolyT.add (hseg hi2) (htc hi2)))
    (PolyT.getD (P1_circ_y.comp hC) hi2 (PolyT.const false))
  refine (PolyT.ite' (PolyT.decide_lt hc hk) hA
    (PolyT.ite' (PolyT.decide_lt hc (PolyT.add hk (PolyT.length ha))) hB hD)).congr fun r => ?_
  rw [P1_cValZ_eq]

private theorem P1_emod_toNat (S : ℤ) (M : ℕ) (hM : 0 < M) :
    (S % (M : ℤ)).toNat = if 0 ≤ S then S.toNat % M else (M - S.natAbs % M) % M := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← Int.natCast_mod, Int.toNat_natCast, Int.toNat_natCast]
  · have hS : S = -((S.natAbs : ℕ) : ℤ) := by omega
    set n := S.natAbs
    rw [hS]
    have hmod := Nat.mod_lt n hM
    have key : (-(n : ℤ)) % (M : ℤ) = (((M - n % M : ℕ) : ℤ)) % (M : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.2
      have hn : (n : ℤ) = (M : ℤ) * ((n / M : ℕ) : ℤ) + ((n % M : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod n M).symm
      rw [Nat.cast_sub hmod.le, hn]
      have : -((M : ℤ) * ((n / M : ℕ) : ℤ) + ((n % M : ℕ) : ℤ)) - ((M : ℤ) - ((n % M : ℕ) : ℤ)) =
          (M : ℤ) * (-((n / M : ℕ) : ℤ) - 1) := by ring
      rw [this, Int.mul_emod_right]
    rw [key, ← Int.natCast_mod, Int.toNat_natCast]

theorem P1_packZ_polyT {β : Type} [Enc β] {K N : β → ℕ} {l : β → List ℤ} (hK : Unary K)
    (hN : Unary N) (hl : PolyT l) : PolyT fun y => packZ (K y) (N y) (l y) := by
  have hu : Unary fun p : β × ℕ => K p.1 * min p.2 (l p.1).length :=
    Unary.mul (hK.comp (PolyT.fst PolyT.id'))
      (PolyT.unary_min_length (PolyT.snd PolyT.id') (hl.comp (PolyT.fst PolyT.id')))
  have hm : PolyT fun y => (List.range (l y).length).map fun i =>
      (l y).getD i 0 * ((2 ^ (K y * min i (l y).length) : ℕ) : ℤ) :=
    PolyT.map (f := fun (y : β) (i : ℕ) => (l y).getD i 0 * ((2 ^ (K y * min i (l y).length) : ℕ) : ℤ))
      (PolyT.mulZ (PolyT.getD (hl.comp (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id') (PolyT.const 0))
        (PolyT.natCast (PolyT.two_pow hu)))
      (PolyT.range (Unary.of_length hl))
  have hS := P1_sumZ_polyT hm
  have hM : PolyT fun y => 2 ^ N y := PolyT.two_pow hN
  have h : PolyT fun y => if 0 ≤ ((List.range (l y).length).map fun i =>
      (l y).getD i 0 * ((2 ^ (K y * min i (l y).length) : ℕ) : ℤ)).sum then
      (((List.range (l y).length).map fun i =>
        (l y).getD i 0 * ((2 ^ (K y * min i (l y).length) : ℕ) : ℤ)).sum).toNat % 2 ^ N y
    else (2 ^ N y - (((List.range (l y).length).map fun i =>
        (l y).getD i 0 * ((2 ^ (K y * min i (l y).length) : ℕ) : ℤ)).sum).natAbs % 2 ^ N y) %
        2 ^ N y :=
    PolyT.ite' (PolyT.decide_leZ (PolyT.const 0) hS) (PolyT.mod (PolyT.toNat hS) hM)
      (PolyT.mod (PolyT.sub hM (PolyT.mod (PolyT.natAbs hS) hM)) hM)
  refine h.congr fun y => ?_
  have hsum : (l y).mapIdx (fun i a => a * 2 ^ (K y * i)) = (List.range (l y).length).map fun i =>
      (l y).getD i 0 * ((2 ^ (K y * min i (l y).length) : ℕ) : ℤ) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]
    have hi : i < (l y).length := by simpa using h1
    rw [Nat.min_eq_left hi.le, List.getD_eq_getElem _ _ hi]
    push_cast
    rfl
  unfold packZ
  rw [hsum, show ((2 : ℤ) ^ N y) = ((2 ^ N y : ℕ) : ℤ) by push_cast; rfl,
    P1_emod_toNat _ _ (Nat.pos_of_ne_zero (by positivity))]

theorem P1_sc_polyT : PolyT fun sd : SData => sd.sc := by
  have hr : PolyT fun sd : SData => sd.rep :=
    PolyT.of_wd (f := fun r : SDataRep => r) PolyT.id' SData.rep (fun _ => rfl) (fun _ => rfl)
  exact (PolyT.snd (PolyT.snd (PolyT.snd hr))).congr fun _ => rfl

theorem P1_cTab_gen {β : Type} [Enc β] (d : ℕ) {C : β → Circ (List (ℤ × ℕ))} {K N L : β → ℕ}
    (hC : PolyT C) (hK : Unary K) (hN : Unary N) (hL : PolyT L) (hL2 : Unary fun y => 2 ^ L y) :
    PolyT fun y => cTab d (K y) (N y) (L y) (C y) := by
  have hsd : PolyT fun y => cSDn (C y) := P1_cSDn_polyT.comp hC
  have hscope : PolyT fun p : β × ℕ => (cSDn (C p.1)).scope p.2 := by
    unfold SData.scope
    exact PolyT.getD (P1_sc_polyT.comp (hsd.comp (PolyT.fst PolyT.id'))) (PolyT.snd PolyT.id')
      (PolyT.const [])
  have hmin : Unary fun p : β × ℕ => min (L p.1) ((cSDn (C p.1)).scope p.2).length :=
    PolyT.unary_min_length (hL.comp (PolyT.fst PolyT.id')) hscope
  have hpow : Unary fun p : β × ℕ => 2 ^ min ((cSDn (C p.1)).scope p.2).length (L p.1) :=
    Unary.of_le (hL2.comp (PolyT.fst PolyT.id'))
      ((PolyT.two_pow hmin).congr fun p => by rw [min_comm])
      fun p => Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have hval : PolyT fun t : (β × ℕ) × ℕ =>
      packZ (K t.1.1) (N t.1.1) (cValZ d (C t.1.1) t.1.2 (asgV ((cSDn (C t.1.1)).scope t.1.2) t.2)) :=
    P1_packZ_polyT (hK.comp (PolyT.fst (PolyT.fst PolyT.id')))
      (hN.comp (PolyT.fst (PolyT.fst PolyT.id')))
      (PolyT.comp (f := fun r : P1_Q => cValZ d r.1 r.2.1 (asgV r.2.2.1 r.2.2.2))
        (g := fun t : (β × ℕ) × ℕ => (C t.1.1, t.1.2, (cSDn (C t.1.1)).scope t.1.2, t.2))
        (P1_cValZ_polyT d) (PolyT.prodMk (hC.comp (PolyT.fst (PolyT.fst PolyT.id')))
          (PolyT.prodMk (PolyT.snd (PolyT.fst PolyT.id'))
            (PolyT.prodMk (hscope.comp (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')))))
  have hrow : PolyT fun p : β × ℕ =>
      (List.range (2 ^ min ((cSDn (C p.1)).scope p.2).length (L p.1))).map fun v =>
        packZ (K p.1) (N p.1) (cValZ d (C p.1) p.2 (asgV ((cSDn (C p.1)).scope p.2) v)) :=
    PolyT.map (f := fun (p : β × ℕ) (v : ℕ) =>
        packZ (K p.1) (N p.1) (cValZ d (C p.1) p.2 (asgV ((cSDn (C p.1)).scope p.2) v)))
      hval (PolyT.range hpow)
  have hm : Unary fun y => (cSDn (C y)).m :=
    (Unary.of_length (P1_cScopes_polyT.comp hC)).congr fun y => by
      dsimp only; rw [cSDn, cShape, P1_sdata_eq]; rfl
  unfold cTab
  exact PolyT.map (f := fun (y : β) (c : ℕ) =>
      (List.range (2 ^ min ((cSDn (C y)).scope c).length (L y))).map fun v =>
        packZ (K y) (N y) (cValZ d (C y) c (asgV ((cSDn (C y)).scope c) v))) hrow
    (PolyT.range hm)

theorem P1_cTab_polyT (d : ℕ) :
    PolyT fun w : List Bool => cTab d (Kpar d (cParse d w))
      (Kpar d (cParse d w) * (Dpar d (cParse d w) + 1)) (2 * Nat.log 2 (w.length + 2) + 2)
      (cParse d w) := by
  have hK : Unary fun w : List Bool => Kpar d (cParse d w) := P1_Kpar_unary d
  have hD : Unary fun w : List Bool => Dpar d (cParse d w) := P1_Dpar_unary d
  have hL : PolyT fun w : List Bool => 2 * Nat.log 2 (w.length + 2) + 2 :=
    PolyT.add (PolyT.mul (PolyT.const 2) ((PolyT.log2' (PolyT.add (PolyT.length PolyT.id')
      (PolyT.const 2))).congr fun _ => Nat.log2_eq_log_two)) (PolyT.const 2)
  have hL2 : Unary fun w : List Bool => 2 ^ (2 * Nat.log 2 (w.length + 2) + 2) := by
    have hw : Unary fun w : List Bool => w.length + 2 :=
      Unary.add (Unary.of_length PolyT.id') (Unary.const 2)
    refine Unary.of_le (Unary.mul (Unary.const 4) (Unary.mul hw hw))
      (PolyT.two_pow (Unary.of_le (Unary.add (Unary.mul (Unary.const 2) hw) (Unary.const 2)) hL
        fun w => by have := Nat.log_le_self 2 (w.length + 2); omega)) fun w => ?_
    have h1 : 2 ^ Nat.log 2 (w.length + 2) ≤ w.length + 2 := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (2 * Nat.log 2 (w.length + 2) + 2) =
        4 * (2 ^ Nat.log 2 (w.length + 2) * 2 ^ Nat.log 2 (w.length + 2)) := by ring
      _ ≤ 4 * ((w.length + 2) * (w.length + 2)) := by gcongr
  exact P1_cTab_gen d (P1_cParse_polyT d) hK (Unary.mul hK (Unary.add hD (Unary.const 1))) hL hL2

/-! ### The output word and the selector -/

/-- The output word of `exactOutput` is polynomial-time. -/
theorem P1_exactOutput_polyT : PolyT fun p : List ℤ × ℕ => exactOutput p.1 p.2 := by
  have hz : PolyT fun z : ℤ => zcode z := by
    unfold zcode
    refine PolyT.ite' (c := fun z : ℤ => 0 ≤ z) ?_ ?_ ?_
    · exact PolyT.decide_leZ (PolyT.const 0) PolyT.id'
    · exact PolyT.mul (PolyT.const 2) (PolyT.natAbs PolyT.id')
    · exact PolyT.sub (PolyT.mul (PolyT.const 2) (PolyT.natAbs PolyT.id')) (PolyT.const 1)
  have hl : PolyT fun p : List ℤ × ℕ => p.1.map zcode :=
    PolyT.map (f := fun (_ : List ℤ × ℕ) (z : ℤ) => zcode z)
      (hz.comp (g := fun q : (List ℤ × ℕ) × ℤ => q.2) (by fun_prop))
      (PolyT.fst PolyT.id')
  have hw : PolyT fun p : List ℤ × ℕ => p.2 :: p.1.map zcode :=
    PolyT.cons' (PolyT.snd PolyT.id') hl
  have h1 : PolyT encNat := by
    unfold encNat
    exact PolyT.append (PolyT.flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop)
      (PolyT.bits PolyT.id')) (by fun_prop)
  have he : PolyT encNats := by
    unfold encNats
    exact PolyT.flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)
  exact (he.comp hw).congr fun p => rfl

/-- The coordinates of the scalar product, written as `zcode` numbers, are polynomial-time. -/
theorem P1_zmap_polyT : PolyT fun l : List ℤ => l.map zcode := by
  have hz : PolyT fun z : ℤ => zcode z := by
    unfold zcode
    refine PolyT.ite' (c := fun z : ℤ => 0 ≤ z) ?_ ?_ ?_
    · exact PolyT.decide_leZ (PolyT.const 0) PolyT.id'
    · exact PolyT.mul (PolyT.const 2) (PolyT.natAbs PolyT.id')
    · exact PolyT.sub (PolyT.mul (PolyT.const 2) (PolyT.natAbs PolyT.id')) (PolyT.const 1)
  exact PolyT.map (f := fun (_ : List ℤ) (z : ℤ) => zcode z)
    (hz.comp (g := fun p : List ℤ × ℤ => p.2) (PolyT.snd PolyT.id')) PolyT.id'

/-- **P1.** The selector `cSel` is polynomial-time. -/
theorem cSel_polyT (d : ℕ) (red : List ℤ) : PolyT (cSel d red) := by
  have hC : PolyT fun w : List Bool => cParse d w := P1_cParse_polyT d
  have hidle : PolyT fun w : List Bool => idleOK (cParse d w) :=
    P1_idleOK_polyT.comp hC
  have hact : PolyT fun w : List Bool => (actQ (cParse d w)).isEmpty :=
    PolyT.isEmpty (P1_actQ_polyT.comp hC)
  have hgn : PolyT fun w : List Bool => gNumOf d red (cParse d w) :=
    (P1_gNumOf_polyT d red).comp hC
  have hDd : PolyT fun w : List Bool => Dden (cParse d w) := P1_Dden_polyT.comp hC
  have hsdn : PolyT fun w : List Bool => cSDn (cParse d w) := P1_cSDn_polyT.comp hC
  have hT : PolyT fun w : List Bool => cTab d (Kpar d (cParse d w))
      (Kpar d (cParse d w) * (Dpar d (cParse d w) + 1)) (2 * Nat.log 2 (w.length + 2) + 2)
      (cParse d w) :=
    P1_cTab_polyT d
  have hrepK : PolyT fun w : List Bool => List.replicate (Kpar d (cParse d w)) () :=
    P1_Kpar_unary d
  have hrepD : PolyT fun w : List Bool => List.replicate (Dpar d (cParse d w)) () :=
    P1_Dpar_unary d
  have hzg : PolyT fun w : List Bool => (gNumOf d red (cParse d w)).map zcode :=
    P1_zmap_polyT.comp hgn
  have hout : PolyT fun w : List Bool =>
      exactOutput (gNumOf d red (cParse d w)) (Dden (cParse d w)) :=
    PolyT.comp (f := fun p : List ℤ × ℕ => exactOutput p.1 p.2)
      (g := fun w : List Bool => (gNumOf d red (cParse d w), Dden (cParse d w)))
      P1_exactOutput_polyT (PolyT.prodMk hgn hDd)
  have hfirst : PolyT fun _ : List Bool => exactOutput (List.replicate d 0) 1 :=
    PolyT.const (exactOutput (List.replicate d 0) 1)
  have key : cSel d red = fun w : List Bool =>
      if (!idleOK (cParse d w)) = true then Sum.inl (exactOutput (List.replicate d 0) 1)
      else if (actQ (cParse d w)).isEmpty = true then
        Sum.inl (exactOutput (gNumOf d red (cParse d w)) (Dden (cParse d w)))
      else Sum.inr (cSDn (cParse d w),
        cTab d (Kpar d (cParse d w)) (Kpar d (cParse d w) * (Dpar d (cParse d w) + 1))
          (2 * Nat.log 2 (w.length + 2) + 2) (cParse d w),
        List.replicate (Kpar d (cParse d w)) (),
        List.replicate (Dpar d (cParse d w)) (),
        (gNumOf d red (cParse d w)).map zcode,
        Dden (cParse d w)) := rfl
  rw [key]
  refine PolyT.ite' (c := fun w : List Bool => (!idleOK (cParse d w)) = true)
    (PolyT.decide_eq_true (PolyT.not' hidle)) (PolyT.inl' hfirst) ?_
  refine PolyT.ite' (c := fun w : List Bool => (actQ (cParse d w)).isEmpty = true)
    (PolyT.decide_eq_true hact) (PolyT.inl' hout) ?_
  exact PolyT.inr' (PolyT.prodMk hsdn (PolyT.prodMk hT (PolyT.prodMk hrepK
    (PolyT.prodMk hrepD (PolyT.prodMk hzg hDd))))) |>.congr fun w => rfl

end RingCSP.Circ
