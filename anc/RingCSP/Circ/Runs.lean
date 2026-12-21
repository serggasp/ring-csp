module

public import RingCSP.Circ.SelSem
public import RingCSP.Circ.Interp
public import RingCSP.Circ.PostVal
public import RingCSP.Circ.Sizes
public import RingCSP.Unif.UPMain
public import RingCSP.Unif.UNCorrect
public import RingCSP.Value.CoreRuns

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Copies of size helpers that are private in their own file -/

/-- All coordinates of the list have absolute value below `2 ^ E`. -/
private def R6_Bd (E : ℕ) (l : List ℤ) : Prop := ∀ z ∈ l, z.natAbs < 2 ^ E

/-- The total absolute value of the reduction list `red` (the growth factor of one reduction). -/
private def R6_Rc (red : List ℤ) : ℕ := (red.map Int.natAbs).sum

private theorem R6_zero_lt (E : ℕ) : 0 < 2 ^ E := pow_pos (by norm_num) E

private theorem R6_Bd_mono {E E' : ℕ} {l : List ℤ} (h : R6_Bd E l) (hE : E ≤ E') :
    R6_Bd E' l :=
  fun z hz => lt_of_lt_of_le (h z hz) (Nat.pow_le_pow_right (by norm_num) hE)

private theorem R6_getD_mem (l : List ℤ) (i : ℕ) : l.getD i 0 = 0 ∨ l.getD i 0 ∈ l := by
  by_cases h : i < l.length
  · right
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · left
    rw [List.getD_eq_default _ _ (by omega)]

private theorem R6_getD_Bd {E : ℕ} {l : List ℤ} (h : R6_Bd E l) (i : ℕ) :
    (l.getD i 0).natAbs < 2 ^ E := by
  rcases R6_getD_mem l i with h0 | hm
  · rw [h0]
    simp
  · exact h _ hm

private theorem R6_red_le (red : List ℤ) (i : ℕ) : (red.getD i 0).natAbs ≤ R6_Rc red := by
  rcases R6_getD_mem red i with h | h
  · rw [h]
    simp
  · unfold R6_Rc
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, h, rfl⟩)

private theorem R6_last_Bd {E : ℕ} {l : List ℤ} (h : R6_Bd E l) :
    ((l.getLast?).getD 0).natAbs < 2 ^ E := by
  cases hl : l.getLast? with
  | none =>
    simp
  | some x =>
    obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.1 hl
    have hx : x ∈ l := by
      rw [hl']
      simp
    simpa [hl] using h x hx

private theorem R6_padTo_Bd {E : ℕ} {l : List ℤ} (h : R6_Bd E l) (d : ℕ) :
    R6_Bd E (padTo d l) := by
  intro z hz
  unfold padTo at hz
  have hz' := List.mem_of_mem_take hz
  rcases List.mem_append.1 hz' with h1 | h1
  · exact h z h1
  · have h0 : z = 0 := List.eq_of_mem_replicate h1
    subst h0
    simp

private theorem R6_padTo_length (d : ℕ) (l : List ℤ) : (padTo d l).length = d := by
  unfold padTo
  simp only [List.length_take, List.length_append, List.length_replicate]
  omega

private theorem R6_redStep_length (d : ℕ) (red : List ℤ) (l : List ℤ) :
    (redStep d red l).length = l.length - 1 := by
  unfold redStep
  simp

private theorem R6_redStep_Bd (d : ℕ) (red : List ℤ) {E : ℕ} {l : List ℤ} (h : R6_Bd E l) :
    R6_Bd (E + R6_Rc red) (redStep d red l) := by
  intro z hz
  unfold redStep at hz
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨e, -, rfl⟩ := hz
  have hx : (l.dropLast.getD e 0).natAbs < 2 ^ E := by
    rcases R6_getD_mem l.dropLast e with h0 | hm
    · rw [h0]
      simp
    · exact h _ ((List.dropLast_sublist l).subset hm)
  have ha := R6_last_Bd h
  split_ifs with hs
  · have hr := R6_red_le red (e - (l.dropLast.length - d))
    have hrc : (((l.getLast?).getD 0) * red.getD (e - (l.dropLast.length - d)) 0).natAbs
        ≤ 2 ^ E * R6_Rc red := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (le_of_lt ha) hr
    have h1 : R6_Rc red < 2 ^ R6_Rc red := Nat.lt_two_pow_self
    have hsum := Int.natAbs_add_le (l.dropLast.getD e 0)
      (((l.getLast?).getD 0) * red.getD (e - (l.dropLast.length - d)) 0)
    have hpow : (2:ℕ) ^ (E + R6_Rc red) = 2 ^ E * 2 ^ R6_Rc red := pow_add _ _ _
    have hle : 2 ^ E * (1 + R6_Rc red) ≤ 2 ^ E * 2 ^ R6_Rc red :=
      Nat.mul_le_mul_left _ (by omega)
    calc (l.dropLast.getD e 0 + (l.getLast?.getD 0) * red.getD (e - (l.dropLast.length - d)) 0).natAbs
        ≤ (l.dropLast.getD e 0).natAbs +
          ((l.getLast?.getD 0) * red.getD (e - (l.dropLast.length - d)) 0).natAbs := hsum
      _ < 2 ^ E + 2 ^ E * R6_Rc red := by linarith
      _ = 2 ^ E * (1 + R6_Rc red) := by ring
      _ ≤ 2 ^ E * 2 ^ R6_Rc red := hle
      _ = 2 ^ (E + R6_Rc red) := hpow.symm
  · have : (l.dropLast.getD e 0 + 0).natAbs < 2 ^ (E + R6_Rc red) := by
      rw [add_zero]
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact this

private theorem R6_redPoly_length (d : ℕ) (red : List ℤ) : ∀ (f : ℕ) (l : List ℤ),
    (redPoly d red f l).length = d := by
  intro f
  induction f with
  | zero =>
    intro l
    simp only [redPoly]
    exact R6_padTo_length d l
  | succ f ih =>
    intro l
    simp only [redPoly]
    split_ifs
    · exact R6_padTo_length d l
    · exact ih _

private theorem R6_redPoly_Bd (d : ℕ) (red : List ℤ) : ∀ (f : ℕ) {E : ℕ} (l : List ℤ),
    R6_Bd E l → R6_Bd (E + l.length * R6_Rc red) (redPoly d red f l) := by
  intro f
  induction f with
  | zero =>
    intro E l h
    simp only [redPoly]
    exact R6_Bd_mono (R6_padTo_Bd h d) (Nat.le_add_right _ _)
  | succ f ih =>
    intro E l h
    simp only [redPoly]
    split_ifs with hlen
    · exact R6_Bd_mono (R6_padTo_Bd h d) (Nat.le_add_right _ _)
    · have h' := ih (E := E + R6_Rc red) (redStep d red l) (R6_redStep_Bd d red h)
      rw [R6_redStep_length] at h'
      apply R6_Bd_mono h'
      obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
      rw [hn]
      simp only [Nat.add_sub_cancel]
      nlinarith

private theorem R6_convZ_length (a b : List ℤ) : (convZ a b).length = a.length + b.length := by
  unfold convZ
  simp

/-- Every entry of the convolution is bounded by `2 ^ (Ea + Eb + (la + lb))`. -/
private theorem R6_convZ_Bd {Ea Eb : ℕ} {a b : List ℤ} (ha : R6_Bd Ea a) (hb : R6_Bd Eb b) :
    R6_Bd (Ea + Eb + (a.length + b.length)) (convZ a b) := by
  intro z hz
  unfold convZ at hz
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨e, he, rfl⟩ := hz
  have hterm : ∀ i ∈ List.range (e + 1),
      (a.getD i 0 * b.getD (e - i) 0).natAbs ≤ 2 ^ (Ea + Eb) := by
    intro i _
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (le_of_lt (R6_getD_Bd ha i)) (le_of_lt (R6_getD_Bd hb _))
  have hsum : ∀ (l : List ℤ) (B : ℕ), (∀ x ∈ l, x.natAbs ≤ B) → l.sum.natAbs ≤ l.length * B := by
    intro l B hl
    induction l with
    | nil => simp
    | cons x t iht =>
      simp only [List.sum_cons, List.length_cons]
      have h1 := Int.natAbs_add_le x t.sum
      have h2 := hl x (by simp)
      have h3 := iht (fun y hy => hl y (by simp [hy]))
      nlinarith
  have hs := hsum ((List.range (e + 1)).map fun i => a.getD i 0 * b.getD (e - i) 0) (2 ^ (Ea + Eb))
    (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hterm i hi)
  simp only [List.length_map, List.length_range] at hs
  have hn : e + 1 ≤ a.length + b.length := by omega
  have hlt : a.length + b.length < 2 ^ (a.length + b.length) := Nat.lt_two_pow_self
  have hpos := R6_zero_lt (Ea + Eb)
  have hpow : (2:ℕ) ^ (Ea + Eb + (a.length + b.length)) =
      2 ^ (Ea + Eb) * 2 ^ (a.length + b.length) := pow_add _ _ _
  calc ((List.map (fun i => a.getD i 0 * b.getD (e - i) 0) (List.range (e + 1))).sum).natAbs
      ≤ (e + 1) * 2 ^ (Ea + Eb) := hs
    _ ≤ (a.length + b.length) * 2 ^ (Ea + Eb) := Nat.mul_le_mul_right _ hn
    _ < 2 ^ (a.length + b.length) * 2 ^ (Ea + Eb) := by
      apply Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = 2 ^ (Ea + Eb + (a.length + b.length)) := by ring

/-- The product in `ℤ[t]/(φ)`: every coordinate is bounded by `2 ^ (Ea + Eb + (la + lb)(Rc + 1))`. -/
private theorem R6_mulRed_Bd (d : ℕ) (red : List ℤ) {Ea Eb : ℕ} {a b : List ℤ}
    (ha : R6_Bd Ea a) (hb : R6_Bd Eb b) :
    (mulRed d red a b).length = d ∧
      R6_Bd (Ea + Eb + (a.length + b.length) * (R6_Rc red + 1)) (mulRed d red a b) := by
  unfold mulRed redPolyF
  have hc := R6_convZ_Bd ha hb
  refine ⟨R6_redPoly_length _ _ _ _, ?_⟩
  have h := R6_redPoly_Bd d red ((convZ a b).length + 1) (convZ a b) hc
  rw [R6_convZ_length] at h ⊢
  apply R6_Bd_mono h
  nlinarith

/-- `zcode` of a coordinate bounded by `2 ^ E` has at most `E + 1` bits. -/
private theorem R6_zcode_size {E : ℕ} {z : ℤ} (h : z.natAbs < 2 ^ E) :
    Nat.size (RingCSPSpecHamSparse.zcode z) ≤ E + 1 := by
  rw [Nat.size_le]
  unfold RingCSPSpecHamSparse.zcode
  have hp : (2:ℕ) ^ (E + 1) = 2 * 2 ^ E := by ring
  split_ifs
  · omega
  · omega

private theorem R6_zdecC_natAbs (a : ℕ) : (zdecC a).natAbs ≤ a := by
  unfold zdecC
  split_ifs
  · exact le_trans (le_of_eq (Int.natAbs_natCast _)) (Nat.div_le_self a 2)
  · simp
    omega

private theorem R6_flat_len (bs : List Bool) :
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    ring

/-- A number has `2 size + 1` bits in `encNat`. -/
private theorem R6_encNat_length (x : ℕ) : (encNat x).length = 2 * Nat.size x + 1 := by
  unfold encNat
  rw [List.length_append, R6_flat_len, Nat.size_eq_bits_len]
  simp

private theorem R6_encNats_length (l : List ℕ) :
    (encNats l).length = (l.map fun x => 2 * Nat.size x + 1).sum := by
  induction l with
  | nil => simp [encNats]
  | cons x t ih =>
    have h1 : encNats (x :: t) = encNat x ++ encNats t := by simp [encNats]
    rw [h1, List.length_append, R6_encNat_length, ih, List.map_cons, List.sum_cons]

/-! ### Digits and the sign shift -/

private theorem R6_digitsK_lt (K D Z : ℕ) : ∀ u ∈ digitsK K D Z, u < 2 ^ K := by
  intro u hu
  unfold digitsK at hu
  simp only [List.mem_map, List.mem_range] at hu
  obtain ⟨e, -, rfl⟩ := hu
  exact Nat.mod_lt _ (pow_pos (by norm_num) K)

private theorem R6_digitsK_length (K D Z : ℕ) : (digitsK K D Z).length = D + 1 := by
  unfold digitsK
  simp

private theorem R6_sd_mem (K D N Z : ℕ) (z : ℤ) (hz : z ∈ signedDigits K D N Z) :
    ∃ u ∈ digitsK K D ((Z + shiftC K D) % 2 ^ N), z = (u : ℤ) - 2 ^ (K - 2) := by
  unfold signedDigits at hz
  simp at hz
  obtain ⟨u, hu, rfl⟩ := hz
  exact ⟨u, hu, rfl⟩

private theorem R6_signedDigits_Bd (K D N Z : ℕ) : R6_Bd (K + 1) (signedDigits K D N Z) := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := R6_sd_mem K D N Z z hz
  have hu' := R6_digitsK_lt K D _ u hu
  have h1 : ((u : ℤ) - 2 ^ (K - 2)).natAbs ≤ u + 2 ^ (K - 2) := by
    have := Int.natAbs_sub_le (u : ℤ) ((2 : ℤ) ^ (K - 2))
    simpa [Int.natAbs_pow] using this
  have h2 : 2 ^ (K - 2) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℕ) ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
  omega

private theorem R6_signedDigits_length (K D N Z : ℕ) :
    (signedDigits K D N Z).length = D + 1 := by
  unfold signedDigits
  simp [digitsK, Function.comp_def]

/-! ### The stored data -/

/-- Every length is at most the size of the list. -/
private theorem R6_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  have : ∀ m : List α, m.length ≤ (m.map fun x => size x + 1).sum := by
    intro m
    induction m with
    | nil => simp
    | cons x t ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have := this l
  omega

/-- An element of a list is at most the size of the list. -/
private theorem R6_elem_size {α : Type} [HasSize α] (l : List α) (a : α) (h : a ∈ l) :
    size a + 1 ≤ size l := by
  have hm : size a + 1 ∈ l.map (fun x => size x + 1) := List.mem_map.2 ⟨a, h, rfl⟩
  have h1 := List.le_sum_of_mem hm
  rw [size_list]
  omega

/-! ### Helpers for `cPrep_size_le`: the decoded numbers -/

private def R6_decInv (K : ℕ) (st : List (List Bool) × List Bool × Bool) : Prop :=
  st.1.length ≤ K ∧ (∀ bs ∈ st.1, bs.length ≤ K) ∧ st.2.1.length ≤ K

private theorem R6_decInv_step (K : ℕ) (st : List (List Bool) × List Bool × Bool) (x : Bool)
    (h : R6_decInv K st) : R6_decInv (K + 1) (RingCSP.Group3.decStep st x) := by
  obtain ⟨f, c, e⟩ := st
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  cases e
  · cases x
    · show R6_decInv (K + 1) (f ++ [c], [], false)
      simp only [R6_decInv, List.length_append, List.length_singleton, List.length_nil,
        List.mem_append, List.mem_singleton]
      refine ⟨by omega, ?_, by omega⟩
      intro bs hbs
      rcases hbs with hbs | rfl
      · have := h2 bs hbs; omega
      · omega
    · show R6_decInv (K + 1) (f, c, true)
      simp only [R6_decInv]
      exact ⟨by omega, fun bs hbs => by have := h2 bs hbs; omega, by omega⟩
  · show R6_decInv (K + 1) (f, c ++ [x], false)
    simp only [R6_decInv, List.length_append, List.length_singleton]
    exact ⟨by omega, fun bs hbs => by have := h2 bs hbs; omega, by omega⟩

private theorem R6_decInv_run (u : List Bool) : ∀ (K : ℕ) (st : List (List Bool) × List Bool × Bool),
    R6_decInv K st → R6_decInv (K + u.length) (u.foldl RingCSP.Group3.decStep st) := by
  induction u with
  | nil => intro K st h; simpa using h
  | cons x u ih =>
    intro K st h
    have h' := ih (K + 1) _ (R6_decInv_step K st x h)
    have e : K + (x :: u).length = K + 1 + u.length := by simp; omega
    rw [List.foldl_cons, e]
    exact h'

private theorem R6_bits_lt : ∀ bs : List Bool, bs.foldr Nat.bit 0 < 2 ^ bs.length := by
  intro bs
  induction bs with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ, Nat.bit_val]
    cases b <;> simp <;> omega

/-- The decoded numbers: at most `|w|` of them, each below `2 ^ |w|`. -/
private theorem R6_decNats (w : List Bool) :
    (RingCSP.Group3.decNats w).length ≤ w.length ∧ ∀ x ∈ RingCSP.Group3.decNats w, x < 2 ^ w.length := by
  have h := R6_decInv_run w 0 ([], [], false) (by simp [R6_decInv])
  rw [Nat.zero_add] at h
  unfold RingCSP.Group3.decNats
  refine ⟨by rw [List.length_map]; exact h.1, ?_⟩
  intro x hx
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 hx
  exact lt_of_lt_of_le (R6_bits_lt bs) (Nat.pow_le_pow_right (by norm_num) (h.2.1 bs hbs))

/-! ### The parsed circuit -/

private theorem R6_getD_or {β : Type} (l : List β) (i : ℕ) (b : β) :
    l.getD i b = b ∨ l.getD i b ∈ l := by
  by_cases h : i < l.length
  · right
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · left
    rw [List.getD_eq_default _ _ (by omega)]

private theorem R6_chunks_mem (s : ℕ) : ∀ (f : ℕ) (l c : List ℕ), c ∈ chunks s f l →
    ∀ x ∈ c, x ∈ l := by
  intro f
  induction f with
  | zero => intro l c hc; simp [chunks] at hc
  | succ f ih =>
    intro l c hc x hx
    cases l with
    | nil => simp [chunks] at hc
    | cons a t =>
      simp only [chunks, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact List.mem_of_mem_take hx
      · exact List.mem_of_mem_drop (ih _ c hc x hx)

private theorem R6_chunks_len (s : ℕ) (hs : 1 ≤ s) : ∀ (f : ℕ) (l : List ℕ),
    (chunks s f l).length ≤ l.length := by
  intro f
  induction f with
  | zero => intro l; simp [chunks]
  | succ f ih =>
    intro l
    cases l with
    | nil => simp [chunks]
    | cons a t =>
      simp only [chunks, List.length_cons]
      have := ih ((a :: t).drop s)
      simp only [List.length_drop, List.length_cons] at this
      omega

private theorem R6_chunks_fuel (s : ℕ) : ∀ (f : ℕ) (l : List ℕ), (chunks s f l).length ≤ f := by
  intro f
  induction f with
  | zero => intro l; simp [chunks]
  | succ f ih =>
    intro l
    cases l with
    | nil => simp [chunks]
    | cons a t =>
      simp only [chunks, List.length_cons]
      have := ih ((a :: t).drop s)
      omega

/-- A parsed entry: at most `d` coordinates, numerators below `2 ^ L`, denominators at most `2 ^ L`. -/
private def R6_EOK (d L : ℕ) (e : List (ℤ × ℕ)) : Prop :=
  e.length ≤ d ∧ ∀ q ∈ e, q.1.natAbs < 2 ^ L ∧ q.2 ≤ 2 ^ L

private theorem R6_decEntry (d L : ℕ) (c : List ℕ) (hc : ∀ x ∈ c, x < 2 ^ L) :
    R6_EOK d L (decEntry d c) := by
  unfold decEntry
  refine ⟨by rw [List.length_map]; exact R6_chunks_fuel 2 d c, ?_⟩
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have hr' := R6_chunks_mem 2 d c r hr
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (R6_zdecC_natAbs _) ?_
    rcases R6_getD_or r 0 0 with h | h
    · rw [h]; exact Nat.two_pow_pos L
    · exact hc _ (hr' _ h)
  · rcases R6_getD_or r 1 1 with h | h
    · rw [h]; exact Nat.one_le_two_pow
    · exact le_of_lt (hc _ (hr' _ h))

/-- A parsed gate: qubits from `l`, at most `L` entries, each as in `R6_EOK`. -/
private def R6_GOK (d L : ℕ) (l : List ℕ) (g : Gate (List (ℤ × ℕ))) : Prop :=
  (∀ q ∈ g.qubits, q ∈ l) ∧ g.mat.length ≤ L ∧ ∀ e ∈ g.mat, R6_EOK d L e

private theorem R6_parseGates (d L : ℕ) (hd : 1 ≤ d) : ∀ (f k : ℕ) (l : List ℕ),
    (∀ x ∈ l, x < 2 ^ L) → l.length ≤ L → ∀ g ∈ parseGates d f k l, R6_GOK d L l g := by
  intro f
  induction f with
  | zero => intro k l _ _ g hg; simp [parseGates] at hg
  | succ f ih =>
    intro k l hl hL g hg
    cases k with
    | zero => simp [parseGates] at hg
    | succ k =>
      simp only [parseGates, List.mem_cons] at hg
      rcases hg with rfl | hg
      · refine ⟨fun q hq => List.mem_of_mem_drop (List.mem_of_mem_take hq), ?_, ?_⟩
        · simp only [List.length_map]
          refine le_trans (R6_chunks_len _ (by omega) _ _) ?_
          simp only [List.length_take, List.length_drop]
          omega
        · intro e he
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
          apply R6_decEntry
          intro x hx
          exact hl _ (List.mem_of_mem_drop (List.mem_of_mem_take (R6_chunks_mem _ _ _ c hc x hx)))
      · have h := ih k _ (fun x hx => hl x (List.mem_of_mem_drop (List.mem_of_mem_drop hx)))
          (by simp only [List.length_drop]; omega) g hg
        exact ⟨fun q hq => List.mem_of_mem_drop (List.mem_of_mem_drop (h.1 q hq)), h.2⟩

/-- Every gate of the parsed circuit (and the empty default gate) is as in `R6_GOK`. -/
private theorem R6_gateAt (d : ℕ) (hd : 1 ≤ d) (w : List Bool) (j : ℕ) :
    R6_GOK d w.length (RingCSP.Group3.decNats w) (gateAt (cParse d w) j) := by
  rcases R6_getD_or (cParse d w).gates j ⟨[], []⟩ with h | h
  · unfold gateAt
    rw [h]
    exact ⟨by simp, by simp, by simp⟩
  · obtain ⟨hl, hx⟩ := R6_decNats w
    have := R6_parseGates d w.length hd _ _ _
      (fun x hx' => hx x (List.mem_of_mem_drop hx')) (by simp only [List.length_drop]; omega) _ h
    exact ⟨fun q hq => List.mem_of_mem_drop (this.1 q hq), this.2⟩

private theorem R6_gates_mem (d : ℕ) (hd : 1 ≤ d) (w : List Bool) (g : Gate (List (ℤ × ℕ)))
    (hg : g ∈ (cParse d w).gates) : R6_GOK d w.length (RingCSP.Group3.decNats w) g := by
  obtain ⟨hl, hx⟩ := R6_decNats w
  have := R6_parseGates d w.length hd _ _ _
    (fun x hx' => hx x (List.mem_of_mem_drop hx')) (by simp only [List.length_drop]; omega) _ hg
  exact ⟨fun q hq => List.mem_of_mem_drop (this.1 q hq), this.2⟩

private theorem R6_sum_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.sum ≤ l.length * B := by
  have := List.sum_le_length_nsmul l B h
  simpa using this

private theorem R6_actQ_len (d : ℕ) (hd : 1 ≤ d) (w : List Bool) :
    (actQ (cParse d w)).length ≤ w.length := by
  unfold actQ
  rw [List.length_mergeSort]
  have hsub : (((cParse d w).gates.flatMap fun g => g.qubits).dedup) ⊆ RingCSP.Group3.decNats w := by
    intro x hx
    rw [List.mem_dedup, List.mem_flatMap] at hx
    obtain ⟨g, hg, hx⟩ := hx
    exact (R6_gates_mem d hd w g hg).1 x hx
  have := ((List.nodup_dedup _).subperm hsub).length_le
  exact le_trans this (R6_decNats w).1

private theorem R6_tcnt_le {α : Type} (C : Circ α) (i : ℕ) : tcnt C i ≤ C.gates.length := by
  unfold tcnt occList
  exact le_trans (List.length_filter_le _ _) (by simp)

private theorem R6_nSeg_le {α : Type} (C : Circ α) :
    nSeg C ≤ (actQ C).length * (C.gates.length + 1) := by
  unfold nSeg
  have := R6_sum_le ((actQ C).map fun i => tcnt C i + 1) (C.gates.length + 1) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    have := R6_tcnt_le C i
    omega)
  simpa using this

private theorem R6_cScopes_len {α : Type} (C : Circ α) :
    (cScopes C).length ≤ C.gates.length + 2 * (actQ C).length := by
  unfold cScopes keptG
  simp only [List.length_append, List.length_map]
  have := List.length_filter_le (fun j => !(gateAt C j).qubits.isEmpty) (List.range C.gates.length)
  simp only [List.length_range] at this
  omega

/-- The bit length of every parsed coordinate. -/
private theorem R6_coord_size (d L : ℕ) (e : List (ℤ × ℕ)) (he : R6_EOK d L e) (q : ℤ × ℕ)
    (hq : q ∈ e) : Nat.size q.1.natAbs + Nat.size q.2 ≤ 2 * L + 1 := by
  obtain ⟨h1, h2⟩ := he.2 q hq
  have a1 : Nat.size q.1.natAbs ≤ L := Nat.size_le.2 h1
  have a2 : Nat.size q.2 ≤ L + 1 := Nat.size_le.2 (by rw [pow_succ]; omega)
  omega

private theorem R6_gate_coords (d L : ℕ) (l : List ℕ) (g : Gate (List (ℤ × ℕ)))
    (hg : R6_GOK d L l g) : (g.mat.flatMap fun e => e).length ≤ L * d := by
  rw [List.length_flatMap]
  have := R6_sum_le (g.mat.map fun e => e.length) d (by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (hg.2.2 e he).1)
  simp only [List.length_map] at this
  exact le_trans this (Nat.mul_le_mul_right _ hg.2.1)

private theorem R6_Apar_le (d : ℕ) (hd : 1 ≤ d) (w : List Bool) :
    Apar (cParse d w) ≤ (cParse d w).gates.length * (w.length * d) * (2 * w.length + 1) := by
  unfold Apar
  set L := w.length
  apply le_trans (R6_sum_le _ (2 * L + 1) ?_)
  · apply Nat.mul_le_mul_right
    rw [List.length_flatMap]
    have := R6_sum_le ((cParse d w).gates.map fun g => (g.mat.flatMap fun e =>
      e.map fun p => Nat.size p.1.natAbs + Nat.size p.2).length) (L * d) (by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      have h := R6_gate_coords d L _ g (R6_gates_mem d hd w g hg)
      rw [List.length_flatMap] at h ⊢
      simpa using h)
    simpa using this
  · intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨g, hg, e, he, q, hq, rfl⟩ := hx
    exact R6_coord_size d L e ((R6_gates_mem d hd w g hg).2.2 e he) q hq

private theorem R6_qden_le (d L : ℕ) (l : List ℕ) (g : Gate (List (ℤ × ℕ)))
    (hg : R6_GOK d L l g) : qden g ≤ 2 ^ (L * (L * d)) := by
  unfold qden
  have hlen : (g.mat.flatMap fun e => e.map Prod.snd).length ≤ L * d := by
    have := R6_gate_coords d L l g hg
    rw [List.length_flatMap] at this ⊢
    simpa using this
  have hp := List.prod_le_pow_length (g.mat.flatMap fun e => e.map Prod.snd) (2 ^ L) (by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨e, he, q, hq, rfl⟩ := hx
    exact ((hg.2.2 e he).2 q hq).2)
  have h2 : (2 ^ L) ^ (g.mat.flatMap fun e => e.map Prod.snd).length ≤ 2 ^ (L * (L * d)) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hlen)
  exact max_le Nat.one_le_two_pow (le_trans hp h2)

private theorem R6_Dden_le (d : ℕ) (hd : 1 ≤ d) (w : List Bool) :
    Dden (cParse d w) ≤ 2 ^ (w.length * (w.length * d) * (cParse d w).gates.length) := by
  unfold Dden
  have := List.prod_le_pow_length ((List.range (cParse d w).gates.length).map
    fun j => qden (gateAt (cParse d w) j)) (2 ^ (w.length * (w.length * d))) (by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact R6_qden_le d _ _ _ (R6_gateAt d hd w j))
  simp only [List.length_map, List.length_range] at this
  rw [pow_mul]
  exact this

private theorem R6_size_list_le {α : Type} [HasSize α] (l : List α) (K : ℕ)
    (h : ∀ x ∈ l, size x ≤ K) : size l ≤ l.length * (K + 1) + 1 := by
  rw [size_list]
  have := R6_sum_le (l.map fun x => size x + 1) (K + 1) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := h x hx
    omega)
  simp only [List.length_map] at this
  omega

private theorem R6_size_nat_le (x : ℕ) : size x ≤ x + 1 := by
  rw [size_nat]
  have : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
  omega

/-! ### The folded scalars -/

private theorem R6_scaled_Bd (d : ℕ) (hd : 1 ≤ d) (w : List Bool) (j : ℕ) :
    R6_Bd (w.length + w.length * (w.length * d)) (padTo d (scaleE (qden (gateAt (cParse d w) j))
      ((gateAt (cParse d w) j).mat.getD 0 []))) := by
  apply R6_padTo_Bd
  set L := w.length
  have hg := R6_gateAt d hd w j
  have hq := R6_qden_le d L _ _ hg
  intro z hz
  unfold scaleE at hz
  obtain ⟨q, hqe, rfl⟩ := List.mem_map.1 hz
  rcases R6_getD_or (gateAt (cParse d w) j).mat 0 [] with h | h
  · rw [h] at hqe
    simp at hqe
  · have h1 := ((hg.2.2 _ h).2 q hqe).1
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : qden (gateAt (cParse d w) j) / max 1 q.2 ≤ 2 ^ (L * (L * d)) :=
      le_trans (Nat.div_le_self _ _) hq
    rw [pow_add]
    calc q.1.natAbs * (qden (gateAt (cParse d w) j) / max 1 q.2)
        ≤ q.1.natAbs * 2 ^ (L * (L * d)) := Nat.mul_le_mul_left _ h2
      _ < 2 ^ L * 2 ^ (L * (L * d)) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)

private theorem R6_fold (d : ℕ) (red : List ℤ) (Eg : ℕ) (F : ℕ → List ℤ)
    (hF : ∀ j, (F j).length = d ∧ R6_Bd Eg (F j)) : ∀ (js : List ℕ) (acc : List ℤ) (E : ℕ),
    acc.length = d → R6_Bd E acc →
      (js.foldl (fun acc j => mulRed d red acc (F j)) acc).length = d ∧
      R6_Bd (E + js.length * (Eg + 2 * d * (R6_Rc red + 1)))
        (js.foldl (fun acc j => mulRed d red acc (F j)) acc) := by
  intro js
  induction js with
  | nil => intro acc E hl hb; simpa using ⟨hl, hb⟩
  | cons j t ih =>
    intro acc E hl hb
    obtain ⟨hlen, hB⟩ := R6_mulRed_Bd d red hb (hF j).2
    rw [hl, (hF j).1] at hB
    have h := ih (mulRed d red acc (F j)) _ hlen hB
    rw [List.foldl_cons]
    refine ⟨h.1, R6_Bd_mono h.2 ?_⟩
    simp only [List.length_cons]
    nlinarith

private theorem R6_gNum_Bd (d : ℕ) (hd : 1 ≤ d) (red : List ℤ) (w : List Bool) :
    (gNumOf d red (cParse d w)).length = d ∧
    R6_Bd (1 + (cParse d w).gates.length * (w.length + w.length * (w.length * d) +
      2 * d * (R6_Rc red + 1))) (gNumOf d red (cParse d w)) := by
  have h1 : (oneCoords d).length = d := by
    unfold oneCoords
    split_ifs with h0
    · omega
    simp only [List.length_cons, List.length_replicate]
    omega
  have h2 : R6_Bd 1 (oneCoords d) := by
    intro z hz
    unfold oneCoords at hz
    split_ifs at hz with h0
    · omega
    simp only [List.mem_cons, List.mem_replicate] at hz
    rcases hz with rfl | ⟨-, rfl⟩ <;> simp
  have h := R6_fold d red _ _ (fun j => ⟨R6_padTo_length _ _, R6_scaled_Bd d hd w j⟩)
    ((List.range (cParse d w).gates.length).filter fun j =>
      (gateAt (cParse d w) j).qubits.isEmpty) (oneCoords d) 1 h1 h2
  have hl : ((List.range (cParse d w).gates.length).filter fun j =>
      (gateAt (cParse d w) j).qubits.isEmpty).length ≤ (cParse d w).gates.length :=
    le_trans (List.length_filter_le _ _) (by simp)
  refine ⟨h.1, R6_Bd_mono h.2 ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _

private theorem R6_gNum_size (d : ℕ) (hd : 1 ≤ d) (red : List ℤ) (w : List Bool) :
    size ((gNumOf d red (cParse d w)).map zcode) ≤ d * ((1 + (cParse d w).gates.length *
      (w.length + w.length * (w.length * d) + 2 * d * (R6_Rc red + 1))) + 3) + 1 := by
  obtain ⟨hl, hB⟩ := R6_gNum_Bd d hd red w
  have := R6_size_list_le ((gNumOf d red (cParse d w)).map zcode) _ (by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    rw [size_nat]
    exact Nat.add_le_add_right (R6_zcode_size (hB z hz)) 1)
  rw [List.length_map, hl] at this
  exact this

private theorem R6_gates_len (d : ℕ) (w : List Bool) :
    (cParse d w).gates.length ≤ w.length + 1 := by
  have h : ∀ (f k : ℕ) (l : List ℕ), (parseGates d f k l).length ≤ f := by
    intro f
    induction f with
    | zero => intro k l; simp [parseGates]
    | succ f ih =>
      intro k l
      cases k with
      | zero => simp [parseGates]
      | succ k =>
        simp only [parseGates, List.length_cons]
        exact Nat.succ_le_succ (ih k _)
  have h2 := (R6_decNats w).1
  have h1 := h ((RingCSP.Group3.decNats w).length + 1) (((RingCSP.Group3.decNats w).drop 1).headD 0)
    ((RingCSP.Group3.decNats w).drop (2 + 2 * (RingCSP.Group3.decNats w).headD 0))
  unfold cParse cParseL
  simp only
  omega

/-! ### Sizes of words and of the immediate answers -/

private theorem R6_size_bools (l : List Bool) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change ((b :: l).map fun x => size x + 1).sum + 1 = _
    change (l.map fun x => size x + 1).sum + 1 = _ at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    change 1 + 1 + _ + 1 = _
    omega

private theorem R6_pow_const (Y c : ℕ) (hY : 2 ≤ Y) : c ≤ Y ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY c)

/-- A bound `c · n^k` with `n ≤ Y` becomes a power of `Y`. -/
private theorem R6_poly (Y n c k x : ℕ) (hn : n ≤ Y) (hY : 2 ≤ Y) (hx : x ≤ c * n ^ k) :
    x ≤ Y ^ (c + k) := by
  calc x ≤ c * n ^ k := hx
    _ ≤ Y ^ c * Y ^ k := Nat.mul_le_mul (R6_pow_const Y c hY) (Nat.pow_le_pow_left hn k)
    _ = Y ^ (c + k) := (pow_add _ _ _).symm

/-- The length of the output word of the scalar answer, and of the zero answer. -/
private theorem R6_inl_len (d : ℕ) (hd : 1 ≤ d) (red : List ℤ) : ∃ a3 : ℕ, ∀ w : List Bool,
    (exactOutput (gNumOf d red (cParse d w)) (Dden (cParse d w))).length ≤
        a3 * (w.length + 1) ^ 3 ∧
      (exactOutput (List.replicate d 0) 1).length ≤ a3 := by
  set K := d + R6_Rc red + 2 with hK
  refine ⟨20 * K ^ 3 + (exactOutput (List.replicate d 0) 1).length, fun w => ⟨?_, by omega⟩⟩
  set L := w.length
  set n := L + 1 with hn
  set m := (cParse d w).gates.length
  have hm : m ≤ n := R6_gates_len d w
  have hL : L ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hdK : d ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hRK : 2 * d * (R6_Rc red + 1) ≤ 2 * K * K := by
    have : R6_Rc red + 1 ≤ K := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdK) this
    linarith
  obtain ⟨hgl, hgB⟩ := R6_gNum_Bd d hd red w
  set E := 1 + m * (L + L * (L * d) + 2 * d * (R6_Rc red + 1)) with hE
  have hDd := R6_Dden_le d hd w
  set X := L * (L * d) * m with hX
  have hDs : Nat.size (Dden (cParse d w)) ≤ X + 1 := by
    rw [Nat.size_le]
    calc Dden (cParse d w) ≤ 2 ^ X := hDd
      _ < 2 ^ (X + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hlen : (exactOutput (gNumOf d red (cParse d w)) (Dden (cParse d w))).length ≤
      2 * (X + 1) + 1 + d * (2 * (E + 1) + 1) := by
    unfold exactOutput
    rw [R6_encNats_length, List.map_cons, List.sum_cons, List.map_map]
    have h := List.sum_le_length_nsmul ((gNumOf d red (cParse d w)).map
      ((fun x => 2 * Nat.size x + 1) ∘ RingCSPSpecHamSparse.zcode)) (2 * (E + 1) + 1) (by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        have := R6_zcode_size (hgB z hz)
        simp only [Function.comp]
        omega)
    simp only [List.length_map, hgl, smul_eq_mul] at h
    omega
  -- arithmetic
  have n3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have hXle : X ≤ K * n ^ 3 := by
    have : X ≤ n * (n * K) * n := by
      rw [hX]
      exact Nat.mul_le_mul (Nat.mul_le_mul hL (Nat.mul_le_mul hL hdK)) hm
    calc X ≤ n * (n * K) * n := this
      _ = K * n ^ 3 := by ring
  have hEle : E ≤ 5 * K ^ 2 * n ^ 3 := by
    have h1 : L + L * (L * d) + 2 * d * (R6_Rc red + 1) ≤ n + n * (n * K) + 2 * K * K := by
      have := Nat.mul_le_mul hL (Nat.mul_le_mul hL hdK)
      omega
    have h2 : m * (L + L * (L * d) + 2 * d * (R6_Rc red + 1)) ≤
        n * (n + n * (n * K) + 2 * K * K) := Nat.mul_le_mul hm h1
    have h3 : n * (n + n * (n * K) + 2 * K * K) + 1 ≤ 5 * K ^ 2 * n ^ 3 := by
      have hn2 : n ≤ n * n := Nat.le_mul_of_pos_left n hn1
      have hn3 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn1
      have hKK : K ≤ K * K := Nat.le_mul_of_pos_left K hK1
      have e1 : n * (n + n * (n * K) + 2 * K * K) + 1 =
          n * n + K * (n * n * n) + 2 * (K * K) * n + 1 := by ring
      have e2 : 5 * K ^ 2 * n ^ 3 = 5 * (K * K) * (n * n * n) := by ring
      rw [e1, e2]
      have a1 : n * n ≤ (K * K) * (n * n * n) :=
        le_trans hn3 (Nat.le_mul_of_pos_left _ (Nat.mul_pos hK1 hK1))
      have a2 : K * (n * n * n) ≤ (K * K) * (n * n * n) := Nat.mul_le_mul_right _ hKK
      have a3 : 2 * (K * K) * n ≤ 2 * (K * K) * (n * n * n) :=
        Nat.mul_le_mul_left _ (le_trans hn2 hn3)
      have a4 : 1 ≤ (K * K) * (n * n * n) :=
        Nat.mul_pos (Nat.mul_pos hK1 hK1) (Nat.mul_pos (Nat.mul_pos hn1 hn1) hn1)
      linarith
    omega
  have hfin : 2 * (X + 1) + 1 + d * (2 * (E + 1) + 1) ≤ 20 * K ^ 3 * n ^ 3 := by
    have b0 : 10 * K ^ 2 * n ^ 3 = 2 * (5 * K ^ 2 * n ^ 3) := by ring
    have b1 : d * (2 * (E + 1) + 1) ≤ K * (10 * K ^ 2 * n ^ 3 + 3) :=
      Nat.mul_le_mul hdK (by rw [b0]; omega)
    have b2 : 1 ≤ K ^ 2 * n ^ 3 := Nat.mul_pos (pow_pos hK1 2) (pow_pos hn1 3)
    have b3 : K * n ^ 3 ≤ K ^ 3 * n ^ 3 := Nat.mul_le_mul_right _ (by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by norm_num))
    have b4 : K * (10 * K ^ 2 * n ^ 3 + 3) = 10 * (K ^ 3 * n ^ 3) + 3 * K := by ring
    have b5 : 3 * K ≤ 3 * (K ^ 3 * n ^ 3) := by
      have : K ≤ K ^ 3 * n ^ 3 := le_trans (by
        calc K = K * 1 := (mul_one K).symm
          _ ≤ K * n ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hn1)) b3
      omega
    have b6 : 20 * K ^ 3 * n ^ 3 = 20 * (K ^ 3 * n ^ 3) := by ring
    have b7 : 1 ≤ K ^ 3 * n ^ 3 := Nat.mul_pos (pow_pos hK1 3) (pow_pos hn1 3)
    rw [b6]
    omega
  have : (exactOutput (gNumOf d red (cParse d w)) (Dden (cParse d w))).length ≤
      20 * K ^ 3 * n ^ 3 := le_trans hlen hfin
  calc _ ≤ 20 * K ^ 3 * n ^ 3 := this
    _ ≤ (20 * K ^ 3 + (exactOutput (List.replicate d 0) 1).length) * n ^ 3 :=
      Nat.mul_le_mul_right _ (by omega)

/-- The output length of the emitter run is bounded through the halting state. -/
private theorem R6_reaches_out {α β : Type} {M : Stepped α β} {S t : ℕ} {b : β} {s : M.σ}
    (h : M.Reaches S b s t) : ∃ s' : M.σ, M.out s' = some b ∧ size s' ≤ S := by
  induction h with
  | halt ho hs => exact ⟨_, ho, hs⟩
  | step _ _ _ ih => exact ih

private theorem R6_foldl_congr {O R : Type} [CommRing R] (e1 e2 : O → R)
    (P : List (OInstr O)) (hP : ∀ q, OInstr.eval q ∈ P → e1 q = e2 q) (regs : List R) :
    P.foldl (fun regs ins => regs ++ [ostep e1 regs ins]) regs =
      P.foldl (fun regs ins => regs ++ [ostep e2 regs ins]) regs := by
  induction P generalizing regs with
  | nil => rfl
  | cons i P ih =>
    simp only [List.foldl_cons]
    have hi : ostep e1 regs i = ostep e2 regs i := by
      cases i with
      | eval q => exact hP q List.mem_cons_self
      | _ => rfl
    rw [hi]
    exact ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) _

private theorem R6_orun_congr {O R : Type} [CommRing R] (e1 e2 : O → R)
    (P : List (OInstr O)) (hP : ∀ q, OInstr.eval q ∈ P → e1 q = e2 q) :
    orun e1 P = orun e2 P :=
  R6_foldl_congr e1 e2 P hP []

/-- The input word is not empty. -/
private theorem R6_input_pos (C : Circ (List ℚ)) : 1 ≤ (exactInput C).length := by
  unfold exactInput Circ.nats
  rw [R6_encNats_length]
  simp only [List.cons_append, List.map_cons, List.sum_cons]
  omega

theorem cirM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (φ : Polynomial ℤ), φ.Monic → 1 ≤ φ.natDegree → ∃ e' : ℕ,
      ∀ (C : Circ (List ℚ)) (b : ℕ), C.Shape → CoordsLen φ.natDegree C → 1 ≤ b → HeightLE b C →
        ∃ (N : List ℤ) (D : ℕ), 1 ≤ D ∧ N.length = φ.natDegree ∧
          ofFrac φ N D = amp (C.map (ofCoords φ)) ∧
          ∃ t Sz : ℕ,
            t ≤ (cirLam c φ.natDegree (redOf φ) (exactInput C) *
                  ((exactInput C).length + 1)) ^ e' ∧
            Sz ≤ (cirLam c φ.natDegree (redOf φ) (exactInput C) *
                  ((exactInput C).length + 1)) ^ e' ∧
            (cirM c1 cp x0 φ.natDegree (redOf φ)).Runs (exactInput C) t Sz
              (exactOutput N D) := by
  obtain ⟨x0, c, hc, e, hmain⟩ := emitter_main c1 hc1 cp
  obtain ⟨a, hslp⟩ := slpCM_runs
  refine ⟨x0, c, hc, fun φ hφ hd => ?_⟩
  have hred : (redOf φ).length = φ.natDegree := by simp [redOf]
  obtain ⟨a1, hsz⟩ := cPrep_size_le φ.natDegree hd (redOf φ) hred
  obtain ⟨a2, hpost⟩ := cPost_len_le φ.natDegree (redOf φ)
  obtain ⟨a3, hinl⟩ := R6_inl_len φ.natDegree hd (redOf φ)
  -- the exponents
  obtain ⟨B, hB⟩ : ∃ B, B = a1 + 8 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = (B + 2) * e + B + 1 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = a + 2 * (K2 + 5) + a2 + 3 * (K2 + 2) + K2 + 2 * a3 + 10 :=
    ⟨_, rfl⟩
  refine ⟨J + 6, fun C b hC hcl _ _ => ?_⟩
  set d := φ.natDegree with hd_def
  set red := redOf φ with hred_def
  set w := exactInput C with hw_def
  set n := w.length + 1 with hn_def
  have hn2 : 2 ≤ n := by
    have := R6_input_pos C
    rw [← hw_def] at this
    omega
  have hbig : ∀ Y : ℕ, 2 ≤ Y → 40 * Y ^ J ≤ Y ^ (J + 6) := by
    intro Y hY2
    have h64 : 2 ^ 6 ≤ Y ^ 6 := Nat.pow_le_pow_left hY2 6
    rw [pow_add]
    calc 40 * Y ^ J ≤ Y ^ J * 64 := by omega
      _ ≤ Y ^ J * Y ^ 6 := Nat.mul_le_mul_left _ (by norm_num at h64; exact h64)
  have hparse : cParse d w = toParsed C := cParse_exactInput d hd C hC hcl
  have hCs : (toParsed C).Shape := SelSem_shape_map _ C hC
  by_cases hI : idleOK (toParsed C) = true
  · by_cases h0 : actQ (toParsed C) = []
    · -- the folded scalar
      obtain ⟨hsel, hlenN, hval⟩ := cSel_inl_scalar φ hφ hd C hC hcl hI h0
      rw [← hd_def, ← hred_def, ← hw_def] at hsel
      rw [← hd_def, ← hred_def] at hlenN hval
      refine ⟨_, _, Dden_pos _, hlenN, hval, ?_⟩
      have hlam : cirLam c d red w = 1 := by simp only [cirLam, hsel]
      rw [hlam, one_mul]
      have hrun := Stepped.branch_runs_inl (M₁ := Stepped.ofFun (id : List Bool → List Bool))
        (M₂ := Stepped.bind (Stepped.bind (Stepped.mapIn cWord (UM c1 cp x0)) slpCM)
          (Stepped.ofFun (cPost d red))) hsel (Stepped.ofFun_runs (id : List Bool → List Bool) _)
      refine ⟨1, _, Nat.one_le_pow _ _ (by omega), ?_, hrun⟩
      have h1 := (hinl w).1
      rw [hparse, ← hn_def] at h1
      simp only [id, R6_size_bools, max_self]
      have e1 : (2 * a3 + 4) * n ^ 3 = 2 * (a3 * n ^ 3) + 4 * n ^ 3 := by ring
      have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega)
      calc _ ≤ (2 * a3 + 4) * n ^ 3 := by rw [e1]; omega
        _ ≤ n ^ (2 * a3 + 4 + 3) := R6_poly n n _ _ _ le_rfl hn2 le_rfl
        _ ≤ n ^ (J + 6) := Nat.pow_le_pow_right (by omega) (by omega)
    · -- the prepared data
      have hAQ : actQ (toParsed C) ≠ [] := h0
      obtain ⟨p, hsel, hsd, hK, hD, hden, hg, henv⟩ := cSel_inr φ hφ hd C hC hcl hI hAQ
      rw [← hd_def, ← hred_def, ← hw_def] at hsel
      rw [← hd_def] at henv
      set S := cShape (toParsed C) with hS_def
      have hredS : S.Reduced := by
        have hSC : S = cShape (C.map (ofCoords φ)) := by
          rw [hS_def, toParsed, cShape_map, cShape_map]
        rw [hSC]
        refine cShape_reduced (C.map (ofCoords φ)) (SelSem_shape_map _ C hC) ?_
        rw [Z2_actQ_map]
        rw [← Z2_actQ_map (fun l : List ℚ => l.map fun q => (q.num, q.den)) C]
        exact hAQ
      obtain ⟨hsp, hNb, hWl⟩ := hsz w p hsel
      rw [← hn_def] at hsp hNb hWl
      set P := progU c1 x0 (sdata S) with hP_def
      obtain ⟨T, hT⟩ : ∃ T, T = ⌈TsqU c S⌉₊ := ⟨_, rfl⟩
      have hTpos : 0 < TsqU c S := by
        unfold TsqU
        exact Real.rpow_pos_of_pos (by norm_num) _
      have hT1 : 1 ≤ T := by
        rw [hT]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
      have hlam : cirLam c d red w = T := by
        simp only [cirLam, hsel]
        rw [hparse, hT]
      rw [hlam]
      obtain ⟨Y, hY⟩ : ∃ Y, Y = T * n := ⟨_, rfl⟩
      rw [← hY]
      have hnY : n ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_left n hT1
      have hY2 : 2 ≤ Y := by omega
      have hTY : T ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_right T (by omega)
      -- the emitter
      have hW : cWord p = encNats (shapeNats S) := by
        unfold cWord
        rw [hsd, shapeNats_sdNats]
      have hdesc : descLen S = (cWord p).length := by
        rw [hW]
        rfl
      obtain ⟨hlen, t₁, Sz₁, ht₁, hSz₁, hrun⟩ := hmain S hredS
      rw [hdesc, ← hT] at ht₁ hSz₁
      have hWY : (cWord p).length + 1 ≤ Y ^ (B + 1) := by
        have h1 : (cWord p).length ≤ Y ^ B := by
          rw [hB]; exact R6_poly Y n a1 8 _ hnY hY2 hWl
        have h2 : Y ^ B + 1 ≤ Y ^ (B + 1) := by
          rw [pow_succ]
          have : 1 ≤ Y ^ B := Nat.one_le_pow _ _ (by omega)
          have : Y ^ B * 2 ≤ Y ^ B * Y := Nat.mul_le_mul_left _ hY2
          omega
        omega
      have hTD : T * ((cWord p).length + 1) ≤ Y ^ (B + 2) := by
        calc T * ((cWord p).length + 1) ≤ Y * Y ^ (B + 1) := Nat.mul_le_mul hTY hWY
          _ = Y ^ (B + 2) := (pow_succ' Y (B + 1)).symm
      have ht1 : t₁ ≤ Y ^ ((B + 2) * e) := by
        calc t₁ ≤ (T * ((cWord p).length + 1)) ^ e := ht₁
          _ ≤ (Y ^ (B + 2)) ^ e := Nat.pow_le_pow_left hTD e
          _ = Y ^ ((B + 2) * e) := by rw [← pow_mul]
      have hS1 : Sz₁ ≤ Y ^ ((B + 2) * e) := by
        calc Sz₁ ≤ (T * ((cWord p).length + 1)) ^ e := hSz₁
          _ ≤ (Y ^ (B + 2)) ^ e := Nat.pow_le_pow_left hTD e
          _ = Y ^ ((B + 2) * e) := by rw [← pow_mul]
      obtain ⟨s', hs'o, hs'S⟩ := R6_reaches_out hrun
      have hout : encNats (P.flatMap onats) = encNats s'.2.1 := by
        change (if s'.2.2.2.2 then some (encNats s'.2.1) else none) = some _ at hs'o
        split at hs'o
        · exact (Option.some.inj hs'o).symm
        · exact absurd hs'o (by simp)
      have hsz2 : size s'.2.1 ≤ size s' := by
        change size s'.2.1 ≤ size s'.1 + (size s'.2.1 + size s'.2.2)
        omega
      have hlo : (encNats (P.flatMap onats)).length ≤ 2 * Sz₁ := by
        rw [hout]
        have := R6_encNats_length s'.2.1
        have h2 : (s'.2.1.map fun x => 2 * Nat.size x + 1).sum ≤ 2 * size s'.2.1 := by
          change _ ≤ 2 * ((s'.2.1.map fun x => size x + 1).sum + 1)
          have : ∀ l : List ℕ, (l.map fun x => 2 * Nat.size x + 1).sum ≤
              2 * (l.map fun x => size x + 1).sum := by
            intro l
            induction l with
            | nil => simp
            | cons x l ih =>
              simp only [List.map_cons, List.sum_cons]
              change _ ≤ 2 * (Nat.size x + 1 + 1 + _)
              omega
          have := this s'.2.1
          omega
        omega
      have hlP : P.length ≤ T := by
        rw [hT]
        exact_mod_cast hlen.trans (Nat.le_ceil _)
      obtain ⟨hcorr, hleaf⟩ := progU_correct c1 hc1 x0 S hredS
      have hM : (Stepped.mapIn cWord (UM c1 cp x0)).Runs p t₁ Sz₁
          (encNats (P.flatMap onats)) := by
        apply Stepped.mapIn_runs
        unfold UM
        apply Stepped.mapIn_runs
        rw [hW, decodeShape_enc]
        exact hrun
      have hN := hslp p S P hsd.symm hleaf
      have hB1 := Stepped.bind_runs hM hN
      -- the value of the last register
      set f : Fns S (ZMod (2 ^ p.N)) := fun c y =>
        kronHom p.K p.N (polyOf (cValZ d (toParsed C) c.val (asgOf (toParsed C) c y))) with hf
      have hcong : orun (cEnv p) P = orun (envS S f) P := by
        apply R6_orun_congr
        intro q hq
        have hq' : QueryOK S q := hleaf _ hq
        obtain ⟨h, hF⟩ := hq'
        have hy := ysOf_assignOf S q ⟨h, hF⟩
        unfold envS
        simp only [h, ↓reduceDIte]
        rw [hf]
        dsimp only
        rw [← henv ⟨q.1, h⟩ (assignOf S ⟨q.1, h⟩ q.2), hy]
      have hlast : (orun (cEnv p) P).getLastD 0 = kronHom p.K p.N (cPartZ d (toParsed C)) := by
        have hr := hcorr (ZMod (2 ^ p.N)) f
        rw [runSLP_map_toInstr] at hr
        rw [hcong, List.getLastD_eq_getLast?, hr, Option.getD_some]
        unfold cPartZ
        rw [partitionFn_map]
      set Z := ((orun (cEnv p) P).getLastD 0).val with hZ_def
      have hZlt : Z < 2 ^ p.N := ZMod.val_lt _
      have hZv : ((Z : ℕ) : ZMod (2 ^ p.N)) = kronHom p.K p.N (cPartZ d (toParsed C)) := by
        rw [hZ_def, ZMod.natCast_zmod_val, hlast]
      obtain ⟨N, D, hD1, hNl, hval, hpe⟩ := cPost_eq φ hφ hd C hC hcl p Z hsel hZlt hZv
      refine ⟨N, D, hD1, hNl, hval, ?_⟩
      have hB2 := Stepped.bind_runs hB1 (Stepped.ofFun_runs (cPost d red) (p, Z))
      have hB3 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : List Bool → List Bool))
        hsel hB2
      rw [hpe] at hB3
      -- the bounds
      have hspK : size p ≤ Y ^ K2 := by
        have := R6_poly Y n a1 8 _ hnY hY2 hsp
        exact this.trans (Nat.pow_le_pow_right (by omega) (by rw [hK2, ← hB]; omega))
      have hNK : p.N ≤ Y ^ K2 := by
        have := R6_poly Y n a1 8 _ hnY hY2 hNb
        exact this.trans (Nat.pow_le_pow_right (by omega) (by rw [hK2, ← hB]; omega))
      have hloK : (encNats (P.flatMap onats)).length ≤ Y ^ K2 := by
        calc (encNats (P.flatMap onats)).length ≤ 2 * Sz₁ := hlo
          _ ≤ Y * Y ^ ((B + 2) * e) := Nat.mul_le_mul hY2 hS1
          _ = Y ^ ((B + 2) * e + 1) := by ring
          _ ≤ Y ^ K2 := Nat.pow_le_pow_right (by omega) (by omega)
      have hlPK : P.length ≤ Y ^ K2 :=
        (hlP.trans hTY).trans (Nat.le_self_pow (n := K2) (by omega) Y)
      have h1K : 1 ≤ Y ^ K2 := Nat.one_le_pow _ _ (by omega)
      have h5 : 5 ≤ Y ^ 5 := R6_pow_const Y 5 hY2
      -- the interpreter
      have hI1 : size p + (encNats (P.flatMap onats)).length + P.length + p.N + 1 ≤
          Y ^ (K2 + 5) := by
        calc _ ≤ 5 * Y ^ K2 := by omega
          _ ≤ Y ^ 5 * Y ^ K2 := Nat.mul_le_mul_right _ h5
          _ = Y ^ (K2 + 5) := by rw [← pow_add, add_comm]
      have hslpS : a * (size p + (encNats (P.flatMap onats)).length + P.length + p.N + 1) ^ 2 ≤
          Y ^ (a + 2 * (K2 + 5)) := by
        calc _ ≤ Y ^ a * (Y ^ (K2 + 5)) ^ 2 :=
              Nat.mul_le_mul (R6_pow_const Y a hY2) (Nat.pow_le_pow_left hI1 2)
          _ = Y ^ (a + 2 * (K2 + 5)) := by rw [← pow_mul, ← pow_add, mul_comm (K2 + 5)]
      -- the extraction
      have hZs : Nat.size Z ≤ p.N := Nat.size_le.2 hZlt
      have hZsize : size Z ≤ p.N + 1 := by
        change Nat.size Z + 1 ≤ _
        omega
      have hpZ : size (p, Z) ≤ 3 * Y ^ K2 := by
        change size p + size Z ≤ _
        omega
      have hpo := hpost (p, Z)
      have hpo' : (cPost d red (p, Z)).length ≤ Y ^ (a2 + 3 * (K2 + 2)) := by
        have hb : size p + Nat.size Z + 1 ≤ Y ^ (K2 + 2) := by
          have h4 : 2 ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hY2 2
          calc _ ≤ Y ^ K2 * 4 := by omega
            _ ≤ Y ^ K2 * Y ^ 2 := Nat.mul_le_mul_left _ (by simpa using h4)
            _ = Y ^ (K2 + 2) := by rw [← pow_add]
        calc _ ≤ a2 * (size p + Nat.size Z + 1) ^ 3 := hpo
          _ ≤ Y ^ a2 * (Y ^ (K2 + 2)) ^ 3 :=
              Nat.mul_le_mul (R6_pow_const Y a2 hY2) (Nat.pow_le_pow_left hb 3)
          _ = Y ^ (a2 + 3 * (K2 + 2)) := by rw [← pow_mul, ← pow_add, mul_comm (K2 + 2)]
      have hsize_out : size (cPost d red (p, Z)) ≤ 3 * Y ^ J := by
        rw [R6_size_bools]
        have : Y ^ (a2 + 3 * (K2 + 2)) ≤ Y ^ J := Nat.pow_le_pow_right (by omega) (by omega)
        have : 1 ≤ Y ^ J := Nat.one_le_pow _ _ (by omega)
        omega
      rw [hpe] at hsize_out
      -- into `Y ^ J`
      have hKJ : Y ^ K2 ≤ Y ^ J := Nat.pow_le_pow_right (by omega) (by omega)
      have hsJ : Y ^ (a + 2 * (K2 + 5)) ≤ Y ^ J := Nat.pow_le_pow_right (by omega) (by omega)
      have heJ : Y ^ ((B + 2) * e) ≤ Y ^ J := Nat.pow_le_pow_right (by omega) (by omega)
      have hJ1 : 1 ≤ Y ^ J := Nat.one_le_pow _ _ (by omega)
      have hYJ := hbig Y hY2
      refine ⟨Y ^ (J + 6), Y ^ (J + 6), le_rfl, le_rfl, ?_⟩
      unfold cirM
      refine Stepped.Runs.mono hB3 ?_ ?_
      · omega
      · omega
  · -- an idle qubit with `x_i ≠ y_i`
    have hI' : idleOK (toParsed C) = false := by simpa using hI
    obtain ⟨hsel, hval⟩ := cSel_inl_idle φ hφ hd C hC hcl hI'
    rw [← hd_def, ← hred_def, ← hw_def] at hsel
    rw [← hd_def] at hval
    refine ⟨_, _, le_rfl, by simp, hval, ?_⟩
    have hlam : cirLam c d red w = 1 := by simp only [cirLam, hsel]
    rw [hlam, one_mul]
    have hrun := Stepped.branch_runs_inl (M₁ := Stepped.ofFun (id : List Bool → List Bool))
      (M₂ := Stepped.bind (Stepped.bind (Stepped.mapIn cWord (UM c1 cp x0)) slpCM)
        (Stepped.ofFun (cPost d red))) hsel (Stepped.ofFun_runs (id : List Bool → List Bool) _)
    refine ⟨1, _, Nat.one_le_pow _ _ (by omega), ?_, hrun⟩
    have h1 := (hinl w).2
    simp only [id, R6_size_bools, max_self]
    have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h4 : a3 ≤ a3 * n ^ 3 := Nat.le_mul_of_pos_right _ h3
    have e1 : (2 * a3 + 4) * n ^ 3 = 2 * (a3 * n ^ 3) + 4 * n ^ 3 := by ring
    calc _ ≤ (2 * a3 + 4) * n ^ 3 := by rw [e1]; omega
      _ ≤ n ^ (2 * a3 + 4 + 3) := R6_poly n n _ _ _ le_rfl hn2 le_rfl
      _ ≤ n ^ (J + 6) := Nat.pow_le_pow_right (by omega) (by omega)

end RingCSP.Circ
