module

public import RingCSP.Circ.MDefs
public import RingCSP.Circ.Shape

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Helpers for `cPost_len_le` -/

/-- All coordinates of the list have absolute value below `2 ^ E`. -/
private def R5_Bd (E : ℕ) (l : List ℤ) : Prop := ∀ z ∈ l, z.natAbs < 2 ^ E

/-- The total absolute value of the reduction list `red` (the growth factor of one reduction). -/
private def R5_Rc (red : List ℤ) : ℕ := (red.map Int.natAbs).sum

private theorem R5_zero_lt (E : ℕ) : 0 < 2 ^ E := pow_pos (by norm_num) E

private theorem R5_Bd_mono {E E' : ℕ} {l : List ℤ} (h : R5_Bd E l) (hE : E ≤ E') :
    R5_Bd E' l :=
  fun z hz => lt_of_lt_of_le (h z hz) (Nat.pow_le_pow_right (by norm_num) hE)

private theorem R5_getD_mem (l : List ℤ) (i : ℕ) : l.getD i 0 = 0 ∨ l.getD i 0 ∈ l := by
  by_cases h : i < l.length
  · right
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · left
    rw [List.getD_eq_default _ _ (by omega)]

private theorem R5_getD_Bd {E : ℕ} {l : List ℤ} (h : R5_Bd E l) (i : ℕ) :
    (l.getD i 0).natAbs < 2 ^ E := by
  rcases R5_getD_mem l i with h0 | hm
  · rw [h0]
    simp
  · exact h _ hm

private theorem R5_red_le (red : List ℤ) (i : ℕ) : (red.getD i 0).natAbs ≤ R5_Rc red := by
  rcases R5_getD_mem red i with h | h
  · rw [h]
    simp
  · unfold R5_Rc
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, h, rfl⟩)

private theorem R5_last_Bd {E : ℕ} {l : List ℤ} (h : R5_Bd E l) :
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

private theorem R5_padTo_Bd {E : ℕ} {l : List ℤ} (h : R5_Bd E l) (d : ℕ) :
    R5_Bd E (padTo d l) := by
  intro z hz
  unfold padTo at hz
  have hz' := List.mem_of_mem_take hz
  rcases List.mem_append.1 hz' with h1 | h1
  · exact h z h1
  · have h0 : z = 0 := List.eq_of_mem_replicate h1
    subst h0
    simp

private theorem R5_padTo_length (d : ℕ) (l : List ℤ) : (padTo d l).length = d := by
  unfold padTo
  simp only [List.length_take, List.length_append, List.length_replicate]
  omega

private theorem R5_redStep_length (d : ℕ) (red : List ℤ) (l : List ℤ) :
    (redStep d red l).length = l.length - 1 := by
  unfold redStep
  simp

private theorem R5_redStep_Bd (d : ℕ) (red : List ℤ) {E : ℕ} {l : List ℤ} (h : R5_Bd E l) :
    R5_Bd (E + R5_Rc red) (redStep d red l) := by
  intro z hz
  unfold redStep at hz
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨e, -, rfl⟩ := hz
  have hx : (l.dropLast.getD e 0).natAbs < 2 ^ E := by
    rcases R5_getD_mem l.dropLast e with h0 | hm
    · rw [h0]
      simp
    · exact h _ ((List.dropLast_sublist l).subset hm)
  have ha := R5_last_Bd h
  split_ifs with hs
  · have hr := R5_red_le red (e - (l.dropLast.length - d))
    have hrc : (((l.getLast?).getD 0) * red.getD (e - (l.dropLast.length - d)) 0).natAbs
        ≤ 2 ^ E * R5_Rc red := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (le_of_lt ha) hr
    have h1 : R5_Rc red < 2 ^ R5_Rc red := Nat.lt_two_pow_self
    have hsum := Int.natAbs_add_le (l.dropLast.getD e 0)
      (((l.getLast?).getD 0) * red.getD (e - (l.dropLast.length - d)) 0)
    have hpow : (2:ℕ) ^ (E + R5_Rc red) = 2 ^ E * 2 ^ R5_Rc red := pow_add _ _ _
    have hle : 2 ^ E * (1 + R5_Rc red) ≤ 2 ^ E * 2 ^ R5_Rc red :=
      Nat.mul_le_mul_left _ (by omega)
    calc (l.dropLast.getD e 0 + (l.getLast?.getD 0) * red.getD (e - (l.dropLast.length - d)) 0).natAbs
        ≤ (l.dropLast.getD e 0).natAbs +
          ((l.getLast?.getD 0) * red.getD (e - (l.dropLast.length - d)) 0).natAbs := hsum
      _ < 2 ^ E + 2 ^ E * R5_Rc red := by linarith
      _ = 2 ^ E * (1 + R5_Rc red) := by ring
      _ ≤ 2 ^ E * 2 ^ R5_Rc red := hle
      _ = 2 ^ (E + R5_Rc red) := hpow.symm
  · have : (l.dropLast.getD e 0 + 0).natAbs < 2 ^ (E + R5_Rc red) := by
      rw [add_zero]
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact this

private theorem R5_redPoly_length (d : ℕ) (red : List ℤ) : ∀ (f : ℕ) (l : List ℤ),
    (redPoly d red f l).length = d := by
  intro f
  induction f with
  | zero =>
    intro l
    simp only [redPoly]
    exact R5_padTo_length d l
  | succ f ih =>
    intro l
    simp only [redPoly]
    split_ifs
    · exact R5_padTo_length d l
    · exact ih _

private theorem R5_redPoly_Bd (d : ℕ) (red : List ℤ) : ∀ (f : ℕ) {E : ℕ} (l : List ℤ),
    R5_Bd E l → R5_Bd (E + l.length * R5_Rc red) (redPoly d red f l) := by
  intro f
  induction f with
  | zero =>
    intro E l h
    simp only [redPoly]
    exact R5_Bd_mono (R5_padTo_Bd h d) (Nat.le_add_right _ _)
  | succ f ih =>
    intro E l h
    simp only [redPoly]
    split_ifs with hlen
    · exact R5_Bd_mono (R5_padTo_Bd h d) (Nat.le_add_right _ _)
    · have h' := ih (E := E + R5_Rc red) (redStep d red l) (R5_redStep_Bd d red h)
      rw [R5_redStep_length] at h'
      apply R5_Bd_mono h'
      obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
      rw [hn]
      simp only [Nat.add_sub_cancel]
      nlinarith

private theorem R5_convZ_length (a b : List ℤ) : (convZ a b).length = a.length + b.length := by
  unfold convZ
  simp

/-- Every entry of the convolution is bounded by `2 ^ (Ea + Eb + (la + lb))`. -/
private theorem R5_convZ_Bd {Ea Eb : ℕ} {a b : List ℤ} (ha : R5_Bd Ea a) (hb : R5_Bd Eb b) :
    R5_Bd (Ea + Eb + (a.length + b.length)) (convZ a b) := by
  intro z hz
  unfold convZ at hz
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨e, he, rfl⟩ := hz
  have hterm : ∀ i ∈ List.range (e + 1),
      (a.getD i 0 * b.getD (e - i) 0).natAbs ≤ 2 ^ (Ea + Eb) := by
    intro i _
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (le_of_lt (R5_getD_Bd ha i)) (le_of_lt (R5_getD_Bd hb _))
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
  have hpos := R5_zero_lt (Ea + Eb)
  have hpow : (2:ℕ) ^ (Ea + Eb + (a.length + b.length)) =
      2 ^ (Ea + Eb) * 2 ^ (a.length + b.length) := pow_add _ _ _
  calc ((List.map (fun i => a.getD i 0 * b.getD (e - i) 0) (List.range (e + 1))).sum).natAbs
      ≤ (e + 1) * 2 ^ (Ea + Eb) := hs
    _ ≤ (a.length + b.length) * 2 ^ (Ea + Eb) := Nat.mul_le_mul_right _ hn
    _ < 2 ^ (a.length + b.length) * 2 ^ (Ea + Eb) := by
      apply Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = 2 ^ (Ea + Eb + (a.length + b.length)) := by ring

/-- The product in `ℤ[t]/(φ)`: every coordinate is bounded by `2 ^ (Ea + Eb + (la + lb)(Rc + 1))`. -/
private theorem R5_mulRed_Bd (d : ℕ) (red : List ℤ) {Ea Eb : ℕ} {a b : List ℤ}
    (ha : R5_Bd Ea a) (hb : R5_Bd Eb b) :
    (mulRed d red a b).length = d ∧
      R5_Bd (Ea + Eb + (a.length + b.length) * (R5_Rc red + 1)) (mulRed d red a b) := by
  unfold mulRed redPolyF
  have hc := R5_convZ_Bd ha hb
  refine ⟨R5_redPoly_length _ _ _ _, ?_⟩
  have h := R5_redPoly_Bd d red ((convZ a b).length + 1) (convZ a b) hc
  rw [R5_convZ_length] at h ⊢
  apply R5_Bd_mono h
  nlinarith

/-- `zcode` of a coordinate bounded by `2 ^ E` has at most `E + 1` bits. -/
private theorem R5_zcode_size {E : ℕ} {z : ℤ} (h : z.natAbs < 2 ^ E) :
    Nat.size (RingCSPSpecHamSparse.zcode z) ≤ E + 1 := by
  rw [Nat.size_le]
  unfold RingCSPSpecHamSparse.zcode
  have hp : (2:ℕ) ^ (E + 1) = 2 * 2 ^ E := by ring
  split_ifs
  · omega
  · omega

private theorem R5_zdecC_natAbs (a : ℕ) : (zdecC a).natAbs ≤ a := by
  unfold zdecC
  split_ifs
  · exact le_trans (le_of_eq (Int.natAbs_natCast _)) (Nat.div_le_self a 2)
  · simp
    omega

private theorem R5_flat_len (bs : List Bool) :
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b t ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    ring

/-- A number has `2 size + 1` bits in `encNat`. -/
private theorem R5_encNat_length (x : ℕ) : (encNat x).length = 2 * Nat.size x + 1 := by
  unfold encNat
  rw [List.length_append, R5_flat_len, Nat.size_eq_bits_len]
  simp

private theorem R5_encNats_length (l : List ℕ) :
    (encNats l).length = (l.map fun x => 2 * Nat.size x + 1).sum := by
  induction l with
  | nil => simp [encNats]
  | cons x t ih =>
    have h1 : encNats (x :: t) = encNat x ++ encNats t := by simp [encNats]
    rw [h1, List.length_append, R5_encNat_length, ih, List.map_cons, List.sum_cons]

/-! ### Digits and the sign shift -/

private theorem R5_digitsK_lt (K D Z : ℕ) : ∀ u ∈ digitsK K D Z, u < 2 ^ K := by
  intro u hu
  unfold digitsK at hu
  simp only [List.mem_map, List.mem_range] at hu
  obtain ⟨e, -, rfl⟩ := hu
  exact Nat.mod_lt _ (pow_pos (by norm_num) K)

private theorem R5_digitsK_length (K D Z : ℕ) : (digitsK K D Z).length = D + 1 := by
  unfold digitsK
  simp

private theorem R5_sd_mem (K D N Z : ℕ) (z : ℤ) (hz : z ∈ signedDigits K D N Z) :
    ∃ u ∈ digitsK K D ((Z + shiftC K D) % 2 ^ N), z = (u : ℤ) - 2 ^ (K - 2) := by
  unfold signedDigits at hz
  simp at hz
  obtain ⟨u, hu, rfl⟩ := hz
  exact ⟨u, hu, rfl⟩

private theorem R5_signedDigits_Bd (K D N Z : ℕ) : R5_Bd (K + 1) (signedDigits K D N Z) := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := R5_sd_mem K D N Z z hz
  have hu' := R5_digitsK_lt K D _ u hu
  have h1 : ((u : ℤ) - 2 ^ (K - 2)).natAbs ≤ u + 2 ^ (K - 2) := by
    have := Int.natAbs_sub_le (u : ℤ) ((2 : ℤ) ^ (K - 2))
    simpa [Int.natAbs_pow] using this
  have h2 : 2 ^ (K - 2) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 : ℕ) ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
  omega

private theorem R5_signedDigits_length (K D N Z : ℕ) :
    (signedDigits K D N Z).length = D + 1 := by
  unfold signedDigits
  simp [digitsK, Function.comp_def]

/-! ### The stored data -/

/-- Every length is at most the size of the list. -/
private theorem R5_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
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
private theorem R5_elem_size {α : Type} [HasSize α] (l : List α) (a : α) (h : a ∈ l) :
    size a + 1 ≤ size l := by
  have hm : size a + 1 ∈ l.map (fun x => size x + 1) := List.mem_map.2 ⟨a, h, rfl⟩
  have h1 := List.le_sum_of_mem hm
  rw [size_list]
  omega

/-! ### Helpers for `cPrep_size_le`: the decoded numbers -/

private def R5_decInv (K : ℕ) (st : List (List Bool) × List Bool × Bool) : Prop :=
  st.1.length ≤ K ∧ (∀ bs ∈ st.1, bs.length ≤ K) ∧ st.2.1.length ≤ K

private theorem R5_decInv_step (K : ℕ) (st : List (List Bool) × List Bool × Bool) (x : Bool)
    (h : R5_decInv K st) : R5_decInv (K + 1) (RingCSP.Group3.decStep st x) := by
  obtain ⟨f, c, e⟩ := st
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  cases e
  · cases x
    · show R5_decInv (K + 1) (f ++ [c], [], false)
      simp only [R5_decInv, List.length_append, List.length_singleton, List.length_nil,
        List.mem_append, List.mem_singleton]
      refine ⟨by omega, ?_, by omega⟩
      intro bs hbs
      rcases hbs with hbs | rfl
      · have := h2 bs hbs; omega
      · omega
    · show R5_decInv (K + 1) (f, c, true)
      simp only [R5_decInv]
      exact ⟨by omega, fun bs hbs => by have := h2 bs hbs; omega, by omega⟩
  · show R5_decInv (K + 1) (f, c ++ [x], false)
    simp only [R5_decInv, List.length_append, List.length_singleton]
    exact ⟨by omega, fun bs hbs => by have := h2 bs hbs; omega, by omega⟩

private theorem R5_decInv_run (u : List Bool) : ∀ (K : ℕ) (st : List (List Bool) × List Bool × Bool),
    R5_decInv K st → R5_decInv (K + u.length) (u.foldl RingCSP.Group3.decStep st) := by
  induction u with
  | nil => intro K st h; simpa using h
  | cons x u ih =>
    intro K st h
    have h' := ih (K + 1) _ (R5_decInv_step K st x h)
    have e : K + (x :: u).length = K + 1 + u.length := by simp; omega
    rw [List.foldl_cons, e]
    exact h'

private theorem R5_bits_lt : ∀ bs : List Bool, bs.foldr Nat.bit 0 < 2 ^ bs.length := by
  intro bs
  induction bs with
  | nil => simp
  | cons b t ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ, Nat.bit_val]
    cases b <;> simp <;> omega

/-- The decoded numbers: at most `|w|` of them, each below `2 ^ |w|`. -/
private theorem R5_decNats (w : List Bool) :
    (RingCSP.Group3.decNats w).length ≤ w.length ∧ ∀ x ∈ RingCSP.Group3.decNats w, x < 2 ^ w.length := by
  have h := R5_decInv_run w 0 ([], [], false) (by simp [R5_decInv])
  rw [Nat.zero_add] at h
  unfold RingCSP.Group3.decNats
  refine ⟨by rw [List.length_map]; exact h.1, ?_⟩
  intro x hx
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 hx
  exact lt_of_lt_of_le (R5_bits_lt bs) (Nat.pow_le_pow_right (by norm_num) (h.2.1 bs hbs))

/-! ### The parsed circuit -/

private theorem R5_getD_or {β : Type} (l : List β) (i : ℕ) (b : β) :
    l.getD i b = b ∨ l.getD i b ∈ l := by
  by_cases h : i < l.length
  · right
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · left
    rw [List.getD_eq_default _ _ (by omega)]

private theorem R5_chunks_mem (s : ℕ) : ∀ (f : ℕ) (l c : List ℕ), c ∈ chunks s f l →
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

private theorem R5_chunks_len (s : ℕ) (hs : 1 ≤ s) : ∀ (f : ℕ) (l : List ℕ),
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

private theorem R5_chunks_fuel (s : ℕ) : ∀ (f : ℕ) (l : List ℕ), (chunks s f l).length ≤ f := by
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
private def R5_EOK (d L : ℕ) (e : List (ℤ × ℕ)) : Prop :=
  e.length ≤ d ∧ ∀ q ∈ e, q.1.natAbs < 2 ^ L ∧ q.2 ≤ 2 ^ L

private theorem R5_decEntry (d L : ℕ) (c : List ℕ) (hc : ∀ x ∈ c, x < 2 ^ L) :
    R5_EOK d L (decEntry d c) := by
  unfold decEntry
  refine ⟨by rw [List.length_map]; exact R5_chunks_fuel 2 d c, ?_⟩
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  have hr' := R5_chunks_mem 2 d c r hr
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (R5_zdecC_natAbs _) ?_
    rcases R5_getD_or r 0 0 with h | h
    · rw [h]; exact Nat.two_pow_pos L
    · exact hc _ (hr' _ h)
  · rcases R5_getD_or r 1 1 with h | h
    · rw [h]; exact Nat.one_le_two_pow
    · exact le_of_lt (hc _ (hr' _ h))

/-- A parsed gate: qubits from `l`, at most `L` entries, each as in `R5_EOK`. -/
private def R5_GOK (d L : ℕ) (l : List ℕ) (g : Gate (List (ℤ × ℕ))) : Prop :=
  (∀ q ∈ g.qubits, q ∈ l) ∧ g.mat.length ≤ L ∧ ∀ e ∈ g.mat, R5_EOK d L e

private theorem R5_parseGates (d L : ℕ) (hd : 1 ≤ d) : ∀ (f k : ℕ) (l : List ℕ),
    (∀ x ∈ l, x < 2 ^ L) → l.length ≤ L → ∀ g ∈ parseGates d f k l, R5_GOK d L l g := by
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
          refine le_trans (R5_chunks_len _ (by omega) _ _) ?_
          simp only [List.length_take, List.length_drop]
          omega
        · intro e he
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
          apply R5_decEntry
          intro x hx
          exact hl _ (List.mem_of_mem_drop (List.mem_of_mem_take (R5_chunks_mem _ _ _ c hc x hx)))
      · have h := ih k _ (fun x hx => hl x (List.mem_of_mem_drop (List.mem_of_mem_drop hx)))
          (by simp only [List.length_drop]; omega) g hg
        exact ⟨fun q hq => List.mem_of_mem_drop (List.mem_of_mem_drop (h.1 q hq)), h.2⟩

/-- Every gate of the parsed circuit (and the empty default gate) is as in `R5_GOK`. -/
private theorem R5_gateAt (d : ℕ) (hd : 1 ≤ d) (w : List Bool) (j : ℕ) :
    R5_GOK d w.length (RingCSP.Group3.decNats w) (gateAt (cParse d w) j) := by
  rcases R5_getD_or (cParse d w).gates j ⟨[], []⟩ with h | h
  · unfold gateAt
    rw [h]
    exact ⟨by simp, by simp, by simp⟩
  · obtain ⟨hl, hx⟩ := R5_decNats w
    have := R5_parseGates d w.length hd _ _ _
      (fun x hx' => hx x (List.mem_of_mem_drop hx')) (by simp only [List.length_drop]; omega) _ h
    exact ⟨fun q hq => List.mem_of_mem_drop (this.1 q hq), this.2⟩

private theorem R5_gates_mem (d : ℕ) (hd : 1 ≤ d) (w : List Bool) (g : Gate (List (ℤ × ℕ)))
    (hg : g ∈ (cParse d w).gates) : R5_GOK d w.length (RingCSP.Group3.decNats w) g := by
  obtain ⟨hl, hx⟩ := R5_decNats w
  have := R5_parseGates d w.length hd _ _ _
    (fun x hx' => hx x (List.mem_of_mem_drop hx')) (by simp only [List.length_drop]; omega) _ hg
  exact ⟨fun q hq => List.mem_of_mem_drop (this.1 q hq), this.2⟩

private theorem R5_sum_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.sum ≤ l.length * B := by
  have := List.sum_le_length_nsmul l B h
  simpa using this

private theorem R5_actQ_len (d : ℕ) (hd : 1 ≤ d) (w : List Bool) :
    (actQ (cParse d w)).length ≤ w.length := by
  unfold actQ
  rw [List.length_mergeSort]
  have hsub : (((cParse d w).gates.flatMap fun g => g.qubits).dedup) ⊆ RingCSP.Group3.decNats w := by
    intro x hx
    rw [List.mem_dedup, List.mem_flatMap] at hx
    obtain ⟨g, hg, hx⟩ := hx
    exact (R5_gates_mem d hd w g hg).1 x hx
  have := ((List.nodup_dedup _).subperm hsub).length_le
  exact le_trans this (R5_decNats w).1

private theorem R5_tcnt_le {α : Type} (C : Circ α) (i : ℕ) : tcnt C i ≤ C.gates.length := by
  unfold tcnt occList
  exact le_trans (List.length_filter_le _ _) (by simp)

private theorem R5_nSeg_le {α : Type} (C : Circ α) :
    nSeg C ≤ (actQ C).length * (C.gates.length + 1) := by
  unfold nSeg
  have := R5_sum_le ((actQ C).map fun i => tcnt C i + 1) (C.gates.length + 1) (by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    have := R5_tcnt_le C i
    omega)
  simpa using this

private theorem R5_cScopes_len {α : Type} (C : Circ α) :
    (cScopes C).length ≤ C.gates.length + 2 * (actQ C).length := by
  unfold cScopes keptG
  simp only [List.length_append, List.length_map]
  have := List.length_filter_le (fun j => !(gateAt C j).qubits.isEmpty) (List.range C.gates.length)
  simp only [List.length_range] at this
  omega

/-- The bit length of every parsed coordinate. -/
private theorem R5_coord_size (d L : ℕ) (e : List (ℤ × ℕ)) (he : R5_EOK d L e) (q : ℤ × ℕ)
    (hq : q ∈ e) : Nat.size q.1.natAbs + Nat.size q.2 ≤ 2 * L + 1 := by
  obtain ⟨h1, h2⟩ := he.2 q hq
  have a1 : Nat.size q.1.natAbs ≤ L := Nat.size_le.2 h1
  have a2 : Nat.size q.2 ≤ L + 1 := Nat.size_le.2 (by rw [pow_succ]; omega)
  omega

private theorem R5_gate_coords (d L : ℕ) (l : List ℕ) (g : Gate (List (ℤ × ℕ)))
    (hg : R5_GOK d L l g) : (g.mat.flatMap fun e => e).length ≤ L * d := by
  rw [List.length_flatMap]
  have := R5_sum_le (g.mat.map fun e => e.length) d (by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (hg.2.2 e he).1)
  simp only [List.length_map] at this
  exact le_trans this (Nat.mul_le_mul_right _ hg.2.1)

private theorem R5_Apar_le (d : ℕ) (hd : 1 ≤ d) (w : List Bool) :
    Apar (cParse d w) ≤ (cParse d w).gates.length * (w.length * d) * (2 * w.length + 1) := by
  unfold Apar
  set L := w.length
  apply le_trans (R5_sum_le _ (2 * L + 1) ?_)
  · apply Nat.mul_le_mul_right
    rw [List.length_flatMap]
    have := R5_sum_le ((cParse d w).gates.map fun g => (g.mat.flatMap fun e =>
      e.map fun p => Nat.size p.1.natAbs + Nat.size p.2).length) (L * d) (by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      have h := R5_gate_coords d L _ g (R5_gates_mem d hd w g hg)
      rw [List.length_flatMap] at h ⊢
      simpa using h)
    simpa using this
  · intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨g, hg, e, he, q, hq, rfl⟩ := hx
    exact R5_coord_size d L e ((R5_gates_mem d hd w g hg).2.2 e he) q hq

private theorem R5_qden_le (d L : ℕ) (l : List ℕ) (g : Gate (List (ℤ × ℕ)))
    (hg : R5_GOK d L l g) : qden g ≤ 2 ^ (L * (L * d)) := by
  unfold qden
  have hlen : (g.mat.flatMap fun e => e.map Prod.snd).length ≤ L * d := by
    have := R5_gate_coords d L l g hg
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

private theorem R5_Dden_le (d : ℕ) (hd : 1 ≤ d) (w : List Bool) :
    Dden (cParse d w) ≤ 2 ^ (w.length * (w.length * d) * (cParse d w).gates.length) := by
  unfold Dden
  have := List.prod_le_pow_length ((List.range (cParse d w).gates.length).map
    fun j => qden (gateAt (cParse d w) j)) (2 ^ (w.length * (w.length * d))) (by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact R5_qden_le d _ _ _ (R5_gateAt d hd w j))
  simp only [List.length_map, List.length_range] at this
  rw [pow_mul]
  exact this

private theorem R5_size_list_le {α : Type} [HasSize α] (l : List α) (K : ℕ)
    (h : ∀ x ∈ l, size x ≤ K) : size l ≤ l.length * (K + 1) + 1 := by
  rw [size_list]
  have := R5_sum_le (l.map fun x => size x + 1) (K + 1) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := h x hx
    omega)
  simp only [List.length_map] at this
  omega

private theorem R5_size_nat_le (x : ℕ) : size x ≤ x + 1 := by
  rw [size_nat]
  have : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
  omega

/-! ### The folded scalars -/

private theorem R5_scaled_Bd (d : ℕ) (hd : 1 ≤ d) (w : List Bool) (j : ℕ) :
    R5_Bd (w.length + w.length * (w.length * d)) (padTo d (scaleE (qden (gateAt (cParse d w) j))
      ((gateAt (cParse d w) j).mat.getD 0 []))) := by
  apply R5_padTo_Bd
  set L := w.length
  have hg := R5_gateAt d hd w j
  have hq := R5_qden_le d L _ _ hg
  intro z hz
  unfold scaleE at hz
  obtain ⟨q, hqe, rfl⟩ := List.mem_map.1 hz
  rcases R5_getD_or (gateAt (cParse d w) j).mat 0 [] with h | h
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

private theorem R5_fold (d : ℕ) (red : List ℤ) (Eg : ℕ) (F : ℕ → List ℤ)
    (hF : ∀ j, (F j).length = d ∧ R5_Bd Eg (F j)) : ∀ (js : List ℕ) (acc : List ℤ) (E : ℕ),
    acc.length = d → R5_Bd E acc →
      (js.foldl (fun acc j => mulRed d red acc (F j)) acc).length = d ∧
      R5_Bd (E + js.length * (Eg + 2 * d * (R5_Rc red + 1)))
        (js.foldl (fun acc j => mulRed d red acc (F j)) acc) := by
  intro js
  induction js with
  | nil => intro acc E hl hb; simpa using ⟨hl, hb⟩
  | cons j t ih =>
    intro acc E hl hb
    obtain ⟨hlen, hB⟩ := R5_mulRed_Bd d red hb (hF j).2
    rw [hl, (hF j).1] at hB
    have h := ih (mulRed d red acc (F j)) _ hlen hB
    rw [List.foldl_cons]
    refine ⟨h.1, R5_Bd_mono h.2 ?_⟩
    simp only [List.length_cons]
    nlinarith

private theorem R5_gNum_Bd (d : ℕ) (hd : 1 ≤ d) (red : List ℤ) (w : List Bool) :
    (gNumOf d red (cParse d w)).length = d ∧
    R5_Bd (1 + (cParse d w).gates.length * (w.length + w.length * (w.length * d) +
      2 * d * (R5_Rc red + 1))) (gNumOf d red (cParse d w)) := by
  have h1 : (oneCoords d).length = d := by
    unfold oneCoords
    split_ifs with h0
    · omega
    simp only [List.length_cons, List.length_replicate]
    omega
  have h2 : R5_Bd 1 (oneCoords d) := by
    intro z hz
    unfold oneCoords at hz
    split_ifs at hz with h0
    · omega
    simp only [List.mem_cons, List.mem_replicate] at hz
    rcases hz with rfl | ⟨-, rfl⟩ <;> simp
  have h := R5_fold d red _ _ (fun j => ⟨R5_padTo_length _ _, R5_scaled_Bd d hd w j⟩)
    ((List.range (cParse d w).gates.length).filter fun j =>
      (gateAt (cParse d w) j).qubits.isEmpty) (oneCoords d) 1 h1 h2
  have hl : ((List.range (cParse d w).gates.length).filter fun j =>
      (gateAt (cParse d w) j).qubits.isEmpty).length ≤ (cParse d w).gates.length :=
    le_trans (List.length_filter_le _ _) (by simp)
  refine ⟨h.1, R5_Bd_mono h.2 ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _

private theorem R5_gNum_size (d : ℕ) (hd : 1 ≤ d) (red : List ℤ) (w : List Bool) :
    size ((gNumOf d red (cParse d w)).map zcode) ≤ d * ((1 + (cParse d w).gates.length *
      (w.length + w.length * (w.length * d) + 2 * d * (R5_Rc red + 1))) + 3) + 1 := by
  obtain ⟨hl, hB⟩ := R5_gNum_Bd d hd red w
  have := R5_size_list_le ((gNumOf d red (cParse d w)).map zcode) _ (by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    rw [size_nat]
    exact Nat.add_le_add_right (R5_zcode_size (hB z hz)) 1)
  rw [List.length_map, hl] at this
  exact this

/-! ### The tables and the shape data -/

private theorem R5_packZ_lt (K N : ℕ) (l : List ℤ) : packZ K N l < 2 ^ N := by
  unfold packZ
  have hp : (0 : ℤ) < (2 ^ N : ℤ) := by positivity
  have h1 := Int.emod_nonneg ((l.mapIdx fun i a => a * 2 ^ (K * i)).sum) (ne_of_gt hp)
  have h2 := Int.emod_lt_of_pos ((l.mapIdx fun i a => a * 2 ^ (K * i)).sum) hp
  have h3 : ((2 ^ N : ℕ) : ℤ) = (2 : ℤ) ^ N := by push_cast; rfl
  omega

private theorem R5_cTab_size (d K N Lc : ℕ) (C : Circ (List (ℤ × ℕ))) :
    size (cTab d K N Lc C) ≤ (cScopes C).length * (2 ^ Lc * (N + 2) + 2) + 1 := by
  have hm : (cSDn C).m = (cScopes C).length := rfl
  unfold cTab
  have := R5_size_list_le ((List.range (cSDn C).m).map fun c =>
    (List.range (2 ^ min ((cSDn C).scope c).length Lc)).map fun v =>
      packZ K N (cValZ d C c (asgV ((cSDn C).scope c) v))) (2 ^ Lc * (N + 2) + 1) (by
    intro t ht
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 ht
    have h := R5_size_list_le ((List.range (2 ^ min ((cSDn C).scope c).length Lc)).map fun v =>
      packZ K N (cValZ d C c (asgV ((cSDn C).scope c) v))) (N + 1) (by
      intro x hx
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      rw [size_nat]
      exact Nat.add_le_add_right (Nat.size_le.2 (R5_packZ_lt _ _ _)) 1)
    simp only [List.length_map, List.length_range] at h
    have h2 : 2 ^ min ((cSDn C).scope c).length Lc ≤ 2 ^ Lc :=
      Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
    have h3 := Nat.mul_le_mul_right (N + 2) h2
    rw [show N + 1 + 1 = N + 2 from rfl] at h
    omega)
  simp only [List.length_map, List.length_range, hm] at this
  exact this

private theorem R5_sdata (S : Shape) (hdom : ∀ x, S.dom x = 2) :
    size (sdata S) ≤ 5 * (S.n + S.m + 2) ^ 3 ∧
      (encNats (sdNats (sdata S))).length ≤ 3 * (S.n + S.m + 2) ^ 3 := by
  set B := S.n + S.m + 2 with hBdef
  have hsc : ∀ s ∈ (sdata S).sc, s.length ≤ S.n ∧ ∀ x ∈ s, x < S.n := by
    intro s hs
    simp only [sdata, List.mem_ofFn] at hs
    obtain ⟨c, rfl⟩ := hs
    refine ⟨?_, ?_⟩
    · simp only [List.length_map, scopeList, Finset.length_sort]
      exact le_trans (Finset.card_le_univ _) (by simp)
    · intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.isLt
  have hdomL : ∀ x ∈ (sdata S).dom, x = 2 := by
    intro x hx
    simp only [sdata, List.mem_ofFn] at hx
    obtain ⟨y, rfl⟩ := hx
    exact hdom y
  have hdl : (sdata S).dom.length = S.n := by simp [sdata]
  have hscl : (sdata S).sc.length = S.m := by simp [sdata]
  have hn : (sdata S).n = S.n := rfl
  have hmm : (sdata S).m = S.m := rfl
  have hB2 : 2 ≤ B := by omega
  constructor
  · show size (sdata S).rep ≤ _
    simp only [SData.rep, size_prod]
    have e1 := R5_size_nat_le (sdata S).n
    have e2 := R5_size_nat_le (sdata S).m
    have e3 := R5_size_list_le (sdata S).dom 3 (by
      intro x hx
      rw [hdomL x hx, size_nat]
      have := Nat.size_le.2 (show 2 < 2 ^ 2 by norm_num)
      omega)
    have e4 := R5_size_list_le (sdata S).sc (B * (B + 1) + 1) (by
      intro s hs
      have h := R5_size_list_le s B (by
        intro x hx
        have := R5_size_nat_le x
        have := (hsc s hs).2 x hx
        omega)
      have hl : s.length ≤ B := by have := (hsc s hs).1; omega
      have := Nat.mul_le_mul_right (B + 1) hl
      omega)
    rw [hdl] at e3
    rw [hscl] at e4
    have f1 : S.n * (3 + 1) ≤ B * 4 := by nlinarith
    have f2 : S.m * (B * (B + 1) + 1 + 1) ≤ B * (B * (B + 1) + 2) := by
      apply Nat.mul_le_mul_right; omega
    have g1 : 2 * B ≤ B ^ 2 := by nlinarith
    have g2 : 2 * B ^ 2 ≤ B ^ 3 := by
      have := Nat.mul_le_mul_right (B ^ 2) hB2
      calc 2 * B ^ 2 ≤ B * B ^ 2 := this
        _ = B ^ 3 := by ring
    have g3 : B * (B * (B + 1) + 2) = B ^ 3 + B ^ 2 + 2 * B := by ring
    have f3 : B * (B * (B + 1) + 2) + B * 4 + 2 * B + 3 ≤ 5 * B ^ 3 := by
      rw [g3]; omega
    omega
  · rw [R5_encNats_length]
    have hmem : ∀ x ∈ sdNats (sdata S), x ≤ B := by
      intro x hx
      simp only [sdNats, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map,
        List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl) | hx) | ⟨l, ⟨s, hs, rfl⟩, hx⟩
      · rw [hn]; omega
      · rw [hmm]; omega
      · rw [hdomL x hx]; omega
      · have := hsc s hs
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := this.2 x hx; omega
    have hlen : (sdNats (sdata S)).length ≤ B ^ 2 := by
      simp only [sdNats, List.length_append, List.length_cons, List.length_nil, hdl,
        List.length_flatten, List.map_map]
      have := R5_sum_le ((sdata S).sc.map ((List.length ∘ fun s => s.length :: s))) (S.n + 1) (by
        intro y hy
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
        have := (hsc s hs).1
        simp only [Function.comp_apply, List.length_cons]
        omega)
      simp only [List.length_map, hscl] at this
      have : S.m * (S.n + 1) ≤ B * B := by
        apply Nat.mul_le_mul <;> omega
      nlinarith
    have := R5_sum_le ((sdNats (sdata S)).map fun x => 2 * Nat.size x + 1) (2 * B + 1) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := hmem x hx
      have : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
      omega)
    simp only [List.length_map] at this
    have h2 := Nat.mul_le_mul_right (2 * B + 1) hlen
    have h3 : B ^ 2 * (2 * B + 1) ≤ 3 * B ^ 3 := by nlinarith
    omega

private theorem R5_gates_len (d : ℕ) (w : List Bool) :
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
  have h2 := (R5_decNats w).1
  have h1 := h ((RingCSP.Group3.decNats w).length + 1) (((RingCSP.Group3.decNats w).drop 1).headD 0)
    ((RingCSP.Group3.decNats w).drop (2 + 2 * (RingCSP.Group3.decNats w).headD 0))
  unfold cParse cParseL
  simp only
  omega

private theorem R5_unit_size (k : ℕ) : size (List.replicate k ()) ≤ 2 * k + 1 := by
  have := R5_size_list_le (List.replicate k ()) 1 (by intro x _; simp)
  rw [List.length_replicate] at this
  omega

private theorem R5_two_pow_Lc (L : ℕ) : 2 ^ (2 * Nat.log 2 (L + 2) + 2) ≤ 16 * (L + 1) ^ 2 := by
  have h := Nat.pow_log_le_self 2 (show L + 2 ≠ 0 by omega)
  have e : 2 ^ (2 * Nat.log 2 (L + 2) + 2) = 4 * (2 ^ Nat.log 2 (L + 2)) ^ 2 := by ring
  rw [e]
  have h2 : (2 ^ Nat.log 2 (L + 2)) ^ 2 ≤ (2 * (L + 1)) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- The sizes of the prepared data, of its register width and of the emitter's word. The
constant depends on `d` and on `red`. -/
theorem cPrep_size_le (d : ℕ) (hd : 1 ≤ d) (red : List ℤ) (hred : red.length = d) :
    ∃ a : ℕ, ∀ (w : List Bool) (p : CPrep), cSel d red w = .inr p →
      size p ≤ a * (w.length + 1) ^ 8 ∧ p.N ≤ a * (w.length + 1) ^ 8 ∧
        (cWord p).length ≤ a * (w.length + 1) ^ 8 := by
  refine ⟨2000 * (d + R5_Rc red + 10) ^ 3, ?_⟩
  intro w p hp
  unfold cSel at hp
  simp only at hp
  split_ifs at hp with h1 h2
  obtain rfl := (Sum.inr.inj hp).symm
  set C := cParse d w with hC
  set L := w.length with hLdef
  set n := L + 1 with hn
  set c := d + R5_Rc red + 10 with hc
  have hn1 : 1 ≤ n := by omega
  have hc10 : 10 ≤ c := by omega
  have hdc : d ≤ c := by omega
  have hRc : R5_Rc red + 1 ≤ c := by omega
  -- the parameters of the circuit
  have hL : L ≤ n := by omega
  have hm : C.gates.length ≤ n := R5_gates_len d w
  have hA : (actQ C).length ≤ n := le_trans (R5_actQ_len d hd w) hL
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have hn3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have hn4 : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
  have hn8 : n ≤ n ^ 8 := Nat.le_self_pow (by norm_num) n
  have h24 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by norm_num)
  have h38 : n ^ 3 ≤ n ^ 8 := Nat.pow_le_pow_right hn1 (by norm_num)
  have h48 : n ^ 4 ≤ n ^ 8 := Nat.pow_le_pow_right hn1 (by norm_num)
  have h58 : n ^ 5 ≤ n ^ 8 := Nat.pow_le_pow_right hn1 (by norm_num)
  have h68 : n ^ 6 ≤ n ^ 8 := Nat.pow_le_pow_right hn1 (by norm_num)
  have h18 : 1 ≤ n ^ 8 := Nat.one_le_pow _ _ hn1
  have hnS : nSeg C ≤ 2 * n ^ 2 := by
    calc nSeg C ≤ (actQ C).length * (C.gates.length + 1) := R5_nSeg_le C
      _ ≤ n * (2 * n) := Nat.mul_le_mul hA (by omega)
      _ = 2 * n ^ 2 := by ring
  have hS : (cScopes C).length ≤ 3 * n := by
    have := R5_cScopes_len C
    omega
  have hAp : Apar C ≤ 3 * d * n ^ 3 := by
    calc Apar C ≤ C.gates.length * (L * d) * (2 * L + 1) := R5_Apar_le d hd w
      _ ≤ n * (n * d) * (3 * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul hm (Nat.mul_le_mul_right d hL)) (by omega)
      _ = 3 * d * n ^ 3 := by ring
  have hsz : Nat.size (d + 1) ≤ d + 1 := Nat.size_le.2 Nat.lt_two_pow_self
  have hK : Kpar d C ≤ 5 * c * n ^ 4 := by
    unfold Kpar
    have e1 : C.gates.length * (Apar C + Nat.size (d + 1)) ≤ n * (3 * d * n ^ 3 + (d + 1)) :=
      Nat.mul_le_mul hm (by omega)
    have e2 : n * (3 * d * n ^ 3 + (d + 1)) = 3 * d * n ^ 4 + (d + 1) * n := by ring
    have e3 : (d + 1) * n ≤ (d + 1) * n ^ 4 := Nat.mul_le_mul_left _ hn4
    have e4 : (4 * d + 9) * n ^ 4 ≤ 5 * c * n ^ 4 := Nat.mul_le_mul_right _ (by omega)
    have e5 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn1
    linarith
  have hD : Dpar d C + 1 ≤ c * n := by
    unfold Dpar
    have e1 : C.gates.length * (d - 1) ≤ n * d := Nat.mul_le_mul hm (by omega)
    have e2 : (d + 1) * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hN : Kpar d C * (Dpar d C + 1) ≤ 5 * c ^ 2 * n ^ 5 := by
    calc Kpar d C * (Dpar d C + 1) ≤ (5 * c * n ^ 4) * (c * n) := Nat.mul_le_mul hK hD
      _ = 5 * c ^ 2 * n ^ 5 := by ring
  -- the shape data
  have hB : nSeg C + (cScopes C).length + 2 ≤ 7 * n ^ 2 := by omega
  obtain ⟨hsd1, hsd2⟩ := R5_sdata (cShape C) (cShape_dom C)
  have hB3 : (nSeg C + (cScopes C).length + 2) ^ 3 ≤ (7 * n ^ 2) ^ 3 := Nat.pow_le_pow_left hB 3
  have e7 : (7 * n ^ 2) ^ 3 = 343 * n ^ 6 := by ring
  have hsdS : size (cSDn C) ≤ 1715 * n ^ 8 := by
    have : size (cSDn C) ≤ 5 * (nSeg C + (cScopes C).length + 2) ^ 3 := hsd1
    omega
  have hW : (encNats (sdNats (cSDn C))).length ≤ 1029 * n ^ 8 := by
    have : (encNats (sdNats (cSDn C))).length ≤ 3 * (nSeg C + (cScopes C).length + 2) ^ 3 := hsd2
    omega
  -- the tables
  have hT := R5_cTab_size d (Kpar d C) (Kpar d C * (Dpar d C + 1))
    (2 * Nat.log 2 (L + 2) + 2) C
  have hLc := R5_two_pow_Lc L
  have hT' : size (cTab d (Kpar d C) (Kpar d C * (Dpar d C + 1)) (2 * Nat.log 2 (L + 2) + 2) C)
      ≤ 250 * c ^ 2 * n ^ 8 := by
    calc _ ≤ (cScopes C).length * (2 ^ (2 * Nat.log 2 (L + 2) + 2) *
          (Kpar d C * (Dpar d C + 1) + 2) + 2) + 1 := hT
      _ ≤ (3 * n) * ((16 * n ^ 2) * (5 * c ^ 2 * n ^ 5 + 2) + 2) + 1 := by
          gcongr
      _ = 240 * c ^ 2 * n ^ 8 + 96 * n ^ 3 + 6 * n + 1 := by ring
      _ ≤ 250 * c ^ 2 * n ^ 8 := by
          have : 103 * n ^ 8 ≤ 10 * c ^ 2 * n ^ 8 := Nat.mul_le_mul_right _
            (le_trans (by norm_num : 103 ≤ 10 * 10 ^ 2)
              (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hc10 2)))
          linarith
  -- the folded scalars and the denominator
  have hG : size ((gNumOf d red C).map zcode) ≤ 10 * c ^ 3 * n ^ 8 := by
    calc _ ≤ d * ((1 + C.gates.length * (L + L * (L * d) + 2 * d * (R5_Rc red + 1))) + 3) + 1 :=
          R5_gNum_size d hd red w
      _ ≤ c * ((1 + n * (n + n * (n * c) + 2 * c * c)) + 3) + 1 := by gcongr
      _ = 4 * c + c * n ^ 2 + c ^ 2 * n ^ 3 + 2 * c ^ 3 * n + 1 := by ring
      _ ≤ 10 * c ^ 3 * n ^ 8 := by
          have hc2 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
          have hc3 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have f1 : c * n ^ 2 ≤ c ^ 3 * n ^ 8 := Nat.mul_le_mul hc2 (le_trans h24 h48)
          have f2 : c ^ 2 * n ^ 3 ≤ c ^ 3 * n ^ 8 := Nat.mul_le_mul hc3 h38
          have f3 : c * n ^ 8 ≤ c ^ 3 * n ^ 8 := Nat.mul_le_mul_right _ hc2
          have f4 : c * 1 ≤ c * n ^ 8 := Nat.mul_le_mul_left _ h18
          have f5 : c ^ 3 * n ≤ c ^ 3 * n ^ 8 := Nat.mul_le_mul_left _ hn8
          have f6 : 1 ≤ c ^ 3 * n ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
          linarith
  have hDen : size (Dden C) ≤ (c + 2) * n ^ 8 := by
    have h := R5_Dden_le d hd w
    rw [size_nat]
    have hs : Nat.size (Dden C) ≤ L * (L * d) * C.gates.length + 1 :=
      Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
    have e1 : L * (L * d) * C.gates.length ≤ n * (n * c) * n :=
      Nat.mul_le_mul (Nat.mul_le_mul hL (Nat.mul_le_mul hL hdc)) hm
    have e2 : n * (n * c) * n = c * n ^ 3 := by ring
    have e3 : c * n ^ 3 ≤ c * n ^ 8 := Nat.mul_le_mul_left _ h38
    linarith
  have hKu := R5_unit_size (Kpar d C)
  have hDu := R5_unit_size (Dpar d C)
  have hc3 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hc1 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have hc0 : 1000 ≤ c ^ 3 := by
    calc 1000 = 10 ^ 3 := by norm_num
      _ ≤ c ^ 3 := Nat.pow_le_pow_left hc10 3
  have g1 : c ^ 2 * n ^ 8 ≤ c ^ 3 * n ^ 8 := Nat.mul_le_mul_right _ hc3
  have g2 : c * n ^ 8 ≤ c ^ 3 * n ^ 8 := Nat.mul_le_mul_right _ hc1
  have g3 : 1000 * n ^ 8 ≤ c ^ 3 * n ^ 8 := Nat.mul_le_mul_right _ hc0
  have g4 : c * n ^ 4 ≤ c * n ^ 8 := Nat.mul_le_mul_left _ h48
  have g5 : c * n ≤ c * n ^ 8 := Nat.mul_le_mul_left _ hn8
  have g6 : c ^ 2 * n ^ 5 ≤ c ^ 2 * n ^ 8 := Nat.mul_le_mul_left _ h58
  have hDp : Dpar d C ≤ c * n := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [size_prod]
    linarith
  · simp only [CPrep.N, CPrep.K, CPrep.D, List.length_replicate]
    linarith
  · show (encNats (sdNats (cSDn C))).length ≤ _
    linarith

/-! ### The bound of `cPost_len_le` -/

/-- The sum of `2 size + 1` over a list of length `d` whose members have size at most `B`. -/
private theorem R5_sum_out_le (N : List ℤ) (d B : ℕ) (hl : N.length = d)
    (hB : ∀ z ∈ N, Nat.size (RingCSPSpecHamSparse.zcode z) ≤ B) :
    ((N.map fun z => RingCSPSpecHamSparse.zcode z).map fun x => 2 * Nat.size x + 1).sum ≤
      d * (2 * B + 1) := by
  have h := List.sum_le_length_nsmul ((N.map fun z => RingCSPSpecHamSparse.zcode z).map
    fun x => 2 * Nat.size x + 1) (2 * B + 1) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have := hB z hz
      show 2 * Nat.size (RingCSPSpecHamSparse.zcode z) + 1 ≤ 2 * B + 1
      omega)
  simp only [List.length_map, hl, smul_eq_mul] at h
  exact h

/-- Arithmetic of the exponent of the output coordinates. -/
private theorem R5_EB_arith (s k g D R : ℕ) (hk : k ≤ s) (hg : g + (D + 1) ≤ 2 * s + 1) :
    s + (k + 1) + (g + (D + 1)) * (R + 1) ≤ (2 * s + 1) * (R + 2) := by
  have h2 := Nat.mul_le_mul_right (R + 1) hg
  have e : (2 * s + 1) * (R + 2) = (2 * s + 1) * (R + 1) + (2 * s + 1) := by ring
  rw [e]
  linarith

/-- Arithmetic of the final bound (plain variables: `s = size p`, `dn = Nat.size den`,
`z = Nat.size Z`, `R = Rc red`). -/
private theorem R5_final_arith (d s dn z R : ℕ) (hdn : dn ≤ s) :
    2 * dn + 1 + d * (2 * ((2 * s + 1) * (R + 2) + 1) + 1) ≤
      (2 + 3 * d + 4 * d * (R + 2)) * (s + z + 1) ^ 3 := by
  have ht1 : 1 ≤ s + z + 1 := by omega
  have h2s : 2 * s + 1 ≤ 2 * (s + z + 1) := by omega
  have htt : s + z + 1 ≤ (s + z + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e1 : (2 * s + 1) * (R + 2) ≤ (2 * (s + z + 1)) * (R + 2) := Nat.mul_le_mul_right _ h2s
  have e2 : d * ((2 * s + 1) * (R + 2)) ≤ d * ((2 * (s + z + 1)) * (R + 2)) :=
    Nat.mul_le_mul_left _ e1
  have e3 : 3 * d ≤ 3 * d * (s + z + 1) := Nat.le_mul_of_pos_right _ ht1
  have e4 : 2 * dn + 1 ≤ 2 * (s + z + 1) := by omega
  have key : 2 * dn + 1 + d * (2 * ((2 * s + 1) * (R + 2) + 1) + 1) ≤
      (2 + 3 * d + 4 * d * (R + 2)) * (s + z + 1) := by
    nlinarith [e2, e3, e4]
  calc _ ≤ (2 + 3 * d + 4 * d * (R + 2)) * (s + z + 1) := key
    _ ≤ (2 + 3 * d + 4 * d * (R + 2)) * (s + z + 1) ^ 3 := Nat.mul_le_mul_left _ htt

/-- The output word of `cPost` has the stated length bound. -/
theorem cPost_len_le (d : ℕ) (red : List ℤ) : ∃ a : ℕ, ∀ q : CPrep × ℕ,
    (cPost d red q).length ≤ a * (size q.1 + Nat.size q.2 + 1) ^ 3 := by
  refine ⟨2 + 3 * d + 4 * d * (R5_Rc red + 2), ?_⟩
  rintro ⟨p, Z⟩
  have hsplit : size p = size p.1 + size p.2.1 + size p.2.2.1 + size p.2.2.2.1
      + size p.2.2.2.2.1 + size p.2.2.2.2.2 := by
    obtain ⟨sd, tab, ku, du, sg, dn⟩ := p
    simp only [size_prod]
    omega
  have hdn : size p.2.2.2.2.2 = Nat.size p.2.2.2.2.2 + 1 := size_nat _
  have hden : p.den = p.2.2.2.2.2 := rfl
  have hgl : p.gNum.length = p.2.2.2.2.1.length := by
    unfold CPrep.gNum
    rw [List.length_map]
  have hKl : p.2.2.1.length ≤ size p := by
    have := R5_len_le_size p.2.2.1
    omega
  have hDl : p.2.2.2.1.length ≤ size p := by
    have := R5_len_le_size p.2.2.2.1
    omega
  have hSl : p.2.2.2.2.1.length ≤ size p := by
    have := R5_len_le_size p.2.2.2.2.1
    omega
  have hdnS : Nat.size p.den ≤ size p := by
    rw [hden]
    omega
  have hel : ∀ a ∈ p.2.2.2.2.1, Nat.size a + 2 ≤ size p := by
    intro a ha
    have h1 := R5_elem_size p.2.2.2.2.1 a ha
    rw [size_nat] at h1
    omega
  -- the stored coordinates are below `2 ^ size p`
  have hgB : R5_Bd (size p) p.gNum := by
    intro z hz
    unfold CPrep.gNum at hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    have h3 := hel a ha
    calc (zdecC a).natAbs ≤ a := R5_zdecC_natAbs a
      _ < 2 ^ Nat.size a := Nat.lt_size_self a
      _ ≤ 2 ^ size p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsd := R5_signedDigits_Bd p.K p.D p.N Z
  have hsdl := R5_signedDigits_length p.K p.D p.N Z
  obtain ⟨hlenN, hB⟩ := R5_mulRed_Bd d red hgB hsd
  rw [hsdl] at hB
  have hK' : p.K ≤ size p := by
    have : p.K = p.2.2.1.length := rfl
    omega
  have hD' : p.D ≤ size p := by
    have : p.D = p.2.2.2.1.length := rfl
    omega
  have hgl' : p.gNum.length + (p.D + 1) ≤ 2 * size p + 1 := by
    rw [hgl]
    omega
  have hEb := R5_EB_arith (size p) p.K p.gNum.length p.D (R5_Rc red) hK' hgl'
  have hN : R5_Bd ((2 * size p + 1) * (R5_Rc red + 2))
      (mulRed d red p.gNum (signedDigits p.K p.D p.N Z)) := R5_Bd_mono hB hEb
  show (exactOutput (mulRed d red p.gNum (signedDigits p.K p.D p.N Z)) p.den).length ≤
    _ * (size p + Nat.size Z + 1) ^ 3
  unfold exactOutput
  rw [R5_encNats_length]
  have hsum := R5_sum_out_le (mulRed d red p.gNum (signedDigits p.K p.D p.N Z)) d
    ((2 * size p + 1) * (R5_Rc red + 2) + 1) hlenN
    (fun z hz => R5_zcode_size (hN z hz))
  have hout : ((p.den :: (mulRed d red p.gNum (signedDigits p.K p.D p.N Z)).map
      fun z => RingCSPSpecHamSparse.zcode z).map fun x => 2 * Nat.size x + 1).sum =
      (2 * Nat.size p.den + 1) + (((mulRed d red p.gNum (signedDigits p.K p.D p.N Z)).map
      fun z => RingCSPSpecHamSparse.zcode z).map fun x => 2 * Nat.size x + 1).sum := by
    simp
  rw [hout]
  have hfin := R5_final_arith d (size p) (Nat.size p.den) (Nat.size Z) (R5_Rc red) hdnS
  calc _ ≤ (2 * Nat.size p.den + 1) + d * (2 * ((2 * size p + 1) * (R5_Rc red + 2) + 1) + 1) := by
        omega
    _ ≤ _ := hfin

end RingCSP.Circ
