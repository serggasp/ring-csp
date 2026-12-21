module

public import RingCSP.Circ.PathSum
public import RingCSP.Circ.SegPath
public import RingCSP.Circ.Gates

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork

/-! ### Generic product and list lemmas -/

theorem M7_range_prod {M : Type} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ x ∈ Finset.range k, f x = ((List.range k).map f).prod := by
  rw [Finset.prod_eq_multiset_prod]
  simp [Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.prod_coe]

theorem M7_getD_prod {M : Type} [CommMonoid M] (l : List ℕ) (g : ℕ → M) :
    ∏ x ∈ Finset.range l.length, g (l.getD x 0) = (l.map g).prod := by
  rw [M7_range_prod]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have hn : n < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ hn]

theorem M7_list_split {M : Type} [CommMonoid M] (H : ℕ → M) (p : ℕ → Bool) (l : List ℕ) :
    (l.map H).prod = ((l.filter p).map H).prod * ((l.filter fun j => !p j).map H).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases hp : p a <;> simp [hp] <;> ac_rfl

theorem M7_prod_ite {R : Type} [CommRing R] (Q : ℕ → Prop) [DecidablePred Q] (l : List ℕ) :
    (l.map fun i => if Q i then (1 : R) else 0).prod = if ∀ i ∈ l, Q i then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases ha : Q a
    · by_cases ht : ∀ i ∈ t, Q i
      · have h' : ∀ i ∈ a :: t, Q i := by
          intro i hi
          rcases List.mem_cons.1 hi with rfl | hi
          · exact ha
          · exact ht i hi
        simp [ha, ht]
      · have h' : ¬ ∀ i ∈ a :: t, Q i := fun h => ht fun i hi => h i (by simp [hi])
        simp [ha, h']
    · have h' : ¬ ∀ i ∈ a :: t, Q i := fun h => ha (h a (by simp))
      simp [ha, h']

/-! ### Counting the gates before a state index -/

/-- The number of gates before the state index `j` that act on qubit `q`. -/
def M7_cnt {α : Type} (C : Circ α) (q j : ℕ) : ℕ :=
  ((occList C q).filter fun j' => decide (j' < j)).length

theorem M7_cnt_zero {α : Type} (C : Circ α) (q : ℕ) : M7_cnt C q 0 = 0 := by
  unfold M7_cnt
  simp

theorem M7_cnt_succ {α : Type} (C : Circ α) (q j : ℕ) :
    M7_cnt C q (j + 1) = M7_cnt C q j + (if j ∈ occList C q then 1 else 0) := by
  unfold M7_cnt
  by_cases h : j ∈ occList C q
  · obtain ⟨h1, h2⟩ := M5_cnt j (occList C q) (M5_occ_pw C q) h
    rw [if_pos h]
    omega
  · rw [if_neg h, Nat.add_zero]
    congr 1
    apply List.filter_congr
    intro x hx
    have hxj : x ≠ j := fun e => h (e ▸ hx)
    simp only [decide_eq_decide]
    constructor <;> intro hh <;> omega

theorem M7_cnt_mono {α : Type} (C : Circ α) (q k d : ℕ) :
    M7_cnt C q k ≤ M7_cnt C q (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, M7_cnt_succ]
    split_ifs <;> omega

theorem M7_cnt_le_tcnt {α : Type} (C : Circ α) (q j : ℕ) : M7_cnt C q j ≤ tcnt C q :=
  List.length_filter_le _ _

theorem M7_cnt_L {α : Type} (C : Circ α) (q : ℕ) : M7_cnt C q C.gates.length = tcnt C q := by
  unfold M7_cnt tcnt
  congr 1
  apply List.filter_eq_self.2
  intro a ha
  have h := ((M4_mem_occList C q a).1 ha).1
  simpa using h

theorem M7_ivt (f : ℕ → ℕ) (h0 : f 0 = 0) (hs : ∀ j, f (j + 1) ≤ f j + 1) :
    ∀ N r, r ≤ f N → ∃ j, j ≤ N ∧ f j = r := by
  intro N
  induction N with
  | zero => intro r hr; exact ⟨0, le_refl _, by omega⟩
  | succ N ih =>
    intro r hr
    by_cases h : r ≤ f N
    · obtain ⟨j, hj, hfj⟩ := ih r h
      exact ⟨j, by omega, hfj⟩
    · exact ⟨N + 1, le_refl _, by have := hs N; omega⟩

theorem M7_cnt_exists {α : Type} (C : Circ α) (q r : ℕ) (hr : r ≤ tcnt C q) :
    ∃ j, j ≤ C.gates.length ∧ M7_cnt C q j = r := by
  refine M7_ivt (M7_cnt C q) (M7_cnt_zero C q) (fun j => ?_) C.gates.length r ?_
  · rw [M7_cnt_succ]
    split_ifs <;> omega
  · rw [M7_cnt_L]
    exact hr

/-- Constancy of a path on a stretch without gates on the qubit `i`. -/
theorem M7_const {α : Type} (C : Circ α) (p : ℕ → Fin C.n → Bool)
    (hc : ∀ j < C.gates.length, ∀ i : Fin C.n, (i : ℕ) ∉ (gateAt C j).qubits →
      p (j + 1) i = p j i)
    (i : Fin C.n) (k d : ℕ) (hkd : k + d ≤ C.gates.length)
    (hcnt : M7_cnt C i k = M7_cnt C i (k + d)) : p k i = p (k + d) i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hmono := M7_cnt_mono C i k d
    have hs := M7_cnt_succ C i (k + d)
    rw [← Nat.add_assoc] at hcnt
    have hnot : (k + d) ∉ occList C i := by
      intro hmem
      rw [if_pos hmem] at hs
      omega
    rw [if_neg hnot] at hs
    have hk : M7_cnt C i k = M7_cnt C i (k + d) := by omega
    have h1 := ih (by omega) hk
    have h2 : p (k + d + 1) i = p (k + d) i :=
      hc (k + d) (by omega) i (fun hq => hnot ((M4_mem_occList C (i : ℕ) (k + d)).2 ⟨by omega, hq⟩))
    rw [← Nat.add_assoc, h2]
    exact h1

theorem M7_const' {α : Type} (C : Circ α) (p : ℕ → Fin C.n → Bool)
    (hc : ∀ j < C.gates.length, ∀ i : Fin C.n, (i : ℕ) ∉ (gateAt C j).qubits →
      p (j + 1) i = p j i)
    (i : Fin C.n) (k k' : ℕ) (hk : k ≤ C.gates.length) (hk' : k' ≤ C.gates.length)
    (hcnt : M7_cnt C i k = M7_cnt C i k') : p k i = p k' i := by
  rcases le_total k k' with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact M7_const C p hc i k d hk' hcnt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (M7_const C p hc i k' d hk hcnt.symm).symm

/-! ### Reading the segments of a path -/

theorem M7_bit {n : ℕ} (z : Fin n → Bool) (i : Fin n) : decide (bitAt z i.val = 1) = z i := by
  unfold bitAt
  rw [dif_pos i.isLt]
  cases z i <;> simp

theorem M7_pathOf_act {α : Type} (C : Circ α) (σ : ℕ → Bool) (j : ℕ) (i : ℕ) (hin : i < C.n)
    (h : 1 ≤ tcnt C i) : pathOf C σ j ⟨i, hin⟩ = σ (segBase C i + M7_cnt C i j) := by
  unfold pathOf M7_cnt
  rw [if_pos h]

theorem M7_pathOf_idle {α : Type} (C : Circ α) (σ : ℕ → Bool) (j : ℕ) (i : ℕ) (hin : i < C.n)
    (h : ¬ 1 ≤ tcnt C i) : pathOf C σ j ⟨i, hin⟩ = C.x.getD i false := by
  unfold pathOf
  rw [if_neg h]

/-- The segments of an active qubit `i` at index `j`. -/
def M7_P {α : Type} (C : Circ α) (s : ℕ) (q : ℕ × ℕ) : Prop :=
  q.2 ∈ actQ C ∧ q.1 ≤ C.gates.length ∧ s = segBase C q.2 + M7_cnt C q.2 q.1

/-- A witness (qubit and state index) of the segment `s`, chosen by `Classical.epsilon`. -/
noncomputable def M7_wit {α : Type} (C : Circ α) (s : ℕ) : ℕ × ℕ := Classical.epsilon (M7_P C s)

/-- The value of the segment `s` read off a path: the qubit value at a witness state. -/
noncomputable def M7_rec {α : Type} (C : Circ α) (p : ℕ → Fin C.n → Bool) (s : ℕ) : Bool :=
  decide (bitAt (p (M7_wit C s).1) (M7_wit C s).2 = 1)

theorem M7_rec_eval {α : Type} (C : Circ α) (p : ℕ → Fin C.n → Bool)
    (hc : ∀ j < C.gates.length, ∀ i : Fin C.n, (i : ℕ) ∉ (gateAt C j).qubits →
      p (j + 1) i = p j i)
    (s : ℕ) (i : Fin C.n) (j : ℕ) (hi : (i : ℕ) ∈ actQ C) (hj : j ≤ C.gates.length)
    (hs : s = segBase C i + M7_cnt C i j) : M7_rec C p s = p j i := by
  have hex : ∃ q, M7_P C s q := ⟨(j, (i : ℕ)), hi, hj, hs⟩
  have hw : M7_P C s (M7_wit C s) := Classical.epsilon_spec hex
  obtain ⟨hA, hL, hEq⟩ := hw
  have hcle := M7_cnt_le_tcnt C i j
  have hcle' := M7_cnt_le_tcnt C (M7_wit C s).2 (M7_wit C s).1
  have hcw : (i : ℕ) = (M7_wit C s).2 :=
    M4_uniq_seg (s := s) C hi hA (by omega) (by omega) (by omega) (by omega)
  unfold M7_rec
  rw [← hcw]
  refine (M7_bit (p (M7_wit C s).1) i).trans ?_
  have hEq' := hEq
  rw [← hcw] at hEq'
  exact M7_const' C p hc i (M7_wit C s).1 j hL hj (by omega)

theorem M7_pathOf_rec {α : Type} (C : Circ α) (p : ℕ → Fin C.n → Bool)
    (hc : ∀ j < C.gates.length, ∀ i : Fin C.n, (i : ℕ) ∉ (gateAt C j).qubits →
      p (j + 1) i = p j i)
    (h0 : p 0 = basisOf C.n C.x) (j : ℕ) (hj : j ≤ C.gates.length) :
    pathOf C (M7_rec C p) j = p j := by
  funext i
  by_cases htc : 1 ≤ tcnt C i.val
  · have hi : (i : ℕ) ∈ actQ C := M5_act C i.val htc
    have e := M7_rec_eval C p hc (segBase C i.val + M7_cnt C i.val j) i j hi hj rfl
    have e2 : pathOf C (M7_rec C p) j i = M7_rec C p (segBase C i.val + M7_cnt C i.val j) := by
      have := M7_pathOf_act C (M7_rec C p) j i.val i.isLt htc
      exact this
    rw [e2, e]
  · have ht0 : tcnt C i.val = 0 := by omega
    have hcz : M7_cnt C i.val 0 = M7_cnt C i.val j := by
      have := M7_cnt_le_tcnt C i.val j
      rw [M7_cnt_zero]
      omega
    have hpij := M7_const' C p hc i 0 j (Nat.zero_le _) hj hcz
    have e2 : pathOf C (M7_rec C p) j i = C.x.getD i.val false :=
      M7_pathOf_idle C (M7_rec C p) j i.val i.isLt htc
    rw [e2, ← hpij, h0]
    rfl

theorem M7_pathOf_congr {α : Type} (C : Circ α) (σ σ' : ℕ → Bool)
    (h : ∀ s, s < nSeg C → σ s = σ' s) (j : ℕ) : pathOf C σ j = pathOf C σ' j := by
  funext i
  by_cases htc : 1 ≤ tcnt C i.val
  · have hi : (i : ℕ) ∈ actQ C := M5_act C i.val htc
    have hb := M4_block_end C i.val hi
    have hcle := M7_cnt_le_tcnt C i.val j
    have e1 := M7_pathOf_act C σ j i.val i.isLt htc
    have e2 := M7_pathOf_act C σ' j i.val i.isLt htc
    rw [e1, e2]
    apply h
    omega
  · have e1 := M7_pathOf_idle C σ j i.val i.isLt htc
    have e2 := M7_pathOf_idle C σ' j i.val i.isLt htc
    rw [e1, e2]

/-! ### The boundary factors -/

theorem M7_act_lt {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (i : ℕ)
    (hi : i ∈ actQ C) : i < C.n := by
  obtain ⟨g, hg, hq⟩ := (M4_mem_actQ C i).1 hi
  exact (hC.2.2 g hg).2.1 i hq

theorem M7_bnd0_iff {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool) :
    pathOf C σ 0 = basisOf C.n C.x ↔ ∀ i ∈ actQ C, σ (segBase C i) = C.x.getD i false := by
  constructor
  · intro h i hi
    have hin := M7_act_lt C hC i hi
    have htc : 1 ≤ tcnt C i := by have := M4_tcnt_pos C i hi; omega
    have h' := congrFun h ⟨i, hin⟩
    rw [M7_pathOf_act C σ 0 i hin htc, M7_cnt_zero, Nat.add_zero] at h'
    simpa [basisOf] using h'
  · intro h
    funext i
    by_cases htc : 1 ≤ tcnt C i.val
    · rw [M7_pathOf_act C σ 0 i.val i.isLt htc, M7_cnt_zero, Nat.add_zero]
      exact h i.val (M5_act C i.val htc)
    · rw [M7_pathOf_idle C σ 0 i.val i.isLt htc]
      rfl

theorem M7_bndL_iff {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool) :
    pathOf C σ C.gates.length = basisOf C.n C.y ↔
      idleOK C = true ∧ ∀ i ∈ actQ C, σ (segBase C i + tcnt C i) = C.y.getD i false := by
  have hn : max C.x.length C.y.length = C.n := by rw [hC.1, hC.2.1, max_self]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · unfold idleOK
      simp only [hn, List.all_eq_true, List.mem_range]
      intro i hi
      by_cases hA : i ∈ actQ C
      · simp [hA]
      · have htc : ¬ 1 ≤ tcnt C i := fun h1 => hA (M5_act C i h1)
        have h' := congrFun h (⟨i, hi⟩ : Fin C.n)
        rw [M7_pathOf_idle C σ _ i hi htc] at h'
        simp only [basisOf, Fin.val_mk] at h'
        have hc : (actQ C).contains i = false := by simpa using hA
        simp only [hc, Bool.false_or, h', beq_self_eq_true]
    · intro i hi
      have hin := M7_act_lt C hC i hi
      have htc : 1 ≤ tcnt C i := by have := M4_tcnt_pos C i hi; omega
      have h' := congrFun h ⟨i, hin⟩
      rw [M7_pathOf_act C σ _ i hin htc, M7_cnt_L] at h'
      simpa [basisOf] using h'
  · rintro ⟨hid, hact⟩
    funext i
    by_cases htc : 1 ≤ tcnt C i.val
    · rw [M7_pathOf_act C σ _ i.val i.isLt htc, M7_cnt_L]
      exact hact i.val (M5_act C i.val htc)
    · rw [M7_pathOf_idle C σ _ i.val i.isLt htc]
      have hA : i.val ∉ actQ C := fun h1 => htc (by have := M4_tcnt_pos C _ h1; omega)
      unfold idleOK at hid
      rw [List.all_eq_true] at hid
      have hm := hid i.val (List.mem_range.2 (by rw [hn]; exact i.isLt))
      have h2 : (C.x.getD i.val false == C.y.getD i.val false) = true := by
        simpa [hA] using hm
      exact beq_iff_eq.1 h2

theorem M7_bnd0_val {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool) :
    (if pathOf C σ 0 = basisOf C.n C.x then (1 : R) else 0) =
      ((actQ C).map (fun i => if σ (segBase C i) = C.x.getD i false then (1 : R) else 0)).prod := by
  rw [M7_prod_ite (fun i => σ (segBase C i) = C.x.getD i false) (actQ C)]
  exact if_congr (M7_bnd0_iff C hC σ) rfl rfl

theorem M7_bndL_val {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool) :
    (if pathOf C σ C.gates.length = basisOf C.n C.y then (1 : R) else 0) =
      (if idleOK C = true then 1 else 0) *
        ((actQ C).map (fun i => if σ (segBase C i + tcnt C i) = C.y.getD i false then (1 : R) else 0)).prod := by
  rw [M7_prod_ite (fun i => σ (segBase C i + tcnt C i) = C.y.getD i false) (actQ C)]
  have key := M7_bndL_iff C hC σ
  by_cases hI : idleOK C = true <;>
    by_cases hJ : ∀ i ∈ actQ C, σ (segBase C i + tcnt C i) = C.y.getD i false <;>
    simp [hI, hJ, key]

/-! ### The factors of a segment assignment -/

/-- The gate factor of gate `j` in the state `σ` (the entry at the local indices). -/
def M7_E {R : Type} [CommRing R] (C : Circ R) (σ : ℕ → Bool) (j : ℕ) : R :=
  (gateAt C j).entry (locOut C j σ) (locIn C j σ)

theorem M7_scal {R : Type} [CommRing R] (C : Circ R) (σ : ℕ → Bool) :
    ∏ j ∈ Finset.range C.gates.length, M7_E C σ j =
      scalF R C * ((keptG C).map (M7_E C σ)).prod := by
  rw [M7_range_prod, M7_list_split (M7_E C σ) (fun j => (gateAt C j).qubits.isEmpty)
    (List.range C.gates.length)]
  congr 1
  · unfold scalF
    congr 1
    apply List.map_congr_left
    intro j hj
    have hq : (gateAt C j).qubits = [] := List.isEmpty_iff.1 (List.mem_filter.1 hj).2
    simp [M7_E, locOut, locIn, hq]

theorem M7_cVal_prod {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool) :
    ∏ c ∈ Finset.range (cShape C).m, cVal R C c σ =
      ((keptG C).map (M7_E C σ)).prod *
        ((actQ C).map (fun i => if σ (segBase C i) = C.x.getD i false then (1 : R) else 0)).prod *
        ((actQ C).map (fun i => if σ (segBase C i + tcnt C i) = C.y.getD i false then
          (1 : R) else 0)).prod := by
  have hm : (cShape C).m = (keptG C).length + (actQ C).length + (actQ C).length := by
    rw [cShape_m]
    exact M5_len C
  rw [hm, Finset.prod_range_add, Finset.prod_range_add]
  have e1 : ∏ c ∈ Finset.range (keptG C).length, cVal R C c σ =
      ((keptG C).map (M7_E C σ)).prod := by
    rw [← M7_getD_prod (keptG C) (M7_E C σ)]
    apply Finset.prod_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    unfold cVal M7_E
    rw [if_pos hc]
  have e2 : ∏ x ∈ Finset.range (actQ C).length, cVal R C ((keptG C).length + x) σ =
      ((actQ C).map (fun i => if σ (segBase C i) = C.x.getD i false then (1 : R) else 0)).prod := by
    rw [← M7_getD_prod (actQ C) (fun i => if σ (segBase C i) = C.x.getD i false then (1 : R) else 0)]
    apply Finset.prod_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    unfold cVal
    rw [if_neg (show ¬ ((keptG C).length + x < (keptG C).length) by omega),
      if_pos (show (keptG C).length + x < (keptG C).length + (actQ C).length by omega),
      Nat.add_sub_cancel_left]
  have e3 : ∏ x ∈ Finset.range (actQ C).length,
      cVal R C ((keptG C).length + (actQ C).length + x) σ =
      ((actQ C).map (fun i => if σ (segBase C i + tcnt C i) = C.y.getD i false then
        (1 : R) else 0)).prod := by
    rw [← M7_getD_prod (actQ C) (fun i => if σ (segBase C i + tcnt C i) = C.y.getD i false then
      (1 : R) else 0)]
    apply Finset.prod_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    unfold cVal
    rw [if_neg (show ¬ ((keptG C).length + (actQ C).length + x < (keptG C).length) by omega),
      if_neg (show ¬ ((keptG C).length + (actQ C).length + x <
        (keptG C).length + (actQ C).length) by omega),
      show (keptG C).length + (actQ C).length + x - (keptG C).length - (actQ C).length = x by omega]
  rw [e1, e2, e3]

/-! ### The path sum and the segment sum -/

/-- The summand of the path sum of `circMat_apply_path` for the path `z`. -/
noncomputable def M7_term {R : Type} [CommRing R] (C : Circ R)
    (z : Fin (C.gates.length + 1) → (Fin C.n → Bool)) : R :=
  (if z 0 = basisOf C.n C.x then (1 : R) else 0) *
    (if z (Fin.last C.gates.length) = basisOf C.n C.y then (1 : R) else 0) *
    ∏ j : Fin C.gates.length,
      gateMat R C.n (C.gates.getD j.val ⟨[], []⟩) (z j.succ) (z j.castSucc)

theorem M7_summand {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool)
    (z : Fin (C.gates.length + 1) → (Fin C.n → Bool))
    (hz : ∀ k : Fin (C.gates.length + 1), z k = pathOf C σ k.val) :
    M7_term C z =
      scalF R C * idleF R C * ∏ c : Fin (cShape C).m, cVal R C c.val σ := by
  have hgate : ∏ j : Fin C.gates.length,
      gateMat R C.n (C.gates.getD j.val ⟨[], []⟩) (z j.succ) (z j.castSucc) =
        ∏ j : Fin C.gates.length, M7_E C σ j.val := by
    apply Finset.prod_congr rfl
    intro j _
    have hj := j.isLt
    have hag : ∀ i : Fin C.n, (i : ℕ) ∉ (C.gates.getD j.val ⟨[], []⟩).qubits →
        z j.succ i = z j.castSucc i := by
      intro i hi
      rw [hz j.succ, hz j.castSucc]
      exact (pathOf_step C hC σ j.val hj).1 i hi
    have hl1 : localIdx (C.gates.getD j.val ⟨[], []⟩).qubits (z j.castSucc) =
        locIn C j.val σ := by
      rw [hz j.castSucc]
      exact (pathOf_step C hC σ j.val hj).2.1
    have hl2 : localIdx (C.gates.getD j.val ⟨[], []⟩).qubits (z j.succ) =
        locOut C j.val σ := by
      rw [hz j.succ]
      exact (pathOf_step C hC σ j.val hj).2.2
    rw [gateMat_apply, if_pos hag, one_mul, hl1, hl2]
    rfl
  have hcV : ∏ c : Fin (cShape C).m, cVal R C c.val σ =
      ∏ c ∈ Finset.range (cShape C).m, cVal R C c σ :=
    Fin.prod_univ_eq_prod_range (fun c => cVal R C c σ) _
  unfold M7_term
  rw [hz 0, hz (Fin.last C.gates.length), Fin.val_zero, Fin.val_last, hgate,
    Fin.prod_univ_eq_prod_range (M7_E C σ) C.gates.length]
  rw [hcV, M7_scal, M7_cVal_prod C hC σ, M7_bnd0_val C hC σ, M7_bndL_val C hC σ]
  unfold idleF
  ring

/-- The path of a segment assignment, read as a path of length `L + 1`. -/
def M7_pth {α : Type} (C : Circ α) (b : Fin (C.gates.length + 1) → (Fin C.n → Bool))
    (k : ℕ) : Fin C.n → Bool :=
  if h : k < C.gates.length + 1 then b ⟨k, h⟩ else b 0

theorem M7_pth_eq {α : Type} (C : Circ α) (b : Fin (C.gates.length + 1) → (Fin C.n → Bool))
    (k : ℕ) (h : k < C.gates.length + 1) : M7_pth C b k = b ⟨k, h⟩ := by
  unfold M7_pth
  rw [dif_pos h]

theorem M7_pth_val {α : Type} (C : Circ α) (b : Fin (C.gates.length + 1) → (Fin C.n → Bool))
    (k : Fin (C.gates.length + 1)) : M7_pth C b k.val = b k := by
  rw [M7_pth_eq C b k.val k.isLt]

theorem partitionFn_cFns (R : Type) [CommRing R] (C : Circ R) (hC : C.Shape) :
    amp C = scalF R C * idleF R C * partitionFn (cShape C) R (cFns R C) := by
  have hA : amp C = ∑ z : Fin (C.gates.length + 1) → (Fin C.n → Bool), M7_term C z := by
    unfold amp
    rw [circMat_apply_path]
    rfl
  have hB : partitionFn (cShape C) R (cFns R C) =
      ∑ φ : (cShape C).FullAssign, ∏ c : Fin (cShape C).m, cVal R C c.val (segAsg C φ) := by
    unfold partitionFn
    simp only [cFns_segAsg]
  have hfg : ∀ φ : (cShape C).FullAssign,
      scalF R C * idleF R C * ∏ c : Fin (cShape C).m, cVal R C c.val (segAsg C φ) =
        M7_term C (fun k => pathOf C (segAsg C φ) k.val) :=
    fun φ => (M7_summand C hC (segAsg C φ) _ (fun k => rfl)).symm
  rw [hA, hB, Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero
    (fun φ _ _ => fun k : Fin (C.gates.length + 1) => pathOf C (segAsg C φ) k.val) ?_ ?_ ?_ ?_
  · intro φ _ _
    exact Finset.mem_univ _
  · -- injectivity
    intro φ₁ _ _ φ₂ _ _ heq
    have heq' : ∀ j, j ≤ C.gates.length →
        pathOf C (segAsg C φ₁) j = pathOf C (segAsg C φ₂) j := by
      intro j hj
      exact congrFun heq ⟨j, Nat.lt_succ_of_le hj⟩
    have key : ∀ s, s < nSeg C → segAsg C φ₁ s = segAsg C φ₂ s := by
      intro s hs
      obtain ⟨i, hi, h1, h2⟩ := M4_cover_seg C s hs
      have hin := M7_act_lt C hC i hi
      have htc : 1 ≤ tcnt C i := by have := M4_tcnt_pos C i hi; omega
      obtain ⟨j, hj, hcj⟩ := M7_cnt_exists C i (s - segBase C i) (by omega)
      have hs' : s = segBase C i + M7_cnt C i j := by omega
      have e := congrFun (heq' j hj) ⟨i, hin⟩
      rw [M7_pathOf_act C (segAsg C φ₁) j i hin htc,
        M7_pathOf_act C (segAsg C φ₂) j i hin htc, ← hs'] at e
      exact e
    funext x
    have hx := key x.val x.isLt
    have hb1 : (φ₁ x).val < 2 := lt_of_lt_of_eq (φ₁ x).isLt (cShape_dom C x)
    have hb2 : (φ₂ x).val < 2 := lt_of_lt_of_eq (φ₂ x).isLt (cShape_dom C x)
    unfold segAsg at hx
    rw [dif_pos x.isLt, dif_pos x.isLt, decide_eq_decide] at hx
    apply Fin.ext
    have e1 : (φ₁ x).val = 0 ∨ (φ₁ x).val = 1 := by omega
    have e2 : (φ₂ x).val = 0 ∨ (φ₂ x).val = 1 := by omega
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> simp_all
  · -- surjectivity on the nonzero terms
    intro b _ hb
    have hbne : M7_term C b ≠ 0 := hb
    have hfac := hbne
    unfold M7_term at hfac
    have hA1 := left_ne_zero_of_mul hfac
    have hB0 := left_ne_zero_of_mul hA1
    have hP := right_ne_zero_of_mul hfac
    have hb0 : b 0 = basisOf C.n C.x := by
      by_contra hne
      exact hB0 (if_neg hne)
    have hag : ∀ j : Fin C.gates.length, ∀ i : Fin C.n,
        (i : ℕ) ∉ (gateAt C j.val).qubits → b j.succ i = b j.castSucc i := by
      intro j i hi
      by_contra hne
      apply hP
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [gateMat_apply, if_neg (fun hall => hne (hall i hi)), zero_mul]
    have hpc : ∀ j < C.gates.length, ∀ i : Fin C.n, (i : ℕ) ∉ (gateAt C j).qubits →
        M7_pth C b (j + 1) i = M7_pth C b j i := by
      intro j hj i hi
      have e1 : M7_pth C b (j + 1) = b (⟨j, hj⟩ : Fin C.gates.length).succ := by
        rw [M7_pth_eq C b (j + 1) (by omega)]
        rfl
      have e2 : M7_pth C b j = b (⟨j, hj⟩ : Fin C.gates.length).castSucc := by
        rw [M7_pth_eq C b j (by omega)]
        rfl
      rw [e1, e2]
      exact hag ⟨j, hj⟩ i hi
    have h0 : M7_pth C b 0 = basisOf C.n C.x := by
      have := M7_pth_eq C b 0 (Nat.succ_pos _)
      rw [this]
      exact hb0
    obtain ⟨φ, hφ⟩ : ∃ φ : (cShape C).FullAssign, ∀ x : Fin (cShape C).n,
        (φ x).val = (if M7_rec C (M7_pth C b) x.val then 1 else 0) :=
      ⟨fun x => ⟨if M7_rec C (M7_pth C b) x.val then 1 else 0, by
        rw [cShape_dom]
        split_ifs <;> norm_num⟩, fun x => rfl⟩
    have hseg : ∀ s, s < nSeg C → segAsg C φ s = M7_rec C (M7_pth C b) s := by
      intro s hs
      have hs' : s < (cShape C).n := hs
      unfold segAsg
      rw [dif_pos hs', hφ ⟨s, hs'⟩]
      cases h : M7_rec C (M7_pth C b) s <;> simp [h]
    have hPb : ∀ j, j ≤ C.gates.length →
        pathOf C (segAsg C φ) j = M7_pth C b j := by
      intro j hj
      rw [M7_pathOf_congr C (segAsg C φ) (M7_rec C (M7_pth C b)) hseg j,
        M7_pathOf_rec C (M7_pth C b) hpc h0 j hj]
    have hPφ : (fun k : Fin (C.gates.length + 1) => pathOf C (segAsg C φ) k.val) = b := by
      funext k
      show pathOf C (segAsg C φ) k.val = b k
      rw [hPb k.val (Nat.le_of_lt_succ k.isLt), M7_pth_val]
    have hfφ : scalF R C * idleF R C * ∏ c : Fin (cShape C).m, cVal R C c.val (segAsg C φ) ≠ 0 := by
      rw [hfg φ, hPφ]
      exact hbne
    exact ⟨φ, Finset.mem_univ _, hfφ, hPφ⟩
  · intro φ _ _
    exact hfg φ

end RingCSP.Circ
