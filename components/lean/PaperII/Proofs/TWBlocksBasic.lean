/-
The step *wide blocks* of thm:tandon-width: the blocks of a variable, locality of the block values
`T_𝒲`, the chain of copy variables and the binary encoding of values. Does not depend on
`TandonHyp`.
-/
import PaperII.Proofs.TWBlocksGreedy

namespace PaperII.Batch5
namespace TWBlocksProof

open TW

/-! ### Binary codes -/

/-- The binary digits of `v` (all `false` if `v ≥ 2^n`). -/
noncomputable def bitsOf (n v : ℕ) : Fin n → Bool := fun j =>
  if h : v < 2 ^ n then (finFunctionFinEquiv.symm ⟨v, h⟩ : Fin n → Fin 2) j = 1 else false

lemma fin2_val_mul (t : Fin 2) (j : ℕ) :
    (t : ℕ) * 2 ^ j = if t = 1 then 2 ^ j else 0 := by
  fin_cases t <;> simp

lemma sum_bits_eq (n : ℕ) (f : Fin n → Bool) :
    (∑ j : Fin n, if f j then 2 ^ (j : ℕ) else 0) =
      (finFunctionFinEquiv (fun j => if f j then (1 : Fin 2) else 0) : ℕ) := by
  rw [finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma bitsOf_sum (n : ℕ) (f : Fin n → Bool) :
    bitsOf n (∑ j : Fin n, if f j then 2 ^ (j : ℕ) else 0) = f := by
  funext j
  have hlt : (∑ j : Fin n, if f j then 2 ^ (j : ℕ) else 0) < 2 ^ n := by
    rw [sum_bits_eq]; exact (finFunctionFinEquiv _).isLt
  unfold bitsOf
  rw [dif_pos hlt]
  have : (⟨∑ j : Fin n, if f j then 2 ^ (j : ℕ) else 0, hlt⟩ : Fin (2 ^ n)) =
      finFunctionFinEquiv (fun j => if f j then (1 : Fin 2) else 0) := Fin.ext (sum_bits_eq n f)
  rw [this, Equiv.symm_apply_apply]
  cases f j <;> simp

lemma sum_bitsOf {n v : ℕ} (h : v < 2 ^ n) :
    (∑ j : Fin n, if bitsOf n v j then 2 ^ (j : ℕ) else 0) = v := by
  rw [sum_bits_eq]
  have e : (fun j => if bitsOf n v j then (1 : Fin 2) else 0) =
      (finFunctionFinEquiv.symm ⟨v, h⟩ : Fin n → Fin 2) := by
    funext j
    unfold bitsOf
    rw [dif_pos h]
    generalize (finFunctionFinEquiv.symm ⟨v, h⟩ : Fin n → Fin 2) j = t
    fin_cases t <;> simp
  rw [e, Equiv.apply_symm_apply]

variable (I : WideInst)

/-! ### The blocks of a variable -/

lemma mem_blocksOf {x : Var I} {j : ℕ} :
    j ∈ blocksOf I x ↔ j < nBlocks I ∧ ∃ k, blk I k = j ∧ inW I (I.wide.get k) x := by
  unfold blocksOf
  simp [List.mem_filter, List.mem_range]

lemma blocksOf_nodup (x : Var I) : (blocksOf I x).Nodup :=
  List.nodup_range.filter _

lemma blk_mem_blocksOf {k : Fin I.wide.length} {x : Var I} (h : inW I (I.wide.get k) x) :
    blk I k ∈ blocksOf I x :=
  (mem_blocksOf I).2 ⟨blk_lt I k, k, rfl, h⟩

lemma lt_of_mem_blocksOf {x : Var I} {j : ℕ} (h : j ∈ blocksOf I x) : j < nBlocks I :=
  ((mem_blocksOf I).1 h).1

lemma idxOf_get (x : Var I) (i : ℕ) (h : i < hh I x) :
    (blocksOf I x).idxOf ((blocksOf I x)[i]) = i :=
  List.Nodup.idxOf_getElem (blocksOf_nodup I x) i h

lemma idxOf_lt {x : Var I} {j : ℕ} : (blocksOf I x).idxOf j < hh I x ↔ j ∈ blocksOf I x :=
  List.idxOf_lt_length_iff

lemma get_idxOf {x : Var I} {j : ℕ} (h : j ∈ blocksOf I x) :
    (blocksOf I x)[(blocksOf I x).idxOf j]'((idxOf_lt I).2 h) = j :=
  List.getElem_idxOf _

lemma mem_Uset_iff (u : Fin I.ord.n0) : u ∈ Uset I ↔ blocksOf I (.inl u) ≠ [] := by
  constructor
  · intro hu
    obtain ⟨c, hc, huc⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨k, rfl⟩ := List.get_of_mem hc
    exact List.ne_nil_of_mem (blk_mem_blocksOf I (x := .inl u) huc)
  · intro h
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨_, k, _, hk⟩ := (mem_blocksOf I).1 hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.wide.get k, List.get_mem _ _, hk⟩

lemma mem_blockCopyScope {j : ℕ} {v : CVar I} :
    v ∈ blockCopyScope I j ↔ j ∈ blocksOf I v.1 ∧
      ((v.2.1 : ℕ) + 1 = (blocksOf I v.1).idxOf j ∨ (v.2.1 : ℕ) = (blocksOf I v.1).idxOf j) := by
  unfold blockCopyScope; simp

lemma mem_blockY {j : ℕ} {i : Fin (Uset I).card} :
    i ∈ blockY I j ↔ (blocksOf I (.inl ((uIso I) i).1)).head? = some j := by
  unfold blockY; simp

/-! ### Locality of the block values -/

lemma code_congr {ω ω' : CVar I → Bool} {x : Var I} {i : ℕ}
    (h : ∀ (hi : i < hh I x - 1) bit, ω ⟨x, ⟨i, hi⟩, bit⟩ = ω' ⟨x, ⟨i, hi⟩, bit⟩) :
    TW.code I ω x i = TW.code I ω' x i := by
  unfold TW.code
  split_ifs with hi
  · exact Finset.sum_congr rfl fun bit _ => by rw [h hi bit]
  · rfl

lemma cands_local {a a' : Fin (Uset I).card → Bool} {ω ω' : CVar I → Bool} {j : ℕ}
    (ha : ∀ i ∈ blockY I j, a i = a' i) (hω : ∀ v ∈ blockCopyScope I j, ω v = ω' v) (x : Var I) :
    cands I a ω j x = cands I a' ω' j x := by
  unfold cands
  dsimp only
  congr 1
  · congr 1
    · split_ifs with h0
      · congr 1
        apply code_congr
        intro hi bit
        apply hω
        rw [mem_blockCopyScope]
        dsimp only
        refine ⟨(idxOf_lt I).1 (by omega), Or.inl (by omega)⟩
      · rfl
    · split_ifs with h1
      · congr 1
        apply code_congr
        intro hi bit
        apply hω
        rw [mem_blockCopyScope]
        dsimp only
        exact ⟨(idxOf_lt I).1 (by omega), Or.inr rfl⟩
      · rfl
  · cases x with
    | inr y => rfl
    | inl u =>
      dsimp only
      split_ifs with h0
      · congr 1
        unfold yval
        by_cases hu : u ∈ Uset I
        · rw [dif_pos hu, dif_pos hu, ha]
          rw [mem_blockY]
          have hne := (mem_Uset_iff I u).1 hu
          have hj : j ∈ blocksOf I (.inl u) := (idxOf_lt I).1 (by
            rw [h0]; exact List.length_pos_of_ne_nil hne)
          have := get_idxOf I hj
          simp only [h0] at this
          simp only [OrderIso.apply_symm_apply]
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne),
            this]
        · rw [dif_neg hu, dif_neg hu]
      · rfl

lemma Tval_local {a a' : Fin (Uset I).card → Bool} {ω ω' : CVar I → Bool} {j : ℕ} (π : ℕ)
    (ha : ∀ i ∈ blockY I j, a i = a' i) (hω : ∀ v ∈ blockCopyScope I j, ω v = ω' v) :
    Tval I π a ω j = Tval I π a' ω' j := by
  have hc := cands_local I ha hω
  have hcar : ∀ x, carried I a ω j x = carried I a' ω' j x := fun x => by
    unfold carried; rw [hc x]
  have hcons : Consistent I a ω j ↔ Consistent I a' ω' j := by
    unfold Consistent
    simp only [hc, hcar]
  have hcarf : carried I a ω j = carried I a' ω' j := funext hcar
  unfold Tval
  rw [show Consistent I a ω j = Consistent I a' ω' j from propext hcons, hcarf]

/-! ### The chain of copy variables -/

variable {I} in
lemma mem_cands {a : Fin (Uset I).card → Bool} {ω : CVar I → Bool} {j : ℕ} {x : Var I} {v : ℕ} :
    v ∈ cands I a ω j x ↔
      (0 < (blocksOf I x).idxOf j ∧ v = TW.code I ω x ((blocksOf I x).idxOf j - 1)) ∨
      ((blocksOf I x).idxOf j + 1 < hh I x ∧ v = TW.code I ω x ((blocksOf I x).idxOf j)) ∨
      (∃ u, x = .inl u ∧ (blocksOf I x).idxOf j = 0 ∧ v = yval I a u) := by
  unfold cands
  cases x with
  | inl u =>
    dsimp only
    simp only [List.mem_append]
    split_ifs <;> simp_all
  | inr y =>
    dsimp only
    simp only [List.mem_append]
    split_ifs <;> simp_all

variable {I} {a : Fin (Uset I).card → Bool} {ω : CVar I → Bool}

lemma code_step (hcons : ∀ j < nBlocks I, Consistent I a ω j) (x : Var I) (i : ℕ)
    (h : i + 2 < hh I x) : TW.code I ω x (i + 1) = TW.code I ω x i := by
  have hlt : i + 1 < (blocksOf I x).length := by unfold hh at h; omega
  set j := (blocksOf I x)[i + 1] with hj
  have hjm : j ∈ blocksOf I x := List.getElem_mem hlt
  have hidx : (blocksOf I x).idxOf j = i + 1 := idxOf_get I x (i + 1) hlt
  have hc := (hcons j (lt_of_mem_blocksOf I hjm) x hjm).1
  have h1 := hc (TW.code I ω x i) (mem_cands.2 (Or.inl ⟨by omega, by rw [hidx]; rfl⟩))
  have h2 := hc (TW.code I ω x (i + 1)) (mem_cands.2 (Or.inr (Or.inl ⟨by omega, by rw [hidx]⟩)))
  rw [h1, h2]

lemma code_eq_zero (hcons : ∀ j < nBlocks I, Consistent I a ω j) (x : Var I) :
    ∀ i, i + 1 < hh I x → TW.code I ω x i = TW.code I ω x 0 := by
  intro i
  induction i with
  | zero => intro; rfl
  | succ i ih => intro h; rw [code_step hcons x i (by omega), ih (by omega)]

lemma code_yval (hcons : ∀ j < nBlocks I, Consistent I a ω j) (u : Fin I.ord.n0)
    (h : 2 ≤ hh I (.inl u)) : TW.code I ω (.inl u) 0 = yval I a u := by
  have hlt : 0 < (blocksOf I (.inl u)).length := by unfold hh at h; omega
  set j := (blocksOf I (.inl u))[0] with hj
  have hjm : j ∈ blocksOf I (.inl u) := List.getElem_mem hlt
  have hidx : (blocksOf I (.inl u)).idxOf j = 0 := idxOf_get I _ 0 hlt
  have hc := (hcons j (lt_of_mem_blocksOf I hjm) _ hjm).1
  have h1 := hc _ (mem_cands.2 (Or.inr (Or.inl ⟨by omega, by rw [hidx]⟩)))
  have h2 := hc (yval I a u) (mem_cands.2 (Or.inr (Or.inr ⟨u, rfl, hidx, rfl⟩)))
  rw [h1, h2]

variable (I a ω) in
/-- The value of a variable that all its copies carry (in a consistent assignment). -/
noncomputable def cval (x : Var I) : ℕ :=
  if 2 ≤ hh I x then TW.code I ω x 0 else
    match x with
    | .inl u => yval I a u
    | .inr _ => 0

lemma cands_cval (hcons : ∀ j < nBlocks I, Consistent I a ω j) {x : Var I} {j : ℕ}
    (hj : j ∈ blocksOf I x) {v : ℕ} (hv : v ∈ cands I a ω j x) : v = cval I a ω x := by
  have hm := (idxOf_lt I).2 hj
  rcases mem_cands.1 hv with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨u, rfl, h0, rfl⟩
  · unfold cval; rw [if_pos (by omega)]; exact code_eq_zero hcons x _ (by omega)
  · unfold cval; rw [if_pos (by omega)]; exact code_eq_zero hcons x _ (by omega)
  · unfold cval
    split_ifs with h2
    · exact (code_yval hcons u h2).symm
    · rfl

lemma carried_cval (hcons : ∀ j < nBlocks I, Consistent I a ω j) {x : Var I} {j : ℕ}
    (hj : j ∈ blocksOf I x) (hne : cands I a ω j x ≠ []) : carried I a ω j x = cval I a ω x := by
  unfold carried
  obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil hne
  rw [hl, List.headD_cons]
  exact cands_cval hcons hj (hl ▸ List.mem_cons_self ..)

lemma cands_ne_nil {x : Var I} {j : ℕ} (hj : j ∈ blocksOf I x) (h : x.isLeft ∨ 2 ≤ hh I x) :
    cands I a ω j x ≠ [] := by
  have hm := (idxOf_lt I).2 hj
  intro he
  by_cases h0 : 0 < (blocksOf I x).idxOf j
  · have := (mem_cands (a := a) (ω := ω) (j := j) (x := x)).2 (Or.inl ⟨h0, rfl⟩)
    rw [he] at this; simp at this
  · rcases h with h | h
    · obtain ⟨u, rfl⟩ : ∃ u, x = .inl u := by cases x <;> simp_all
      have := (mem_cands (a := a) (ω := ω) (j := j)).2 (Or.inr (Or.inr ⟨u, rfl, by omega, rfl⟩))
      rw [he] at this; simp at this
    · have := (mem_cands (a := a) (ω := ω) (j := j) (x := x)).2 (Or.inr (Or.inl ⟨by omega, rfl⟩))
      rw [he] at this; simp at this

lemma cval_lt (hcons : ∀ j < nBlocks I, Consistent I a ω j) {x : Var I} {j : ℕ}
    (hj : j ∈ blocksOf I x) (hne : cands I a ω j x ≠ []) : cval I a ω x < dsize I x := by
  rw [← carried_cval hcons hj hne]
  exact (hcons j (lt_of_mem_blocksOf I hj) x hj).2 hne

/-! ### Encoding values by copy variables -/

variable (I a) in
/-- The value of a variable for an assignment `a` of `U` and `b` of the auxiliary variables. -/
noncomputable def xval (b : (y : Fin I.na) → Fin (I.adom y)) : Var I → ℕ
  | .inl u => yval I a u
  | .inr y => b y

variable (I a) in
/-- The copy variables carrying the values `xval`. -/
noncomputable def enc (b : (y : Fin I.na) → Fin (I.adom y)) : CVar I → Bool :=
  fun v => bitsOf (nbits I v.1) (xval I a b v.1) v.2.2

lemma yval_le_one (u : Fin I.ord.n0) : yval I a u ≤ 1 := by
  unfold yval; split_ifs <;> simp

lemma nbits_inl (u : Fin I.ord.n0) : nbits I (.inl u) = 1 := by
  show Nat.clog 2 2 = 1
  have := Nat.clog_pow 2 1 (by norm_num); simpa using this

lemma xval_lt_dsize (b : (y : Fin I.na) → Fin (I.adom y)) (x : Var I) :
    xval I a b x < dsize I x := by
  cases x with
  | inl u => have := yval_le_one (a := a) u; show yval I a u < 2; omega
  | inr y => exact (b y).isLt

lemma xval_lt_pow (b : (y : Fin I.na) → Fin (I.adom y)) (x : Var I) :
    xval I a b x < 2 ^ nbits I x :=
  lt_of_lt_of_le (xval_lt_dsize b x) (Nat.le_pow_clog (by norm_num) _)

lemma code_enc (b : (y : Fin I.na) → Fin (I.adom y)) (x : Var I) (i : ℕ) (h : i < hh I x - 1) :
    TW.code I (enc I a b) x i = xval I a b x := by
  unfold TW.code
  rw [dif_pos h]
  exact sum_bitsOf (xval_lt_pow b x)

lemma cands_enc (b : (y : Fin I.na) → Fin (I.adom y)) {x : Var I} {j : ℕ} (hj : j ∈ blocksOf I x)
    {v : ℕ} (hv : v ∈ cands I a (enc I a b) j x) : v = xval I a b x := by
  have hm := (idxOf_lt I).2 hj
  rcases mem_cands.1 hv with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨u, rfl, h0, rfl⟩
  · exact code_enc b x _ (by omega)
  · exact code_enc b x _ (by omega)
  · rfl

lemma carried_enc (b : (y : Fin I.na) → Fin (I.adom y)) {x : Var I} {j : ℕ}
    (hj : j ∈ blocksOf I x) (hne : cands I a (enc I a b) j x ≠ []) :
    carried I a (enc I a b) j x = xval I a b x := by
  unfold carried
  obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil hne
  rw [hl, List.headD_cons]
  exact cands_enc b hj (hl ▸ List.mem_cons_self ..)

lemma consistent_enc (b : (y : Fin I.na) → Fin (I.adom y)) (j : ℕ) :
    Consistent I a (enc I a b) j := by
  intro x hj
  refine ⟨fun v hv => ?_, fun hne => ?_⟩
  · rw [cands_enc b hj hv, carried_enc b hj (List.ne_nil_of_mem hv)]
  · rw [carried_enc b hj hne]; exact xval_lt_dsize b x

lemma enc_of_cval (hcons : ∀ j < nBlocks I, Consistent I a ω j)
    (b : (y : Fin I.na) → Fin (I.adom y))
    (hb : ∀ y, 2 ≤ hh I (.inr y) → (b y : ℕ) = cval I a ω (.inr y)) : enc I a b = ω := by
  funext v
  obtain ⟨x, i, bit⟩ := v
  have hi := i.isLt
  have hx : xval I a b x = TW.code I ω x i := by
    rw [code_eq_zero hcons x i (by omega)]
    cases x with
    | inl u => exact (code_yval hcons u (by omega)).symm
    | inr y => rw [show xval I a b (.inr y) = b y from rfl, hb y (by omega)]; unfold cval; rw [if_pos (by omega)]
  show bitsOf (nbits I x) (xval I a b x) bit = _
  rw [hx]
  unfold TW.code
  rw [dif_pos hi, bitsOf_sum]

end TWBlocksProof
end PaperII.Batch5
