/-
Paper II, Appendix A, Part G, `enc:checkprog`: the check program `P_𝔭` computes `z_𝔭(𝔯)`.
This file: words and their comparisons, the colour words of a ball, the evaluation of operands,
and one level of `P_𝔭` (`run_level`).
-/
import PaperII.Proofs.Enc8ScanI
import PaperII.Proofs.Enc8Locality
import PaperII.Spec.Batch8b

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace PaperII.Batch8.G.Enc8CheckProg
open PaperII.Batch8.G Finset

/-! ### Words -/

def cshift : CmpRes → CmpRes
  | .eq => .eq
  | .diff j b => .diff (j + 1) b

lemma natBits_succ (w a : ℕ) : natBits (w + 1) a = Nat.testBit a w :: natBits w a := by
  unfold natBits
  rw [List.ofFn_succ]
  congr 1
  congr 1; funext j; congr 1; simp only [Fin.val_succ]; omega

@[simp] lemma natBits_length (w a : ℕ) : (natBits w a).length = w := by simp [natBits]

lemma cmpWords_range (x y : List Bool) : cmpWords x y =
    (match (List.range (min x.length y.length)).find? (fun j => decide (x[j]? ≠ y[j]?)) with
      | some j => .diff (j + 1) (x[j]?.getD false)
      | none => .eq) := by
  unfold cmpWords
  congr 2
  simp only [List.pure_def, List.bind_eq_flatMap]
  have : ∀ (L : List (Fin (min x.length y.length))),
      List.flatMap (fun a : Fin (min x.length y.length) => [a.val]) L = L.map Fin.val := by
    intro L; induction L with
    | nil => rfl
    | cons a L ih => simp [List.flatMap_cons, ih]
  rw [this]; exact List.map_coe_finRange_eq_range

lemma cmpWords_cons (x y : Bool) (xs ys : List Bool) :
    cmpWords (x :: xs) (y :: ys) = if x = y then cshift (cmpWords xs ys) else .diff 1 x := by
  rw [cmpWords_range, cmpWords_range]
  simp only [List.length_cons]
  rw [show min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 by omega,
    List.range_succ_eq_map, List.find?_cons]
  by_cases hxy : x = y
  · subst hxy
    simp only [List.getElem?_cons_zero, ne_eq, not_true_eq_false, decide_false, List.find?_map,
      ite_true]
    have e : ((fun j => decide ((x :: xs)[j]? ≠ (x :: ys)[j]?)) ∘ Nat.succ) =
        fun j => decide (xs[j]? ≠ ys[j]?) := by
      funext j; simp
    rw [e]
    rcases List.find? (fun j => decide (xs[j]? ≠ ys[j]?)) (List.range (min xs.length ys.length))
      with _ | j <;> simp [cshift]
  · simp [hxy]

@[simp] lemma cmpWords_nil_left (y : List Bool) : cmpWords [] y = .eq := by
  rw [cmpWords_range]; simp
@[simp] lemma cmpWords_nil_right (x : List Bool) : cmpWords x [] = .eq := by
  rw [cmpWords_range]; simp

lemma cmpWords_eq_iff : ∀ (x y : List Bool), x.length = y.length → (cmpWords x y = .eq ↔ x = y)
  | [], [], _ => by simp
  | a :: x, b :: y, h => by
    rw [cmpWords_cons]
    have := cmpWords_eq_iff x y (by simpa using h)
    by_cases hab : a = b
    · subst hab; simp only [ite_true, List.cons.injEq, true_and]; rw [← this]
      cases cmpWords x y <;> simp [cshift]
    · simp [hab]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma firstLarger_append : ∀ (x1 y1 x2 y2 : List Bool), x1.length = y1.length →
    (cmpWords (x1 ++ x2) (y1 ++ y2)).firstLarger =
      if x1 = y1 then (cmpWords x2 y2).firstLarger else (cmpWords x1 y1).firstLarger
  | [], [], _, _, _ => by simp
  | a :: x1, b :: y1, x2, y2, h => by
    simp only [List.cons_append, cmpWords_cons]
    have := firstLarger_append x1 y1 x2 y2 (by simpa using h)
    have sh : ∀ c : CmpRes, (cshift c).firstLarger = c.firstLarger := by
      intro c; cases c <;> rfl
    by_cases hab : a = b
    · subst hab; simp only [ite_true, sh, this, List.cons.injEq, true_and]
    · simp [hab]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

lemma firstLarger_natBits : ∀ (w a b : ℕ),
    (cmpWords (natBits w a) (natBits w b)).firstLarger = decide (b % 2 ^ w < a % 2 ^ w)
  | 0, a, b => by simp [natBits, CmpRes.firstLarger, Nat.mod_one]
  | w + 1, a, b => by
    rw [natBits_succ, natBits_succ, cmpWords_cons]
    have ih := firstLarger_natBits w a b
    have sh : ∀ c : CmpRes, (cshift c).firstLarger = c.firstLarger := by
      intro c; cases c <;> rfl
    have ea : a % 2 ^ (w + 1) = a % 2 ^ w + 2 ^ w * (a.testBit w).toNat := by
      rw [pow_succ, Nat.mod_mul, Nat.toNat_testBit]
    have eb : b % 2 ^ (w + 1) = b % 2 ^ w + 2 ^ w * (b.testBit w).toNat := by
      rw [pow_succ, Nat.mod_mul, Nat.toNat_testBit]
    have ha : a % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hb : b % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    rw [ea, eb]
    by_cases hab : a.testBit w = b.testBit w
    · simp only [hab, ite_true, sh, ih]
      simp
    · simp only [hab, ite_false]
      cases h1 : a.testBit w <;> cases h2 : b.testBit w <;> simp_all [CmpRes.firstLarger] <;> omega

lemma natBits_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : natBits w a = natBits w b) :
    a = b := by
  have h1 := firstLarger_natBits w a b
  have h2 := firstLarger_natBits w b a
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1 h2
  rw [h] at h1
  rw [h] at h2
  rw [h1] at h2
  simp only [decide_eq_decide] at h2
  omega



lemma cmpWords_self (x : List Bool) : cmpWords x x = .eq := (cmpWords_eq_iff x x rfl).2 rfl

lemma cmp_natBits {w a c : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) :
    (cmpWords (natBits w a) (natBits w c) = .eq ↔ a = c) ∧
    (cmpWords (natBits w a) (natBits w c)).firstLarger = decide (c < a) := by
  refine ⟨⟨fun h => natBits_inj ha hc ((cmpWords_eq_iff _ _ (by simp)).1 h),
    fun h => h ▸ cmpWords_self _⟩, ?_⟩
  rw [firstLarger_natBits, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]

lemma firstLarger_natBits2 {w a1 a2 c1 c2 : ℕ} (ha1 : a1 < 2 ^ w) (ha2 : a2 < 2 ^ w)
    (hc1 : c1 < 2 ^ w) (hc2 : c2 < 2 ^ w) :
    (cmpWords (natBits w a1 ++ natBits w a2) (natBits w c1 ++ natBits w c2)).firstLarger =
      decide (c1 < a1 ∨ (c1 = a1 ∧ c2 < a2)) := by
  rw [firstLarger_append _ _ _ _ (by simp)]
  by_cases h : natBits w a1 = natBits w c1
  · have := natBits_inj ha1 hc1 h
    subst this
    simp only [↓reduceIte]; rw [(cmp_natBits ha2 hc2).2]
    simp
  · simp only [h, ↓reduceIte]; rw [(cmp_natBits ha1 hc1).2]
    have : a1 ≠ c1 := fun e => h (e ▸ rfl)
    simp only [decide_eq_decide]
    omega

lemma lex_lt {A B a c n : ℕ} (ha : a < n) (hc : c < n) :
    A * n + a < B * n + c ↔ A < B ∨ (A = B ∧ a < c) := by
  constructor
  · intro h
    by_contra hc'
    push Not at hc'
    rcases Nat.lt_or_ge B A with h1 | h1
    · have : (B + 1) * n ≤ A * n := Nat.mul_le_mul_right _ h1
      nlinarith
    · have hAB : A = B := le_antisymm h1 hc'.1
      subst hAB
      have := hc'.2 rfl
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have : (A + 1) * n ≤ B * n := Nat.mul_le_mul_right _ h
      nlinarith
    · omega

lemma lex_eq {A B a c n : ℕ} (ha : a < n) (hc : c < n) (h : A * n + a = B * n + c) :
    A = B ∧ a = c := by
  rcases lt_trichotomy A B with h1 | h1 | h1
  · have := (lex_lt ha hc).2 (Or.inl h1); omega
  · subst h1; omega
  · have := (lex_lt hc ha).2 (Or.inl h1); omega

/-! ### Distances and balls -/

section Balls

variable {K : KeyData} {P : GParams} {b : ExtBranch K}

lemma mem_ball_iff {R : ℕ} {u x : Fin K.n} :
    x ∈ ball P b R u ↔ (undir (G0 P b)).edist u x ≤ R := by
  simp [ball]

lemma mem_ball_trans {R1 R2 R : ℕ} {u x y : Fin K.n} (h1 : x ∈ ball P b R1 u)
    (h2 : y ∈ ball P b R2 x) (h : R1 + R2 ≤ R) : y ∈ ball P b R u := by
  rw [mem_ball_iff] at *
  calc (undir (G0 P b)).edist u y ≤ (undir (G0 P b)).edist u x + (undir (G0 P b)).edist x y :=
        SimpleGraph.edist_triangle
    _ ≤ (R1 : ℕ∞) + R2 := add_le_add h1 h2
    _ = ((R1 + R2 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ R := by exact_mod_cast h

lemma mem_ball_symm {R : ℕ} {u x : Fin K.n} (h : x ∈ ball P b R u) : u ∈ ball P b R x := by
  rw [mem_ball_iff] at *; rwa [SimpleGraph.edist_comm]

lemma mem_ball_mono {R R' : ℕ} {u x : Fin K.n} (h : x ∈ ball P b R u) (hR : R ≤ R') :
    x ∈ ball P b R' u := by
  rw [mem_ball_iff] at *; exact h.trans (by exact_mod_cast hR)

lemma mem_ball_self (R : ℕ) (u : Fin K.n) : u ∈ ball P b R u := by
  rw [mem_ball_iff]; simp

variable {r : ORec K P}

open Enc8ScanRec in
/-- A position `o ∈ G_0^𝔟` whose generation path visits `q` at level `i`: its tail is in
`Ball_{4^i}(q.1)`, its head in `Ball_{2·4^i}(q.1)`; and `q.2 ∈ Ball_{4^i}(q.1)`. -/
lemma origin_near (hb : b ∈ extBranches K P) (hK : K.Good) (hI : InDom b r) (hD : Direct b r)
    {o q : Fin K.n × Fin K.n} {i : ℕ} (ho : o ∈ G0 P b) (hq : (genPath r o)[i]? = some q) :
    o.1 ∈ ball P b (4 ^ i) q.1 ∧ o.2 ∈ ball P b (2 * 4 ^ i) q.1 ∧ q.2 ∈ ball P b (4 ^ i) q.1 := by
  have hK0 : ∀ e ∈ K.arcs, e.1 ≠ e.2 := hK.2.2.2
  obtain ⟨ht, hh⟩ := genPath_tl_hd hb hK0 hD ho i q hq
  obtain ⟨d1, hd1, hb1⟩ := tlFrom_dist hI 0 o.1 i q.1 ht
  obtain ⟨d2, hd2, hb2⟩ := hdFrom_dist hI 0 o.2 i q.2 hh
  simp only [Nat.zero_add, pow_zero] at hb1 hb2
  have hsp := Gr_span hb hK0 hI hD i q (mem_Gr.2 ⟨o, ho, hq⟩)
  have h1 : o.1 ∈ ball P b (4 ^ i) q.1 := by
    rw [mem_ball_iff, SimpleGraph.edist_comm]; exact hd1.trans (by exact_mod_cast (by omega))
  have h3 : q.2 ∈ ball P b (4 ^ i) q.1 := by rw [mem_ball_iff]; exact_mod_cast hsp
  have h2' : o.2 ∈ ball P b (4 ^ i) q.2 := by
    rw [mem_ball_iff, SimpleGraph.edist_comm]; exact hd2.trans (by exact_mod_cast (by omega))
  exact ⟨h1, mem_ball_trans h3 h2' (by omega), h3⟩

end Balls


/-! ### Colour words -/

section Colours

variable {K : KeyData} {P : GParams} {b : ExtBranch K}

lemma col_lt_n (i : ℕ) (v : Fin K.n) : col P b i v < K.n := by
  classical
  have h1 := Enc8Locality.greedy_le K.n (Enc8Locality.adjC P b i) v
  rw [← Enc8Locality.col_eq] at h1
  have hsub : (univ.filter fun w => Enc8Locality.adjC P b i v w = true) ⊆ univ.erase v := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and, Enc8Locality.adjC, decide_eq_true_eq] at hw
    exact mem_erase.2 ⟨Ne.symm hw.1, mem_univ _⟩
  have h2 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
  have := v.2
  omega

lemma col_lt_pow (hP : P.Pos) (hb : b ∈ extBranches K P) (i : ℕ) (v : Fin K.n) :
    col P b i v < 2 ^ wcol P i :=
  (Enc8Locality.col_lt hP hb i v).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

lemma cmp_wd (hP : P.Pos) (hb : b ∈ extBranches K P) {i : ℕ} {u x y : Fin K.n}
    (hx : x ∈ ball P b (16 * 4 ^ i) u) (hy : y ∈ ball P b (16 * 4 ^ i) u) :
    (cmpWords (wd (P := P) b i x) (wd (P := P) b i y) = .eq ↔ x = y) ∧
    (cmpWords (wd (P := P) b i x) (wd (P := P) b i y)).firstLarger =
      decide (ordT P b i y < ordT P b i x) := by
  have h := cmp_natBits (col_lt_pow hP hb i x) (col_lt_pow hP hb i y)
  unfold wd
  refine ⟨h.1.trans ⟨fun e => Enc8Locality.col_injOn b i u hx hy e, fun e => e ▸ rfl⟩, ?_⟩
  rw [h.2]
  simp only [decide_eq_decide]
  exact Enc8Locality.col_order b i u y hy x hx

lemma cmp_wdP (hP : P.Pos) (hb : b ∈ extBranches K P) {i : ℕ} {u : Fin K.n}
    {o q : Fin K.n × Fin K.n}
    (ho1 : o.1 ∈ ball P b (16 * 4 ^ i) u) (ho2 : o.2 ∈ ball P b (16 * 4 ^ i) u)
    (hq1 : q.1 ∈ ball P b (16 * 4 ^ i) u) (hq2 : q.2 ∈ ball P b (16 * 4 ^ i) u) :
    (cmpWords (wdP (P := P) b i o) (wdP (P := P) b i q)).firstLarger =
      decide (ordP P b i q < ordP P b i o) := by
  unfold wdP wd
  rw [firstLarger_natBits2 (col_lt_pow hP hb i _) (col_lt_pow hP hb i _) (col_lt_pow hP hb i _)
    (col_lt_pow hP hb i _)]
  simp only [decide_eq_decide]
  have inj1 : col P b i q.1 = col P b i o.1 → q.1 = o.1 :=
    fun e => Enc8Locality.col_injOn b i u hq1 ho1 e
  have inj2 : col P b i q.2 = col P b i o.2 → q.2 = o.2 :=
    fun e => Enc8Locality.col_injOn b i u hq2 ho2 e
  have n1 := col_lt_n (P := P) (b := b) i q.1
  have n2 := col_lt_n (P := P) (b := b) i q.2
  have n3 := col_lt_n (P := P) (b := b) i o.1
  have n4 := col_lt_n (P := P) (b := b) i o.2
  have q1 := q.1.2; have q2 := q.2.2; have o1 := o.1.2; have o2 := o.2.2
  unfold ordP
  have L1 : col P b i q.1 * K.n + col P b i q.2 < col P b i o.1 * K.n + col P b i o.2 ↔
      col P b i q.1 < col P b i o.1 ∨ (col P b i q.1 = col P b i o.1 ∧ col P b i q.2 < col P b i o.2) :=
    lex_lt n2 n4
  rw [lex_lt q2 o2, lex_lt q1 o1, L1]
  rcases lt_trichotomy (col P b i q.1) (col P b i o.1) with h | h | h
  · simp [h]
  · have e1 := inj1 h
    rcases lt_trichotomy (col P b i q.2) (col P b i o.2) with h' | h' | h'
    · simp [h, h']
    · have e2 := inj2 h'
      rw [e1, e2]; simp
    · have : ¬ col P b i q.2 < col P b i o.2 := by omega
      simp only [h, this, lt_irrefl, false_or, true_and, or_false, false_iff, not_or, not_and]
      constructor
      · intro h1; have := (lex_eq n2 n4 (h ▸ h1)).2; omega
      · intro h1; have := (lex_eq n2 n4 (lex_eq q1 o1 (h ▸ h1)).1).2; omega
  · have h2 : ¬ col P b i q.1 < col P b i o.1 := by omega
    have h3 : col P b i q.1 ≠ col P b i o.1 := by omega
    simp only [h2, h3, false_or, false_and, or_false, false_iff, not_or, not_and]
    constructor
    · intro h1; exact absurd (lex_eq n2 n4 h1).1 h3
    · intro h1; exact absurd (lex_eq n2 n4 (lex_eq q1 o1 h1).1).1 h3

end Colours


/-! ### List searches -/

lemma finRange_bind_coe (m : ℕ) :
    (do let a ← List.finRange m; pure (a : ℕ) : List ℕ) = List.range m := by
  simp only [List.pure_def, List.bind_eq_flatMap]
  have : ∀ (L : List (Fin m)), List.flatMap (fun a : Fin m => [a.val]) L = L.map Fin.val := by
    intro L; induction L with
    | nil => rfl
    | cons a L ih => simp [List.flatMap_cons, ih]
  rw [this]; exact List.map_coe_finRange_eq_range

lemma searchWords_range (x : List Bool) (ys : List (List Bool)) : searchWords x ys =
    (match (List.range ys.length).find? (fun k => decide (ys[k]? = some x)) with
      | some k => .hit (k + 1)
      | none => .gap (ys.countP fun y => wordLt y x)) := by
  unfold searchWords
  rw [finRange_bind_coe]
  congr

section Search

variable {K : KeyData} {P : GParams} {b : ExtBranch K}

lemma mem_sortedEntries {i : ℕ} {L : Finset (Fin K.n)} {v : Fin K.n} :
    v ∈ sortedEntries (P := P) b i L ↔ v ∈ L := by
  unfold sortedEntries
  rw [List.mem_mergeSort, Finset.mem_toList]

lemma search_wd (hP : P.Pos) (hb : b ∈ extBranches K P) {i : ℕ} {u v : Fin K.n}
    {L : Finset (Fin K.n)} (hL : L ⊆ ball P b (16 * 4 ^ i) u) (hv : v ∈ ball P b (16 * 4 ^ i) u) :
    (v ∈ L → ∃ k, searchWords (wd (P := P) b i v) ((sortedEntries (P := P) b i L).map (wd (P := P) b i))
        = .hit k ∧ (sortedEntries (P := P) b i L)[k - 1]? = some v) ∧
    (v ∉ L → ∃ g, searchWords (wd (P := P) b i v) ((sortedEntries (P := P) b i L).map (wd (P := P) b i))
        = .gap g) := by
  set S := sortedEntries (P := P) b i L
  have key : ∀ k : ℕ, (S.map (wd (P := P) b i))[k]? = some (wd (P := P) b i v) → S[k]? = some v := by
    intro k hk
    rw [List.getElem?_map] at hk
    cases hs : S[k]? with
    | none => rw [hs] at hk; cases hk
    | some x =>
      rw [hs] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      have hx : x ∈ L := mem_sortedEntries.1 (List.mem_of_getElem? hs)
      have := (cmp_wd hP hb (hL hx) hv).1
      rw [hk, cmpWords_self] at this
      rw [this.1 rfl]
  rw [searchWords_range]
  constructor
  · intro hvL
    rcases hf : List.find? (fun k => decide ((S.map (wd (P := P) b i))[k]? = some (wd (P := P) b i v)))
        (List.range (S.map (wd (P := P) b i)).length) with _ | k
    · exfalso
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem (mem_sortedEntries.2 hvL : v ∈ S)
      have := List.find?_eq_none.1 hf k (List.mem_range.2 (by simpa using hk))
      simp only [decide_eq_true_eq, List.getElem?_map] at this
      rw [List.getElem?_eq_getElem hk, hkv] at this
      exact this rfl
    · refine ⟨k + 1, rfl, ?_⟩
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      simpa using key k this
  · intro hvL
    rcases hf : List.find? (fun k => decide ((S.map (wd (P := P) b i))[k]? = some (wd (P := P) b i v)))
        (List.range (S.map (wd (P := P) b i)).length) with _ | k
    · exact ⟨_, rfl⟩
    · exfalso
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      exact hvL (mem_sortedEntries.1 (List.mem_of_getElem? (key k this)))

end Search


lemma firstLarger_eq' : CmpRes.firstLarger .eq = false := rfl

/-! ### Evaluation of operands -/

section Eval

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {r : ORec K P} {p : Fin K.n × Fin K.n}

lemma evalS_at {hm : Side × ℕ} {x : Fin K.n} (hx : homeTask r p hm = some x) {i : ℕ}
    (hi : i < P.h) :
    evalS r p hm (.sel i) = some (if (r ⟨i, hi⟩ x).sel = true then 1 else 0) ∧
    evalS r p hm (.ownNone i) = some (if (r ⟨i, hi⟩ x).own = none then 1 else 0) ∧
    evalS r p hm (.thrNone i) = some (if (r ⟨i, hi⟩ x).thr = none then 1 else 0) ∧
    evalS r p hm (.len i) = some (r ⟨i, hi⟩ x).lst.card := by
  simp [evalS, hx, hi]

lemma evalOp_at {hm : Side × ℕ} {x : Fin K.n} (hx : homeTask r p hm = some x) {i : ℕ}
    (hi : i < P.h) :
    evalOp b r p ⟨some hm, .self i⟩ = some (wd (P := P) b i x) ∧
    evalOp b r p ⟨some hm, .own i⟩ = (r ⟨i, hi⟩ x).own.map (wd (P := P) b i) ∧
    evalOp b r p ⟨some hm, .wit i⟩ = (r ⟨i, hi⟩ x).wit.map (wd (P := P) b i) ∧
    evalOp b r p ⟨some hm, .thr i⟩ = (r ⟨i, hi⟩ x).thr.map (wd (P := P) b i) ∧
    (∀ k, evalOp b r p ⟨some hm, .entry i k⟩ =
      ((sortedEntries (P := P) b i (r ⟨i, hi⟩ x).lst)[k - 1]?).map (wd (P := P) b i)) ∧
    evalOp b r p ⟨some hm, .origO i⟩ = (r ⟨i, hi⟩ x).own.bind (fun w =>
      (r ⟨i, hi⟩ x).ctO.map fun c => wdP (P := P) b i (namedOrigin c (w, x))) ∧
    (∀ k, evalOp b r p ⟨some hm, .origL i k⟩ =
      ((sortedEntries (P := P) b i (r ⟨i, hi⟩ x).lst)[k - 1]?).bind fun v =>
        ((r ⟨i, hi⟩ x).ctL v).map fun c => wdP (P := P) b i (namedOrigin c (x, v))) ∧
    evalOp b r p ⟨some hm, .origW i⟩ = (r ⟨i, hi⟩ x).wit.bind (fun y =>
      (r ⟨i, hi⟩ x).ctW.map fun c => wdP (P := P) b i (namedOrigin c (x, y))) := by
  refine ⟨?_, ?_, ?_, ?_, fun k => ?_, ?_, fun k => ?_, ?_⟩ <;> simp [evalOp, hx, hi]

lemma evalOp_keyB {hm : Side × ℕ} {x : Fin K.n} (hx : homeTask r p hm = some x) :
    evalOp b r p ⟨some hm, .keyB⟩ = some (natBits K.D (κb b x).toNat) := by
  simp [evalOp, hx]

lemma evalOp_pos (i : ℕ) : evalOp b r p ⟨none, .pos i⟩ = some (wdP (P := P) b i p) := by
  simp [evalOp]

end Eval


section Level

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {r : ORec K P} {p : Fin K.n × Fin K.n}

open Enc8ScanRec Enc8ScanI Enc8ScanCommon

lemma Z3_iff {i : Fin P.h} {u v : Fin K.n} :
    (∀ c ∈ claims r i, c.2.2 = (u, v) → ∀ o, claimOrigin r i c = some o → ordP P b i o ≤ ordP P b i p) ↔
    (((r i v).own = some u → ∀ ce, (r i v).ctO = some ce →
        ordP P b i (namedOrigin ce (u, v)) ≤ ordP P b i p) ∧
      (v ∈ (r i u).lst → ∀ ce, (r i u).ctL v = some ce →
        ordP P b i (namedOrigin ce (u, v)) ≤ ordP P b i p) ∧
      ((r i u).wit = some v → ∀ ce, (r i u).ctW = some ce →
        ordP P b i (namedOrigin ce (u, v)) ≤ ordP P b i p)) := by
  constructor
  · intro h
    refine ⟨fun h1 ce hce => ?_, fun h1 ce hce => ?_, fun h1 ce hce => ?_⟩
    · exact h (.own, v, (u, v)) (mem_claims.2 (Or.inl ⟨rfl, h1, rfl⟩)) rfl _
        (by simp [claimOrigin, certSlot, hce])
    · exact h (.list, u, (u, v)) (mem_claims.2 (Or.inr (Or.inl ⟨rfl, rfl, h1⟩))) rfl _
        (by simp [claimOrigin, certSlot, hce])
    · exact h (.wit, u, (u, v)) (mem_claims.2 (Or.inr (Or.inr ⟨rfl, rfl, h1⟩))) rfl _
        (by simp [claimOrigin, certSlot, hce])
  · rintro ⟨h1, h2, h3⟩ ⟨k, x, y, z⟩ hc he o ho
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [mem_claims] at hc
    simp only [claimOrigin, certSlot] at ho
    rcases hc with ⟨hk, h, hz⟩ | ⟨hk, hz, h⟩ | ⟨hk, hz, h⟩ <;> (try simp only at hk h hz) <;> subst hk hz
    · simp only [Option.map_eq_some_iff] at ho
      obtain ⟨ce, hce, rfl⟩ := ho
      exact h1 h ce hce
    · simp only [Option.map_eq_some_iff] at ho
      obtain ⟨ce, hce, rfl⟩ := ho
      exact h2 h ce hce
    · simp only [Option.map_eq_some_iff] at ho
      obtain ⟨ce, hce, rfl⟩ := ho
      exact h3 h ce hce

set_option maxHeartbeats 10000000 in
open Classical in
lemma run_level (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) (hp : p ∈ G0 P b)
    (hr : r ∈ recs (P := P) b) {i : ℕ} (hi : i < P.h) {q : Fin K.n × Fin K.n}
    (hq : (genPath r p)[i]? = some q) (cont : Prog) :
    run b r p (levelProg i cont) =
      if ZOK b r p ⟨i, hi⟩ q then
        (match genStep r i q with
         | none => some false
         | some _ => run b r p cont)
      else some true := by
  have hK0 : ∀ e ∈ K.arcs, e.1 ≠ e.2 := hK.2.2.2
  simp only [recs, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  obtain ⟨hI, hD, -⟩ := hr
  obtain ⟨htl, hhd⟩ := genPath_tl_hd hb hK0 hD hp i q hq
  obtain ⟨hp1, hp2, hvB'⟩ := origin_near hb hK hI hD hp hq
  obtain ⟨u, v⟩ := q
  simp only at htl hhd hp1 hp2 hvB'
  have hu : homeTask r p (.tl, i) = some u := htl
  have hv : homeTask r p (.hd, i) = some v := hhd
  obtain ⟨eS1, -, eS3, -⟩ := evalS_at (r := r) hu hi
  obtain ⟨-, eS2, -, -⟩ := evalS_at (r := r) hv hi
  obtain ⟨eu_self, -, eu_wit, eu_thr, -, -, eu_origL, eu_origW⟩ := evalOp_at (b := b) hu hi
  obtain ⟨ev_self, ev_own, -, -, -, ev_origO, -, -⟩ := evalOp_at (b := b) hv hi
  have epos := evalOp_pos (b := b) (r := r) (p := p) i
  -- balls
  set B := ball P b (16 * 4 ^ i) u with hB
  have huB : u ∈ B := mem_ball_self _ _
  have hvB : v ∈ B := mem_ball_mono hvB' (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega)
  have hp1B : p.1 ∈ B := mem_ball_mono hp1 (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega)
  have hp2B : p.2 ∈ B := mem_ball_mono hp2 (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega)
  have hownB : ∀ w, (r ⟨i, hi⟩ v).own = some w → w ∈ B := fun w hw =>
    mem_ball_trans hvB' ((hI ⟨i, hi⟩ v).1 w hw) (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega)
  have hlstB : (r ⟨i, hi⟩ u).lst ⊆ B := fun x hx =>
    mem_ball_mono ((hI ⟨i, hi⟩ u).2.1 hx) (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega)
  have hthrB : ∀ x, (r ⟨i, hi⟩ u).thr = some x → x ∈ B := fun x hx =>
    mem_ball_mono ((hI ⟨i, hi⟩ u).2.2.2.1 x hx) (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega)
  have hwitB : ∀ y, (r ⟨i, hi⟩ u).wit = some y → y ∈ B := fun y hy =>
    mem_ball_mono ((hI ⟨i, hi⟩ u).2.2.2.2.1 y hy) (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega)
  have horigB : ∀ ce, CertOK b r i ce (u, v) →
      (namedOrigin ce (u, v)).1 ∈ B ∧ (namedOrigin ce (u, v)).2 ∈ B := by
    intro ce hce
    have h1 := cert_path hce i le_rfl
    have h2 : certAt ce (u, v) i = (u, v) := by simp [certAt]
    rw [h2] at h1
    obtain ⟨a1, a2, -⟩ := origin_near hb hK hI hD hce.2.1 h1
    exact ⟨mem_ball_mono a1 (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega),
      mem_ball_mono a2 (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow i 4 (by norm_num); omega)⟩
  -- direct checks
  obtain ⟨-, -, hD2, hD3a, hD3b, hD3c, -, -, -, hD5, -⟩ := hD ⟨i, hi⟩ u
  obtain ⟨-, -, -, -, -, -, -, -, -, hD5v, -⟩ := hD ⟨i, hi⟩ v
  have hce_own : ∀ w, (r ⟨i, hi⟩ v).own = some w →
      ∃ ce, (r ⟨i, hi⟩ v).ctO = some ce ∧ CertOK b r i ce (w, v) := by
    intro w hw
    obtain ⟨ce, h1, h2⟩ := hD5v (.own, v, (w, v)) (mem_claims.2 (Or.inl ⟨rfl, hw, rfl⟩)) rfl
    exact ⟨ce, h1, h2⟩
  have hce_lst : v ∈ (r ⟨i, hi⟩ u).lst →
      ∃ ce, (r ⟨i, hi⟩ u).ctL v = some ce ∧ CertOK b r i ce (u, v) := by
    intro hw
    obtain ⟨ce, h1, h2⟩ := hD5 (.list, u, (u, v)) (mem_claims.2 (Or.inr (Or.inl ⟨rfl, rfl, hw⟩))) rfl
    exact ⟨ce, h1, h2⟩
  have hce_wit : ∀ y, (r ⟨i, hi⟩ u).wit = some y →
      ∃ ce, (r ⟨i, hi⟩ u).ctW = some ce ∧ CertOK b r i ce (u, y) := by
    intro y hw
    obtain ⟨ce, h1, h2⟩ := hD5 (.wit, u, (u, y)) (mem_claims.2 (Or.inr (Or.inr ⟨rfl, rfl, hw⟩))) rfl
    exact ⟨ce, h1, h2⟩
  have hZ : ZOK b r p ⟨i, hi⟩ (u, v) ↔
      ((r ⟨i, hi⟩ u).sel = true → (r ⟨i, hi⟩ v).own ≠ none) ∧
      ((r ⟨i, hi⟩ u).sel = false → v ∉ (r ⟨i, hi⟩ u).lst →
        (r ⟨i, hi⟩ u).thr ≠ none ∧ (r ⟨i, hi⟩ v).own ≠ none ∧
        ((r ⟨i, hi⟩ v).own = (r ⟨i, hi⟩ u).thr →
          ∃ y, (r ⟨i, hi⟩ u).wit = some y ∧ ordT P b i y ≤ ordT P b i v)) ∧
      (((r ⟨i, hi⟩ v).own = some u → ∀ ce, (r ⟨i, hi⟩ v).ctO = some ce →
          ordP P b i (namedOrigin ce (u, v)) ≤ ordP P b i p) ∧
        (v ∈ (r ⟨i, hi⟩ u).lst → ∀ ce, (r ⟨i, hi⟩ u).ctL v = some ce →
          ordP P b i (namedOrigin ce (u, v)) ≤ ordP P b i p) ∧
        ((r ⟨i, hi⟩ u).wit = some v → ∀ ce, (r ⟨i, hi⟩ u).ctW = some ce →
          ordP P b i (namedOrigin ce (u, v)) ≤ ordP P b i p)) := by
    unfold ZOK
    rw [Z3_iff]
  have hG := genStep_iff r hi u v
  by_cases hs : (r ⟨i, hi⟩ u).sel = true
  · have hl := hD2 hs
    have ht := hD3b hs
    have hw : (r ⟨i, hi⟩ u).wit = none := by
      have := hD3a; rw [ht] at this; simpa using this.symm
    cases ho : (r ⟨i, hi⟩ v).own with
    | none =>
      simp [levelProg, optStep, run, eS1, eS2, hs, ho, cmpWords_self, firstLarger_eq']
      intro hz; exact absurd ho ((hZ.1 hz).1 hs)
    | some w =>
      have hc3 := cmp_wd hP hb (hownB w ho) huB
      by_cases hwu : w = u
      · subst hwu
        obtain ⟨ce, hce, hcok⟩ := hce_own w ho
        have h8 := cmp_wdP hP hb (horigB ce hcok).1 (horigB ce hcok).2 hp1B hp2B
        simp [levelProg, optStep, run, eS1, eS2, hs, ho, ev_own, eu_self, cmpWords_self, ev_origO, hce, epos, h8, cmpWords_self, firstLarger_eq']
        have hgs : genStep r i (w, v) = none := by unfold genStep; simp [hi, hs, ho]
        rw [hgs]
        by_cases hC : ordP P b i p < ordP P b i (namedOrigin ce (w, v))
        · simp only [hC, ite_true, run]
          rw [if_neg]
          intro hz; have := (hZ.1 hz).2.2.1 ho ce hce; omega
        · simp only [hC, ite_false, run]
          rw [if_pos]
          rw [hZ]
          simp only [hs, ho, hl, hw, hce, ne_eq, reduceCtorEq, not_false_eq_true, imp_self,
            Bool.true_eq_false, IsEmpty.forall_iff, true_and, Option.some.injEq, forall_eq',
            Finset.notMem_empty, and_true]
          omega
      · simp [levelProg, optStep, run, eS1, eS2, hs, ho, ev_own, eu_self, hc3.1, hwu, Ne.symm hwu, cmpWords_self, firstLarger_eq']
        have hgs : genStep r i (u, v) = some (u, w) := by unfold genStep; simp [hi, hs, ho, hwu, Ne.symm hwu]
        rw [hgs]
        simp only
        rw [if_pos]
        rw [hZ]
        simp [hs, ho, hl, hw, hwu, Ne.symm hwu]
  · have hsf : (r ⟨i, hi⟩ u).sel = false := by simpa using hs
    obtain ⟨hsrch1, hsrch2⟩ := search_wd hP hb hlstB hvB
    by_cases hvl : v ∈ (r ⟨i, hi⟩ u).lst
    · obtain ⟨k, hk, hkv⟩ := hsrch1 hvl
      obtain ⟨ceL, hceL, hcokL⟩ := hce_lst hvl
      have h8l := cmp_wdP hP hb (horigB ceL hcokL).1 (horigB ceL hcokL).2 hp1B hp2B
      have hgs : genStep r i (u, v) = none := by unfold genStep; simp [hi, hsf, hvl]
      rw [hgs]
      cases ht : (r ⟨i, hi⟩ u).thr with
      | none =>
        have hw : (r ⟨i, hi⟩ u).wit = none := by
          have := hD3a; rw [ht] at this; simpa using this.symm
        cases ho : (r ⟨i, hi⟩ v).own with
        | none =>
          simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hk, eu_origL, hkv, hceL, epos, h8l, cmpWords_self, firstLarger_eq']
          rw [hZ]
          simp [hsf, ho, ht, hw, hvl, hceL, run]
          (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
        | some w =>
          have hc3 := cmp_wd hP hb (hownB w ho) huB
          by_cases hwu : w = u
          · subst hwu
            obtain ⟨ce, hce, hcok⟩ := hce_own w ho
            have h8 := cmp_wdP hP hb (horigB ce hcok).1 (horigB ce hcok).2 hp1B hp2B
            simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hk, eu_origL, hkv, hceL, epos, h8l, ev_own, eu_self, cmpWords_self, ev_origO, hce, h8, cmpWords_self, firstLarger_eq']
            rw [hZ]
            simp [hsf, ho, ht, hw, hvl, hceL, hce, run]
            (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
          · simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hk, eu_origL, hkv, hceL, epos, h8l, ev_own, eu_self, hc3.1, hwu, Ne.symm hwu, cmpWords_self, firstLarger_eq']
            rw [hZ]
            simp [hsf, ho, ht, hw, hvl, hceL, hwu, Ne.symm hwu, run]
            (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
      | some x =>
        obtain ⟨y, hw⟩ : ∃ y, (r ⟨i, hi⟩ u).wit = some y := by
          have := hD3a; rw [ht] at this; exact Option.isSome_iff_exists.1 this.symm
        have hyv : y ≠ v := fun e => hD3c y hw (e ▸ hvl)
        have hc6 := cmp_wd hP hb (hwitB y hw) hvB
        cases ho : (r ⟨i, hi⟩ v).own with
        | none =>
          simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hk, eu_origL, hkv, hceL, epos, h8l, eu_wit, hc6.1, hyv, Ne.symm hyv, cmpWords_self, firstLarger_eq']
          rw [hZ]
          simp [hsf, ho, ht, hw, hvl, hceL, hyv, Ne.symm hyv, run]
          (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
        | some w =>
          have hc3 := cmp_wd hP hb (hownB w ho) huB
          by_cases hwu : w = u
          · subst hwu
            obtain ⟨ce, hce, hcok⟩ := hce_own w ho
            have h8 := cmp_wdP hP hb (horigB ce hcok).1 (horigB ce hcok).2 hp1B hp2B
            simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hk, eu_origL, hkv, hceL, epos, h8l, ev_own, eu_self, cmpWords_self, ev_origO, hce, h8, eu_wit, hc6.1, hyv, Ne.symm hyv, cmpWords_self, firstLarger_eq']
            rw [hZ]
            simp [hsf, ho, ht, hw, hvl, hceL, hce, hyv, Ne.symm hyv, run]
            (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
          · simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hk, eu_origL, hkv, hceL, epos, h8l, ev_own, eu_self, hc3.1, hwu, Ne.symm hwu, eu_wit, hc6.1, hyv, Ne.symm hyv, cmpWords_self, firstLarger_eq']
            rw [hZ]
            simp [hsf, ho, ht, hw, hvl, hceL, hwu, Ne.symm hwu, hyv, Ne.symm hyv, run]
            (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
    · obtain ⟨g, hg⟩ := hsrch2 hvl
      cases ht : (r ⟨i, hi⟩ u).thr with
      | none =>
        have hw : (r ⟨i, hi⟩ u).wit = none := by
          have := hD3a; rw [ht] at this; simpa using this.symm
        have hgs : genStep r i (u, v) = none := by unfold genStep; simp [hi, hsf, hvl, ht]
        rw [hgs]
        cases ho : (r ⟨i, hi⟩ v).own with
        | none =>
          simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, cmpWords_self, firstLarger_eq']
          rw [hZ]
          simp [hsf, ho, ht, hw, hvl, run]
          (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
        | some w =>
          have hc3 := cmp_wd hP hb (hownB w ho) huB
          by_cases hwu : w = u
          · have e := hwu.symm; subst e
            obtain ⟨ce, hce, hcok⟩ := hce_own u ho
            have h8 := cmp_wdP hP hb (horigB ce hcok).1 (horigB ce hcok).2 hp1B hp2B
            simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, cmpWords_self, ev_origO, hce, h8, cmpWords_self, firstLarger_eq']
            rw [hZ]
            simp [hsf, ho, ht, hw, hvl, run, hce]
            (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
          · simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc3.1, hwu, Ne.symm hwu, cmpWords_self, firstLarger_eq']
            rw [hZ]
            simp [hsf, ho, ht, hw, hvl, run, hwu, Ne.symm hwu]
            (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
      | some x =>
        obtain ⟨y, hw⟩ : ∃ y, (r ⟨i, hi⟩ u).wit = some y := by
          have := hD3a; rw [ht] at this; exact Option.isSome_iff_exists.1 this.symm
        have hc6 := cmp_wd hP hb (hwitB y hw) hvB
        by_cases hyv : y = v
        · have e := hyv.symm; subst e
          obtain ⟨ceW, hceW, hcokW⟩ := hce_wit v hw
          have h8w := cmp_wdP hP hb (horigB ceW hcokW).1 (horigB ceW hcokW).2 hp1B hp2B
          cases ho : (r ⟨i, hi⟩ v).own with
          | none =>
            have hgs : genStep r i (u, v) = none := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hceW]
            rw [hgs]
            simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hceW, h8w, cmpWords_self, firstLarger_eq']
            rw [hZ]
            simp [hsf, ho, ht, hw, hvl, run, hceW]
            (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
          | some w =>
            have hc3 := cmp_wd hP hb (hownB w ho) huB
            have hc7 := cmp_wd hP hb (hthrB x ht) (hownB w ho)
            by_cases hwu : w = u
            · have e := hwu.symm; subst e
              obtain ⟨ce, hce, hcok⟩ := hce_own u ho
              have h8 := cmp_wdP hP hb (horigB ce hcok).1 (horigB ce hcok).2 hp1B hp2B
              by_cases hxw : x = u
              · have e := hxw.symm; subst e
                have hgs : genStep r i (u, v) = none := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hce, hceW]
                rw [hgs]
                simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hc7.1, cmpWords_self, ev_origO, hce, h8, hceW, h8w, cmpWords_self, firstLarger_eq']
                rw [hZ]
                simp [hsf, ho, ht, hw, hvl, run, hce, hceW]
                (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
              · have hgs : genStep r i (u, v) = some (x, u) := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hce, hceW, hxw, Ne.symm hxw]
                rw [hgs]
                simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hc7.1, cmpWords_self, ev_origO, hce, h8, hceW, h8w, hxw, Ne.symm hxw, cmpWords_self, firstLarger_eq']
                rw [hZ]
                simp [hsf, ho, ht, hw, hvl, run, hce, hceW, hxw, Ne.symm hxw]
                (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
            · by_cases hxw : x = w
              · have e := hxw.symm; subst e
                have hgs : genStep r i (u, v) = none := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hwu, Ne.symm hwu, hceW]
                rw [hgs]
                simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hc7.1, hc3.1, hwu, Ne.symm hwu, hceW, h8w, cmpWords_self, firstLarger_eq']
                rw [hZ]
                simp [hsf, ho, ht, hw, hvl, run, hwu, Ne.symm hwu, hceW]
                (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
              · have hgs : genStep r i (u, v) = some (x, w) := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hwu, Ne.symm hwu, hceW, hxw, Ne.symm hxw]
                rw [hgs]
                simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hc7.1, hc3.1, hwu, Ne.symm hwu, hceW, h8w, hxw, Ne.symm hxw, cmpWords_self, firstLarger_eq']
                rw [hZ]
                simp [hsf, ho, ht, hw, hvl, run, hwu, Ne.symm hwu, hceW, hxw, Ne.symm hxw]
                (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
        · cases ho : (r ⟨i, hi⟩ v).own with
          | none =>
            have hgs : genStep r i (u, v) = none := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hyv, Ne.symm hyv]
            rw [hgs]
            simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hyv, Ne.symm hyv, cmpWords_self, firstLarger_eq']
            rw [hZ]
            simp [hsf, ho, ht, hw, hvl, run, hyv, Ne.symm hyv]
            (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
          | some w =>
            have hc3 := cmp_wd hP hb (hownB w ho) huB
            have hc7 := cmp_wd hP hb (hthrB x ht) (hownB w ho)
            by_cases hwu : w = u
            · have e := hwu.symm; subst e
              obtain ⟨ce, hce, hcok⟩ := hce_own u ho
              have h8 := cmp_wdP hP hb (horigB ce hcok).1 (horigB ce hcok).2 hp1B hp2B
              by_cases hxw : x = u
              · have e := hxw.symm; subst e
                have hgs : genStep r i (u, v) = none := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hce, hyv, Ne.symm hyv]
                rw [hgs]
                simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hc7.1, cmpWords_self, ev_origO, hce, h8, hyv, Ne.symm hyv, cmpWords_self, firstLarger_eq']
                rw [hZ]
                simp [hsf, ho, ht, hw, hvl, run, hce, hyv, Ne.symm hyv]
                (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
              · have hgs : genStep r i (u, v) = some (x, u) := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hce, hyv, Ne.symm hyv, hxw, Ne.symm hxw]
                rw [hgs]
                simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hc7.1, cmpWords_self, ev_origO, hce, h8, hyv, Ne.symm hyv, hxw, Ne.symm hxw, cmpWords_self, firstLarger_eq']
                rw [hZ]
                simp [hsf, ho, ht, hw, hvl, run, hce, hyv, Ne.symm hyv, hxw, Ne.symm hxw]
                (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
            · by_cases hxw : x = w
              · have e := hxw.symm; subst e
                have hgs : genStep r i (u, v) = none := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hwu, Ne.symm hwu, hyv, Ne.symm hyv]
                rw [hgs]
                simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hc7.1, hc3.1, hwu, Ne.symm hwu, hyv, Ne.symm hyv, cmpWords_self, firstLarger_eq']
                rw [hZ]
                simp [hsf, ho, ht, hw, hvl, run, hwu, Ne.symm hwu, hyv, Ne.symm hyv]
                (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))
              · have hgs : genStep r i (u, v) = some (x, w) := by unfold genStep; simp [hi, hsf, hvl, ht, ho, hwu, Ne.symm hwu, hyv, Ne.symm hyv, hxw, Ne.symm hxw]
                rw [hgs]
                simp [levelProg, optStep, run, eS1, eS2, eS3, hsf, ho, ht, hw, ev_self, hu, hi, hg, epos, ev_own, eu_self, eu_wit, eu_thr, eu_origW, hc6.1, hc6.2, hc7.1, hc3.1, hwu, Ne.symm hwu, hyv, Ne.symm hyv, hxw, Ne.symm hxw, cmpWords_self, firstLarger_eq']
                rw [hZ]
                simp [hsf, ho, ht, hw, hvl, run, hwu, Ne.symm hwu, hyv, Ne.symm hyv, hxw, Ne.symm hxw]
                (try (split_ifs <;> (try simp only [run]) <;> first | rfl | (exfalso; omega)))

end Level

end PaperII.Batch8.G.Enc8CheckProg
