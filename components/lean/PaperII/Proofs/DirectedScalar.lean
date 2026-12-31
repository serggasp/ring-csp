/-
Paper II, thm:directed: the scalar identities `DirScalar pr` (one per property), which give
`ThmDirectedR` by `thmDirectedR_of_scalar` (Directed.lean).

Informal proof: main.tex, proof of thm:directed, parts (i)–(v). The counts of maps `U → [q]` that
increase along the arcs of `H[U]` are the order polynomials `Σ_j C(q,j) N_j(U)`; their values at
`-1` are the alternating sums `F(U)` of the proof of lem:reciprocity (Reciprocity.lean), at `0` and
`1` they are `1[U = ∅]` and `1`.
-/
import PaperII.Proofs.Directed
import PaperII.Proofs.Reciprocity

namespace PaperII.Batch2.DirectedScalar

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Proofs.Reciprocity Finset
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Order polynomials on a vertex set `U` -/

section count

variable {V : Type} [Fintype V] (D : Digraph V)

/-- `a : U → Fin q` increases (strictly or weakly) along every arc of `D[U]`. -/
def Mono (s : Bool) (U : Finset V) {q : ℕ} (a : U → Fin q) : Prop :=
  ∀ u v : U, D.Adj u v → rel s (a u) (a v)

/-- The number of such maps. -/
def cntAll (s : Bool) (U : Finset V) (q : ℕ) : ℕ :=
  (univ.filter (fun a : U → Fin q => Mono D s U a)).card

lemma rel_emb (s : Bool) {j q : ℕ} (e : Fin j ↪o Fin q) (x y : Fin j) :
    rel s (e x) (e y) ↔ rel s x y := by
  cases s <;> simp [rel]

lemma fiber_card' (s : Bool) (U : Finset V) {q : ℕ} (J : Finset (Fin q)) :
    (univ.filter (fun a : U → Fin q => Mono D s U a ∧ univ.image a = J)).card =
      cnt D s U J.card := by
  set e := J.orderEmbOfFin rfl
  unfold cnt
  symm
  refine Finset.card_bij (fun b _ => fun x => e (b x)) ?_ ?_ ?_
  · intro b hb
    replace hb := (Finset.mem_filter.1 hb).2
    unfold Valid at hb
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun u v huv => (rel_emb s e _ _).2 (hb.2 u v huv), ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; exact J.orderEmbOfFin_mem rfl _
    · intro hy
      have : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨i, rfl⟩ := this
      obtain ⟨x, rfl⟩ := hb.1 i
      exact ⟨x, rfl⟩
  · intro b₁ _ b₂ _ h
    funext x
    exact e.injective (congrFun h x)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hmem : ∀ x, a x ∈ Set.range e := by
      intro x; rw [Finset.range_orderEmbOfFin, ← ha.2]; simp
    choose b hb using hmem
    refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, funext hb⟩
    refine ⟨fun i => ?_, fun u v huv => ?_⟩
    · have : e i ∈ (univ.image a : Finset (Fin q)) := by
        rw [ha.2]; exact J.orderEmbOfFin_mem rfl _
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
      obtain ⟨x, hx⟩ := this
      exact ⟨x, e.injective (by rw [hb x, hx])⟩
    · have := ha.1 u v huv
      rw [← hb u, ← hb v] at this
      exact (rel_emb s e _ _).1 this

/-- The order polynomial at `q ≥ 0`: `Σ_j C(q,j) N_j(U)`. -/
theorem cntAll_eq (s : Bool) (U : Finset V) (q : ℕ) :
    (cntAll D s U q : ℚ) = ∑ j ∈ range (U.card + 1), (q.choose j : ℚ) * cnt D s U j := by
  have h1 : cntAll D s U q = ∑ J : Finset (Fin q), cnt D s U J.card := by
    unfold cntAll
    rw [Finset.card_eq_sum_card_fiberwise (f := fun a : U → Fin q => univ.image a)
      (t := (univ : Finset (Finset (Fin q)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← fiber_card' D s U J, Finset.filter_filter]
  have h2 : (∑ J : Finset (Fin q), (cnt D s U J.card : ℚ))
      = ∑ j ∈ range (q + 1), (q.choose j : ℚ) * cnt D s U j := by
    rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (f := fun j => (cnt D s U j : ℚ))]
    simp [nsmul_eq_mul]
  rw [h1, Nat.cast_sum, h2]
  have key : ∀ N, q ≤ N → U.card ≤ N →
      ∑ j ∈ range (N + 1), (q.choose j : ℚ) * cnt D s U j
        = ∑ j ∈ range (q + 1), (q.choose j : ℚ) * cnt D s U j ∧
      ∑ j ∈ range (N + 1), (q.choose j : ℚ) * cnt D s U j
        = ∑ j ∈ range (U.card + 1), (q.choose j : ℚ) * cnt D s U j := by
    intro N hq hn
    constructor
    · symm
      apply Finset.sum_subset
      · intro j; simp only [Finset.mem_range]; omega
      · intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · symm
      apply Finset.sum_subset
      · intro j; simp only [Finset.mem_range]; omega
      · intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        rw [cnt_eq_zero D s U (by omega)]; simp
  obtain ⟨k1, k2⟩ := key (q + U.card) (by omega) (by omega)
  rw [← k1, k2]

/-- The order polynomial as a polynomial. -/
def ordPoly (s : Bool) (U : Finset V) : Polynomial ℚ :=
  ∑ j ∈ range (U.card + 1),
    Polynomial.C ((cnt D s U j : ℚ) / (j.factorial : ℚ)) * descPochhammer ℚ j

lemma ordPoly_degree (s : Bool) (U : Finset V) : (ordPoly D s U).natDegree ≤ U.card := by
  unfold ordPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  simp only [Finset.mem_range] at hj; omega

lemma eval_term (j : ℕ) (x : ℚ) (c : ℚ) :
    (Polynomial.C (c / (j.factorial : ℚ)) * descPochhammer ℚ j).eval x =
      c * ((descPochhammer ℚ j).eval x / j.factorial) := by
  rw [Polynomial.eval_mul, Polynomial.eval_C]; ring

lemma ordPoly_nat (s : Bool) (U : Finset V) (q : ℕ) :
    (ordPoly D s U).eval (q : ℚ) = cntAll D s U q := by
  rw [cntAll_eq]
  unfold ordPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_term, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma desc_neg_one (j : ℕ) : (descPochhammer ℚ j).eval (-1) = (-1) ^ j * j.factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_eval, ih, Nat.factorial_succ, pow_succ]
    push_cast; ring

lemma ordPoly_neg_one (s : Bool) (U : Finset V) :
    (ordPoly D s U).eval (-1) = (F D s U : ℚ) := by
  unfold ordPoly F
  rw [Polynomial.eval_finsetSum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_term, desc_neg_one]
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma ordPoly_zero (s : Bool) (U : Finset V) :
    (ordPoly D s U).eval 0 = if U = ∅ then 1 else 0 := by
  have := ordPoly_nat D s U 0
  push_cast at this
  rw [this, cntAll_eq]
  rw [Finset.sum_eq_single 0]
  · rw [cnt_zero]; split_ifs <;> simp
  · intro j _ hj; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro h; simp at h

end count

/-! ## Lagrange extrapolation is exact for polynomials of small degree -/

lemma lag_exact (s : Finset ℕ) (P : Polynomial ℚ) (hP : P.natDegree < s.card) (x : ℚ) :
    P.eval x = ∑ j ∈ s, lagAt s j x * P.eval (j : ℚ) := by
  have hinj : Set.InjOn (fun k : ℕ => (k : ℚ)) (s : Set ℕ) :=
    fun a _ b _ h => by simpa using h
  have hdeg : P.degree < s.card := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast hP
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rfl

/-! ## Coordinates of the added variables -/

section coord

open PaperII.Batch2.DirectedProof PaperII.Batch2.Comp

variable {t : ℕ} (Dd : DirData t)

/-- Offsets of `⊤_H`, `α_v`, `β_v`, `γ^-_v`, `γ^+_v`, `e₁`, `e₂`. -/
def oT : Fin (4 * Dd.nH + 3) := ⟨0, by omega⟩
def oA (v : Fin Dd.nH) : Fin (4 * Dd.nH + 3) := ⟨1 + v, by have := v.isLt; omega⟩
def oB (v : Fin Dd.nH) : Fin (4 * Dd.nH + 3) := ⟨1 + Dd.nH + v, by have := v.isLt; omega⟩
def oGm (v : Fin Dd.nH) : Fin (4 * Dd.nH + 3) := ⟨1 + 2 * Dd.nH + v, by have := v.isLt; omega⟩
def oGp (v : Fin Dd.nH) : Fin (4 * Dd.nH + 3) := ⟨1 + 3 * Dd.nH + v, by have := v.isLt; omega⟩
def oE1 : Fin (4 * Dd.nH + 3) := ⟨4 * Dd.nH + 1, by omega⟩
def oE2 : Fin (4 * Dd.nH + 3) := ⟨4 * Dd.nH + 2, by omega⟩

lemma o_cases (o : Fin (4 * Dd.nH + 3)) : o = oT Dd ∨ (∃ v, o = oA Dd v) ∨ (∃ v, o = oB Dd v) ∨
    (∃ v, o = oGm Dd v) ∨ (∃ v, o = oGp Dd v) ∨ o = oE1 Dd ∨ o = oE2 Dd := by
  obtain ⟨o, ho⟩ := o
  by_cases h0 : o = 0
  · left; subst h0; rfl
  by_cases h1 : o ≤ Dd.nH
  · right; left; exact ⟨⟨o - 1, by omega⟩, Fin.ext (by simp [oA]; omega)⟩
  by_cases h2 : o ≤ 2 * Dd.nH
  · right; right; left; exact ⟨⟨o - 1 - Dd.nH, by omega⟩, Fin.ext (by simp [oB]; omega)⟩
  by_cases h3 : o ≤ 3 * Dd.nH
  · right; right; right; left
    exact ⟨⟨o - 1 - 2 * Dd.nH, by omega⟩, Fin.ext (by simp [oGm]; omega)⟩
  by_cases h4 : o ≤ 4 * Dd.nH
  · right; right; right; right; left
    exact ⟨⟨o - 1 - 3 * Dd.nH, by omega⟩, Fin.ext (by simp [oGp]; omega)⟩
  by_cases h5 : o = 4 * Dd.nH + 1
  · right; right; right; right; right; left; exact Fin.ext (by simp [oE1]; omega)
  · right; right; right; right; right; right; exact Fin.ext (by simp [oE2]; omega)

lemma ext_coord {e e' : Fin (4 * Dd.nH + 3) → ℤ} (hT : e (oT Dd) = e' (oT Dd))
    (hA : ∀ v, e (oA Dd v) = e' (oA Dd v)) (hB : ∀ v, e (oB Dd v) = e' (oB Dd v))
    (hGm : ∀ v, e (oGm Dd v) = e' (oGm Dd v)) (hGp : ∀ v, e (oGp Dd v) = e' (oGp Dd v))
    (h1 : e (oE1 Dd) = e' (oE1 Dd)) (h2 : e (oE2 Dd) = e' (oE2 Dd)) : e = e' := by
  funext o
  rcases o_cases Dd o with rfl | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl
  exacts [hT, hA v, hB v, hGm v, hGp v, h1, h2]

/-- `γ^±` are used (properties (ii), (iii)). -/
def Cyc (pr : DirProp) : Prop := pr = .cyclic ∨ pr = .strong

/-- The value of `e₁`. -/
def e1v (pr : DirProp) (p qq : ℕ) : ℕ :=
  match pr with
  | .cyclic | .strong => p + 1
  | .rooted | .separated => qq
  | .acyclic => 0

lemma mem_extBox (pr : DirProp) (p qq : ℕ) (e : Fin (4 * Dd.nH + 3) → ℤ) :
    e ∈ extBox Dd pr p qq ↔ e (oT Dd) = qq + 1 ∧
      (∀ v, 1 ≤ e (oA Dd v) ∧ e (oA Dd v) ≤ qq + 1) ∧ (∀ v, 0 ≤ e (oB Dd v) ∧ e (oB Dd v) ≤ qq) ∧
      (∀ v, 0 ≤ e (oGm Dd v) ∧ e (oGm Dd v) ≤ (if Cyc pr then p else 0 : ℕ)) ∧
      (∀ v, ((if Cyc pr then 1 else 0 : ℕ) : ℤ) ≤ e (oGp Dd v) ∧
        e (oGp Dd v) ≤ (if Cyc pr then p + 1 else 0 : ℕ)) ∧
      e (oE1 Dd) = e1v pr p qq ∧ e (oE2 Dd) = (if pr = .separated then 1 else 0 : ℕ) := by
  have hT : ∀ o : Fin (4 * Dd.nH + 3), o = oT Dd →
      Dir.extLo Dd pr p qq o = qq + 1 ∧ Dir.extHi Dd pr p qq o = qq + 1 := by
    rintro o rfl; simp [Dir.extLo, Dir.extHi, oT]
  have hA : ∀ v, Dir.extLo Dd pr p qq (oA Dd v) = 1 ∧ Dir.extHi Dd pr p qq (oA Dd v) = qq + 1 := by
    intro v; have := v.isLt
    unfold Dir.extLo Dir.extHi oA; dsimp only
    split_ifs <;> first | omega | simp_all
  have hB : ∀ v, Dir.extLo Dd pr p qq (oB Dd v) = 0 ∧ Dir.extHi Dd pr p qq (oB Dd v) = qq := by
    intro v; have := v.isLt
    unfold Dir.extLo Dir.extHi oB; dsimp only
    split_ifs <;> first | omega | simp_all
  have hGm : ∀ v, Dir.extLo Dd pr p qq (oGm Dd v) = 0 ∧
      Dir.extHi Dd pr p qq (oGm Dd v) = (if Cyc pr then p else 0 : ℕ) := by
    intro v; have := v.isLt
    unfold Dir.extLo Dir.extHi oGm Cyc; dsimp only
    split_ifs <;> first | omega | simp_all
  have hGp : ∀ v, Dir.extLo Dd pr p qq (oGp Dd v) = (if Cyc pr then 1 else 0 : ℕ) ∧
      Dir.extHi Dd pr p qq (oGp Dd v) = (if Cyc pr then p + 1 else 0 : ℕ) := by
    intro v; have := v.isLt
    unfold Dir.extLo Dir.extHi oGp Cyc; dsimp only
    split_ifs <;> first | omega | simp_all
  have hE1 : Dir.extLo Dd pr p qq (oE1 Dd) = e1v pr p qq ∧
      Dir.extHi Dd pr p qq (oE1 Dd) = e1v pr p qq := by
    unfold Dir.extLo Dir.extHi oE1 e1v; dsimp only
    have h0 : ¬ (4 * Dd.nH + 1 = 0) := by omega
    have h1 : ¬ (4 * Dd.nH + 1 ≤ Dd.nH) := by omega
    have h2 : ¬ (4 * Dd.nH + 1 ≤ 2 * Dd.nH) := by omega
    have h3 : ¬ (4 * Dd.nH + 1 ≤ 3 * Dd.nH) := by omega
    have h4 : ¬ (4 * Dd.nH + 1 ≤ 4 * Dd.nH) := by omega
    simp only [h0, h1, h2, h3, h4, if_false, if_true]
    cases pr <;> simp
  have hE2 : Dir.extLo Dd pr p qq (oE2 Dd) = (if pr = .separated then 1 else 0 : ℕ) ∧
      Dir.extHi Dd pr p qq (oE2 Dd) = (if pr = .separated then 1 else 0 : ℕ) := by
    unfold Dir.extLo Dir.extHi oE2; dsimp only
    have h0 : ¬ (4 * Dd.nH + 2 = 0) := by omega
    have h1 : ¬ (4 * Dd.nH + 2 ≤ Dd.nH) := by omega
    have h2 : ¬ (4 * Dd.nH + 2 ≤ 2 * Dd.nH) := by omega
    have h3 : ¬ (4 * Dd.nH + 2 ≤ 3 * Dd.nH) := by omega
    have h4 : ¬ (4 * Dd.nH + 2 ≤ 4 * Dd.nH) := by omega
    have h5 : ¬ (4 * Dd.nH + 2 = 4 * Dd.nH + 1) := by omega
    simp only [h0, h1, h2, h3, h4, h5, if_false, if_true]
    simp
  unfold extBox
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]
  constructor
  · intro H
    refine ⟨?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, ?_, ?_⟩
    · have := H (oT Dd); rw [(hT _ rfl).1, (hT _ rfl).2] at this; push_cast at this; omega
    · have := H (oA Dd v); rw [(hA v).1, (hA v).2] at this; push_cast at this; exact this
    · have := H (oB Dd v); rw [(hB v).1, (hB v).2] at this; push_cast at this; exact this
    · have := H (oGm Dd v); rw [(hGm v).1, (hGm v).2] at this; exact_mod_cast this
    · have := H (oGp Dd v); rw [(hGp v).1, (hGp v).2] at this; exact this
    · have := H (oE1 Dd); rw [hE1.1, hE1.2] at this; omega
    · have := H (oE2 Dd); rw [hE2.1, hE2.2] at this; omega
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩ o
    rcases o_cases Dd o with rfl | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl
    · rw [(hT _ rfl).1, (hT _ rfl).2, h0]; push_cast; omega
    · rw [(hA v).1, (hA v).2]; push_cast; exact h1 v
    · rw [(hB v).1, (hB v).2]; push_cast; exact h2 v
    · rw [(hGm v).1, (hGm v).2]; exact_mod_cast h3 v
    · rw [(hGp v).1, (hGp v).2]; exact h4 v
    · rw [hE1.1, hE1.2, h5]; omega
    · rw [hE2.1, hE2.2, h6]; omega

end coord

/-! ## The weight of the added part in coordinates -/

section eval

open PaperII.Batch2.DirectedProof PaperII.Batch2.Comp

variable {t : ℕ} (Dd : DirData t) (φ : Fin Dd.D.I.nX → Bool) (e : Fin (4 * Dd.nH + 3) → ℤ)

local notation "aa" => comb Dd (asm0 Dd φ) e

lemma hb' : base Dd.D ≤ Dir.n0 Dd := Dir.base_le Dd (hN Dd)

lemma c_X (x : Fin Dd.D.I.nX) : aa (ixX Dd.D (hb' Dd) x) = if φ x then 1 else 0 := by
  unfold comb; rw [dif_pos (by simp [ixX]; unfold base; omega)]
  exact ComponentsProof.asm_X Dd.D _ φ _ x

lemma c_Xb (x : Fin Dd.D.I.nX) : aa (ixXb Dd.D (hb' Dd) x) = if φ x then 0 else 1 := by
  unfold comb; rw [dif_pos (by simp [ixXb]; unfold base; omega)]
  exact ComponentsProof.asm_Xb Dd.D _ φ _ x

lemma c_Bot : aa (ixBot Dd.D (hb' Dd)) = 0 := by
  unfold comb; rw [dif_pos (by simp [ixBot]; unfold base; omega)]
  exact ComponentsProof.asm_Bot Dd.D _ φ _

lemma c_ext (k : Fin (Dir.n0 Dd)) (o : Fin (4 * Dd.nH + 3)) (hk : (k : ℕ) = base Dd.D + o) :
    aa k = e o := by
  unfold comb; rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1; ext; simp; omega

lemma c_T : aa (Dir.ixTopH Dd (hN Dd)) = e (oT Dd) := c_ext Dd φ e _ _ (by simp [Dir.ixTopH, oT])
lemma c_A (v : Fin Dd.nH) : aa (Dir.ixA Dd (hN Dd) v) = e (oA Dd v) :=
  c_ext Dd φ e _ _ (by simp [Dir.ixA, oA]; omega)
lemma c_B (v : Fin Dd.nH) : aa (Dir.ixB Dd (hN Dd) v) = e (oB Dd v) :=
  c_ext Dd φ e _ _ (by simp [Dir.ixB, oB]; omega)
lemma c_Gm (v : Fin Dd.nH) : aa (Dir.ixGm Dd (hN Dd) v) = e (oGm Dd v) :=
  c_ext Dd φ e _ _ (by simp [Dir.ixGm, oGm]; omega)
lemma c_Gp (v : Fin Dd.nH) : aa (Dir.ixGp Dd (hN Dd) v) = e (oGp Dd v) :=
  c_ext Dd φ e _ _ (by simp [Dir.ixGp, oGp]; omega)
lemma c_E1 : aa (Dir.ixE1 Dd (hN Dd)) = e (oE1 Dd) := c_ext Dd φ e _ _ (by simp [Dir.ixE1, oE1]; omega)
lemma c_E2 : aa (Dir.ixE2 Dd (hN Dd)) = e (oE2 Dd) := c_ext Dd φ e _ _ (by simp [Dir.ixE2, oE2]; omega)

/-- The value of the constraint of `v` in coordinates. -/
def vval (pr : DirProp) (v : Fin Dd.nH) : ℚ :=
  let sel := φ (Dd.xv v) = true
  let A := e (oA Dd v)
  let B := e (oB Dd v)
  let unsel := ¬ sel ∧ A = e (oT Dd) ∧ B = 0
  match pr with
  | .acyclic => if sel ∧ A = B then -1 else if unsel then 1 else 0
  | .cyclic | .strong => if (sel ∧ A = B ∧ e (oGm Dd v) = e (oGp Dd v)) ∨
      (unsel ∧ e (oGm Dd v) = 0 ∧ e (oGp Dd v) = e (oE1 Dd)) then 1 else 0
  | .rooted => if v = Dd.r then (if sel ∧ A = e (oE1 Dd) ∧ B = e (oE1 Dd) then 1 else 0)
      else (if (sel ∧ A = B) ∨ unsel then 1 else 0)
  | .separated => if v ∈ Dd.W ∨ v ∈ Dd.T then
        (if (sel ∧ A = (if v ∈ Dd.W then e (oE1 Dd) else e (oE2 Dd)) ∧
          B = (if v ∈ Dd.W then e (oE1 Dd) else e (oE2 Dd))) ∨ unsel then 1 else 0)
      else (if (sel ∧ A = B) ∨ unsel then 1 else 0)

lemma eq_dec (x y : ℤ) : (!decide (x < y) && !decide (y < x)) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', h, le_of_lt h', not_lt.2 (le_of_lt h')]

lemma vtx_eval (pr : DirProp) (v : Fin Dd.nH) :
    (Dir.vtxCons Dd (hN Dd) pr v).f (fun x => aa x) = vval Dd φ e pr v := by
  unfold Dir.vtxCons vval
  cases pr <;> dsimp only
  · rw [ComponentsProof.ocOfLt_f]
    simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
      if_true, eq_self_iff_true, eq_dec]
    simp only [c_X, c_Bot, c_T, c_A, c_B, c_Gm, c_Gp, c_E1, c_E2]
    by_cases hs : φ (Dd.xv v) = true <;> simp [hs, and_assoc]
  · rw [ComponentsProof.ocOfLt_f]
    simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
      if_true, eq_self_iff_true, eq_dec]
    simp only [c_X, c_Bot, c_T, c_A, c_B, c_Gm, c_Gp, c_E1, c_E2]
    by_cases hs : φ (Dd.xv v) = true <;> simp [hs, and_assoc]
  · rw [ComponentsProof.ocOfLt_f]
    simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
      if_true, eq_self_iff_true, eq_dec]
    simp only [c_X, c_Bot, c_T, c_A, c_B, c_Gm, c_Gp, c_E1, c_E2]
    by_cases hs : φ (Dd.xv v) = true <;> simp [hs, and_assoc]
  · by_cases hr : v = Dd.r
    · rw [if_pos hr, if_pos hr, ComponentsProof.ocOfLt_f]
      simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
        if_true, eq_self_iff_true, eq_dec]
      simp only [c_X, c_Bot, c_T, c_A, c_B, c_Gm, c_Gp, c_E1, c_E2]
      by_cases hs : φ (Dd.xv v) = true <;> simp [hs, and_assoc]
    · rw [if_neg hr, if_neg hr, ComponentsProof.ocOfLt_f]
      simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
        if_true, eq_self_iff_true, eq_dec]
      simp only [c_X, c_Bot, c_T, c_A, c_B, c_Gm, c_Gp, c_E1, c_E2]
      by_cases hs : φ (Dd.xv v) = true <;> simp [hs, and_assoc]
  · by_cases hr : v ∈ Dd.W ∨ v ∈ Dd.T
    · rw [if_pos hr, if_pos hr]
      rw [ComponentsProof.ocOfLt_f]
      by_cases hW : v ∈ Dd.W
      · simp only [hW, ↓reduceIte]
        simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
          if_true, eq_self_iff_true, eq_dec]
        simp only [c_X, c_Bot, c_T, c_A, c_B, c_Gm, c_Gp, c_E1, c_E2]
        by_cases hs : φ (Dd.xv v) = true <;> simp [hs, and_assoc]
      · simp only [hW, ↓reduceIte]
        simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
          if_true, eq_self_iff_true, eq_dec]
        simp only [c_X, c_Bot, c_T, c_A, c_B, c_Gm, c_Gp, c_E1, c_E2]
        by_cases hs : φ (Dd.xv v) = true <;> simp [hs, and_assoc]
    · rw [if_neg hr, if_neg hr, ComponentsProof.ocOfLt_f]
      simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self,
        if_true, eq_self_iff_true, eq_dec]
      simp only [c_X, c_Bot, c_T, c_A, c_B, c_Gm, c_Gp, c_E1, c_E2]
      by_cases hs : φ (Dd.xv v) = true <;> simp [hs, and_assoc]

/-- The comparisons of the arcs, in coordinates. -/
def ArcOK (pr : DirProp) : Prop :=
  ∀ u v, Dd.H.Adj u v → (if pr = .acyclic then e (oB Dd u) < e (oA Dd v)
      else e (oB Dd u) ≤ e (oA Dd v)) ∧
    (Cyc pr → e (oGm Dd u) ≤ e (oGp Dd v) ∧ e (oGm Dd v) ≤ e (oGp Dd u))

/-- The clauses `¬x_v ∨ ¬x_v` (`v ∈ W ∩ T`) of (v). -/
def SepOK (pr : DirProp) : Prop :=
  pr = .separated → ∀ v, v ∈ Dd.W → v ∈ Dd.T → φ (Dd.xv v) = false

lemma mem_arcList' (x : Fin Dd.nH × Fin Dd.nH) :
    (haveI := Dd.decH; x ∈ arcList Dd.H) ↔ Dd.H.Adj x.1 x.2 := by
  obtain ⟨a, b⟩ := x
  unfold arcList
  simp [List.mem_filter, List.pair_mem_product]

lemma cmps_iff (pr : DirProp) :
    (∀ c ∈ Dir.arcCmps Dd (hN Dd) pr ++ Dir.sepCmps Dd (hN Dd) pr, c.holds aa) ↔
      ArcOK Dd e pr ∧ SepOK Dd φ pr := by
  rw [List.forall_mem_append]
  apply and_congr
  · unfold Dir.arcCmps ArcOK
    simp only [List.forall_mem_flatMap, List.forall_mem_cons]
    constructor
    · intro H u v huv
      have h := H (u, v) ((mem_arcList' Dd _).2 huv)
      refine ⟨?_, fun hc => ?_⟩
      · have h1 := h.1
        unfold Comparison.holds at h1
        simp only [c_A, c_B] at h1
        by_cases hp : pr = .acyclic
        · simp only [hp, decide_true, if_true] at h1 ⊢; exact h1
        · simp only [hp, decide_false, if_false, Bool.false_eq_true] at h1 ⊢; exact h1
      · have h2 := h.2
        rw [if_pos (show pr = .cyclic ∨ pr = .strong from hc)] at h2
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true, Comparison.holds, Bool.false_eq_true, if_false, c_Gm, c_Gp] at h2
        exact h2
    · rintro H ⟨u, v⟩ huv
      have h := H u v ((mem_arcList' Dd _).1 huv)
      refine ⟨?_, ?_⟩
      · unfold Comparison.holds
        simp only [c_A, c_B]
        by_cases hp : pr = .acyclic
        · simp only [hp, decide_true, if_true] at h ⊢; exact h.1
        · simp only [hp, decide_false, if_false, Bool.false_eq_true] at h ⊢; exact h.1
      · split_ifs with hc
        · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            and_true, Comparison.holds, Bool.false_eq_true, if_false, c_Gm, c_Gp]
          exact h.2 hc
        · simp
  · unfold Dir.sepCmps SepOK
    by_cases hp : pr = .separated
    · simp only [hp, if_true, true_implies, List.forall_mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq]
      apply forall_congr'; intro v
      constructor
      · intro H hW hT
        have := H ⟨hW, hT⟩
        unfold Comparison.holds at this
        simp only [clauseCmp, litVar, Bool.not_false, if_true, Bool.false_eq_true,
          if_false] at this
        rw [c_X, c_Xb] at this
        cases h : φ (Dd.xv v) <;> simp_all
      · intro H hWT
        unfold Comparison.holds
        simp only [clauseCmp, litVar, Bool.not_false, if_true, Bool.false_eq_true, if_false]
        rw [c_X, c_Xb, H hWT.1 hWT.2]
        simp
    · simp [hp]

lemma EW_eval (pr : DirProp) : DirectedProof.EW Dd pr aa =
    (if ArcOK Dd e pr ∧ SepOK Dd φ pr then 1 else 0) * ∏ v, vval Dd φ e pr v := by
  unfold DirectedProof.EW
  rw [Fin.prod_univ_def]
  have hl : ((List.finRange Dd.nH).map fun v => (Dir.vtxCons Dd (hN Dd) pr v).f fun x => aa x) =
      (List.finRange Dd.nH).map (vval Dd φ e pr) :=
    List.map_congr_left fun v _ => vtx_eval Dd φ e pr v
  rw [hl]
  by_cases h : ArcOK Dd e pr ∧ SepOK Dd φ pr
  · rw [if_pos ((cmps_iff Dd φ e pr).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((cmps_iff Dd φ e pr).1 h')), if_neg h]

end eval

/-! ## Encoding the added variables -/

section enc

open PaperII.Batch2.DirectedProof PaperII.Batch2.Comp

variable {t : ℕ} (Dd : DirData t)

/-- The assignment of the added variables with the given `α, β, γ^-, γ^+` (and the forced values
of `⊤_H`, `e₁`, `e₂`). -/
def enc (pr : DirProp) (p qq : ℕ) (A B Gm Gp : Fin Dd.nH → ℤ) (o : Fin (4 * Dd.nH + 3)) : ℤ :=
  if h0 : (o : ℕ) = 0 then qq + 1
  else if h1 : (o : ℕ) ≤ Dd.nH then A ⟨o - 1, by omega⟩
  else if h2 : (o : ℕ) ≤ 2 * Dd.nH then B ⟨o - 1 - Dd.nH, by omega⟩
  else if h3 : (o : ℕ) ≤ 3 * Dd.nH then Gm ⟨o - 1 - 2 * Dd.nH, by omega⟩
  else if h4 : (o : ℕ) ≤ 4 * Dd.nH then Gp ⟨o - 1 - 3 * Dd.nH, by omega⟩
  else if (o : ℕ) = 4 * Dd.nH + 1 then (e1v pr p qq : ℤ)
  else (if pr = .separated then 1 else 0)

variable (pr : DirProp) (p qq : ℕ) (A B Gm Gp : Fin Dd.nH → ℤ)

@[simp] lemma enc_T : enc Dd pr p qq A B Gm Gp (oT Dd) = qq + 1 := by simp [enc, oT]
@[simp] lemma enc_A (v : Fin Dd.nH) : enc Dd pr p qq A B Gm Gp (oA Dd v) = A v := by
  have := v.isLt
  unfold enc oA; dsimp only
  rw [dif_neg (by omega), dif_pos (by omega)]; congr 1; ext; simp
@[simp] lemma enc_B (v : Fin Dd.nH) : enc Dd pr p qq A B Gm Gp (oB Dd v) = B v := by
  have := v.isLt
  unfold enc oB; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; congr 1; ext; simp; omega
@[simp] lemma enc_Gm (v : Fin Dd.nH) : enc Dd pr p qq A B Gm Gp (oGm Dd v) = Gm v := by
  have := v.isLt
  unfold enc oGm; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 1; ext; simp; omega
@[simp] lemma enc_Gp (v : Fin Dd.nH) : enc Dd pr p qq A B Gm Gp (oGp Dd v) = Gp v := by
  have := v.isLt
  unfold enc oGp; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
    dif_pos (by omega)]
  congr 1; ext; simp; omega
@[simp] lemma enc_E1 : enc Dd pr p qq A B Gm Gp (oE1 Dd) = e1v pr p qq := by
  unfold enc oE1; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
    dif_neg (by omega), if_pos rfl]
@[simp] lemma enc_E2 : enc Dd pr p qq A B Gm Gp (oE2 Dd) = if pr = .separated then 1 else 0 := by
  unfold enc oE2; dsimp only
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
    dif_neg (by omega), if_neg (by omega)]

lemma eq_enc (e : Fin (4 * Dd.nH + 3) → ℤ) (he : e ∈ extBox Dd pr p qq) :
    e = enc Dd pr p qq (fun v => e (oA Dd v)) (fun v => e (oB Dd v)) (fun v => e (oGm Dd v))
      (fun v => e (oGp Dd v)) := by
  rw [mem_extBox] at he
  obtain ⟨h0, -, -, -, -, h5, h6⟩ := he
  refine ext_coord Dd ?_ (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_) ?_ ?_ <;>
    simp [h0, h5, h6]

lemma enc_inj {A B Gm Gp A' B' Gm' Gp' : Fin Dd.nH → ℤ}
    (h : enc Dd pr p qq A B Gm Gp = enc Dd pr p qq A' B' Gm' Gp') :
    A = A' ∧ B = B' ∧ Gm = Gm' ∧ Gp = Gp' := by
  refine ⟨funext fun v => ?_, funext fun v => ?_, funext fun v => ?_, funext fun v => ?_⟩
  · simpa using congrFun h (oA Dd v)
  · simpa using congrFun h (oB Dd v)
  · simpa using congrFun h (oGm Dd v)
  · simpa using congrFun h (oGp Dd v)

lemma enc_mem (hA : ∀ v, 1 ≤ A v ∧ A v ≤ qq + 1) (hB : ∀ v, 0 ≤ B v ∧ B v ≤ qq)
    (hGm : ∀ v, 0 ≤ Gm v ∧ Gm v ≤ (if Cyc pr then p else 0 : ℕ))
    (hGp : ∀ v, ((if Cyc pr then 1 else 0 : ℕ) : ℤ) ≤ Gp v ∧ Gp v ≤ (if Cyc pr then p + 1 else 0 : ℕ)) :
    enc Dd pr p qq A B Gm Gp ∈ extBox Dd pr p qq := by
  rw [mem_extBox]
  simp only [enc_T, enc_A, enc_B, enc_Gm, enc_Gp, enc_E1, enc_E2]
  refine ⟨trivial, hA, hB, hGm, hGp, trivial, ?_⟩
  split_ifs <;> simp

end enc

/-! ## (i) No directed cycle -/

section acyc

open PaperII.Batch2.DirectedProof PaperII.Batch2.Comp

variable {t : ℕ} (Dd : DirData t) (φ : Fin Dd.D.I.nX → Bool)

/-- The vertex set `U_φ`. -/
def selU : Finset (Fin Dd.nH) := univ.filter fun v => φ (Dd.xv v) = true

lemma mem_selU (v : Fin Dd.nH) : v ∈ selU Dd φ ↔ φ (Dd.xv v) = true := by simp [selU]

lemma nsel (v : Fin Dd.nH) (h : v ∉ selU Dd φ) : φ (Dd.xv v) = false := by
  rw [mem_selU] at h; simpa using h

/-- `α` from a map `a : U → [q]` (values shifted by one). -/
def Aof {qq : ℕ} (a : selU Dd φ → Fin qq) (v : Fin Dd.nH) : ℤ :=
  if h : v ∈ selU Dd φ then (a ⟨v, h⟩ : ℤ) + 1 else qq + 1

/-- `β` from a map `a : U → [q]`. -/
def Bof {qq : ℕ} (a : selU Dd φ → Fin qq) (v : Fin Dd.nH) : ℤ :=
  if h : v ∈ selU Dd φ then (a ⟨v, h⟩ : ℤ) + 1 else 0

lemma prod_sign (f : Fin Dd.nH → ℚ) (hf : ∀ v, f v = if v ∈ selU Dd φ then -1 else 1) :
    ∏ v, f v = (-1) ^ (selU Dd φ).card := by
  rw [Finset.prod_congr rfl fun v _ => hf v, Finset.prod_ite]
  simp [selU, Finset.filter_filter]

theorem g_acyc (qq : ℕ) : gfun Dd .acyclic 0 qq φ =
    (-1) ^ (selU Dd φ).card * (cntAll Dd.H true (selU Dd φ) qq : ℚ) := by
  unfold gfun cntAll
  simp_rw [EW_eval]
  rw [Finset.cast_card, Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero
    (fun a _ _ => enc Dd .acyclic 0 qq (Aof Dd φ a) (Bof Dd φ a) 0 0) ?_ ?_ ?_ ?_
  · intro a _ _
    refine enc_mem Dd _ _ _ _ _ _ _ (fun v => ?_) (fun v => ?_) (fun v => by simp [Cyc])
      (fun v => by simp [Cyc])
    · unfold Aof; split_ifs
      · have := (a ⟨v, ‹_›⟩).isLt; omega
      · omega
    · unfold Bof; split_ifs
      · have := (a ⟨v, ‹_›⟩).isLt; omega
      · omega
  · intro a _ _ b _ _ h
    have := (enc_inj Dd _ _ _ h).1
    funext ⟨v, hv⟩
    have h2 := congrFun this v
    simp only [Aof, dif_pos hv] at h2
    exact Fin.ext (by omega)
  · intro e he hne
    rw [mul_ne_zero_iff] at hne
    obtain ⟨h1, h2⟩ := hne
    have hok : ArcOK Dd e .acyclic := by by_contra h; simp [h] at h1
    have hv : ∀ v, vval Dd φ e .acyclic v ≠ 0 := fun v => (Finset.prod_ne_zero_iff.1 h2) v
      (Finset.mem_univ _)
    have hbox := (mem_extBox Dd _ _ _ e).1 he
    have hsel : ∀ v, φ (Dd.xv v) = true → e (oA Dd v) = e (oB Dd v) := by
      intro v hs; have := hv v; unfold vval at this; simp only [hs] at this
      by_contra h; simp [h] at this
    have hun : ∀ v, φ (Dd.xv v) = false → e (oA Dd v) = qq + 1 ∧ e (oB Dd v) = 0 := by
      intro v hs; have := hv v; unfold vval at this; simp only [hs] at this
      simp only [Bool.false_eq_true, false_and, if_false, not_false_eq_true, true_and,
        hbox.1] at this
      by_contra h
      exact this (if_neg h)
    refine ⟨fun x => ⟨(e (oA Dd x.1) - 1).toNat, ?_⟩, ?_, ?_, ?_⟩
    · have hs := (mem_selU Dd φ x.1).1 x.2
      have := hsel x.1 hs; have := (hbox.2.1 x.1).1; have := (hbox.2.2.1 x.1).2; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv
      have hu := (mem_selU Dd φ u.1).1 u.2
      have hv' := (mem_selU Dd φ v.1).1 v.2
      have := (hok u v huv).1
      simp only [if_true] at this
      have := hsel u hu; have := (hbox.2.1 u.1).1; have := (hbox.2.1 v.1).1
      show (⟨_, _⟩ : Fin qq) < ⟨_, _⟩
      rw [Fin.mk_lt_mk]; omega
    · simp
    · conv_rhs => rw [eq_enc Dd _ _ _ e he]
      have hgm : ∀ v, e (oGm Dd v) = 0 := fun v => by
        have := hbox.2.2.2.1 v; simp [Cyc] at this; omega
      have hgp : ∀ v, e (oGp Dd v) = 0 := fun v => by
        have := hbox.2.2.2.2.1 v; simp [Cyc] at this; omega
      congr 1
      · funext v; unfold Aof
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h]
          have hA := (hbox.2.1 v).1
          have := Int.toNat_of_nonneg (show 0 ≤ e (oA Dd v) - 1 by omega)
          simp only; omega
        · rw [dif_neg h]; exact (hun v (nsel Dd φ v h)).1.symm
      · funext v; unfold Bof
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h]
          have hA := (hbox.2.1 v).1
          have := Int.toNat_of_nonneg (show 0 ≤ e (oA Dd v) - 1 by omega)
          have := hsel v ((mem_selU Dd φ v).1 h)
          simp only; omega
        · rw [dif_neg h]; exact (hun v (nsel Dd φ v h)).2.symm
      · funext v; exact (hgm v).symm
      · funext v; exact (hgp v).symm
  · intro a ha _
    have hm := (Finset.mem_filter.1 ha).2
    have hok : ArcOK Dd (enc Dd .acyclic 0 qq (Aof Dd φ a) (Bof Dd φ a) 0 0) .acyclic := by
      intro u v huv
      refine ⟨?_, fun h => by simp [Cyc] at h⟩
      simp only [if_true, enc_A, enc_B]
      unfold Aof Bof
      split_ifs with h1 h2 h2
      · have := hm ⟨u, h1⟩ ⟨v, h2⟩ huv
        simp only [rel, Fin.lt_def] at this
        omega
      · have := (a ⟨u, h1⟩).isLt; omega
      · have := (a ⟨v, h2⟩).isLt; omega
      · omega
    have hsep : SepOK Dd φ .acyclic := fun h => by cases h
    rw [if_pos ⟨hok, hsep⟩, one_mul, mul_one]
    symm
    refine prod_sign Dd φ _ fun v => ?_
    unfold vval
    simp only [enc_A, enc_B, enc_T, mem_selU]
    unfold Aof Bof
    by_cases h : φ (Dd.xv v) = true
    · simp [h, (mem_selU Dd φ v).2 h]
    · have h' : v ∉ selU Dd φ := fun h'' => h ((mem_selU Dd φ v).1 h'')
      simp [h, h']

lemma coe_selU : (↑(selU Dd φ) : Set (Fin Dd.nH)) = Dd.sel φ := by
  ext v; simp [selU, DirData.sel]

lemma card_selU : (selU Dd φ).card ≤ Dd.nH := by
  simpa using Finset.card_le_univ (selU Dd φ)

/-- A directed cycle in `D[U]`: no strictly increasing map. -/
lemma F_strict_cyc {V : Type} [Fintype V] (D : Digraph V) (U : Finset V)
    (h : ¬ AcyclicOn D (↑U : Set V)) : F D true U = 0 := by
  simp only [AcyclicOn, not_forall, not_not] at h
  obtain ⟨u, hu⟩ := h
  unfold F
  refine Finset.sum_eq_zero fun j _ => ?_
  have : cnt D true U j = 0 := by
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - ⟨-, harc⟩
    have key : ∀ x y, Relation.TransGen (adjIn D ↑U) x y →
        ∃ (hx : x ∈ U) (hy : y ∈ U), a ⟨x, hx⟩ < a ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | single hxy =>
        obtain ⟨h1, h2, h3⟩ := hxy
        exact ⟨h1, h2, harc ⟨_, h1⟩ ⟨_, h2⟩ h3⟩
      | tail _ hcd ih =>
        obtain ⟨hx, hc, hlt⟩ := ih
        obtain ⟨h1, h2, h3⟩ := hcd
        exact ⟨hx, h2, hlt.trans (harc ⟨_, h1⟩ ⟨_, h2⟩ h3)⟩
    obtain ⟨_, _, hlt⟩ := key u u hu
    exact lt_irrefl _ hlt
  rw [this]; simp

theorem dirScalar_acyclic : DirectedProof.DirScalar .acyclic := by
  intro t Dd φ
  unfold DirectedProof.Lfun
  dsimp only
  simp_rw [g_acyc]
  have hpoly : ∀ qq : ℕ, (cntAll Dd.H true (selU Dd φ) qq : ℚ) =
      (ordPoly Dd.H true (selU Dd φ)).eval (qq : ℚ) := fun qq => (ordPoly_nat _ _ _ _).symm
  simp_rw [hpoly]
  have hex := lag_exact (Finset.range (Dd.nH + 1)) (ordPoly Dd.H true (selU Dd φ))
    (by rw [Finset.card_range]; have := ordPoly_degree Dd.H true (selU Dd φ)
        have := card_selU Dd φ; omega) (-1)
  rw [ordPoly_neg_one] at hex
  have : ∑ qq ∈ Finset.range (Dd.nH + 1), lagAt (Finset.range (Dd.nH + 1)) qq (-1) *
      ((-1) ^ (selU Dd φ).card * (ordPoly Dd.H true (selU Dd φ)).eval (qq : ℚ)) =
      (-1) ^ (selU Dd φ).card * (F Dd.H true (selU Dd φ) : ℚ) := by
    rw [hex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun qq _ => ?_
    ring
  rw [this]
  unfold DirData.holds
  rw [← coe_selU]
  split_ifs with h
  · rw [F_strict Dd.H _ h]; push_cast
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  · rw [F_strict_cyc Dd.H _ h]; simp

end acyc

/-! ## (ii), (iii) Cycles and strong connectivity: the count -/

section cyc

open PaperII.Batch2.DirectedProof PaperII.Batch2.Comp

variable {t : ℕ} (Dd : DirData t) (φ : Fin Dd.D.I.nX → Bool)

/-- The colourings `U → [p]` that are constant along the arcs of `H[U]`. -/
def Gam (p : ℕ) : ℕ :=
  (univ.filter (fun c : selU Dd φ → Fin p => ∀ u v : selU Dd φ, Dd.H.Adj u v → c u = c v)).card

/-- `γ^-` from a colouring. -/
def GmOf {p : ℕ} (c : selU Dd φ → Fin p) (v : Fin Dd.nH) : ℤ :=
  if h : v ∈ selU Dd φ then (c ⟨v, h⟩ : ℤ) + 1 else 0

/-- `γ^+` from a colouring. -/
def GpOf {p : ℕ} (c : selU Dd φ → Fin p) (v : Fin Dd.nH) : ℤ :=
  if h : v ∈ selU Dd φ then (c ⟨v, h⟩ : ℤ) + 1 else p + 1

lemma vval_cyc (pr : DirProp) (hc : Cyc pr) (e : Fin (4 * Dd.nH + 3) → ℤ) (v : Fin Dd.nH) :
    vval Dd φ e pr v = if (φ (Dd.xv v) = true ∧ e (oA Dd v) = e (oB Dd v) ∧
      e (oGm Dd v) = e (oGp Dd v)) ∨ ((¬ φ (Dd.xv v) = true ∧ e (oA Dd v) = e (oT Dd) ∧
        e (oB Dd v) = 0) ∧ e (oGm Dd v) = 0 ∧ e (oGp Dd v) = e (oE1 Dd)) then 1 else 0 := by
  rcases hc with rfl | rfl <;> rfl

lemma e1v_cyc (pr : DirProp) (hc : Cyc pr) (p qq : ℕ) : e1v pr p qq = p + 1 := by
  rcases hc with rfl | rfl <;> rfl

lemma ne_acyc (pr : DirProp) (hc : Cyc pr) : pr ≠ .acyclic := by
  rcases hc with rfl | rfl <;> simp

lemma ne_sep (pr : DirProp) (hc : Cyc pr) : pr ≠ .separated := by
  rcases hc with rfl | rfl <;> simp

theorem g_cyc (pr : DirProp) (hc : Cyc pr) (p qq : ℕ) : gfun Dd pr p qq φ =
    (Gam Dd φ p : ℚ) * (cntAll Dd.H false (selU Dd φ) qq : ℚ) := by
  unfold gfun cntAll Gam
  simp_rw [EW_eval]
  rw [← Nat.cast_mul, ← Finset.card_product, Finset.cast_card]
  symm
  refine Finset.sum_bij_ne_zero
    (fun x _ _ => enc Dd pr p qq (Aof Dd φ x.2) (Bof Dd φ x.2) (GmOf Dd φ x.1) (GpOf Dd φ x.1))
    ?_ ?_ ?_ ?_
  · intro x _ _
    refine enc_mem Dd _ _ _ _ _ _ _ (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_)
    · unfold Aof; split_ifs
      · have := (x.2 ⟨v, ‹_›⟩).isLt; omega
      · omega
    · unfold Bof; split_ifs
      · have := (x.2 ⟨v, ‹_›⟩).isLt; omega
      · omega
    · unfold GmOf; rw [if_pos hc]; split_ifs
      · have := (x.1 ⟨v, ‹_›⟩).isLt; omega
      · omega
    · unfold GpOf; rw [if_pos hc, if_pos hc]; split_ifs
      · have := (x.1 ⟨v, ‹_›⟩).isLt; push_cast; omega
      · push_cast; omega
  · intro x _ _ y _ _ h
    obtain ⟨hA, -, hGm, -⟩ := enc_inj Dd _ _ _ h
    refine Prod.ext (funext fun ⟨v, hv⟩ => ?_) (funext fun ⟨v, hv⟩ => ?_)
    · have h2 := congrFun hGm v
      simp only [GmOf, dif_pos hv] at h2
      exact Fin.ext (by omega)
    · have h2 := congrFun hA v
      simp only [Aof, dif_pos hv] at h2
      exact Fin.ext (by omega)
  · intro e he hne
    rw [mul_ne_zero_iff] at hne
    obtain ⟨h1, h2⟩ := hne
    have hok : ArcOK Dd e pr := by by_contra h; simp [h] at h1
    have hv : ∀ v, vval Dd φ e pr v ≠ 0 := fun v => (Finset.prod_ne_zero_iff.1 h2) v
      (Finset.mem_univ _)
    have hbox := (mem_extBox Dd _ _ _ e).1 he
    simp only [if_pos hc, Nat.cast_one, Nat.cast_add] at hbox
    have hsel : ∀ v, φ (Dd.xv v) = true →
        e (oA Dd v) = e (oB Dd v) ∧ e (oGm Dd v) = e (oGp Dd v) := by
      intro v hs; have := hv v; rw [vval_cyc Dd φ pr hc] at this; simp only [hs] at this
      by_contra h; exact this (if_neg (by tauto))
    have hun : ∀ v, φ (Dd.xv v) = false → e (oA Dd v) = qq + 1 ∧ e (oB Dd v) = 0 ∧
        e (oGm Dd v) = 0 ∧ e (oGp Dd v) = p + 1 := by
      intro v hs; have := hv v; rw [vval_cyc Dd φ pr hc] at this; simp only [hs] at this
      have hE1 := hbox.2.2.2.2.2.1
      rw [e1v_cyc pr hc] at hE1
      rw [hbox.1, hE1] at this
      by_contra h
      refine this (if_neg ?_)
      push_cast at h ⊢
      tauto
    refine ⟨(fun x => ⟨(e (oGm Dd x.1) - 1).toNat, ?_⟩, fun x => ⟨(e (oA Dd x.1) - 1).toNat, ?_⟩),
      ?_, ?_, ?_⟩
    · have hs := (mem_selU Dd φ x.1).1 x.2
      have := (hsel x.1 hs).2; have := (hbox.2.2.2.1 x.1).2; have := (hbox.2.2.2.2.1 x.1).1
      omega
    · have hs := (mem_selU Dd φ x.1).1 x.2
      have := (hsel x.1 hs).1; have := (hbox.2.1 x.1).1; have := (hbox.2.2.1 x.1).2; omega
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro u v huv
        have hu := (mem_selU Dd φ u.1).1 u.2
        have hv' := (mem_selU Dd φ v.1).1 v.2
        have h3 := (hok u v huv).2 hc
        have := (hsel u hu).2; have := (hsel v hv').2
        have := (hbox.2.2.2.2.1 u.1).1; have := (hbox.2.2.2.2.1 v.1).1
        exact Fin.ext (by simp only; omega)
      · intro u v huv
        have hu := (mem_selU Dd φ u.1).1 u.2
        have := (hok u v huv).1
        rw [if_neg (ne_acyc pr hc)] at this
        have := (hsel u hu).1; have := (hbox.2.1 u.1).1; have := (hbox.2.1 v.1).1
        show (⟨_, _⟩ : Fin qq) ≤ ⟨_, _⟩
        rw [Fin.mk_le_mk]; omega
    · simp
    · conv_rhs => rw [eq_enc Dd _ _ _ e he]
      congr 1
      · funext v; unfold Aof
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h]
          have hA := (hbox.2.1 v).1
          have := Int.toNat_of_nonneg (show 0 ≤ e (oA Dd v) - 1 by omega)
          simp only; omega
        · rw [dif_neg h]; exact (hun v (nsel Dd φ v h)).1.symm
      · funext v; unfold Bof
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h]
          have hA := (hbox.2.1 v).1
          have := Int.toNat_of_nonneg (show 0 ≤ e (oA Dd v) - 1 by omega)
          have := (hsel v ((mem_selU Dd φ v).1 h)).1
          simp only; omega
        · rw [dif_neg h]; exact (hun v (nsel Dd φ v h)).2.1.symm
      · funext v; unfold GmOf
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h]
          have := (hsel v ((mem_selU Dd φ v).1 h)).2
          have := (hbox.2.2.2.2.1 v).1
          have := Int.toNat_of_nonneg (show 0 ≤ e (oGm Dd v) - 1 by omega)
          simp only; omega
        · rw [dif_neg h]; exact (hun v (nsel Dd φ v h)).2.2.1.symm
      · funext v; unfold GpOf
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h]
          have := (hsel v ((mem_selU Dd φ v).1 h)).2
          have := (hbox.2.2.2.2.1 v).1
          have := Int.toNat_of_nonneg (show 0 ≤ e (oGm Dd v) - 1 by omega)
          simp only; omega
        · rw [dif_neg h]; exact (hun v (nsel Dd φ v h)).2.2.2.symm
  · intro x hx _
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hcst, hm⟩ := hx
    have hok : ArcOK Dd (enc Dd pr p qq (Aof Dd φ x.2) (Bof Dd φ x.2) (GmOf Dd φ x.1)
        (GpOf Dd φ x.1)) pr := by
      intro u v huv
      refine ⟨?_, fun _ => ?_⟩
      · rw [if_neg (ne_acyc pr hc)]
        simp only [enc_A, enc_B]
        unfold Aof Bof
        split_ifs with h1 h2 h2
        · have := hm ⟨u, h1⟩ ⟨v, h2⟩ huv
          simp only [rel, Fin.le_def] at this
          omega
        · have := (x.2 ⟨u, h1⟩).isLt; omega
        · have := (x.2 ⟨v, h2⟩).isLt; omega
        · omega
      · simp only [enc_Gm, enc_Gp]
        unfold GmOf GpOf
        split_ifs with h1 h2 h2
        · have := hcst ⟨u, h1⟩ ⟨v, h2⟩ huv
          rw [this]; exact ⟨le_refl _, le_refl _⟩
        · have := (x.1 ⟨u, h1⟩).isLt; exact ⟨by omega, by omega⟩
        · have := (x.1 ⟨v, h2⟩).isLt; exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
    have hsep : SepOK Dd φ pr := fun h => absurd h (ne_sep pr hc)
    rw [if_pos ⟨hok, hsep⟩, one_mul]
    symm
    refine Finset.prod_eq_one fun v _ => ?_
    rw [vval_cyc Dd φ pr hc]
    simp only [enc_A, enc_B, enc_T, enc_Gm, enc_Gp, enc_E1, e1v_cyc pr hc]
    unfold Aof Bof GmOf GpOf
    by_cases h : φ (Dd.xv v) = true
    · simp [h, (mem_selU Dd φ v).2 h]
    · have h' : v ∉ selU Dd φ := fun h'' => h ((mem_selU Dd φ v).1 h'')
      simp [h, h']

end cyc

/-! ## (ii), (iii) The colourings and the identities -/

section cycid

variable {V : Type} [Fintype V] (D : Digraph V) (U : Finset V)

lemma reach_const {p : ℕ} (c : U → Fin p) (hc : ∀ u v : U, D.Adj u v → c u = c v) :
    ∀ x y, ReachIn D ↑U x y → ∀ (hx : x ∈ U) (hy : y ∈ U), c ⟨x, hx⟩ = c ⟨y, hy⟩ := by
  intro x y hxy
  induction hxy with
  | refl => intro _ _; rfl
  | @tail b d _ hbd ih =>
    intro hx hy
    obtain ⟨hb, hd, hadj⟩ := hbd
    exact (ih hx hb).trans (hc ⟨b, hb⟩ ⟨d, hd⟩ hadj)

lemma cls_of_arc (h : CyclicOn D (↑U : Set V)) {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (hadj : D.Adj u v) : cls D U v = cls D U u := by
  apply cls_eq
  have huv : adjIn D ↑U u v := ⟨hu, hv, hadj⟩
  exact Finset.mem_filter.2 ⟨hv, h u v huv, reach_single D huv⟩

/-- The colourings constant along the arcs number `p^{c}` when every arc lies on a cycle. -/
theorem card_const (h : CyclicOn D (↑U : Set V)) (p : ℕ) :
    (univ.filter (fun c : U → Fin p => ∀ u v : U, D.Adj u v → c u = c v)).card =
      p ^ (comps D U).card := by
  have hmem : ∀ u : U, cls D U u ∈ comps D U := fun u => Finset.mem_image_of_mem _ u.2
  have hrep : ∀ C : comps D U, ∃ s ∈ U, cls D U s = C.1 := fun C => Finset.mem_image.1 C.2
  choose rep hrepU hrepC using hrep
  have hcard : (univ : Finset (comps D U → Fin p)).card = p ^ (comps D U).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun g _ => fun u => g ⟨cls D U u, hmem u⟩) ?_ ?_ ?_
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro u v huv
    congr 2
    exact (cls_of_arc D U h u.2 v.2 huv).symm
  · intro g1 _ g2 _ hg
    funext C
    have := congrFun hg ⟨rep C, hrepU C⟩
    simp only at this
    have hC : (⟨cls D U (rep C), hmem ⟨rep C, hrepU C⟩⟩ : comps D U) = C := Subtype.ext (hrepC C)
    rwa [hC] at this
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨fun C => c ⟨rep C, hrepU C⟩, Finset.mem_univ _, funext fun u => ?_⟩
    simp only
    have hu : (u : V) ∈ cls D U (rep ⟨cls D U u, hmem u⟩) := by
      rw [hrepC]; exact self_mem_cls D u.2
    exact reach_const D U c hc _ _ (Finset.mem_filter.1 hu).2.2 _ _

lemma strong_cyc (h : StrongOn D (↑U : Set V)) : CyclicOn D (↑U : Set V) :=
  fun u v huv => h.2 v huv.2.1 u huv.1

lemma strong_iff : StrongOn D (↑U : Set V) ↔ (comps D U).card = 1 := by
  constructor
  · rintro ⟨⟨s, hs⟩, hall⟩
    rw [Finset.card_eq_one]
    refine ⟨cls D U s, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_image_of_mem _ hs, ?_⟩⟩
    intro C hC
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hC
    exact cls_eq D (Finset.mem_filter.2 ⟨hu, hall u hu s hs, hall s hs u hu⟩)
  · intro h1
    obtain ⟨C, hC⟩ := Finset.card_eq_one.1 h1
    have hne : U.Nonempty := by
      by_contra hU
      rw [Finset.not_nonempty_iff_eq_empty] at hU
      simp [comps, hU] at hC
    refine ⟨hne, fun u hu v hv => ?_⟩
    have h1 : cls D U u ∈ comps D U := Finset.mem_image_of_mem _ hu
    have h2 : cls D U v ∈ comps D U := Finset.mem_image_of_mem _ hv
    rw [hC, Finset.mem_singleton] at h1 h2
    have : v ∈ cls D U u := by rw [h1, ← h2]; exact self_mem_cls D hv
    exact (Finset.mem_filter.1 this).2.2

lemma comps_card_le : (comps D U).card ≤ U.card := Finset.card_image_le

end cycid

lemma lag_coeff (s : Finset ℕ) (P : Polynomial ℚ) (hP : P.natDegree < s.card) (k : ℕ) :
    P.coeff k = ∑ j ∈ s, (lagBasis s j).coeff k * P.eval (j : ℚ) := by
  have hinj : Set.InjOn (fun k : ℕ => (k : ℚ)) (s : Set ℕ) :=
    fun a _ b _ h => by simpa using h
  have hdeg : P.degree < s.card := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast hP
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm]
  rfl

section cycfinal

open PaperII.Batch2.DirectedProof

variable {t : ℕ} (Dd : DirData t) (φ : Fin Dd.D.I.nX → Bool)

lemma omega_lag : ∑ qq ∈ Finset.range (Dd.nH + 1), lagAt (Finset.range (Dd.nH + 1)) qq (-1) *
    (cntAll Dd.H false (selU Dd φ) qq : ℚ) = (F Dd.H false (selU Dd φ) : ℚ) := by
  have hex := lag_exact (Finset.range (Dd.nH + 1)) (ordPoly Dd.H false (selU Dd φ))
    (by rw [Finset.card_range]; have := ordPoly_degree Dd.H false (selU Dd φ)
        have := card_selU Dd φ; omega) (-1)
  rw [ordPoly_neg_one] at hex
  rw [hex]
  refine Finset.sum_congr rfl fun qq _ => ?_
  rw [ordPoly_nat]

lemma pow_deg (h : CyclicOn Dd.H (↑(selU Dd φ) : Set (Fin Dd.nH))) :
    (Polynomial.X ^ (comps Dd.H (selU Dd φ)).card : Polynomial ℚ).natDegree <
      (Finset.range (Dd.nH + 1)).card := by
  rw [Polynomial.natDegree_X_pow, Finset.card_range]
  have := comps_card_le Dd.H (selU Dd φ); have := card_selU Dd φ; omega

lemma Gam_eq (h : CyclicOn Dd.H (↑(selU Dd φ) : Set (Fin Dd.nH))) (p : ℕ) :
    Gam Dd φ p = p ^ (comps Dd.H (selU Dd φ)).card := by
  unfold Gam; convert card_const Dd.H (selU Dd φ) h p

theorem dirScalar_cyclic : DirScalar .cyclic := by
  intro t Dd φ
  unfold Lfun
  dsimp only
  simp_rw [g_cyc Dd φ .cyclic (Or.inl rfl)]
  have : ∀ p qq : ℕ, lagAt (Finset.range (Dd.nH + 1)) p (-1) *
      lagAt (Finset.range (Dd.nH + 1)) qq (-1) *
      ((Gam Dd φ p : ℚ) * (cntAll Dd.H false (selU Dd φ) qq : ℚ)) =
      (lagAt (Finset.range (Dd.nH + 1)) p (-1) * Gam Dd φ p) *
      (lagAt (Finset.range (Dd.nH + 1)) qq (-1) * cntAll Dd.H false (selU Dd φ) qq) :=
    fun p qq => by ring
  simp_rw [this, ← Finset.sum_mul_sum, omega_lag]
  unfold DirData.holds
  rw [← coe_selU]
  split_ifs with h
  · rw [F_weak_cyclic Dd.H _ h]
    have hG : ∀ p : ℕ, (Gam Dd φ p : ℚ) =
        (Polynomial.X ^ (comps Dd.H (selU Dd φ)).card : Polynomial ℚ).eval (p : ℚ) := by
      intro p; rw [Gam_eq Dd φ h]; simp
    simp_rw [hG]
    rw [← lag_exact _ _ (pow_deg Dd φ h)]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]; push_cast
    rw [← mul_pow]; norm_num
  · rw [F_weak_not_cyclic Dd.H _ h]; simp

theorem dirScalar_strong : DirScalar .strong := by
  intro t Dd φ
  unfold Lfun
  dsimp only
  simp_rw [g_cyc Dd φ .strong (Or.inr rfl)]
  have : ∀ p qq : ℕ, (lagBasis (Finset.range (Dd.nH + 1)) p).coeff 1 *
      lagAt (Finset.range (Dd.nH + 1)) qq (-1) *
      ((Gam Dd φ p : ℚ) * (cntAll Dd.H false (selU Dd φ) qq : ℚ)) =
      ((lagBasis (Finset.range (Dd.nH + 1)) p).coeff 1 * Gam Dd φ p) *
      (lagAt (Finset.range (Dd.nH + 1)) qq (-1) * cntAll Dd.H false (selU Dd φ) qq) :=
    fun p qq => by ring
  simp_rw [this, ← Finset.sum_mul_sum, omega_lag]
  unfold DirData.holds
  rw [← coe_selU]
  by_cases hc : CyclicOn Dd.H (↑(selU Dd φ) : Set (Fin Dd.nH))
  · rw [F_weak_cyclic Dd.H _ hc]
    have hG : ∀ p : ℕ, (Gam Dd φ p : ℚ) =
        (Polynomial.X ^ (comps Dd.H (selU Dd φ)).card : Polynomial ℚ).eval (p : ℚ) := by
      intro p; rw [Gam_eq Dd φ hc]; simp
    simp_rw [hG]
    rw [← lag_coeff _ _ (pow_deg Dd φ hc), Polynomial.coeff_X_pow]
    by_cases h1 : (comps Dd.H (selU Dd φ)).card = 1
    · rw [if_pos h1.symm, if_pos ((strong_iff Dd.H _).2 h1), h1]; norm_num
    · rw [if_neg (Ne.symm h1), if_neg (fun h => h1 ((strong_iff Dd.H _).1 h))]; simp
  · rw [F_weak_not_cyclic Dd.H _ hc, if_neg (fun h => hc (strong_cyc Dd.H _ h))]; simp

end cycfinal

/-! ## (iv) Rooted -/

section rooted

open PaperII.Batch2.DirectedProof

variable {t : ℕ} (Dd : DirData t) (φ : Fin Dd.D.I.nX → Bool)

/-- `R_φ`: the vertices reachable from `r` in `D_φ`. -/
def Rr : Finset (Fin Dd.nH) := (selU Dd φ).filter fun v => ReachIn Dd.H ↑(selU Dd φ) Dd.r v

/-- `U_φ ∖ R_φ`. -/
def Mr : Finset (Fin Dd.nH) := selU Dd φ \ Rr Dd φ

lemma Rr_sub : Rr Dd φ ⊆ selU Dd φ := Finset.filter_subset _ _

lemma r_mem_Rr (hr : Dd.r ∈ selU Dd φ) : Dd.r ∈ Rr Dd φ :=
  Finset.mem_filter.2 ⟨hr, Relation.ReflTransGen.refl⟩

lemma Rr_closed {u v : Fin Dd.nH} (hu : u ∈ Rr Dd φ) (hv : v ∈ selU Dd φ) (h : Dd.H.Adj u v) :
    v ∈ Rr Dd φ := by
  obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
  exact Finset.mem_filter.2 ⟨hv, hu2.tail ⟨hu1, hv, h⟩⟩

/-- Extend a map on `U ∖ R` by the largest value on `R`. -/
def extR {qq : ℕ} (hq : 1 ≤ qq) (b : Mr Dd φ → Fin qq) : selU Dd φ → Fin qq := fun u =>
  if h : u.1 ∈ Rr Dd φ then ⟨qq - 1, by omega⟩ else b ⟨u.1, Finset.mem_sdiff.2 ⟨u.2, h⟩⟩

lemma g_rooted_zero (qq : ℕ) (hr : Dd.r ∉ selU Dd φ) : gfun Dd .rooted 0 qq φ = 0 := by
  unfold gfun
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [EW_eval]
  have : vval Dd φ e .rooted Dd.r = 0 := by
    unfold vval
    have : ¬ φ (Dd.xv Dd.r) = true := fun h => hr ((mem_selU Dd φ _).2 h)
    simp [this]
  rw [Finset.prod_eq_zero (Finset.mem_univ _) this, mul_zero]

theorem g_rooted (qq : ℕ) (hq : 1 ≤ qq) (hr : Dd.r ∈ selU Dd φ) :
    gfun Dd .rooted 0 qq φ = (cntAll Dd.H false (Mr Dd φ) qq : ℚ) := by
  unfold gfun cntAll
  simp_rw [EW_eval]
  rw [Finset.cast_card]
  symm
  refine Finset.sum_bij_ne_zero (fun b _ _ => enc Dd .rooted 0 qq (Aof Dd φ (extR Dd φ hq b))
    (Bof Dd φ (extR Dd φ hq b)) 0 0) ?_ ?_ ?_ ?_
  · intro b _ _
    refine enc_mem Dd _ _ _ _ _ _ _ (fun v => ?_) (fun v => ?_) (fun v => by simp [Cyc])
      (fun v => by simp [Cyc])
    · unfold Aof; split_ifs
      · have := (extR Dd φ hq b ⟨v, ‹_›⟩).isLt; omega
      · omega
    · unfold Bof; split_ifs
      · have := (extR Dd φ hq b ⟨v, ‹_›⟩).isLt; omega
      · omega
  · intro b _ _ b' _ _ h
    have := (enc_inj Dd _ _ _ h).1
    funext ⟨v, hv⟩
    have hvU := (Finset.mem_sdiff.1 hv).1
    have hvR := (Finset.mem_sdiff.1 hv).2
    have h2 := congrFun this v
    simp only [Aof, dif_pos hvU, extR, dif_neg hvR] at h2
    exact Fin.ext (by omega)
  · intro e he hne
    rw [mul_ne_zero_iff] at hne
    obtain ⟨h1, h2⟩ := hne
    have hok : ArcOK Dd e .rooted := by by_contra h; simp [h] at h1
    have hv : ∀ v, vval Dd φ e .rooted v ≠ 0 := fun v => (Finset.prod_ne_zero_iff.1 h2) v
      (Finset.mem_univ _)
    have hbox := (mem_extBox Dd _ _ _ e).1 he
    have hE1 : e (oE1 Dd) = qq := hbox.2.2.2.2.2.1
    have hrr : e (oA Dd Dd.r) = qq ∧ e (oB Dd Dd.r) = qq := by
      have := hv Dd.r; unfold vval at this; simp only [if_true] at this
      by_contra h; refine this (if_neg ?_); rw [hE1]; tauto
    have hsel : ∀ v, φ (Dd.xv v) = true → e (oA Dd v) = e (oB Dd v) := by
      intro v hs
      by_cases hvr : v = Dd.r
      · subst hvr; rw [hrr.1, hrr.2]
      have := hv v; unfold vval at this; simp only [hvr, hs, if_false] at this
      by_contra h; refine this (if_neg ?_); tauto
    have hun : ∀ v, φ (Dd.xv v) = false → e (oA Dd v) = qq + 1 ∧ e (oB Dd v) = 0 := by
      intro v hs
      by_cases hvr : v = Dd.r
      · exfalso; have := hv v; unfold vval at this; simp [hvr] at this
        subst hvr; simp [hs] at this
      have := hv v; unfold vval at this
      simp only [hvr, hs, if_false, Bool.false_eq_true, false_and, false_or, not_false_eq_true,
        true_and, hbox.1] at this
      by_contra h; exact this (if_neg h)
    -- on `R` the value is the largest
    have hR : ∀ v ∈ Rr Dd φ, e (oA Dd v) = qq := by
      intro v hv'
      obtain ⟨hvU, hreach⟩ := Finset.mem_filter.1 hv'
      clear hv'
      induction hreach with
      | refl => exact hrr.1
      | @tail b d hrb hbd ih =>
        obtain ⟨hb, hd, hadj⟩ := hbd
        have h1 := ih hb
        have h2 := (hok b d hadj).1
        simp only [if_neg (show DirProp.rooted ≠ .acyclic by simp)] at h2
        have h3 := hsel b ((mem_selU Dd φ b).1 hb)
        have h4 := hsel d ((mem_selU Dd φ d).1 hd)
        have h5 := (hbox.2.2.1 d).2
        omega
    refine ⟨fun x => ⟨(e (oA Dd x.1) - 1).toNat, ?_⟩, ?_, ?_, ?_⟩
    · have hs := (mem_selU Dd φ x.1).1 (Finset.mem_sdiff.1 x.2).1
      have := hsel x.1 hs; have := (hbox.2.1 x.1).1; have := (hbox.2.2.1 x.1).2; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv
      have hu := (mem_selU Dd φ u.1).1 (Finset.mem_sdiff.1 u.2).1
      have := (hok u v huv).1
      simp only [if_neg (show DirProp.rooted ≠ .acyclic by simp)] at this
      have := hsel u hu; have := (hbox.2.1 u.1).1; have := (hbox.2.1 v.1).1
      show (⟨_, _⟩ : Fin qq) ≤ ⟨_, _⟩
      rw [Fin.mk_le_mk]; omega
    · simp
    · conv_rhs => rw [eq_enc Dd _ _ _ e he]
      have hgm : ∀ v, e (oGm Dd v) = 0 := fun v => by
        have := hbox.2.2.2.1 v; simp [Cyc] at this; omega
      have hgp : ∀ v, e (oGp Dd v) = 0 := fun v => by
        have := hbox.2.2.2.2.1 v; simp [Cyc] at this; omega
      have key : ∀ v (h : v ∈ selU Dd φ), ((extR Dd φ hq (fun x => ⟨(e (oA Dd x.1) - 1).toNat,
          by have hs := (mem_selU Dd φ x.1).1 (Finset.mem_sdiff.1 x.2).1
             have := hsel x.1 hs; have := (hbox.2.1 x.1).1; have := (hbox.2.2.1 x.1).2
             omega⟩) ⟨v, h⟩ : ℕ) : ℤ) + 1 = e (oA Dd v) := by
        intro v h
        have hA := (hbox.2.1 v).1
        have := Int.toNat_of_nonneg (show 0 ≤ e (oA Dd v) - 1 by omega)
        unfold extR
        by_cases hvR : v ∈ Rr Dd φ
        · rw [dif_pos hvR]; have := hR v hvR; dsimp only; omega
        · rw [dif_neg hvR]; dsimp only; omega
      congr 1
      · funext v; unfold Aof
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h]; exact key v h
        · rw [dif_neg h]; exact (hun v (nsel Dd φ v h)).1.symm
      · funext v; unfold Bof
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h, key v h]; exact hsel v ((mem_selU Dd φ v).1 h)
        · rw [dif_neg h]; exact (hun v (nsel Dd φ v h)).2.symm
      · funext v; exact (hgm v).symm
      · funext v; exact (hgp v).symm
  · intro b hb _
    have hm := (Finset.mem_filter.1 hb).2
    have hok : ArcOK Dd (enc Dd .rooted 0 qq (Aof Dd φ (extR Dd φ hq b))
        (Bof Dd φ (extR Dd φ hq b)) 0 0) .rooted := by
      intro u v huv
      refine ⟨?_, fun h => by simp [Cyc] at h⟩
      rw [if_neg (show DirProp.rooted ≠ .acyclic by simp)]
      simp only [enc_A, enc_B]
      unfold Aof Bof
      split_ifs with h1 h2 h2
      · unfold extR
        split_ifs with h3 h4 h4
        · simp
        · exact absurd (Rr_closed Dd φ h3 h2 huv) h4
        · have := (b ⟨u, Finset.mem_sdiff.2 ⟨h1, h3⟩⟩).isLt; dsimp only; omega
        · have := hm ⟨u, Finset.mem_sdiff.2 ⟨h1, h3⟩⟩ ⟨v, Finset.mem_sdiff.2 ⟨h2, h4⟩⟩ huv
          simp only [rel, Fin.le_def] at this
          simp only; omega
      · have := (extR Dd φ hq b ⟨u, h1⟩).isLt; omega
      · have := (extR Dd φ hq b ⟨v, h2⟩).isLt; omega
      · omega
    have hsep : SepOK Dd φ .rooted := fun h => by cases h
    rw [if_pos ⟨hok, hsep⟩, one_mul]
    symm
    refine Finset.prod_eq_one fun v _ => ?_
    unfold vval
    simp only [enc_A, enc_B, enc_T, enc_E1, e1v]
    unfold Aof Bof
    by_cases hvr : v = Dd.r
    · subst hvr
      have hR := r_mem_Rr Dd φ hr
      simp only [if_true, dif_pos hr, (mem_selU Dd φ _).1 hr, extR, dif_pos hR]
      simp; omega
    · by_cases h : φ (Dd.xv v) = true
      · simp [hvr, h, (mem_selU Dd φ v).2 h]
      · have h' : v ∉ selU Dd φ := fun h'' => h ((mem_selU Dd φ v).1 h'')
        simp [hvr, h, h']

lemma card_Mr (hr : Dd.r ∈ selU Dd φ) : (Mr Dd φ).card < Dd.nH := by
  unfold Mr
  have h1 := Finset.card_sdiff_add_card_eq_card (Rr_sub Dd φ)
  have h2 : 0 < (Rr Dd φ).card := Finset.card_pos.2 ⟨_, r_mem_Rr Dd φ hr⟩
  have h3 := card_selU Dd φ
  omega

theorem dirScalar_rooted : DirScalar .rooted := by
  intro t Dd φ
  unfold Lfun
  dsimp only
  unfold DirData.holds RootedOn
  rw [← coe_selU]
  by_cases hr : Dd.r ∈ selU Dd φ
  · have hg : ∀ qq ∈ Finset.Icc 1 Dd.nH, lagAt (Finset.Icc 1 Dd.nH) qq 0 * gfun Dd .rooted 0 qq φ
        = lagAt (Finset.Icc 1 Dd.nH) qq 0 * (ordPoly Dd.H false (Mr Dd φ)).eval (qq : ℚ) := by
      intro qq hqq
      rw [g_rooted Dd φ qq (Finset.mem_Icc.1 hqq).1 hr, ordPoly_nat]
    rw [Finset.sum_congr rfl hg, ← lag_exact _ _ (by
      rw [Nat.card_Icc]; have := ordPoly_degree Dd.H false (Mr Dd φ)
      have := card_Mr Dd φ hr; omega), ordPoly_zero]
    have hiff : (Dd.r ∈ (↑(selU Dd φ) : Set (Fin Dd.nH)) ∧
        ∀ v ∈ (↑(selU Dd φ) : Set (Fin Dd.nH)), ReachIn Dd.H ↑(selU Dd φ) Dd.r v) ↔
        Mr Dd φ = ∅ := by
      constructor
      · rintro ⟨-, h⟩
        unfold Mr
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro v hv
        exact Finset.mem_filter.2 ⟨hv, h v hv⟩
      · intro h
        unfold Mr at h
        rw [Finset.sdiff_eq_empty_iff_subset] at h
        exact ⟨hr, fun v hv => (Finset.mem_filter.1 (h hv)).2⟩
    by_cases hM : Mr Dd φ = ∅
    · rw [if_pos hM, if_pos (hiff.2 hM)]
    · rw [if_neg hM, if_neg (fun h => hM (hiff.1 h))]
  · have : ∀ qq ∈ Finset.Icc 1 Dd.nH,
        lagAt (Finset.Icc 1 Dd.nH) qq 0 * gfun Dd .rooted 0 qq φ = 0 := by
      intro qq _; rw [g_rooted_zero Dd φ qq hr, mul_zero]
    rw [Finset.sum_eq_zero this, if_neg (fun h => hr h.1)]

end rooted

/-! ## (v) Separated -/

section sep

open PaperII.Batch2.DirectedProof

variable {t : ℕ} (Dd : DirData t) (φ : Fin Dd.D.I.nX → Bool)

/-- `R_φ`: reachable from a vertex of `W ∩ U`. -/
def Rs : Finset (Fin Dd.nH) :=
  (selU Dd φ).filter fun v => ∃ w ∈ selU Dd φ, w ∈ Dd.W ∧ ReachIn Dd.H ↑(selU Dd φ) w v

/-- `R'_φ`: a vertex of `T ∩ U` is reachable from it. -/
def Rs' : Finset (Fin Dd.nH) :=
  (selU Dd φ).filter fun v => ∃ x ∈ selU Dd φ, x ∈ Dd.T ∧ ReachIn Dd.H ↑(selU Dd φ) v x

/-- `M_φ`. -/
def Ms : Finset (Fin Dd.nH) := selU Dd φ \ (Rs Dd φ ∪ Rs' Dd φ)

lemma card_Ms : (Ms Dd φ).card ≤ Dd.nH :=
  (Finset.card_le_card Finset.sdiff_subset).trans (card_selU Dd φ)

lemma vval_sep_ne (e : Fin (4 * Dd.nH + 3) → ℤ) (v : Fin Dd.nH)
    (h : vval Dd φ e .separated v ≠ 0) :
    (φ (Dd.xv v) = true → e (oA Dd v) = e (oB Dd v) ∧ (v ∈ Dd.W → e (oA Dd v) = e (oE1 Dd)) ∧
      (v ∈ Dd.T → v ∉ Dd.W → e (oA Dd v) = e (oE2 Dd))) ∧
    (φ (Dd.xv v) = false → e (oA Dd v) = e (oT Dd) ∧ e (oB Dd v) = 0) := by
  unfold vval at h
  by_cases hs : φ (Dd.xv v) = true
  · have hs' : ¬ φ (Dd.xv v) = false := by simp [hs]
    refine ⟨fun _ => ?_, fun h' => absurd h' hs'⟩
    by_cases hW : v ∈ Dd.W
    · simp only [hW, true_or, if_true, hs, not_true_eq_false, false_and, or_false] at h
      split_ifs at h with hh
      · exact ⟨hh.2.1.trans hh.2.2.symm, fun _ => hh.2.1, fun _ hn => absurd hW hn⟩
      · exact absurd rfl h
    · by_cases hT : v ∈ Dd.T
      · simp only [hW, hT, or_true, if_true, if_false, hs, not_true_eq_false, false_and,
          or_false] at h
        split_ifs at h with hh
        · exact ⟨hh.2.1.trans hh.2.2.symm, fun hw => absurd hw hW, fun _ _ => hh.2.1⟩
        · exact absurd rfl h
      · simp only [hW, hT, or_false, if_false, hs, not_true_eq_false, false_and,
          or_false] at h
        split_ifs at h with hh
        · exact ⟨hh.2, fun hw => absurd hw hW, fun ht => absurd ht hT⟩
        · exact absurd rfl h
  · have hs' : φ (Dd.xv v) = false := by simpa using hs
    refine ⟨fun h' => absurd h' hs, fun _ => ?_⟩
    dsimp only at h
    split_ifs at h <;> first | exact absurd rfl h |
      (rename_i hh; tauto)

/-- Facts read off a nonzero term (v). -/
structure SepFacts (qq : ℕ) (e : Fin (4 * Dd.nH + 3) → ℤ) : Prop where
  sel : ∀ v, φ (Dd.xv v) = true → e (oA Dd v) = e (oB Dd v)
  un : ∀ v, φ (Dd.xv v) = false → e (oA Dd v) = qq + 1 ∧ e (oB Dd v) = 0
  w : ∀ v, φ (Dd.xv v) = true → v ∈ Dd.W → e (oA Dd v) = qq
  t : ∀ v, φ (Dd.xv v) = true → v ∈ Dd.T → v ∉ Dd.W → e (oA Dd v) = 1

lemma sep_facts (qq : ℕ) (e : Fin (4 * Dd.nH + 3) → ℤ) (he : e ∈ extBox Dd .separated 0 qq)
    (hv : ∀ v, vval Dd φ e .separated v ≠ 0) : SepFacts Dd φ qq e := by
  have hbox := (mem_extBox Dd _ _ _ e).1 he
  have hE1 : e (oE1 Dd) = qq := hbox.2.2.2.2.2.1
  have hE2 : e (oE2 Dd) = 1 := by have := hbox.2.2.2.2.2.2; simpa using this
  refine ⟨fun v hs => ?_, fun v hs => ?_, fun v hs hw => ?_, fun v hs ht hw => ?_⟩
  · exact ((vval_sep_ne Dd φ e v (hv v)).1 hs).1
  · have := (vval_sep_ne Dd φ e v (hv v)).2 hs; rw [hbox.1] at this; exact this
  · rw [((vval_sep_ne Dd φ e v (hv v)).1 hs).2.1 hw, hE1]
  · rw [((vval_sep_ne Dd φ e v (hv v)).1 hs).2.2 ht hw, hE2]

lemma reach_mono_e (qq : ℕ) (e : Fin (4 * Dd.nH + 3) → ℤ) (hF : SepFacts Dd φ qq e)
    (hok : ArcOK Dd e .separated) :
    ∀ x y, ReachIn Dd.H ↑(selU Dd φ) x y → x ∈ selU Dd φ → e (oA Dd x) ≤ e (oA Dd y) := by
  intro x y hxy hx
  induction hxy with
  | refl => exact le_refl _
  | @tail b d _ hbd ih =>
    obtain ⟨hb, hd, hadj⟩ := hbd
    have h2 := (hok b d hadj).1
    simp only [if_neg (show DirProp.separated ≠ .acyclic by simp)] at h2
    have := hF.sel b ((mem_selU Dd φ b).1 hb)
    exact ih.trans (by omega)

lemma sepOn_iff : SeparatedOn Dd.H (↑(selU Dd φ) : Set (Fin Dd.nH)) ↑Dd.W ↑Dd.T ↔
    ∀ w ∈ selU Dd φ, w ∈ Dd.W → ∀ x ∈ selU Dd φ, x ∈ Dd.T →
      ¬ ReachIn Dd.H ↑(selU Dd φ) w x := by
  unfold SeparatedOn
  constructor
  · intro h w hw hwW x hx hxT; exact h w ⟨hwW, hw⟩ x ⟨hxT, hx⟩
  · rintro h w ⟨hwW, hw⟩ x ⟨hxT, hx⟩; exact h w hw hwW x hx hxT

lemma g_sep_zero (qq : ℕ) (hq : 2 ≤ qq)
    (hS : ¬ SeparatedOn Dd.H (↑(selU Dd φ) : Set (Fin Dd.nH)) ↑Dd.W ↑Dd.T) :
    gfun Dd .separated 0 qq φ = 0 := by
  rw [sepOn_iff] at hS
  simp only [not_forall, not_not, exists_prop] at hS
  obtain ⟨w, hw, hwW, x, hx, hxT, hreach⟩ := hS
  unfold gfun
  refine Finset.sum_eq_zero fun e he => ?_
  rw [EW_eval]
  by_contra hne
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  have hok : ArcOK Dd e .separated ∧ SepOK Dd φ .separated := by by_contra h; simp [h] at h1
  have hv : ∀ v, vval Dd φ e .separated v ≠ 0 := fun v => (Finset.prod_ne_zero_iff.1 h2) v
    (Finset.mem_univ _)
  have hF := sep_facts Dd φ qq e he hv
  have hxW : x ∉ Dd.W := by
    intro hxW
    have := hok.2 rfl x hxW hxT
    rw [(mem_selU Dd φ x).1 hx] at this; simp at this
  have h3 := reach_mono_e Dd φ qq e hF hok.1 w x hreach hw
  rw [hF.w w ((mem_selU Dd φ w).1 hw) hwW, hF.t x ((mem_selU Dd φ x).1 hx) hxT hxW] at h3
  omega

lemma Rs_sub : Rs Dd φ ⊆ selU Dd φ := Finset.filter_subset _ _
lemma Rs'_sub : Rs' Dd φ ⊆ selU Dd φ := Finset.filter_subset _ _

lemma W_Rs {v : Fin Dd.nH} (hv : v ∈ selU Dd φ) (hW : v ∈ Dd.W) : v ∈ Rs Dd φ :=
  Finset.mem_filter.2 ⟨hv, v, hv, hW, Relation.ReflTransGen.refl⟩

lemma T_Rs' {v : Fin Dd.nH} (hv : v ∈ selU Dd φ) (hT : v ∈ Dd.T) : v ∈ Rs' Dd φ :=
  Finset.mem_filter.2 ⟨hv, v, hv, hT, Relation.ReflTransGen.refl⟩

lemma Rs_closed {u v : Fin Dd.nH} (hu : u ∈ Rs Dd φ) (hv : v ∈ selU Dd φ) (h : Dd.H.Adj u v) :
    v ∈ Rs Dd φ := by
  obtain ⟨hu1, w, hw, hwW, hr⟩ := Finset.mem_filter.1 hu
  exact Finset.mem_filter.2 ⟨hv, w, hw, hwW, hr.tail ⟨hu1, hv, h⟩⟩

lemma Rs'_closed {u v : Fin Dd.nH} (hv : v ∈ Rs' Dd φ) (hu : u ∈ selU Dd φ) (h : Dd.H.Adj u v) :
    u ∈ Rs' Dd φ := by
  obtain ⟨hv1, x, hx, hxT, hr⟩ := Finset.mem_filter.1 hv
  exact Finset.mem_filter.2 ⟨hu, x, hx, hxT, Relation.ReflTransGen.head ⟨hu, hv1, h⟩ hr⟩

variable {Dd φ} in
lemma disj (hS : SeparatedOn Dd.H (↑(selU Dd φ) : Set (Fin Dd.nH)) ↑Dd.W ↑Dd.T)
    {v : Fin Dd.nH} (h1 : v ∈ Rs Dd φ) (h2 : v ∈ Rs' Dd φ) : False := by
  obtain ⟨-, w, hw, hwW, hr⟩ := Finset.mem_filter.1 h1
  obtain ⟨-, x, hx, hxT, hr'⟩ := Finset.mem_filter.1 h2
  exact (sepOn_iff Dd φ).1 hS w hw hwW x hx hxT (hr.trans hr')

/-- Extend a map on `M` by the largest value on `R` and the smallest on `R'`. -/
def extS {qq : ℕ} (hq : 2 ≤ qq) (b : Ms Dd φ → Fin qq) : selU Dd φ → Fin qq := fun u =>
  if h : u.1 ∈ Rs Dd φ then ⟨qq - 1, by omega⟩
  else if h' : u.1 ∈ Rs' Dd φ then ⟨0, by omega⟩
  else b ⟨u.1, Finset.mem_sdiff.2 ⟨u.2, by simp [h, h']⟩⟩

theorem g_sep (qq : ℕ) (hq : 2 ≤ qq)
    (hS : SeparatedOn Dd.H (↑(selU Dd φ) : Set (Fin Dd.nH)) ↑Dd.W ↑Dd.T) :
    gfun Dd .separated 0 qq φ = (cntAll Dd.H false (Ms Dd φ) qq : ℚ) := by
  unfold gfun cntAll
  simp_rw [EW_eval]
  rw [Finset.cast_card]
  symm
  refine Finset.sum_bij_ne_zero (fun b _ _ => enc Dd .separated 0 qq
    (Aof Dd φ (extS Dd φ hq b)) (Bof Dd φ (extS Dd φ hq b)) 0 0) ?_ ?_ ?_ ?_
  · intro b _ _
    refine enc_mem Dd _ _ _ _ _ _ _ (fun v => ?_) (fun v => ?_) (fun v => by simp [Cyc])
      (fun v => by simp [Cyc])
    · unfold Aof; split_ifs
      · have := (extS Dd φ hq b ⟨v, ‹_›⟩).isLt; omega
      · omega
    · unfold Bof; split_ifs
      · have := (extS Dd φ hq b ⟨v, ‹_›⟩).isLt; omega
      · omega
  · intro b _ _ b' _ _ h
    have := (enc_inj Dd _ _ _ h).1
    funext ⟨v, hv⟩
    have hvU := (Finset.mem_sdiff.1 hv).1
    have hvR : v ∉ Rs Dd φ := fun h' => (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_left _ h')
    have hvR' : v ∉ Rs' Dd φ := fun h' => (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_right _ h')
    have h2 := congrFun this v
    simp only [Aof, dif_pos hvU, extS, dif_neg hvR, dif_neg hvR'] at h2
    exact Fin.ext (by omega)
  · intro e he hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    have hok : ArcOK Dd e .separated ∧ SepOK Dd φ .separated := by by_contra h; simp [h] at h1
    have hv : ∀ v, vval Dd φ e .separated v ≠ 0 := fun v => (Finset.prod_ne_zero_iff.1 h2) v
      (Finset.mem_univ _)
    have hbox := (mem_extBox Dd _ _ _ e).1 he
    have hF := sep_facts Dd φ qq e he hv
    have hle : ∀ v ∈ selU Dd φ, 1 ≤ e (oA Dd v) ∧ e (oA Dd v) ≤ qq := fun v hv' => by
      have := hF.sel v ((mem_selU Dd φ v).1 hv'); have := (hbox.2.1 v).1
      have := (hbox.2.2.1 v).2; omega
    have hR : ∀ v ∈ Rs Dd φ, e (oA Dd v) = qq := by
      intro v hv'
      obtain ⟨hvU, w, hw, hwW, hr⟩ := Finset.mem_filter.1 hv'
      have h3 := reach_mono_e Dd φ qq e hF hok.1 w v hr hw
      rw [hF.w w ((mem_selU Dd φ w).1 hw) hwW] at h3
      have := (hle v hvU).2; omega
    have hR' : ∀ v ∈ Rs' Dd φ, e (oA Dd v) = 1 := by
      intro v hv'
      obtain ⟨hvU, x, hx, hxT, hr⟩ := Finset.mem_filter.1 hv'
      have hxW : x ∉ Dd.W := by
        intro hxW
        have := hok.2 rfl x hxW hxT
        rw [(mem_selU Dd φ x).1 hx] at this; simp at this
      have h3 := reach_mono_e Dd φ qq e hF hok.1 v x hr hvU
      rw [hF.t x ((mem_selU Dd φ x).1 hx) hxT hxW] at h3
      have := (hle v hvU).1; omega
    refine ⟨fun x => ⟨(e (oA Dd x.1) - 1).toNat, ?_⟩, ?_, ?_, ?_⟩
    · have := hle x.1 (Finset.mem_sdiff.1 x.2).1; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v huv
      have hu := (mem_selU Dd φ u.1).1 (Finset.mem_sdiff.1 u.2).1
      have := (hok.1 u v huv).1
      simp only [if_neg (show DirProp.separated ≠ .acyclic by simp)] at this
      have := hF.sel u hu; have := (hbox.2.1 u.1).1; have := (hbox.2.1 v.1).1
      show (⟨_, _⟩ : Fin qq) ≤ ⟨_, _⟩
      rw [Fin.mk_le_mk]; omega
    · simp
    · conv_rhs => rw [eq_enc Dd _ _ _ e he]
      have hgm : ∀ v, e (oGm Dd v) = 0 := fun v => by
        have := hbox.2.2.2.1 v; simp [Cyc] at this; omega
      have hgp : ∀ v, e (oGp Dd v) = 0 := fun v => by
        have := hbox.2.2.2.2.1 v; simp [Cyc] at this; omega
      have key : ∀ v (h : v ∈ selU Dd φ), ((extS Dd φ hq (fun x => ⟨(e (oA Dd x.1) - 1).toNat,
          by have := hle x.1 (Finset.mem_sdiff.1 x.2).1; omega⟩) ⟨v, h⟩ : ℕ) : ℤ) + 1 =
            e (oA Dd v) := by
        intro v h
        have := hle v h
        have := Int.toNat_of_nonneg (show 0 ≤ e (oA Dd v) - 1 by omega)
        unfold extS
        by_cases hvR : v ∈ Rs Dd φ
        · rw [dif_pos hvR]; have := hR v hvR; dsimp only; omega
        · rw [dif_neg hvR]
          by_cases hvR' : v ∈ Rs' Dd φ
          · rw [dif_pos hvR']; have := hR' v hvR'; dsimp only; omega
          · rw [dif_neg hvR']; dsimp only; omega
      congr 1
      · funext v; unfold Aof
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h]; exact key v h
        · rw [dif_neg h]; exact (hF.un v (nsel Dd φ v h)).1.symm
      · funext v; unfold Bof
        by_cases h : v ∈ selU Dd φ
        · rw [dif_pos h, key v h]; exact hF.sel v ((mem_selU Dd φ v).1 h)
        · rw [dif_neg h]; exact (hF.un v (nsel Dd φ v h)).2.symm
      · funext v; exact (hgm v).symm
      · funext v; exact (hgp v).symm
  · intro b hb _
    have hm := (Finset.mem_filter.1 hb).2
    have hok : ArcOK Dd (enc Dd .separated 0 qq (Aof Dd φ (extS Dd φ hq b))
        (Bof Dd φ (extS Dd φ hq b)) 0 0) .separated := by
      intro u v huv
      refine ⟨?_, fun h => by simp [Cyc] at h⟩
      rw [if_neg (show DirProp.separated ≠ .acyclic by simp)]
      simp only [enc_A, enc_B]
      unfold Aof Bof
      split_ifs with h1 h2 h2
      · unfold extS
        by_cases hu : u ∈ Rs Dd φ
        · rw [dif_pos hu, dif_pos (Rs_closed Dd φ hu h2 huv)]
        · rw [dif_neg hu]
          by_cases hv : v ∈ Rs Dd φ
          · rw [dif_pos hv]
            split_ifs with hu'
            · dsimp only; omega
            · have := (b ⟨u, Finset.mem_sdiff.2 ⟨h1, by simp [hu, hu']⟩⟩).isLt; dsimp only; omega
          · rw [dif_neg hv]
            by_cases hu' : u ∈ Rs' Dd φ
            · rw [dif_pos hu']; split_ifs <;> dsimp only <;> omega
            · rw [dif_neg hu']
              by_cases hv' : v ∈ Rs' Dd φ
              · exact absurd (Rs'_closed Dd φ hv' h1 huv) hu'
              · rw [dif_neg hv']
                have := hm ⟨u, Finset.mem_sdiff.2 ⟨h1, by simp [hu, hu']⟩⟩
                  ⟨v, Finset.mem_sdiff.2 ⟨h2, by simp [hv, hv']⟩⟩ huv
                simp only [rel, Fin.le_def] at this
                dsimp only; omega
      · have := (extS Dd φ hq b ⟨u, h1⟩).isLt; omega
      · have := (extS Dd φ hq b ⟨v, h2⟩).isLt; omega
      · omega
    have hsep : SepOK Dd φ .separated := by
      intro _ v hW hT
      by_contra hs
      have hvU : v ∈ selU Dd φ := (mem_selU Dd φ v).2 (by simpa using hs)
      exact disj hS (W_Rs Dd φ hvU hW) (T_Rs' Dd φ hvU hT)
    rw [if_pos ⟨hok, hsep⟩, one_mul]
    symm
    refine Finset.prod_eq_one fun v _ => ?_
    unfold vval
    simp only [enc_A, enc_B, enc_T, enc_E1, enc_E2, e1v, if_true]
    unfold Aof Bof
    by_cases h : φ (Dd.xv v) = true
    · have hvU := (mem_selU Dd φ v).2 h
      simp only [h, dif_pos hvU, true_and, not_true_eq_false, false_and, or_false]
      by_cases hW : v ∈ Dd.W
      · have hR := W_Rs Dd φ hvU hW
        simp only [hW, true_or, if_true, extS, dif_pos hR]
        split_ifs with hh
        · rfl
        · exfalso; apply hh; exact ⟨by omega, by omega⟩
      · by_cases hT : v ∈ Dd.T
        · have hR' := T_Rs' Dd φ hvU hT
          have hR : v ∉ Rs Dd φ := fun hR => disj hS hR hR'
          simp only [hW, hT, or_true, if_true, if_false, extS, dif_neg hR, dif_pos hR']
          split_ifs with hh
          · rfl
          · exfalso; apply hh; push_cast; simp
        · simp only [hW, hT, or_false, if_false]
          simp
    · have h' : v ∉ selU Dd φ := fun h'' => h ((mem_selU Dd φ v).1 h'')
      simp only [h, dif_neg h', false_and, false_or, not_false_eq_true, true_and, and_self,
        if_true, ite_self]
      simp

lemma cntAll_one {V : Type} [Fintype V] (D : Digraph V) (U : Finset V) :
    cntAll D false U 1 = 1 := by
  unfold cntAll
  rw [Finset.filter_true_of_mem]
  · simp
  · intro a _ u v _
    simp only [rel]
    exact le_of_eq (Subsingleton.elim _ _)

theorem dirScalar_separated : DirScalar .separated := by
  intro t Dd φ
  unfold Lfun
  dsimp only
  unfold DirData.holds
  rw [← coe_selU]
  by_cases hS : SeparatedOn Dd.H (↑(selU Dd φ) : Set (Fin Dd.nH)) ↑Dd.W ↑Dd.T
  · have hg : ∀ qq ∈ Finset.Icc 2 (Dd.nH + 2),
        lagAt (Finset.Icc 2 (Dd.nH + 2)) qq 1 * gfun Dd .separated 0 qq φ
        = lagAt (Finset.Icc 2 (Dd.nH + 2)) qq 1 * (ordPoly Dd.H false (Ms Dd φ)).eval (qq : ℚ) := by
      intro qq hqq
      rw [g_sep Dd φ qq (Finset.mem_Icc.1 hqq).1 hS, ordPoly_nat]
    rw [Finset.sum_congr rfl hg, ← lag_exact _ _ (by
      rw [Nat.card_Icc]; have := ordPoly_degree Dd.H false (Ms Dd φ)
      have := card_Ms Dd φ; omega), if_pos hS]
    have := ordPoly_nat Dd.H false (Ms Dd φ) 1
    push_cast at this
    rw [this, cntAll_one]; simp
  · have : ∀ qq ∈ Finset.Icc 2 (Dd.nH + 2),
        lagAt (Finset.Icc 2 (Dd.nH + 2)) qq 1 * gfun Dd .separated 0 qq φ = 0 := by
      intro qq hqq; rw [g_sep_zero Dd φ qq (Finset.mem_Icc.1 hqq).1 hS, mul_zero]
    rw [Finset.sum_eq_zero this, if_neg hS]

end sep

/-- **thm:directed** (the five scalar identities give the identity `P_Π = post(Z)`). -/
theorem _root_.PaperII.Batch2.thmDirectedR : ThmDirectedR :=
  DirectedProof.thmDirectedR_of_scalar fun pr => by
    cases pr
    exacts [dirScalar_acyclic, dirScalar_cyclic, dirScalar_strong, dirScalar_rooted,
      dirScalar_separated]

end

end PaperII.Batch2.DirectedScalar

#print axioms PaperII.Batch2.DirectedScalar.dirScalar_acyclic
#print axioms PaperII.Batch2.DirectedScalar.dirScalar_cyclic
#print axioms PaperII.Batch2.DirectedScalar.dirScalar_strong
#print axioms PaperII.Batch2.DirectedScalar.dirScalar_rooted
#print axioms PaperII.Batch2.DirectedScalar.dirScalar_separated
#print axioms PaperII.Batch2.thmDirectedR
