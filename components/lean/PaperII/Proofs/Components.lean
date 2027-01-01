/-
Proof of `thm:components`, reduction form (`PaperII.Batch2.ThmComponentsR`). Does not depend on
`TandonHyp`.

* `card_colourings` (reusable): the colourings `V → s` that are constant along the edges of a
  graph `H` number `|s|^{k(H)}`.
* `card_valid`: the colourings of `G_i` with colours in `[q_i]` on `U_i` and `0` off `U_i`, constant
  on the edges of `G_i[U_i]`, number `q_i^{k_i(φ)}`.
* `Z_inst`: `Z(𝓘_q) = P_𝓘(q)`, by the bijection `asm` between such colourings and the assignments
  of `𝓘_q` with nonzero weight over a given `φ` (proof of thm:components).
-/
import PaperII.Spec.Batch2

namespace PaperII.Batch2.ComponentsProof

open PaperII PaperII.Batch1 PaperII.Batch2.Comp

/-! ## Colourings constant on components -/

lemma eq_of_reachable {V β : Type*} {H : SimpleGraph V} {f : V → β}
    (hf : ∀ u v, H.Adj u v → f u = f v) {u v : V} (h : H.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (hf _ _ ha).trans ih

/-- **Colourings constant on components**: `|s|^{k(H)}` of them. -/
lemma card_colourings {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]
    (H : SimpleGraph V) (s : Finset β)
    [DecidablePred fun (f : V → β) => ∀ u v, H.Adj u v → f u = f v] :
    ((Fintype.piFinset fun _ : V => s).filter fun (f : V → β) => ∀ u v, H.Adj u v → f u = f v).card =
      s.card ^ Nat.card H.ConnectedComponent := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hs : (Fintype.piFinset fun _ : H.ConnectedComponent => s).card = s.card ^
      Fintype.card H.ConnectedComponent := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
  rw [← hs]
  symm
  refine Finset.card_nbij' (fun g v => g (H.connectedComponentMk v)) (fun f c => f c.out)
    ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hg ⊢
    refine ⟨fun v => hg _, fun u v huv => ?_⟩
    rw [SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable huv)]
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
    exact fun c => hf.1 _
  · intro g _
    funext c
    exact congrArg g (Quot.out_eq c)
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hf
    funext v
    exact eq_of_reachable hf.2
      (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v)))


/-- The colourings of a graph on `Fin k` with colours in `[q]` on the selected vertices and `0`
on the others, equal at the ends of every edge between selected vertices. -/
noncomputable def validSet {k : ℕ} (G : SimpleGraph (Fin k)) (sel : Fin k → Bool) (q : ℕ) : Finset (Fin k → ℤ) :=
  haveI := Classical.decRel G.Adj
  (Fintype.piFinset fun v => if sel v then Finset.Icc (1 : ℤ) q else {0}).filter
    fun col => ∀ u v, G.Adj u v → sel u = true → sel v = true → col u = col v

lemma card_validSet {k : ℕ} (G : SimpleGraph (Fin k)) (sel : Fin k → Bool) (q : ℕ) :
    (validSet G sel q).card = q ^ kInd G {v | sel v = true} := by
  classical
  unfold kInd
  have e : (Finset.Icc (1 : ℤ) q).card = q := by simp
  conv_rhs => rw [← e]
  rw [← card_colourings (G.induce {v | sel v = true}) (Finset.Icc (1 : ℤ) q)]
  refine Finset.card_nbij' (fun col x => col x)
    (fun f v => if h : sel v = true then f ⟨v, h⟩ else 0) ?_ ?_ ?_ ?_
  · intro col hc
    simp only [validSet, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hc ⊢
    refine ⟨fun x => ?_, fun x y hxy => hc.2 x y hxy x.2 y.2⟩
    have := hc.1 x
    have hx : sel x.1 = true := x.2
    rwa [if_pos hx] at this
  · intro f hf
    simp only [validSet, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
    refine ⟨fun v => ?_, fun u v huv hu hv => ?_⟩
    · by_cases h : sel v = true
      · simp only [h, if_true, dif_pos h]; exact hf.1 _
      · simp [h]
    · simp only [dif_pos hu, dif_pos hv]
      exact hf.2 ⟨u, hu⟩ ⟨v, hv⟩ huv
  · intro col hc
    simp only [validSet, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hc
    funext v
    by_cases h : sel v = true
    · simp [h]
    · have := hc.1 v
      simp only [h, Bool.false_eq_true, if_false, Finset.mem_singleton] at this
      simp [h, this]
  · intro f _
    funext x
    have hx : sel x.1 = true := x.2
    simp [hx]

/-! ## Indices of `𝓘_q` -/

variable {t : ℕ} (D : ComponentRCSPInstance t)

lemma hb : base D ≤ n0 D := Nat.le_add_right _ _

lemma vOf_vflat (i : Fin t) (v : Fin (D.nv i)) : vOf D (vflat D i v) = ⟨i, v⟩ := by
  simp [vOf, vflat]

lemma vOf_mk (i : Fin t) (v : Fin (D.nv i)) (k : ℕ) (hk : k = (vflat D i v : ℕ)) (h' : k < D.n) :
    vOf D ⟨k, h'⟩ = ⟨i, v⟩ := by
  have : (⟨k, h'⟩ : Fin D.n) = vflat D i v := Fin.ext hk
  rw [this, vOf_vflat]

lemma vflat_lt (i : Fin t) (v : Fin (D.nv i)) : (vflat D i v : ℕ) < D.n := (vflat D i v).isLt

section idx
variable {N : ℕ} (h : base D ≤ N)

@[simp] lemma ixX_val (x : Fin D.I.nX) : (ixX D h x : ℕ) = x := rfl
@[simp] lemma ixXb_val (x : Fin D.I.nX) : (ixXb D h x : ℕ) = D.I.nX + x := rfl
@[simp] lemma ixBot_val : (ixBot D h : ℕ) = 2 * D.I.nX := rfl
@[simp] lemma ixTop_val (i : Fin t) : (ixTop D h i : ℕ) = 2 * D.I.nX + 1 + i := rfl
@[simp] lemma ixSm_val (i : Fin t) (v : Fin (D.nv i)) :
    (ixSm D h i v : ℕ) = 2 * D.I.nX + 1 + t + vflat D i v := rfl
@[simp] lemma ixSp_val (i : Fin t) (v : Fin (D.nv i)) :
    (ixSp D h i v : ℕ) = 2 * D.I.nX + 1 + t + D.n + vflat D i v := rfl

/-- Every index is one of the named variables or a padding variable. -/
lemma idx_cases (k : Fin N) :
    (∃ x, k = ixX D h x) ∨ (∃ x, k = ixXb D h x) ∨ k = ixBot D h ∨ (∃ i, k = ixTop D h i) ∨
      (∃ i v, k = ixSm D h i v) ∨ (∃ i v, k = ixSp D h i v) ∨ base D ≤ k := by
  by_cases h0 : (k : ℕ) < D.I.nX
  · exact Or.inl ⟨⟨k, h0⟩, Fin.ext rfl⟩
  by_cases h1 : (k : ℕ) < 2 * D.I.nX
  · exact Or.inr (Or.inl ⟨⟨k - D.I.nX, by omega⟩, Fin.ext (by simp; omega)⟩)
  by_cases h2 : (k : ℕ) = 2 * D.I.nX
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
  by_cases h3 : (k : ℕ) < 2 * D.I.nX + 1 + t
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨k - (2 * D.I.nX + 1), by omega⟩,
      Fin.ext (by simp; omega)⟩)))
  by_cases h4 : (k : ℕ) < 2 * D.I.nX + 1 + t + D.n
  · set j : Fin D.n := ⟨k - (2 * D.I.nX + 1 + t), by omega⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(vOf D j).1, (vOf D j).2, Fin.ext ?_⟩))))
    have : vflat D (vOf D j).1 (vOf D j).2 = j := Equiv.apply_symm_apply _ _
    simp only [ixSm_val, this, j]; omega
  by_cases h5 : (k : ℕ) < base D
  · set j : Fin D.n := ⟨k - (2 * D.I.nX + 1 + t + D.n), by unfold base at h5; omega⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(vOf D j).1, (vOf D j).2,
      Fin.ext ?_⟩)))))
    have : vflat D (vOf D j).1 (vOf D j).2 = j := Equiv.apply_symm_apply _ _
    simp only [ixSp_val, this, j]; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

end idx

/-! ## Domains -/

variable (q : Fin t → ℕ)

macro "ixo" : tactic => `(tactic| ((try simp only [ixX_val, ixXb_val, ixBot_val, ixTop_val, ixSm_val, ixSp_val, base] at *) <;> omega))

lemma lo_X (x : Fin D.I.nX) : baseLo D q (ixX D (hb D) x) = 0 := by
  unfold baseLo; rw [dif_pos (by ixo)]
lemma hi_X (x : Fin D.I.nX) : baseHi D q (ixX D (hb D) x) = 1 := by
  unfold baseHi; rw [dif_pos (by ixo)]
lemma lo_Xb (x : Fin D.I.nX) : baseLo D q (ixXb D (hb D) x) = 0 := by
  unfold baseLo; rw [dif_pos (by ixo)]
lemma hi_Xb (x : Fin D.I.nX) : baseHi D q (ixXb D (hb D) x) = 1 := by
  unfold baseHi; rw [dif_pos (by ixo)]
lemma lo_Bot : baseLo D q (ixBot D (hb D)) = 0 := by
  unfold baseLo; rw [dif_pos (by ixo)]
lemma hi_Bot : baseHi D q (ixBot D (hb D)) = 0 := by
  unfold baseHi; rw [dif_neg (by ixo), dif_pos (by ixo)]
lemma lo_Top (i : Fin t) : baseLo D q (ixTop D (hb D) i) = q i + 1 := by
  have := i.isLt
  unfold baseLo
  rw [dif_neg (by ixo), dif_pos (by ixo)]
  congr 2; ext; simp
lemma hi_Top (i : Fin t) : baseHi D q (ixTop D (hb D) i) = q i + 1 := by
  have := i.isLt
  unfold baseHi
  rw [dif_neg (by ixo), dif_neg (by ixo), dif_pos (by ixo)]
  congr 2; ext; simp
lemma lo_Sm (i : Fin t) (v : Fin (D.nv i)) : baseLo D q (ixSm D (hb D) i v) = 0 := by
  have := vflat_lt D i v
  unfold baseLo
  rw [dif_neg (by ixo), dif_neg (by ixo), if_pos (by ixo)]
lemma hi_Sm (i : Fin t) (v : Fin (D.nv i)) : baseHi D q (ixSm D (hb D) i v) = q i := by
  have := vflat_lt D i v
  unfold baseHi
  rw [dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo),
    dif_pos (by ixo), vOf_mk D i v _ (by simp)]
lemma lo_Sp (i : Fin t) (v : Fin (D.nv i)) : baseLo D q (ixSp D (hb D) i v) = 1 := by
  have := vflat_lt D i v
  unfold baseLo
  rw [dif_neg (by ixo), dif_neg (by ixo), if_neg (by ixo), if_pos (by ixo)]
lemma hi_Sp (i : Fin t) (v : Fin (D.nv i)) : baseHi D q (ixSp D (hb D) i v) = q i + 1 := by
  have := vflat_lt D i v
  unfold baseHi
  rw [dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo),
    dif_neg (by ixo), dif_pos (by ixo), vOf_mk D i v _ (by simp)]
lemma lo_pad (k : ℕ) (hk : base D ≤ k) : baseLo D q k = 0 := by
  unfold baseLo
  rw [dif_neg (by ixo), dif_neg (by ixo), if_neg (by ixo), if_neg (by ixo)]
lemma hi_pad (k : ℕ) (hk : base D ≤ k) : baseHi D q k = 0 := by
  unfold baseHi
  rw [dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo),
    dif_neg (by ixo)]

/-! ## The assignment of a colouring -/

/-- The assignment of `𝓘_q` determined by `φ` and colourings `col` (colour `col i v` on
selected vertices, `0` elsewhere): `x = φ(x)`, `x̄ = ¬φ(x)`, `⊥ = 0`, `⊤_i = q_i + 1`,
`σ^{i-}_v = col i v`, `σ^{i+}_v = col i v` if `v` is selected and `q_i + 1` otherwise, padding
`0`. -/
def asm (φ : Fin D.I.nX → Bool) (col : (i : Fin t) → Fin (D.nv i) → ℤ) (k : Fin (n0 D)) : ℤ :=
  if h0 : (k : ℕ) < D.I.nX then (if φ ⟨k, h0⟩ then 1 else 0)
  else if h1 : (k : ℕ) < 2 * D.I.nX then (if φ ⟨k - D.I.nX, by omega⟩ then 0 else 1)
  else if h2 : (k : ℕ) = 2 * D.I.nX then 0
  else if h3 : (k : ℕ) < 2 * D.I.nX + 1 + t then (q ⟨k - (2 * D.I.nX + 1), by omega⟩ : ℤ) + 1
  else if h4 : (k : ℕ) < 2 * D.I.nX + 1 + t + D.n then
    col (vOf D ⟨k - (2 * D.I.nX + 1 + t), by omega⟩).1 (vOf D ⟨k - (2 * D.I.nX + 1 + t), by omega⟩).2
  else if h5 : (k : ℕ) < base D then
    (if φ (D.var (vOf D ⟨k - (2 * D.I.nX + 1 + t + D.n), by unfold base at h5; omega⟩).1
        (vOf D ⟨k - (2 * D.I.nX + 1 + t + D.n), by unfold base at h5; omega⟩).2) then
      col (vOf D ⟨k - (2 * D.I.nX + 1 + t + D.n), by unfold base at h5; omega⟩).1
        (vOf D ⟨k - (2 * D.I.nX + 1 + t + D.n), by unfold base at h5; omega⟩).2
    else (q (vOf D ⟨k - (2 * D.I.nX + 1 + t + D.n), by unfold base at h5; omega⟩).1 : ℤ) + 1)
  else 0

variable (φ : Fin D.I.nX → Bool) (col : (i : Fin t) → Fin (D.nv i) → ℤ)

lemma asm_X (x : Fin D.I.nX) : asm D q φ col (ixX D (hb D) x) = if φ x then 1 else 0 := by
  unfold asm; rw [dif_pos (by ixo)]; rfl
lemma asm_Xb (x : Fin D.I.nX) : asm D q φ col (ixXb D (hb D) x) = if φ x then 0 else 1 := by
  unfold asm; rw [dif_neg (by ixo), dif_pos (by ixo)]
  simp
lemma asm_Bot : asm D q φ col (ixBot D (hb D)) = 0 := by
  unfold asm; rw [dif_neg (by ixo), dif_neg (by ixo), dif_pos (by ixo)]
lemma asm_Top (i : Fin t) : asm D q φ col (ixTop D (hb D) i) = q i + 1 := by
  have := i.isLt
  unfold asm; rw [dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo), dif_pos (by ixo)]
  congr 3; ext; simp
lemma asm_Sm (i : Fin t) (v : Fin (D.nv i)) : asm D q φ col (ixSm D (hb D) i v) = col i v := by
  have := vflat_lt D i v
  unfold asm
  rw [dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo), dif_pos (by ixo),
    vOf_mk D i v _ (by simp)]
lemma asm_Sp (i : Fin t) (v : Fin (D.nv i)) : asm D q φ col (ixSp D (hb D) i v) =
    if φ (D.var i v) then col i v else q i + 1 := by
  have := vflat_lt D i v
  unfold asm
  rw [dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo),
    dif_pos (by ixo), vOf_mk D i v _ (by simp)]
lemma asm_pad (k : Fin (n0 D)) (hk : base D ≤ k) : asm D q φ col k = 0 := by
  unfold asm
  rw [dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo), dif_neg (by ixo),
    dif_neg (by ixo)]

/-! ## Constraint values -/

lemma ocOfLt_f {N : ℕ} (s : Finset (Fin N)) (g : (Fin N → Fin N → Bool) → ℚ) (a : Fin N → ℤ) :
    (ocOfLt s g).f (fun x => a x) =
      g (fun u v => if u ∈ s ∧ v ∈ s then decide (a u < a v) else false) := by
  show g (ltOn s _) = _
  congr 1

variable {D} in
lemma consI_f {N : ℕ} (h : base D ≤ N) (c : BoolConstraint D.I.nX ℚ) (a : Fin N → ℤ) :
    (consI D h c).f (fun x => a x) = c.f fun x => decide (a (ixBot D h) < a (ixX D h x)) := by
  unfold consI
  rw [ocOfLt_f]
  congr 1
  funext x
  dsimp only
  rw [if_pos ⟨by simp, by simp; exact Or.inr ⟨x.1, x.2, rfl⟩⟩]

variable {D} in
lemma constCons_f {N : ℕ} (h : base D ≤ N) (a : Fin N → ℤ) :
    (constCons D h).f (fun x => a x) =
      ((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map fun c => c.f fun _ => false).prod := by
  unfold constCons; rw [ocOfLt_f]

variable {D} in
lemma negCons_f {N : ℕ} (h : base D ≤ N) (x : Fin D.I.nX) (a : Fin N → ℤ) :
    (negCons D h x).f (fun y => a y) =
      if a (ixX D h x) ≠ a (ixXb D h x) then 1 else 0 := by
  unfold negCons; rw [ocOfLt_f]
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, if_true,
    Bool.or_eq_true, decide_eq_true_eq, ne_eq]
  congr 1
  apply propext; constructor
  · intro h; omega
  · intro h; omega

lemma eqb (x y : ℤ) : (!decide (x < y) && !decide (y < x)) = decide (x = y) := by
  by_cases h1 : x < y <;> by_cases h2 : y < x <;> simp [h1, h2] <;> omega

variable {D} in
lemma vertCons_f {N : ℕ} (h : base D ≤ N) (i : Fin t) (v : Fin (D.nv i)) (a : Fin N → ℤ) :
    (vertCons D h i v).f (fun y => a y) =
      if (a (ixX D h (D.var i v)) = a (ixBot D h) ∧ a (ixSm D h i v) = a (ixBot D h) ∧
            a (ixSp D h i v) = a (ixTop D h i)) ∨
          (a (ixX D h (D.var i v)) ≠ a (ixBot D h) ∧ a (ixSm D h i v) = a (ixSp D h i v))
      then 1 else 0 := by
  unfold vertCons; rw [ocOfLt_f]
  simp only [eqOn, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, if_true, eqb]
  congr 1
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, ne_eq, and_assoc]

/-! ## The weight of an assignment -/

lemma prod_ind {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun c => if P c then (1 : ℚ) else 0).prod = if ∀ c ∈ l, P c then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hc : P c <;> simp [hc]

lemma prod_eq_one_of {α : Type*} (l : List α) (f : α → ℚ) (h : ∀ c ∈ l, f c = 1) :
    (l.map f).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact h c hc

lemma ne_zero_of_prod {α : Type*} (l : List α) (f : α → ℚ) (h : (l.map f).prod ≠ 0) :
    ∀ c ∈ l, f c ≠ 0 := by
  intro c hc h0
  exact h (List.prod_eq_zero (List.mem_map.2 ⟨c, hc, h0⟩))

lemma ne_zero_of_list_prod (l : List ℚ) (h : l.prod ≠ 0) : ∀ y ∈ l, y ≠ 0 :=
  fun y hy h0 => h (List.prod_eq_zero (h0 ▸ hy))

lemma weight_eq (a : Fin (n0 D) → ℤ) : (inst D q).weight a =
    (if ∀ c ∈ baseCmps D (hb D), c.holds a then 1 else 0) *
      ((((D.I.cons.filter fun c => c.scope.Nonempty).map
          fun c => c.f fun x => decide (a (ixBot D (hb D)) < a (ixX D (hb D) x))).prod *
        ((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map fun c => c.f fun _ => false).prod) *
      ((List.finRange D.I.nX).map
          fun x => if a (ixX D (hb D) x) ≠ a (ixXb D (hb D) x) then (1 : ℚ) else 0).prod *
      ((List.finRange t).flatMap fun i => (List.finRange (D.nv i)).map fun v =>
          if (a (ixX D (hb D) (D.var i v)) = a (ixBot D (hb D)) ∧
                a (ixSm D (hb D) i v) = a (ixBot D (hb D)) ∧
                a (ixSp D (hb D) i v) = a (ixTop D (hb D) i)) ∨
              (a (ixX D (hb D) (D.var i v)) ≠ a (ixBot D (hb D)) ∧
                a (ixSm D (hb D) i v) = a (ixSp D (hb D) i v))
          then (1 : ℚ) else 0).prod) := by
  unfold OrderInst.weight
  rw [prod_ind]
  congr 1
  simp only [inst, baseFurther, List.map_append, List.prod_append, List.map_map, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.map_flatMap, Function.comp_def]
  have e1 := List.map_congr_left (l := D.I.cons.filter fun c => c.scope.Nonempty)
    fun c _ => consI_f (hb D) c a
  have e3 := List.map_congr_left (l := List.finRange D.I.nX) fun x _ => negCons_f (hb D) x a
  have e4 := List.flatMap_congr (l := List.finRange t) fun i _ =>
    List.map_congr_left (l := List.finRange (D.nv i)) fun v _ => vertCons_f (hb D) i v a
  erw [e1, e3, e4, constCons_f]

/-! ## Comparisons -/

lemma mem_edgeList {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (e : Fin k × Fin k) :
    e ∈ edgeList G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  obtain ⟨u, v⟩ := e
  simp [edgeList, List.pair_mem_product]

section cmps
variable {N : ℕ} (h : base D ≤ N)

lemma mem_edgeCmps_of_adj (i : Fin t) (u v : Fin (D.nv i)) (huv : (D.G i).Adj u v) :
    (⟨ixSm D h i u, ixSp D h i v, false⟩ : Comparison N) ∈ edgeCmps D h := by
  unfold edgeCmps
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨i, ?_⟩
  rcases lt_or_gt_of_ne huv.ne with hlt | hlt
  · exact ⟨(u, v), (@mem_edgeList _ (D.G i) (D.dec i) _).2 ⟨hlt, huv⟩, by simp⟩
  · exact ⟨(v, u), (@mem_edgeList _ (D.G i) (D.dec i) _).2 ⟨hlt, huv.symm⟩, by simp⟩

lemma adj_of_mem_edgeCmps (c : Comparison N) (hc : c ∈ edgeCmps D h) :
    ∃ i u v, (D.G i).Adj u v ∧ c = ⟨ixSm D h i u, ixSp D h i v, false⟩ := by
  unfold edgeCmps at hc
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at hc
  obtain ⟨i, e, he, hc⟩ := hc
  have he' := (@mem_edgeList _ (D.G i) (D.dec i) _).1 he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨i, e.1, e.2, he'.2, rfl⟩
  · exact ⟨i, e.2, e.1, he'.2.symm, rfl⟩

end cmps

lemma holds_iff {N : ℕ} (x y : Fin N) (a : Fin N → ℤ) :
    (⟨x, y, false⟩ : Comparison N).holds a ↔ a x ≤ a y := by
  simp [Comparison.holds]

lemma asm_lit (x : Fin D.I.nX) (p : Bool) :
    asm D q φ col (litVar D (hb D) x p) = if φ x = p then 1 else 0 := by
  cases p <;> simp [litVar, asm_X, asm_Xb] <;> cases φ x <;> simp

lemma clause_holds_asm (cl : Clause D.I.nX) :
    (clauseCmp D (hb D) cl).holds (asm D q φ col) ↔ cl.holds φ := by
  unfold clauseCmp
  rw [holds_iff, asm_lit, asm_lit, Clause.holds]
  cases h1 : φ cl.x <;> cases h2 : φ cl.x' <;> cases cl.p <;> cases cl.p' <;> simp_all

/-! ## Valid colourings and the forward direction -/

/-- The colourings of all graphs that `asm` turns into assignments of nonzero weight. -/
noncomputable def Valid : Finset ((i : Fin t) → Fin (D.nv i) → ℤ) :=
  Fintype.piFinset fun i => validSet (D.G i) (fun v => φ (D.var i v)) (q i)

lemma card_Valid : (Valid D q φ).card = ∏ i, q i ^ D.kSel φ i := by
  unfold Valid
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [card_validSet]
  rfl

lemma mem_Valid {col} : col ∈ Valid D q φ ↔ ∀ i, (∀ v, col i v ∈
      (if φ (D.var i v) then Finset.Icc (1 : ℤ) (q i) else {0})) ∧
      ∀ u v, (D.G i).Adj u v → φ (D.var i u) = true → φ (D.var i v) = true →
        col i u = col i v := by
  simp [Valid, validSet, Fintype.mem_piFinset]

lemma box_iff (a : Fin (n0 D) → ℤ) : a ∈ (inst D q).assignments ↔
    ∀ k : Fin (n0 D), (baseLo D q k : ℤ) ≤ a k ∧ a k ≤ baseHi D q k := by
  unfold OrderInst.assignments
  constructor
  · intro h k; exact Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h k)
  · intro h; exact Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (h k)

lemma col_range (hcol : col ∈ Valid D q φ) (i : Fin t) (v : Fin (D.nv i)) :
    (φ (D.var i v) = true → 1 ≤ col i v ∧ col i v ≤ q i) ∧
      (φ (D.var i v) = false → col i v = 0) := by
  have := ((mem_Valid D q φ).1 hcol i).1 v
  constructor
  · intro h; rw [if_pos h] at this; simpa using this
  · intro h; rw [if_neg (by simp [h])] at this; simpa using this

lemma asm_mem (hcol : col ∈ Valid D q φ) : asm D q φ col ∈ (inst D q).assignments := by
  rw [box_iff]
  intro k
  rcases idx_cases D (hb D) k with ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨i, v, rfl⟩ |
    ⟨i, v, rfl⟩ | hk
  · rw [asm_X, lo_X, hi_X]; split_ifs <;> simp
  · rw [asm_Xb, lo_Xb, hi_Xb]; split_ifs <;> simp
  · rw [asm_Bot, lo_Bot, hi_Bot]; simp
  · rw [asm_Top, lo_Top, hi_Top]; simp
  · rw [asm_Sm, lo_Sm, hi_Sm]
    have := col_range D q φ col hcol i v
    cases h : φ (D.var i v)
    · simp [this.2 h]
    · have := this.1 h; push_cast; omega
  · rw [asm_Sp, lo_Sp, hi_Sp]
    have := col_range D q φ col hcol i v
    cases h : φ (D.var i v)
    · simp
    · have := this.1 h; simp only [if_true]; push_cast; omega
  · rw [asm_pad D q φ col k hk, lo_pad D q k hk, hi_pad D q k hk]; simp

lemma edge_holds_asm (hcol : col ∈ Valid D q φ) (c : Comparison (n0 D))
    (hc : c ∈ edgeCmps D (hb D)) : c.holds (asm D q φ col) := by
  obtain ⟨i, u, v, huv, rfl⟩ := adj_of_mem_edgeCmps D (hb D) c hc
  rw [holds_iff, asm_Sm, asm_Sp]
  have hu := col_range D q φ col hcol i u
  have hv := col_range D q φ col hcol i v
  cases h1 : φ (D.var i u) <;> cases h2 : φ (D.var i v)
  · simp only [Bool.false_eq_true, if_false]; rw [hu.2 h1]; omega
  · simp only [if_true]; rw [hu.2 h1]; have := hv.1 h2; omega
  · simp only [Bool.false_eq_true, if_false]; have := hu.1 h1; omega
  · simp only [if_true]
    exact le_of_eq (((mem_Valid D q φ).1 hcol i).2 u v huv h1 h2)

lemma weight_asm (hcol : col ∈ Valid D q φ) : (inst D q).weight (asm D q φ col) = D.weight φ := by
  rw [weight_eq]
  have hc : (∀ c ∈ baseCmps D (hb D), c.holds (asm D q φ col)) ↔ ∀ cl ∈ D.clauses, cl.holds φ := by
    unfold baseCmps
    constructor
    · intro H cl hcl
      exact (clause_holds_asm D q φ col cl).1 (H _ (List.mem_append_left _ (List.mem_map_of_mem hcl)))
    · intro H c hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hc
        exact (clause_holds_asm D q φ col cl).2 (H cl hcl)
      · exact edge_holds_asm D q φ col hcol c hc
  have h1 : ((D.I.cons.filter fun c => c.scope.Nonempty).map
      fun c => c.f fun x => decide (asm D q φ col (ixBot D (hb D)) <
        asm D q φ col (ixX D (hb D) x))) =
      (D.I.cons.filter fun c => c.scope.Nonempty).map fun c => c.f fun x => φ x := by
    refine List.map_congr_left fun c _ => ?_
    congr 1; funext x
    rw [asm_Bot, asm_X]; cases φ x <;> simp
  have h2 : ((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map fun c => c.f fun _ => false) =
      (D.I.cons.filter fun c => ¬ c.scope.Nonempty).map fun c => c.f fun x => φ x := by
    refine List.map_congr_left fun c hc => ?_
    have hc' : ¬ c.scope.Nonempty := by simpa using (List.mem_filter.1 hc).2
    congr 1; funext x
    exact absurd ⟨x.1, x.2⟩ hc'
  have h3 : ((List.finRange D.I.nX).map fun x => if asm D q φ col (ixX D (hb D) x) ≠
      asm D q φ col (ixXb D (hb D) x) then (1 : ℚ) else 0).prod = 1 := by
    refine prod_eq_one_of _ _ fun x _ => ?_
    rw [asm_X, asm_Xb]; cases φ x <;> simp
  have h4 : ((List.finRange t).flatMap fun i => (List.finRange (D.nv i)).map fun v =>
      if (asm D q φ col (ixX D (hb D) (D.var i v)) = asm D q φ col (ixBot D (hb D)) ∧
            asm D q φ col (ixSm D (hb D) i v) = asm D q φ col (ixBot D (hb D)) ∧
            asm D q φ col (ixSp D (hb D) i v) = asm D q φ col (ixTop D (hb D) i)) ∨
          (asm D q φ col (ixX D (hb D) (D.var i v)) ≠ asm D q φ col (ixBot D (hb D)) ∧
            asm D q φ col (ixSm D (hb D) i v) = asm D q φ col (ixSp D (hb D) i v))
      then (1 : ℚ) else 0).prod = 1 := by
    refine List.prod_eq_one fun y hy => ?_
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hy
    obtain ⟨i, v, rfl⟩ := hy
    rw [if_pos]
    rw [asm_X, asm_Bot, asm_Sm, asm_Sp, asm_Top]
    have := col_range D q φ col hcol i v
    cases h : φ (D.var i v)
    · left; simp [this.2 h]
    · right; simp
  rw [h1, h2, h3, h4, List.prod_map_filter_mul_prod_map_filter_not, mul_one, mul_one]
  unfold ComponentRCSPInstance.weight BoolInst.weight
  congr 1
  exact if_congr hc rfl rfl

/-! ## The backward direction -/

/-- The Boolean assignment read off an integer assignment. -/
def phiOf (a : Fin (n0 D) → ℤ) : Fin D.I.nX → Bool := fun x => decide (a (ixX D (hb D) x) = 1)

lemma phiOf_asm : phiOf D (asm D q φ col) = φ := by
  funext x; unfold phiOf; rw [asm_X]; cases φ x <;> simp

lemma back (a : Fin (n0 D) → ℤ) (ha : a ∈ (inst D q).assignments)
    (hw : (inst D q).weight a ≠ 0) :
    (fun i v => a (ixSm D (hb D) i v)) ∈ Valid D q (phiOf D a) ∧
      asm D q (phiOf D a) (fun i v => a (ixSm D (hb D) i v)) = a := by
  rw [box_iff] at ha
  rw [weight_eq] at hw
  have hcmp : ∀ c ∈ baseCmps D (hb D), c.holds a := by
    by_contra hc; rw [if_neg hc] at hw; simp at hw
  have hw' := right_ne_zero_of_mul hw
  have hvert := ne_zero_of_list_prod _ (right_ne_zero_of_mul hw')
  have hneg := ne_zero_of_prod _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hw'))
  have hX : ∀ x, a (ixX D (hb D) x) = if phiOf D a x then 1 else 0 := by
    intro x
    have := ha (ixX D (hb D) x); rw [lo_X, hi_X] at this
    unfold phiOf
    by_cases h : a (ixX D (hb D) x) = 1 <;> simp [h] <;> omega
  have hXb : ∀ x, a (ixXb D (hb D) x) = if phiOf D a x then 0 else 1 := by
    intro x
    have h1 := ha (ixXb D (hb D) x); rw [lo_Xb, hi_Xb] at h1
    have h2 := hneg x (List.mem_finRange x)
    have h3 := hX x
    split_ifs at h2 with h4
    · split_ifs at h3 ⊢ <;> push_cast at h1 <;> omega
    · simp at h2
  have hBot : a (ixBot D (hb D)) = 0 := by
    have := ha (ixBot D (hb D)); rw [lo_Bot, hi_Bot] at this; push_cast at this; omega
  have hTop : ∀ i, a (ixTop D (hb D) i) = q i + 1 := by
    intro i; have := ha (ixTop D (hb D) i); rw [lo_Top, hi_Top] at this; push_cast at this; omega
  have hV : ∀ i v, (phiOf D a (D.var i v) = true → a (ixSp D (hb D) i v) = a (ixSm D (hb D) i v) ∧
        1 ≤ a (ixSm D (hb D) i v) ∧ a (ixSm D (hb D) i v) ≤ q i) ∧
      (phiOf D a (D.var i v) = false → a (ixSm D (hb D) i v) = 0 ∧
        a (ixSp D (hb D) i v) = q i + 1) := by
    intro i v
    have h1 := ha (ixSm D (hb D) i v); rw [lo_Sm, hi_Sm] at h1
    have h2 := ha (ixSp D (hb D) i v); rw [lo_Sp, hi_Sp] at h2
    have h3 := hvert (if (a (ixX D (hb D) (D.var i v)) = a (ixBot D (hb D)) ∧
                a (ixSm D (hb D) i v) = a (ixBot D (hb D)) ∧
                a (ixSp D (hb D) i v) = a (ixTop D (hb D) i)) ∨
              (a (ixX D (hb D) (D.var i v)) ≠ a (ixBot D (hb D)) ∧
                a (ixSm D (hb D) i v) = a (ixSp D (hb D) i v))
          then (1 : ℚ) else 0) (by
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨i, v, rfl⟩)
    split_ifs at h3 with h4
    · rw [hX, hBot, hTop] at h4
      push_cast at h1 h2
      constructor
      · intro h; simp only [h, if_true] at h4; omega
      · intro h; simp only [h, Bool.false_eq_true, if_false] at h4; omega
    · simp at h3
  refine ⟨(mem_Valid D q _).2 fun i => ⟨fun v => ?_, fun u v huv hu hv => ?_⟩, ?_⟩
  · cases h : phiOf D a (D.var i v)
    · simp [(hV i v).2 h]
    · simp only [if_true, Finset.mem_Icc]; exact ⟨((hV i v).1 h).2.1, ((hV i v).1 h).2.2⟩
  · have e1 := (holds_iff _ _ a).1 (hcmp _ (List.mem_append_right _
      (mem_edgeCmps_of_adj D (hb D) i u v huv)))
    have e2 := (holds_iff _ _ a).1 (hcmp _ (List.mem_append_right _
      (mem_edgeCmps_of_adj D (hb D) i v u huv.symm)))
    rw [((hV i v).1 hv).1] at e1
    rw [((hV i u).1 hu).1] at e2
    exact le_antisymm e1 e2
  · funext k
    rcases idx_cases D (hb D) k with ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨i, v, rfl⟩ |
      ⟨i, v, rfl⟩ | hk
    · rw [asm_X, hX]
    · rw [asm_Xb, hXb]
    · rw [asm_Bot, hBot]
    · rw [asm_Top, hTop]
    · rw [asm_Sm]
    · rw [asm_Sp]
      cases h : phiOf D a (D.var i v)
      · simp [((hV i v).2 h).2]
      · simp [((hV i v).1 h).1]
    · rw [asm_pad D q _ _ k hk]
      have := ha k; rw [lo_pad D q k hk, hi_pad D q k hk] at this; push_cast at this; omega

/-! ## `Z(𝓘_q) = P_𝓘(q)` -/

theorem Z_inst : (inst D q).Z = MvPolynomial.eval (fun i => (q i : ℚ)) D.P := by
  have step : ∀ φ : Fin D.I.nX → Bool,
      ∑ a ∈ (inst D q).assignments.filter (fun a => phiOf D a = φ), (inst D q).weight a =
        D.weight φ * ∏ i, (q i : ℚ) ^ D.kSel φ i := by
    intro φ
    have : ∑ col ∈ Valid D q φ, (inst D q).weight (asm D q φ col) =
        ∑ a ∈ (inst D q).assignments.filter (fun a => phiOf D a = φ), (inst D q).weight a := by
      refine Finset.sum_bij_ne_zero (fun col _ _ => asm D q φ col) ?_ ?_ ?_ ?_
      · intro col hcol _
        exact Finset.mem_filter.2 ⟨asm_mem D q φ col hcol, phiOf_asm D q φ col⟩
      · intro c1 _ _ c2 _ _ h
        funext i v
        have := congrFun h (ixSm D (hb D) i v)
        rwa [asm_Sm, asm_Sm] at this
      · intro a ha hw
        obtain ⟨ha1, hφ⟩ := Finset.mem_filter.1 ha
        subst hφ
        obtain ⟨h1, h2⟩ := back D q a ha1 hw
        exact ⟨_, h1, by rw [h2]; exact hw, h2⟩
      · intro _ _ _; rfl
    rw [← this, Finset.sum_congr rfl fun col hcol => weight_asm D q φ col hcol,
      Finset.sum_const, card_Valid, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  calc (inst D q).Z = ∑ φ : Fin D.I.nX → Bool,
        ∑ a ∈ (inst D q).assignments.filter (fun a => phiOf D a = φ), (inst D q).weight a := by
          unfold OrderInst.Z; exact (Finset.sum_fiberwise _ (phiOf D) _).symm
    _ = ∑ φ : Fin D.I.nX → Bool, D.weight φ * ∏ i, (q i : ℚ) ^ D.kSel φ i :=
          Finset.sum_congr rfl fun φ _ => step φ
    _ = _ := by
          unfold ComponentRCSPInstance.P
          simp [map_sum, map_prod]

/-! ## Interpolation -/

lemma lag_monomial (b e : ℕ) (he : e ≤ b) :
    ∑ j ∈ Finset.Icc 1 (b + 1), Polynomial.C ((j : ℚ) ^ e) * lagBasis (Finset.Icc 1 (b + 1)) j =
      Polynomial.X ^ e := by
  have hinj : Set.InjOn (fun k : ℕ => (k : ℚ)) (Finset.Icc 1 (b + 1) : Set ℕ) :=
    fun x _ y _ h => by simpa using h
  have hdeg : (Polynomial.X ^ e : Polynomial ℚ).degree < (Finset.Icc 1 (b + 1)).card := by
    rw [Polynomial.degree_X_pow, Nat.card_Icc]
    exact_mod_cast (show e < b + 1 + 1 - 1 by omega)
  rw [Lagrange.eq_interpolate hinj hdeg]
  simp [Lagrange.interpolate_apply, lagBasis]

lemma mvInterp_monomial (b e : Fin t → ℕ) (he : ∀ i, e i ≤ b i) :
    mvInterp b (fun q => ∏ i, ((q i : ℚ)) ^ e i) = ∏ i, MvPolynomial.X i ^ e i := by
  unfold mvInterp
  have : ∀ i, MvPolynomial.X i ^ e i = ∑ j ∈ Finset.Icc 1 (b i + 1),
      MvPolynomial.C ((j : ℚ) ^ e i) * Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin t) ℚ)
        (lagBasis (Finset.Icc 1 (b i + 1)) j) := by
    intro i
    have h := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin t) ℚ))
      (lag_monomial (b i) (e i) (he i))
    rw [map_sum, map_pow, Polynomial.aeval_X] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  simp_rw [this]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_prod, ← Finset.prod_mul_distrib]

lemma kSel_le (φ : Fin D.I.nX → Bool) (i : Fin t) : D.kSel φ i ≤ D.nv i := by
  classical
  unfold ComponentRCSPInstance.kSel kInd
  have h1 := Nat.card_le_card_of_surjective
    ((D.G i).induce {v | φ (D.var i v) = true}).connectedComponentMk (fun c => c.exists_rep)
  refine h1.trans ?_
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans (by simp)

theorem P_interp : D.P = mvInterp D.nv (fun q => (inst D q).Z) := by
  simp_rw [Z_inst]
  have hP : ∀ q : Fin t → ℕ, MvPolynomial.eval (fun i => (q i : ℚ)) D.P =
      ∑ φ : Fin D.I.nX → Bool, D.weight φ * ∏ i, (q i : ℚ) ^ D.kSel φ i := by
    intro q; unfold ComponentRCSPInstance.P; simp [map_sum, map_prod]
  simp_rw [hP]
  have lin : mvInterp D.nv (fun q => ∑ φ : Fin D.I.nX → Bool, D.weight φ *
      ∏ i, (q i : ℚ) ^ D.kSel φ i) = ∑ φ : Fin D.I.nX → Bool, MvPolynomial.C (D.weight φ) *
      mvInterp D.nv (fun q => ∏ i, (q i : ℚ) ^ D.kSel φ i) := by
    unfold mvInterp
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
    exact Finset.sum_comm
  rw [lin]
  unfold ComponentRCSPInstance.P
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mvInterp_monomial D.nv _ (fun i => kSel_le D φ i)]

/-! ## Sizes -/

lemma length_edgeList_le {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    (edgeList G).length ≤ k ^ 2 := by
  unfold edgeList
  refine (List.length_filter_le _ _).trans ?_
  exact (List.length_product (List.finRange k) (List.finRange k)).le.trans (by simp [sq])

lemma nodup_edgeList {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    (edgeList G).Nodup :=
  ((List.nodup_finRange k).product (List.nodup_finRange k)).filter _

lemma length_edgeList {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    (edgeList G).length = G.edgeSet.ncard := by
  classical
  have hset : G.edgeSet = ↑((edgeList G).toFinset.image fun e => s(e.1, e.2)) := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [SimpleGraph.mem_edgeSet, Finset.coe_image, List.coe_toFinset, Set.mem_image,
        Set.mem_setOf_eq, Prod.exists]
      constructor
      · intro huv
        rcases lt_or_gt_of_ne huv.ne with h | h
        · exact ⟨u, v, (mem_edgeList G _).2 ⟨h, huv⟩, rfl⟩
        · exact ⟨v, u, (mem_edgeList G _).2 ⟨h, huv.symm⟩, Sym2.eq_swap⟩
      · rintro ⟨a, b, hab, he⟩
        have := ((mem_edgeList G _).1 hab).2
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, List.toFinset_card_of_nodup
    (nodup_edgeList G)]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  simp only [List.coe_toFinset, Set.mem_setOf_eq] at hab hcd
  have h1 := ((mem_edgeList G _).1 hab).1
  have h2 := ((mem_edgeList G _).1 hcd).1
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (h1.trans h2) (lt_irrefl _)

lemma length_edgeCmps : (edgeCmps D (hb D)).length = 2 * D.m := by
  unfold edgeCmps ComponentRCSPInstance.m
  rw [List.length_flatMap, Finset.mul_sum, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
  rw [List.map_const', List.sum_replicate, smul_eq_mul, length_edgeList]
  ring

lemma m0_eq : (inst D q).m0 = D.clauses.length + 2 * D.m := by
  show (baseCmps D (hb D)).length = _
  unfold baseCmps
  rw [List.length_append, List.length_map, length_edgeCmps]

lemma length_filter_le_sum {nX : ℕ} (l : List (BoolConstraint nX ℚ)) :
    (l.filter fun c => c.scope.Nonempty).length ≤ (l.map fun c => c.scope.card).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [List.length_cons]
      have : 1 ≤ c.scope.card := Finset.card_pos.2 (by simpa using h)
      omega
    · omega

lemma r_le : (inst D q).r ≤ D.S + 1 := by
  show (baseFurther D (hb D)).length ≤ _
  unfold baseFurther ComponentRCSPInstance.S ComponentRCSPInstance.n
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_finRange, List.length_flatMap]
  have h1 := length_filter_le_sum D.I.cons
  have h2 : ((List.finRange t).map fun i => (D.nv i)).sum = ∑ i, D.nv i :=
    (Fin.sum_univ_def _).symm
  rw [h2]
  unfold BoolInst.totalWidth
  omega

lemma nv_le_n (i : Fin t) : D.nv i ≤ D.n :=
  Finset.single_le_sum (f := D.nv) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma hi_le (hq : ∀ i, 1 ≤ q i ∧ q i ≤ D.nv i + 1) (k : Fin (n0 D)) :
    baseHi D q k ≤ n0 D := by
  have hN : n0 D = 2 * D.I.nX + 1 + t + 2 * D.n + D.S := rfl
  rcases idx_cases D (hb D) k with ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨i, v, rfl⟩ |
    ⟨i, v, rfl⟩ | hk
  · rw [hi_X]; omega
  · rw [hi_Xb]; omega
  · rw [hi_Bot]; omega
  · rw [hi_Top]; have := (hq i).2; have := nv_le_n D i; have := i.isLt; omega
  · rw [hi_Sm]; have := (hq i).2; have := nv_le_n D i; have := i.isLt; omega
  · rw [hi_Sp]; have := (hq i).2; have := nv_le_n D i; have := i.isLt; omega
  · rw [hi_pad D q k hk]; omega

lemma lo_le_hi (hq : ∀ i, 1 ≤ q i ∧ q i ≤ D.nv i + 1) (k : Fin (n0 D)) :
    baseLo D q k ≤ baseHi D q k := by
  rcases idx_cases D (hb D) k with ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨i, v, rfl⟩ |
    ⟨i, v, rfl⟩ | hk
  · rw [lo_X, hi_X]; omega
  · rw [lo_Xb, hi_Xb]; omega
  · rw [lo_Bot, hi_Bot]
  · rw [lo_Top, hi_Top]
  · rw [lo_Sm, hi_Sm]; omega
  · rw [lo_Sp, hi_Sp]; omega
  · rw [lo_pad D q k hk, hi_pad D q k hk]

lemma card_scope_le (B : ℕ) (hB : D.Arity B) (c : OrderConstraint (n0 D) ℚ)
    (hc : c ∈ baseFurther D (hb D)) : c.scope.card ≤ max (B + 1) 5 := by
  unfold baseFurther at hc
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ((⟨c0, hc0, rfl⟩ | rfl) | ⟨x, rfl⟩) | ⟨i, v, rfl⟩
  · show (c0.scope.image (ixX D (hb D)) ∪ {ixBot D (hb D)}).card ≤ _
    have := hB c0 (List.mem_filter.1 hc0).1
    have := Finset.card_union_le (c0.scope.image (ixX D (hb D))) {ixBot D (hb D)}
    have := Finset.card_image_le (s := c0.scope) (f := ixX D (hb D))
    simp only [Finset.card_singleton] at *
    omega
  · show ({ixBot D (hb D)} : Finset _).card ≤ _
    simp
  · show ({ixX D (hb D) x, ixXb D (hb D) x} : Finset _).card ≤ _
    have := Finset.card_le_two (a := ixX D (hb D) x) (b := ixXb D (hb D) x)
    omega
  · show ({ixX D (hb D) (D.var i v), ixBot D (hb D), ixTop D (hb D) i, ixSm D (hb D) i v,
      ixSp D (hb D) i v} : Finset _).card ≤ _
    have := Finset.card_le_five (a := ixX D (hb D) (D.var i v)) (b := ixBot D (hb D))
      (c := ixTop D (hb D) i) (d := ixSm D (hb D) i v) (e := ixSp D (hb D) i v)
    omega

lemma grid_le : ((∏ i, (D.nv i + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t * ell D.S) := by
  have h : ∀ i, D.nv i + 1 ≤ 2 ^ ell D.S := by
    intro i
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (D.S + 2)
    have h2 := nv_le_n D i
    have h3 : D.n ≤ D.S := by unfold ComponentRCSPInstance.S; omega
    unfold ell; omega
  have : (∏ i, (D.nv i + 1) : ℕ) ≤ 2 ^ (t * ell D.S) := by
    calc (∏ i, (D.nv i + 1) : ℕ) ≤ ∏ _i : Fin t, 2 ^ ell D.S := Finset.prod_le_prod' fun i _ => h i
      _ = 2 ^ (t * ell D.S) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, mul_comm]
  exact_mod_cast this

/-! ## The encoding length of `𝓘_q` -/

lemma size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

lemma size_le_of_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : Nat.size a ≤ Nat.size b :=
  Nat.size_le_size (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) h)

lemma one_le_ratBits (x : ℚ) : 1 ≤ ratBits x := by
  unfold ratBits intBits; omega

lemma ratBits_mul_le (x y : ℚ) : ratBits (x * y) ≤ ratBits x + ratBits y := by
  by_cases h0 : x * y = 0
  · rw [h0]
    have := one_le_ratBits x; have := one_le_ratBits y
    have : ratBits 0 = 2 := by simp [ratBits, intBits]
    omega
  have hx : x ≠ 0 := left_ne_zero_of_mul h0
  have hy : y ≠ 0 := right_ne_zero_of_mul h0
  have hnum : (x * y).num.natAbs ∣ x.num.natAbs * y.num.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natAbs_dvd_natAbs.2 (Dvd.intro _ (Rat.num_mul_num_eq_num_mul_gcd x y).symm)
  have hn0 : x.num.natAbs * y.num.natAbs ≠ 0 := by
    simp [Rat.num_ne_zero, hx, hy]
  have h1 := size_le_of_dvd hnum hn0
  have h2 := size_le_of_dvd (Rat.mul_den_dvd x y) (by positivity)
  have h3 := size_mul_le x.num.natAbs y.num.natAbs
  have h4 := size_mul_le x.den y.den
  unfold ratBits intBits
  omega

lemma ratBits_one : ratBits 1 = 3 := by simp [ratBits, intBits]

lemma ratBits_prod_le (l : List ℚ) : ratBits l.prod ≤ 3 + (l.map ratBits).sum := by
  induction l with
  | nil => simp [ratBits_one]
  | cons x l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    have := ratBits_mul_le x l.prod
    omega

lemma ratBits_ite_le (P : Prop) [Decidable P] : ratBits (if P then (1 : ℚ) else 0) ≤ 3 := by
  split_ifs
  · rw [ratBits_one]
  · simp [ratBits, intBits]

lemma ratBits_le_boolConsLen {nX : ℕ} (c : BoolConstraint nX ℚ) (b : c.scope → Bool) :
    ratBits (c.f b) ≤ boolConsLen c := by
  unfold boolConsLen
  have := Finset.single_le_sum (f := fun b => ratBits (c.f b)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)
  omega

lemma sum_cons_le : (D.I.cons.map boolConsLen).sum ≤ ComponentRCSPInstance.encLen D := by
  unfold ComponentRCSPInstance.encLen; omega

lemma value_le (c : OrderConstraint (n0 D) ℚ) (hc : c ∈ baseFurther D (hb D))
    (a : c.scope → ℤ) : ratBits (c.f a) ≤ ComponentRCSPInstance.encLen D + 3 := by
  have hE := sum_cons_le D
  unfold baseFurther at hc
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ((⟨c0, hc0, rfl⟩ | rfl) | ⟨x, rfl⟩) | ⟨i, v, rfl⟩
  · show ratBits (c0.f _) ≤ _
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := boolConsLen)
      (List.mem_filter.1 hc0).1)
    refine (ratBits_le_boolConsLen c0 _).trans ?_
    omega
  · show ratBits (((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map
      fun c => c.f fun _ => false).prod) ≤ _
    refine (ratBits_prod_le _).trans ?_
    have h1 : (((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map
        fun c => c.f fun _ => false).map ratBits).sum ≤
        ((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map boolConsLen).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun c _ => ratBits_le_boolConsLen c _
    have h2 : ((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map boolConsLen).sum ≤
        (D.I.cons.map boolConsLen).sum :=
      List.Sublist.sum_le_sum (List.filter_sublist.map _) fun _ _ => Nat.zero_le _
    omega
  · unfold negCons ocOfLt; dsimp only
    exact (ratBits_ite_le _).trans (by omega)
  · unfold vertCons ocOfLt; dsimp only
    exact (ratBits_ite_le _).trans (by omega)

lemma box_card_le (hq : ∀ i, 1 ≤ q i ∧ q i ≤ D.nv i + 1) (s : Finset (Fin (n0 D))) :
    (Fintype.piFinset fun x : ↥s => Finset.Icc (baseLo D q x : ℤ) (baseHi D q x)).card ≤
      (n0 D + 1) ^ s.card := by
  rw [Fintype.card_piFinset]
  calc ∏ x : ↥s, (Finset.Icc (baseLo D q x : ℤ) (baseHi D q x)).card
      ≤ ∏ _x : ↥s, (n0 D + 1) := Finset.prod_le_prod' fun x _ => by
        rw [Int.card_Icc]
        have := hi_le D q hq x
        omega
    _ = (n0 D + 1) ^ s.card := by simp

lemma m_le : D.m ≤ ∑ i, D.nv i ^ 2 := by
  unfold ComponentRCSPInstance.m
  refine Finset.sum_le_sum fun i _ => ?_
  haveI := D.dec i
  rw [← length_edgeList]
  exact length_edgeList_le _

lemma sum_sq_le : ∑ i, D.nv i ^ 2 ≤ ComponentRCSPInstance.encLen D := by
  have : ∑ i, D.nv i ^ 2 ≤ ∑ i, (D.nv i + D.nv i ^ 2 + D.nv i * (Nat.size D.I.nX + 1)) :=
    Finset.sum_le_sum fun i _ => by omega
  unfold ComponentRCSPInstance.encLen; omega

lemma clauses_le : D.clauses.length ≤ ComponentRCSPInstance.encLen D := by
  unfold ComponentRCSPInstance.encLen
  have := Nat.le_mul_of_pos_right D.clauses.length (show 0 < 2 * Nat.size D.I.nX + 4 by omega)
  omega

lemma S_le_n0 : D.S ≤ n0 D := Nat.le_add_left _ _

lemma lt_two_pow_le (k A : ℕ) (hA : 2 ≤ A) : k ≤ A ^ k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hA k)

lemma sum_map_le {α : Type*} (l : List α) (g : α → ℕ) (K : ℕ) (h : ∀ x ∈ l, g x ≤ K) :
    (l.map g).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul, add_comm (l.length * K)]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem encLen_le (B c : ℕ) (hB : D.Arity B) (ht : 1 ≤ t)
    (hS : ComponentRCSPInstance.encLen D ≤ D.S ^ c) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ D.nv i + 1) :
    (inst D q).encLen ≤ (n0 D) ^ (2 * (B + c + 10)) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = ComponentRCSPInstance.encLen D := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = n0 D + 1 := ⟨_, rfl⟩
  have hN2 : 2 ≤ n0 D := by
    have : n0 D = 2 * D.I.nX + 1 + t + 2 * D.n + D.S := rfl
    omega
  have hA3 : 3 ≤ A := by omega
  have hEc : E ≤ A ^ c := by
    rw [hEdef]
    exact hS.trans (Nat.pow_le_pow_left (by have := S_le_n0 D; omega) c)
  -- the four terms
  have T2 : (∑ x : Fin (n0 D), (Nat.size (baseLo D q x) + Nat.size (baseHi D q x))) ≤ 2 * A ^ 2 := by
    calc (∑ x : Fin (n0 D), (Nat.size (baseLo D q x) + Nat.size (baseHi D q x)))
        ≤ ∑ _x : Fin (n0 D), 2 * A := Finset.sum_le_sum fun x _ => by
          have h1 := hi_le D q hq x
          have h2 := lo_le_hi D q hq x
          have h3 := Nat.size_le_size (show baseLo D q x ≤ n0 D by omega)
          have h4 := Nat.size_le_size h1
          have h5 : Nat.size (n0 D) ≤ n0 D := Nat.size_le.2 Nat.lt_two_pow_self
          omega
      _ ≤ 2 * A ^ 2 := by simp [hA]; nlinarith
  have T3 : (inst D q).m0 * (Nat.size (n0 D) + 2) ≤ 6 * A ^ (c + 1) := by
    rw [m0_eq]
    have h1 := m_le D
    have h2 := sum_sq_le D
    have h3 := clauses_le D
    have h5 : Nat.size (n0 D) + 2 ≤ 2 * A := by
      have : Nat.size (n0 D) ≤ n0 D := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    calc (D.clauses.length + 2 * D.m) * (Nat.size (n0 D) + 2) ≤ (3 * A ^ c) * (2 * A) :=
          Nat.mul_le_mul (by omega) h5
      _ = 6 * A ^ (c + 1) := by ring
  have hper : ∀ cc ∈ (inst D q).further, cc.scope.card * (Nat.size (inst D q).n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((inst D q).lo x : ℤ)
        ((inst D q).hi x)), ratBits (cc.f a) ≤ 2 * A ^ (B + 6) + A ^ (B + c + 5) := by
    intro cc hcc
    have hcard' : cc.scope.card ≤ B + 5 :=
      (card_scope_le D B hB cc hcc).trans (max_le (by omega) (by omega))
    have hval := value_le D cc hcc
    have hbox := box_card_le D q hq cc.scope
    have hs : Nat.size (n0 D) + 1 ≤ A := by
      have : Nat.size (n0 D) ≤ n0 D := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    have hB5 : B + 5 ≤ A ^ (B + 5) := lt_two_pow_le _ _ (by omega)
    have hpow : (n0 D + 1) ^ cc.scope.card ≤ A ^ (B + 5) := by
      rw [← hA]; exact Nat.pow_le_pow_right (by omega) hcard'
    have e1 : cc.scope.card * (Nat.size (n0 D) + 1) ≤ A ^ (B + 6) :=
      calc cc.scope.card * (Nat.size (n0 D) + 1) ≤ A ^ (B + 5) * A :=
            Nat.mul_le_mul (hcard'.trans hB5) hs
        _ = A ^ (B + 6) := by ring
    have e2 : ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((inst D q).lo x : ℤ)
        ((inst D q).hi x)), ratBits (cc.f a) ≤ A ^ (B + 6) + A ^ (B + c + 5) :=
      calc _ ≤ ∑ _a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((inst D q).lo x : ℤ)
            ((inst D q).hi x)), (E + 3) := Finset.sum_le_sum fun a _ => (hval a).trans (by omega)
        _ = (Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc (baseLo D q x : ℤ)
            (baseHi D q x))).card * (E + 3) := by rw [Finset.sum_const, smul_eq_mul]; rfl
        _ ≤ A ^ (B + 5) * (A ^ c + A) := Nat.mul_le_mul (hbox.trans hpow) (by omega)
        _ = A ^ (B + 6) + A ^ (B + c + 5) := by ring
    exact add_le_add e1 e2 |>.trans (by omega)
  have T4 := sum_map_le _ _ _ hper
  have hr : (inst D q).further.length ≤ A := by
    have := r_le D q; have := S_le_n0 D
    show (inst D q).r ≤ A
    omega
  have T4' : ((inst D q).further.map fun (cc : OrderConstraint (inst D q).n0 ℚ) => cc.scope.card * (Nat.size (inst D q).n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((inst D q).lo x : ℤ)
        ((inst D q).hi x)), ratBits (cc.f a)).sum ≤ 2 * A ^ (B + 7) + A ^ (B + c + 6) :=
    T4.trans (by
      calc (inst D q).further.length * (2 * A ^ (B + 6) + A ^ (B + c + 5))
          ≤ A * (2 * A ^ (B + 6) + A ^ (B + c + 5)) := Nat.mul_le_mul_right _ hr
        _ = 2 * A ^ (B + 7) + A ^ (B + c + 6) := by ring)
  -- assemble
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = A ^ (B + c + 7) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  have z1 : A ≤ Z := by
    rw [hZ]
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ _ := Nat.pow_le_pow_right hA1 (by omega)
  have z2 : A ^ 2 ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z3 : A ^ (c + 1) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z4 : A ^ (B + 7) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z5 : A ^ (B + c + 6) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have hsum : (inst D q).encLen ≤ 12 * Z := by
    unfold OrderInst.encLen
    have h0 : (inst D q).n0 ≤ A := by rw [hA]; exact Nat.le_succ _
    have hT3 : (inst D q).m0 * (Nat.size (inst D q).n0 + 2) ≤ 6 * A ^ (c + 1) := T3
    have hT2 : (∑ x : Fin (inst D q).n0, (Nat.size ((inst D q).lo x) + Nat.size ((inst D q).hi x))) ≤
      2 * A ^ 2 := T2
    omega
  have h27 : 12 ≤ A ^ 3 := by
    calc 12 ≤ 3 ^ 3 := by norm_num
      _ ≤ A ^ 3 := Nat.pow_le_pow_left hA3 3
  calc (inst D q).encLen ≤ 12 * Z := hsum
    _ ≤ A ^ 3 * Z := Nat.mul_le_mul_right _ h27
    _ = A ^ (B + c + 10) := by rw [hZ, ← pow_add]; ring_nf
    _ ≤ (n0 D ^ 2) ^ (B + c + 10) := Nat.pow_le_pow_left (by nlinarith) _
    _ = n0 D ^ (2 * (B + c + 10)) := by rw [← pow_mul]

end PaperII.Batch2.ComponentsProof

namespace PaperII.Batch2

open ComponentsProof in
theorem thmComponentsR : ThmComponentsR := by
  intro B c _
  refine ⟨2 * (B + c + 10), fun t D ht hAr hS => ⟨P_interp D, fun q hq => ?_, grid_le D⟩⟩
  refine ⟨Z_inst D q, ⟨fun x => ?_, fun cc hcc => card_scope_le D B hAr cc hcc⟩,
    encLen_le D q B c hAr ht hS hq, rfl, m0_eq D q, r_le D q⟩
  rw [pow_one]
  exact hi_le D q hq x

end PaperII.Batch2

#print axioms PaperII.Batch2.thmComponentsR
