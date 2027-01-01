/-
Paper II, batch 1 proofs: `lem:network`, operation form (`LemNetworkOps`), from `thm:engine`.

Construction (the paper's proof): the nonempty scopes become the constraints of a RingCSP shape with
Boolean domains, and every variable gets a further unary constraint with value `1` (this pays the
factor `2` of a variable in no scope and makes the shape `PaperReduced`); the engine program is
translated instruction by instruction, and the values of the constraints with empty scope are
multiplied in at the end (`2` instructions each, at most `2p`). The total width is at most `3s`
and the largest width at most `d`; the monotonicity of `L ↦ L/√log₂(2 + L/d)`
(`div_sqrt_logb_mono`) turns the engine bound into `2^{3c s/√log₂(2+s/d)}`.
-/
import PaperII.Proofs.Engine

namespace PaperII.Batch1.Proofs.NetworkAux

lemma one_le_logb_two_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.logb 2 (2 + x) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  simp; linarith

/-- Larger denominators argument: `L / √log₂(2 + y) ≤ L / √log₂(2 + x)` for `0 ≤ x ≤ y`. -/
lemma div_sqrt_logb_anti {L x y : ℝ} (hL : 0 ≤ L) (hx : 0 ≤ x) (hxy : x ≤ y) :
    L / Real.sqrt (Real.logb 2 (2 + y)) ≤ L / Real.sqrt (Real.logb 2 (2 + x)) := by
  have h1 := one_le_logb_two_add hx
  apply div_le_div_of_nonneg_left hL (Real.sqrt_pos.2 (by linarith))
  apply Real.sqrt_le_sqrt
  apply Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

lemma logb_le_sq_sub_one {t : ℝ} (ht : 1 ≤ t) : Real.logb 2 t ≤ t ^ 2 - 1 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  have h2 := Real.log_two_gt_d9
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have h3 : 0 ≤ (t - 1) * ((t + 1) * Real.log 2 - 1) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

/-- `L ↦ L / √log₂(2 + L/d)` is monotone on `[0, ∞)`. -/
lemma div_sqrt_logb_mono {L L' d : ℝ} (hL : 0 ≤ L) (hLL : L ≤ L') (hd : 0 < d) :
    L / Real.sqrt (Real.logb 2 (2 + L / d)) ≤ L' / Real.sqrt (Real.logb 2 (2 + L' / d)) := by
  rcases hL.eq_or_lt with h0 | hpos
  · subst h0
    simp only [zero_div]
    exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  set a := Real.logb 2 (2 + L / d) with ha
  set b := Real.logb 2 (2 + L' / d) with hb
  have ha1 : 1 ≤ a := one_le_logb_two_add (div_nonneg hL hd.le)
  have hb1 : 1 ≤ b := one_le_logb_two_add (div_nonneg (by linarith) hd.le)
  set t := L' / L with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hpos]; linarith
  have hL' : L' = t * L := by rw [ht]; field_simp
  -- b ≤ a + log₂ t
  have hbt : b ≤ a + Real.logb 2 t := by
    have hLd : 0 ≤ L / d := div_nonneg hL hd.le
    rw [ha, hb, ← Real.logb_mul (by positivity) (by linarith)]
    apply Real.logb_le_logb_of_le (by norm_num) (by rw [hL']; positivity)
    rw [hL']
    have : 0 ≤ L / d := div_nonneg hL hd.le
    have e : t * L / d = t * (L / d) := by ring
    rw [e]; nlinarith
  have hlt := logb_le_sq_sub_one ht1
  -- L² b ≤ L'² a
  have key : L ^ 2 * b ≤ L' ^ 2 * a := by
    rw [hL']
    have : b ≤ t ^ 2 * a := by
      have : 0 ≤ (t ^ 2 - 1) * (a - 1) := mul_nonneg (by nlinarith) (by linarith)
      nlinarith
    nlinarith [sq_nonneg L]
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith))]
  rw [← Real.sqrt_sq hL, ← Real.sqrt_sq (show 0 ≤ L' by linarith), ← Real.sqrt_mul (sq_nonneg _),
    ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt key


open RingCSPSpec RingCSPSpecGroup2 PaperII.Batch1

variable (σ : BoolShape)

/-- Indices of the nonempty scopes. -/
def E : List (Fin σ.scopes.length) :=
  (List.finRange σ.scopes.length).filter fun i => decide (σ.scopes.get i).Nonempty

/-- Indices of the empty scopes. -/
def Emp : List (Fin σ.scopes.length) :=
  (List.finRange σ.scopes.length).filter fun i => decide ¬ (σ.scopes.get i).Nonempty

/-- The RingCSP shape of a Boolean instance: the nonempty scopes, then a unary constraint on every
variable (value `1`). -/
def shape : Shape where
  n := σ.nX
  m := (E σ).length + σ.nX
  dom := fun _ => 2
  dom_pos := fun _ => by norm_num
  scope j := if h : (j : ℕ) < (E σ).length then σ.scopes.get ((E σ).get ⟨j, h⟩)
    else {⟨(j : ℕ) - (E σ).length, by have := j.isLt; omega⟩}

lemma shape_scope_lt (j : Fin (shape σ).m) (h : (j : ℕ) < (E σ).length) :
    (shape σ).scope j = σ.scopes.get ((E σ).get ⟨j, h⟩) := by
  simp [shape, h]

/-- Constraint values of the RingCSP shape from the Boolean oracle. -/
def fns (R : Type) [CommRing R] (h : boolShapeProblem.Q σ → R) : Fns (shape σ) R :=
  fun j y => if hj : (j : ℕ) < (E σ).length then
      h ⟨(E σ).get ⟨j, hj⟩, fun x => finTwoEquiv (y ⟨x.1, by rw [shape_scope_lt σ j hj]; exact x.2⟩)⟩
    else 1

/-- Translation of the instructions of the RingCSP program. -/
def tr : Instr (shape σ) → OInstr (boolShapeProblem.Q σ)
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .eval j y => if hj : (j : ℕ) < (E σ).length then
      .query ⟨(E σ).get ⟨j, hj⟩, fun x => finTwoEquiv (y ⟨x.1, by rw [shape_scope_lt σ j hj]; exact x.2⟩)⟩
    else .one

lemma runO_map_tr (R : Type) [CommRing R] (h : boolShapeProblem.Q σ → R)
    (P : List (Instr (shape σ))) :
    runO R h (P.map (tr σ)) = runSLP (shape σ) R (fns σ R h) P := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P ins ih =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    unfold runO runSLP at *
    rw [List.foldl_append, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 2
    cases ins with
    | eval j y =>
      by_cases hj : (j : ℕ) < (E σ).length
      · simp only [tr, fns, hj, ↓reduceDIte]
      · simp only [tr, fns, hj, ↓reduceDIte]
    | _ => rfl


lemma length_runO {Q : Type} (R : Type) [CommRing R] (h : Q → R) (P : List (OInstr Q)) :
    (runO R h P).length = P.length := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P ins ih =>
    unfold runO at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, ih]
    simp

lemma runO_append_two {Q : Type} (R : Type) [CommRing R] (h : Q → R) (P : List (OInstr Q))
    (q : Q) (i j : ℕ) :
    runO R h (P ++ [.query q, .mul i j]) =
      runO R h P ++ [h q, (runO R h P ++ [h q]).getD i 0 * (runO R h P ++ [h q]).getD j 0] := by
  unfold runO
  rw [List.foldl_append]
  simp

/-- Multiplying the last result by the values of the constraints `is` (empty scopes). -/
def tail (ℓ : ℕ) : List (Fin σ.scopes.length) → List (OInstr (boolShapeProblem.Q σ))
  | [] => []
  | i :: is => .query ⟨i, fun _ => false⟩ :: .mul (ℓ - 1) ℓ :: tail (ℓ + 2) is

lemma length_tail (ℓ : ℕ) (is : List (Fin σ.scopes.length)) :
    (tail σ ℓ is).length = 2 * is.length := by
  induction is generalizing ℓ with
  | nil => rfl
  | cons i is ih => simp [tail, ih]; ring

lemma runO_tail (R : Type) [CommRing R] (h : boolShapeProblem.Q σ → R)
    (is : List (Fin σ.scopes.length)) : ∀ (P : List (OInstr (boolShapeProblem.Q σ))) (v : R),
    (runO R h P).getLast? = some v →
    (runO R h (P ++ tail σ P.length is)).getLast? =
      some (v * (is.map fun i => h ⟨i, fun _ => false⟩).prod) := by
  induction is with
  | nil => intro P v hv; simpa [tail] using hv
  | cons i is ih =>
    intro P v hv
    have hlen := length_runO R h P
    have hpos : 0 < P.length := by
      rcases P with _ | ⟨a, P⟩
      · simp [runO] at hv
      · simp
    have hP2 := ih (P ++ [.query ⟨i, fun _ => false⟩, .mul (P.length - 1) P.length])
      (v * h ⟨i, fun _ => false⟩) (by
        have e := runO_append_two R h P ⟨i, fun _ => false⟩ (P.length - 1) P.length
        rw [e]
        have hv' : (runO R h P).getD (P.length - 1) 0 = v := by
          rw [List.getLast?_eq_getElem?, hlen] at hv
          rw [List.getD_eq_getElem?_getD, hv]; rfl
        simp only [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some_or]
        rw [List.getD_append _ _ _ _ (by omega), hv', List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen])
    simp only [List.length_append, List.length_cons, List.length_nil] at hP2
    rw [show P.length + (0 + 1 + 1) = P.length + 2 by ring] at hP2
    simp only [tail, List.map_cons, List.prod_cons]
    rw [show P ++ OInstr.query ⟨i, fun _ => false⟩ :: OInstr.mul (P.length - 1) P.length ::
        tail σ (P.length + 2) is =
      (P ++ [.query ⟨i, fun _ => false⟩, .mul (P.length - 1) P.length]) ++
        tail σ (P.length + 2) is by simp]
    rw [hP2, mul_assoc]


lemma prod_fns (R : Type) [CommRing R] (h : boolShapeProblem.Q σ → R)
    (ψ : (shape σ).FullAssign) :
    ∏ j : Fin (shape σ).m, fns σ R h j (fun x => ψ x) =
      ((E σ).map fun i => h ⟨i, fun x => finTwoEquiv (ψ x.1)⟩).prod := by
  rw [← Fin.prod_univ_fun_getElem]
  change ∏ j : Fin ((E σ).length + σ.nX), _ = _
  rw [Fin.prod_univ_add]
  have h1 : ∀ x : Fin σ.nX, fns σ R h (Fin.natAdd (E σ).length x) (fun x => ψ x) = 1 := by
    intro x
    simp [fns]
  simp only [h1, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [fns]

lemma Z_eq (R : Type) [CommRing R] (h : boolShapeProblem.Q σ → R) :
    partitionFn (shape σ) R (fns σ R h) * ((Emp σ).map fun i => h ⟨i, fun _ => false⟩).prod =
      boolShapeProblem.spec σ R h := by
  unfold partitionFn
  simp only [prod_fns]
  rw [Finset.sum_mul]
  change _ = ∑ φ : Fin σ.nX → Bool, ∏ i : Fin σ.scopes.length, h ⟨i, fun x => φ x⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv) _ _ fun ψ => ?_
  have hemp : ((Emp σ).map fun i => h ⟨i, fun _ => false⟩) =
      ((Emp σ).map fun i => h ⟨i, fun x => (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv ψ) x.1⟩) := by
    refine List.map_congr_left fun i hi => ?_
    have hne : ¬ (σ.scopes.get i).Nonempty := by
      simpa [Emp] using hi
    congr 2
    funext x
    exact (hne ⟨x.1, x.2⟩).elim
  rw [hemp, Fin.prod_univ_def]
  rw [← List.prod_map_filter_mul_prod_map_filter_not (fun i => (σ.scopes.get i).Nonempty)
    _ (List.finRange σ.scopes.length)]
  rfl


lemma sum_card_eq_sum_occ {n : ℕ} (l : List (Finset (Fin n))) :
    (l.map Finset.card).sum = ∑ x : Fin n, (l.filter fun U => decide (x ∈ U)).length := by
  induction l with
  | nil => simp
  | cons U l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    rw [show ∑ x : Fin n, ((if decide (x ∈ U) = true then U :: List.filter (fun U => decide (x ∈ U)) l
        else List.filter (fun U => decide (x ∈ U)) l).length) =
        ∑ x : Fin n, ((if x ∈ U then 1 else 0) + (List.filter (fun U => decide (x ∈ U)) l).length) from
      Finset.sum_congr rfl fun x _ => by split_ifs <;> simp_all [add_comm]]
    rw [Finset.sum_add_distrib]
    simp

lemma PaperReduced_shape : PaperReduced (shape σ) := by
  refine ⟨fun j => ?_, fun _ => le_rfl, fun x => ?_⟩
  · by_cases hj : (j : ℕ) < (E σ).length
    · rw [shape_scope_lt σ j hj]
      have : (E σ).get ⟨j, hj⟩ ∈ E σ := List.get_mem _ _
      have h3 : (σ.scopes.get ((E σ).get ⟨j, hj⟩)).Nonempty := by
        simpa using (List.mem_filter.1 this).2
      exact h3
    · simp [shape, hj]
  · refine ⟨⟨(E σ).length + x, Nat.add_lt_add_left x.isLt _⟩, ?_⟩
    simp only [shape]
    simp only [add_lt_iff_neg_left, not_lt_zero, ↓reduceDIte]
    exact Finset.mem_singleton.2 (Fin.ext (by simp))

lemma cwidth_shape (j : Fin (shape σ).m) : (shape σ).cwidth j = ((shape σ).scope j).card := by
  simp [Shape.cwidth, Shape.width, shape]

lemma card_scope_le (d : ℕ) (hd : 1 ≤ d) (hU : ∀ U ∈ σ.scopes, U.card ≤ d)
    (j : Fin (shape σ).m) : ((shape σ).scope j).card ≤ d := by
  by_cases hj : (j : ℕ) < (E σ).length
  · rw [shape_scope_lt σ j hj]; exact hU _ (List.get_mem _ _)
  · simp [shape, hj]; exact hd

lemma totalWidth_shape (hocc : ∀ x, σ.occ x ≤ 2) : (shape σ).totalWidth ≤ 3 * σ.nX := by
  unfold Shape.totalWidth
  simp only [cwidth_shape]
  change ∑ j : Fin ((E σ).length + σ.nX), (((shape σ).scope j).card : ℝ) ≤ _
  rw [Fin.sum_univ_add]
  have h2 : ∀ x : Fin σ.nX, (((shape σ).scope (Fin.natAdd (E σ).length x)).card : ℝ) = 1 := by
    intro x; simp [shape]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1 : ∑ a : Fin (E σ).length, ((shape σ).scope (Fin.castAdd σ.nX a)).card ≤ 2 * σ.nX := by
    have e : ∀ a : Fin (E σ).length, ((shape σ).scope (Fin.castAdd σ.nX a)).card =
        (fun i => (σ.scopes.get i).card) (E σ)[(a : ℕ)] := by
      intro a; simp [shape]
    rw [Finset.sum_congr rfl fun a _ => e a,
      Fin.sum_univ_fun_getElem (E σ) (fun i => (σ.scopes.get i).card)]
    calc ((E σ).map fun i => (σ.scopes.get i).card).sum
        ≤ ((List.finRange σ.scopes.length).map fun i => (σ.scopes.get i).card).sum :=
          ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _
      _ = (σ.scopes.map Finset.card).sum := by
          rw [show (fun i => (σ.scopes.get i).card) = Finset.card ∘ σ.scopes.get from rfl,
            ← List.map_map, List.map_get_finRange]
      _ = ∑ x, σ.occ x := sum_card_eq_sum_occ _
      _ ≤ ∑ _x : Fin σ.nX, 2 := Finset.sum_le_sum fun x _ => hocc x
      _ = 2 * σ.nX := by simp [mul_comm]
  have : (∑ a : Fin (E σ).length, (((shape σ).scope (Fin.castAdd σ.nX a)).card : ℝ)) ≤ 2 * σ.nX := by
    exact_mod_cast h1
  linarith

lemma maxWidth_le (d : ℕ) (hd : 1 ≤ d) (hU : ∀ U ∈ σ.scopes, U.card ≤ d) :
    (shape σ).maxWidth ≤ d := by
  unfold Shape.maxWidth
  refine Real.iSup_le (fun j => ?_) (by positivity)
  rw [cwidth_shape]; exact_mod_cast card_scope_le σ d hd hU j

lemma one_le_maxWidth (j : Fin (shape σ).m) : 1 ≤ (shape σ).maxWidth := by
  unfold Shape.maxWidth
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove j)
  rw [cwidth_shape]
  exact_mod_cast Finset.card_pos.2 ((PaperReduced_shape σ).1 j)


lemma netExp_nonneg (s d : ℕ) : 0 ≤ netExp s d :=
  div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

lemma engineBound_le (c : ℝ) (hc : 0 < c) (s d p : ℕ) (hd : 1 ≤ d)
    (hσ : σ ∈ NetFamily s d p) :
    engineBound c (shape σ).totalWidth (shape σ).maxWidth ≤ (2 : ℝ) ^ (3 * c * netExp s d) := by
  obtain ⟨hn, hocc, -, hU⟩ := hσ
  unfold engineBound
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hL0 : 0 ≤ (shape σ).totalWidth := by
    unfold Shape.totalWidth; simp only [cwidth_shape]; positivity
  have hL3 : (shape σ).totalWidth ≤ 3 * s := by
    have := totalWidth_shape σ hocc
    have : (σ.nX : ℝ) ≤ s := by exact_mod_cast hn
    linarith
  rcases isEmpty_or_nonempty (Fin (shape σ).m) with hm | ⟨⟨j⟩⟩
  · have : (shape σ).totalWidth = 0 := by unfold Shape.totalWidth; simp
    rw [this]; simp only [mul_zero, zero_div]
    exact mul_nonneg (by positivity) (netExp_nonneg s d)
  · have hB1 := one_le_maxWidth σ j
    have hBd := maxWidth_le σ d hd hU
    set L := (shape σ).totalWidth
    set B := (shape σ).maxWidth
    rw [mul_div_assoc, show 3 * c * netExp s d = c * (3 * netExp s d) by ring]
    apply mul_le_mul_of_nonneg_left _ hc.le
    calc L / Real.sqrt (Real.logb 2 (2 + L / B))
        ≤ L / Real.sqrt (Real.logb 2 (2 + L / d)) :=
          div_sqrt_logb_anti hL0 (div_nonneg hL0 hdpos.le)
            (div_le_div_of_nonneg_left hL0 (by linarith) hBd)
      _ ≤ (3 * s) / Real.sqrt (Real.logb 2 (2 + (3 * s) / d)) :=
          div_sqrt_logb_mono hL0 hL3 hdpos
      _ ≤ (3 * s) / Real.sqrt (Real.logb 2 (2 + s / d)) :=
          div_sqrt_logb_anti (by positivity) (by positivity)
            (div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]) hdpos.le)
      _ = 3 * netExp s d := by unfold netExp; ring

end PaperII.Batch1.Proofs.NetworkAux

namespace PaperII.Batch1.Proofs

open RingCSPSpec RingCSPSpecGroup2 NetworkAux

/-- **lem:network**, operation form (Tier O), from `thm:engine`. -/
theorem lemNetworkOps : LemNetworkOps := by
  obtain ⟨c, hc, hW⟩ := thm_engine
  obtain ⟨A, hA⟩ := (slpRcspIff _ _).1 hW
  refine ⟨3 * c + 2, by positivity, fun s d p hs hd hsp => ?_⟩
  refine ⟨fun σ => ((A (shape σ)).map (tr σ)) ++
    tail σ ((A (shape σ)).map (tr σ)).length (Emp σ), fun σ hσ => ?_⟩
  obtain ⟨hAl, hAv⟩ := hA (shape σ) (PaperReduced_shape σ)
  constructor
  · have hE : (Emp σ).length ≤ p := by
      have := List.length_filter_le (fun i => decide ¬ (σ.scopes.get i).Nonempty)
        (List.finRange σ.scopes.length)
      simp only [List.length_finRange] at this
      exact le_trans this hσ.2.2.1
    have hEr : ((Emp σ).length : ℝ) ≤ p := by exact_mod_cast hE
    have hb := engineBound_le σ (p := p) c hc s d hd hσ
    have he := netExp_nonneg s d
    have h1 : (2 : ℝ) ^ (3 * c * netExp s d) ≤ (2 : ℝ) ^ ((3 * c + 2) * netExp s d) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((3 * c + 2) * netExp s d) := by positivity
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hl := length_tail σ (A (shape σ)).length (Emp σ)
    simp only [List.length_append, List.length_map, hl, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    nlinarith
  · intro R _ h
    have hv := hAv R (fns σ R h)
    rw [← runO_map_tr σ R h (A (shape σ))] at hv
    have := runO_tail σ R h (Emp σ) _ _ hv
    exact this.trans (congrArg some (Z_eq σ R h))

end PaperII.Batch1.Proofs

#print axioms PaperII.Batch1.Proofs.lemNetworkOps
