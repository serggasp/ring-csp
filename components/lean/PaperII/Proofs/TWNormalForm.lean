/-
Proof of `TWNormalFormR` (thm:tandon-width, the step *normal form*). The auxiliary variables split
into the kept ones, those in a scope with at most one value, and those in no scope; summing out the
last two gives the factor `nfFactor`. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch5

namespace PaperII.Batch5
namespace TWNormalProof

open TW
open scoped Classical

lemma prod_filter_split {α M : Type} [CommMonoid M] (l : List α) (p : α → Prop) [DecidablePred p]
    (g : α → M) :
    (l.map g).prod = ((l.filter fun c => decide (p c)).map g).prod *
      ((l.filter fun c => !decide (p c)).map g).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x
    · simp [h, ih, mul_assoc]
    · simp [h, ih, mul_left_comm]

variable (I : WideInst)

lemma adom_lt_two {y : Fin I.na} (hk : ¬keepA I y) {c : WideConstraint I.ord.n0 I.na I.adom}
    (hc : c ∈ I.wide) (hy : y ∈ c.ascope) : I.adom y < 2 := by
  by_contra h
  exact hk ⟨by omega, c, hc, hy⟩

lemma iscope_empty {c : WideConstraint I.ord.n0 I.na I.adom} (h : ¬keepC I c) : c.iscope = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp fun hn => h (Or.inl hn)

lemma not_keepA_of {c : WideConstraint I.ord.n0 I.na I.adom} (h : ¬keepC I c) {y : Fin I.na}
    (hy : y ∈ c.ascope) : ¬keepA I y := fun hk => h (Or.inr ⟨y, hy, hk⟩)

/-- Values of a dependent function at equal arguments, as natural numbers. -/
lemma val_congr {α : Type} {β : α → ℕ} (f : (x : α) → Fin (β x)) {x x' : α} (h : x = x') :
    ((f x : ℕ)) = (f x' : ℕ) := by subst h; rfl

/-- The transport of an assignment of the kept auxiliary variables to `Fin (nk I)`. -/
noncomputable def T : ((y : KT I) → Fin (I.adom y.1)) ≃ ((i : Fin (nk I)) → Fin (adomN I i)) :=
  Equiv.piCongrLeft' (fun y : KT I => Fin (I.adom y.1)) (kE I)

/-- Merging kept and other auxiliary values. -/
noncomputable def mergeE :
    ((y : Fin I.na) → Fin (I.adom y)) ≃
      ((y : {y // keepA I y}) → Fin (I.adom y.1)) × ((y : {y // ¬keepA I y}) → Fin (I.adom y.1)) :=
  Equiv.piEquivPiSubtypeProd (keepA I) (fun y => Fin (I.adom y))

lemma merge_keep (bk : (y : KT I) → Fin (I.adom y.1)) (bn : (y : {y // ¬keepA I y}) → Fin (I.adom y.1))
    (y : Fin I.na) (h : keepA I y) : (mergeE I).symm (bk, bn) y = bk ⟨y, h⟩ := by
  show (Equiv.piEquivPiSubtypeProd (keepA I) (fun y => Fin (I.adom y))).symm (bk, bn) y = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos h]

section Pos

variable (hD : ∀ y, ¬keepA I y → ∀ c ∈ I.wide, y ∈ c.ascope → I.adom y = 1)

include hD in
lemma kept_val (a : Fin I.ord.n0 → ℤ) (bk : (y : KT I) → Fin (I.adom y.1))
    (bn : (y : {y // ¬keepA I y}) → Fin (I.adom y.1)) (c : WideConstraint I.ord.n0 I.na I.adom)
    (hc : c ∈ I.wide) :
    (normW I c).f (fun x => a x) (fun i => T I bk i) =
      c.f (fun x => a x) (fun y => (mergeE I).symm (bk, bn) y) := by
  have hmatch : ∀ (y : ↥c.ascope) (h : keepA I y.1),
      (((mergeE I).symm (bk, bn) y.1 : Fin (I.adom y.1)) : ℕ) = ((T I bk (kE I ⟨y.1, h⟩) : Fin _) : ℕ) := by
    intro y h
    rw [merge_keep I bk bn y.1 h]
    simp only [T]
    exact val_congr bk (by simp)
  unfold normW
  dsimp only
  rw [Finset.sum_eq_single (fun y : ↥c.ascope => (mergeE I).symm (bk, bn) y.1)]
  · rw [if_pos hmatch]
  · intro z _ hz
    rw [if_neg]
    intro hcond
    apply hz
    funext y
    by_cases hk : keepA I y.1
    · exact Fin.ext ((hcond y hk).trans (hmatch y hk).symm)
    · have h1 := hD y.1 hk c hc y.2
      have : Subsingleton (Fin (I.adom y.1)) := by rw [h1]; infer_instance
      exact Subsingleton.elim _ _
  · intro h; exact absurd (Finset.mem_univ _) h

include hD in
lemma removed_val (a : Fin I.ord.n0 → ℤ) (b : (y : Fin I.na) → Fin (I.adom y))
    (c : WideConstraint I.ord.n0 I.na I.adom) (hc : c ∈ I.wide) (hk : ¬keepC I c) :
    c.f (fun x => a x) (fun y => b y) =
      ∑ z : ((y : ↥c.ascope) → Fin (I.adom y)), c.f (fun _ => 0) z := by
  rw [Finset.sum_eq_single (fun y : ↥c.ascope => b y.1)]
  · have he := iscope_empty I hk
    congr 1
    funext x
    exact absurd x.2 (by simp [he])
  · intro z _ hz
    exfalso; apply hz
    funext y
    have h1 := hD y.1 (not_keepA_of I hk y.2) c hc y.2
    have : Subsingleton (Fin (I.adom y.1)) := by rw [h1]; infer_instance
    exact Subsingleton.elim _ _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The weight of `normal I`, with clean types. -/
noncomputable def Psi (a : Fin I.ord.n0 → ℤ) (b' : (i : Fin (nk I)) → Fin (adomN I i)) : ℚ :=
  ((I.wide.filter fun c => decide (keepC I c)).map
    fun c => (normW I c).f (fun x => a x) (fun i => b' i)).prod

lemma ww_normal (a : Fin I.ord.n0 → ℤ) (b' : (i : Fin (nk I)) → Fin (adomN I i)) :
    (normal I).wideWeight a b' = Psi I a b' := by
  unfold WideInst.wideWeight normal Psi
  dsimp only
  rw [List.map_map]
  rfl

/-- The product of the removed constraints. -/
noncomputable def G : ℚ :=
  ((I.wide.filter (fun c => !decide (keepC I c))).map
      (fun c : WideConstraint I.ord.n0 I.na I.adom =>
        ∑ z : ((y : ↥c.ascope) → Fin (I.adom y)), c.f (fun _ => 0) z)).prod

include hD in
lemma ww_eq (a : Fin I.ord.n0 → ℤ) (bk : (y : KT I) → Fin (I.adom y.1))
    (bn : (y : {y // ¬keepA I y}) → Fin (I.adom y.1)) :
    I.wideWeight a ((mergeE I).symm (bk, bn)) = Psi I a (T I bk) * G I := by
  unfold WideInst.wideWeight
  rw [prod_filter_split I.wide (keepC I)]
  congr 1
  · unfold Psi
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact (kept_val I hD a bk bn c (List.mem_filter.mp hc).1).symm
  · unfold G
    congr 1
    refine List.map_congr_left fun c hc => ?_
    have hc' := List.mem_filter.mp hc
    exact removed_val I hD a _ c hc'.1 (by simpa using hc'.2)

include hD in
lemma card_rest :
    (Fintype.card ((y : {y // ¬keepA I y}) → Fin (I.adom y.1)) : ℚ) =
      ∏ y ∈ Finset.univ.filter (fun y => ¬∃ c ∈ I.wide, y ∈ c.ascope), (I.adom y : ℚ) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  push_cast
  rw [← Finset.prod_subtype (Finset.univ.filter fun y => ¬keepA I y) (by simp)
    (fun y => (I.adom y : ℚ))]
  symm
  refine Finset.prod_subset (fun y hy => ?_) (fun y hy hy' => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact fun hk => hy hk.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy hy'
    obtain ⟨c, hc, hyc⟩ := hy'
    rw [hD y hy c hc hyc]; simp

include hD in
lemma sum_pos (a : Fin I.ord.n0 → ℤ) :
    ∑ b : (y : Fin I.na) → Fin (I.adom y), I.wideWeight a b =
      nfFactor I * ∑ b' : (i : Fin (nk I)) → Fin (adomN I i), Psi I a b' := by
  rw [← (mergeE I).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [ww_eq I hD a]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← (T I).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun bk _ => ?_
  unfold nfFactor
  rw [← card_rest I hD]
  unfold G
  ring

end Pos

lemma sum_neg (a : Fin I.ord.n0 → ℤ) (y : Fin I.na) (_hk : ¬keepA I y) (h0 : I.adom y = 0) :
    ∑ b : (y : Fin I.na) → Fin (I.adom y), I.wideWeight a b =
      nfFactor I * ∑ b' : (i : Fin (nk I)) → Fin (adomN I i), (normal I).wideWeight a b' := by
  have hE : IsEmpty ((y : Fin I.na) → Fin (I.adom y)) :=
    isEmpty_pi.mpr ⟨y, by rw [h0]; infer_instance⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  by_cases hF : ∃ c ∈ I.wide, y ∈ c.ascope
  · obtain ⟨c, hc, hyc⟩ := hF
    have hEz : IsEmpty ((y' : ↥c.ascope) → Fin (I.adom y')) :=
      isEmpty_pi.mpr ⟨⟨y, hyc⟩, by simp only; rw [h0]; infer_instance⟩
    by_cases hkc : keepC I c
    · symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ => ?_)
      unfold WideInst.wideWeight
      refine List.prod_eq_zero (List.mem_map.mpr ⟨normW I c, ?_, ?_⟩)
      · exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simpa using hkc⟩, rfl⟩
      · unfold normW; dsimp only
        rw [Finset.univ_eq_empty, Finset.sum_empty]
    · symm
      refine mul_eq_zero_of_left ?_ _
      unfold nfFactor
      refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr ⟨c, ?_, ?_⟩))
      · exact List.mem_filter.mpr ⟨hc, by simpa using hkc⟩
      · rw [Finset.univ_eq_empty, Finset.sum_empty]
  · symm
    refine mul_eq_zero_of_left ?_ _
    unfold nfFactor
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := y) (by simpa using hF) (by simp [h0])) _

lemma sum_eq (a : Fin I.ord.n0 → ℤ) :
    ∑ b : (y : Fin I.na) → Fin (I.adom y), I.wideWeight a b =
      nfFactor I * ∑ b' : (i : Fin (nk I)) → Fin (adomN I i), (normal I).wideWeight a b' := by
  by_cases hpos : ∀ y, ¬keepA I y → 1 ≤ I.adom y
  · simp_rw [ww_normal]
    refine sum_pos I (fun y hk c hc hy => ?_) a
    have := adom_lt_two I hk hc hy
    have := hpos y hk
    omega
  · push Not at hpos
    obtain ⟨y, hk, h0⟩ := hpos
    exact sum_neg I a y hk (by omega)

lemma Z_eq : I.Z = nfFactor I * (normal I).Z := by
  unfold WideInst.Z
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_eq I a, mul_left_comm]
  rfl

lemma mem_normal {c : WideConstraint I.ord.n0 (nk I) (adomN I)} (hc : c ∈ (normal I).wide) :
    ∃ c0 ∈ I.wide, keepC I c0 ∧ normW I c0 = c := by
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  have := List.mem_filter.mp hc0
  exact ⟨c0, this.1, by simpa using this.2, rfl⟩

lemma normW_mem {c0 : WideConstraint I.ord.n0 I.na I.adom} (hc : c0 ∈ I.wide) (hk : keepC I c0) :
    normW I c0 ∈ (normal I).wide :=
  List.mem_map.mpr ⟨c0, List.mem_filter.mpr ⟨hc, by simpa using hk⟩, rfl⟩

lemma logb_small {n : ℕ} (h : n < 2) : Real.logb 2 (n : ℝ) = 0 := by
  interval_cases n <;> simp

lemma logb_nat_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma one_le_logb {n : ℕ} (h : 2 ≤ n) : 1 ≤ Real.logb 2 (n : ℝ) := by
  rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h)

lemma sum_ascope (c : WideConstraint I.ord.n0 I.na I.adom) (hc : c ∈ I.wide) :
    ∑ i ∈ Finset.univ.filter (fun i => ((kE I).symm i).1 ∈ c.ascope), Real.logb 2 (adomN I i : ℝ) =
      ∑ y ∈ c.ascope, Real.logb 2 (I.adom y : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not c.ascope (keepA I)]
  have h0 : ∑ y ∈ c.ascope.filter (fun y => ¬keepA I y), Real.logb 2 (I.adom y : ℝ) = 0 :=
    Finset.sum_eq_zero fun y hy => by
      have := Finset.mem_filter.mp hy
      exact logb_small (adom_lt_two I this.2 hc this.1)
  rw [h0, add_zero]
  refine Finset.sum_bij (fun i _ => ((kE I).symm i).1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ((kE I).symm i).2⟩
  · intro i _ j _ h
    exact (kE I).symm.injective (Subtype.ext h)
  · intro y hy
    have := Finset.mem_filter.mp hy
    refine ⟨kE I ⟨y, this.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using this.1⟩, ?_⟩
    simp
  · intro i _; rfl

lemma cwidth_normW (c : WideConstraint I.ord.n0 I.na I.adom) (hc : c ∈ I.wide) :
    (normal I).cwidth (normW I c) = I.cwidth c := by
  unfold WideInst.cwidth
  exact congrArg (_ + ·) (sum_ascope I c hc)

lemma cwidth_removed (c : WideConstraint I.ord.n0 I.na I.adom) (hc : c ∈ I.wide)
    (hk : ¬keepC I c) : I.cwidth c = 0 := by
  unfold WideInst.cwidth
  rw [iscope_empty I hk, Finset.sum_eq_zero fun y hy =>
    logb_small (adom_lt_two I (not_keepA_of I hk hy) hc hy)]
  simp

lemma sum_filter_split {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → ℝ) :
    (l.map g).sum = ((l.filter fun c => decide (p c)).map g).sum +
      ((l.filter fun c => !decide (p c)).map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases h : p x
    · simp [h, ih, add_assoc]
    · simp [h, ih, add_left_comm]

lemma map_cwidth :
    (normal I).wide.map (normal I).cwidth =
      (I.wide.filter fun c => decide (keepC I c)).map I.cwidth := by
  refine (List.map_map (l := I.wide.filter fun c => decide (keepC I c)) (f := normW I)
    (g := (normal I).cwidth)).trans (List.map_congr_left fun c hc => ?_)
  exact cwidth_normW I c (List.mem_filter.mp hc).1

lemma totalWidth_eq : (normal I).totalWidth = I.totalWidth := by
  unfold WideInst.totalWidth
  rw [map_cwidth, sum_filter_split I.wide (keepC I) I.cwidth]
  have : ((I.wide.filter fun c => !decide (keepC I c)).map I.cwidth).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := List.mem_filter.mp hc
    exact cwidth_removed I c this.1 (by simpa using this.2)
  rw [this, add_zero]

lemma foldr_max_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons x l ih => exact le_max_of_le_right ih

lemma foldr_filter {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → ℝ)
    (h : ∀ x ∈ l, ¬p x → g x = 0) :
    ((l.filter fun c => decide (p c)).map g).foldr max 0 = (l.map g).foldr max 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih fun y hy => h y (by simp [hy])
    by_cases hx : p x
    · simp [hx, ih']
    · simp only [List.filter_cons, hx, decide_false, Bool.false_eq_true, ite_false, List.map_cons,
        List.foldr_cons, ih', h x (by simp) hx]
      exact (max_eq_right (foldr_max_nonneg _)).symm

lemma Bw_eq : Bw (normal I) = Bw I := by
  unfold TW.Bw
  rw [map_cwidth]
  exact foldr_filter I.wide (keepC I) I.cwidth fun c hc hk => cwidth_removed I c hc hk

lemma length_le_sum {α : Type} (l : List α) (g : α → ℝ) (h : ∀ x ∈ l, 1 ≤ g x) :
    (l.length : ℝ) ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith [h x (by simp), ih fun y hy => h y (by simp [hy])]

lemma cwidth_kept (c : WideConstraint I.ord.n0 I.na I.adom) (hk : keepC I c) :
    1 ≤ I.cwidth c := by
  unfold WideInst.cwidth
  have hs : 0 ≤ ∑ y ∈ c.ascope, Real.logb 2 (I.adom y : ℝ) :=
    Finset.sum_nonneg fun y _ => logb_nat_nonneg _
  rcases hk with hn | ⟨y, hy, hky⟩
  · have : (1 : ℝ) ≤ c.iscope.card := by exact_mod_cast hn.card_pos
    linarith
  · have h1 := Finset.single_le_sum (f := fun y => Real.logb 2 (I.adom y : ℝ))
      (fun y _ => logb_nat_nonneg _) hy
    have h2 := one_le_logb hky.1
    have h3 : (0 : ℝ) ≤ c.iscope.card := by positivity
    linarith

lemma length_le : ((normal I).wide.length : ℝ) ≤ (normal I).totalWidth := by
  unfold WideInst.totalWidth
  rw [map_cwidth]
  have : (normal I).wide.length = (I.wide.filter fun c => decide (keepC I c)).length := by
    simp [normal]
  rw [this]
  exact length_le_sum _ _ fun c hc => cwidth_kept I c (by simpa using (List.mem_filter.mp hc).2)

lemma Z_zero (h : ¬∀ u, I.ord.lo u ≤ I.ord.hi u) : I.Z = 0 := by
  push Not at h
  obtain ⟨u, hu⟩ := h
  have : I.ord.assignments = ∅ := by
    unfold OrderInst.assignments
    rw [Fintype.piFinset_eq_empty]
    exact ⟨u, Finset.Icc_eq_empty (by omega)⟩
  unfold WideInst.Z
  rw [this, Finset.sum_empty]

lemma countP_map_filter_le {α β : Type} (l : List α) (f : α → β) (p : α → Bool) (q : β → Bool)
    (r : α → Bool) (h : ∀ a ∈ l, q (f a) = r a) : ((l.filter p).map f).countP q ≤ l.countP r := by
  rw [List.countP_map]
  refine le_trans (List.filter_sublist.countP_le) (le_of_eq (List.countP_congr fun c hc => ?_))
  simp [h c hc]

lemma count_le (i : Fin (normal I).na) :
    ((normal I).wide.filter fun c => decide (i ∈ c.ascope)).length ≤
      (I.wide.filter fun c => decide (((kE I).symm i).1 ∈ c.ascope)).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact countP_map_filter_le _ (normW I) _ _ _ fun c _ => by
    rw [decide_eq_decide]
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

lemma determined (hDet : I.Determined) (hF : nfFactor I ≠ 0) : (normal I).Determined := by
  intro a ha b' b'' hb' hb'' i hi
  have hF1 : ∀ y, (¬∃ c ∈ I.wide, y ∈ c.ascope) → I.adom y ≠ 0 := by
    intro y hy h0
    apply hF; unfold nfFactor
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (i := y) (by simpa using hy) (by simp [h0])) _
  have hF2 : ∀ c ∈ I.wide, ¬keepC I c →
      ∑ z : ((y : ↥c.ascope) → Fin (I.adom y)), c.f (fun _ => 0) z ≠ 0 := by
    intro c hc hk h0
    apply hF; unfold nfFactor
    exact mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr
      ⟨c, List.mem_filter.mpr ⟨hc, by simpa using hk⟩, h0⟩))
  have hpos : ∀ y, ¬keepA I y → 1 ≤ I.adom y := by
    intro y hk
    by_contra h0
    have h0 : I.adom y = 0 := by omega
    by_cases hs : ∃ c ∈ I.wide, y ∈ c.ascope
    · obtain ⟨c, hc, hyc⟩ := hs
      have hEz : IsEmpty ((y' : ↥c.ascope) → Fin (I.adom y')) :=
        isEmpty_pi.mpr ⟨⟨y, hyc⟩, by simp only; rw [h0]; infer_instance⟩
      by_cases hkc : keepC I c
      · have := hb' (normW I c) (normW_mem I hc hkc)
        apply this
        unfold normW; dsimp only
        rw [Finset.univ_eq_empty, Finset.sum_empty]
      · apply hF2 c hc hkc
        rw [Finset.univ_eq_empty, Finset.sum_empty]
    · exact hF1 y hs h0
  have hD : ∀ y, ¬keepA I y → ∀ c ∈ I.wide, y ∈ c.ascope → I.adom y = 1 := by
    intro y hk c hc hy
    have := adom_lt_two I hk hc hy
    have := hpos y hk
    omega
  let bn0 : (y : {y // ¬keepA I y}) → Fin (I.adom y.1) := fun y => ⟨0, hpos y.1 y.2⟩
  let lift : ((i : Fin (nk I)) → Fin (adomN I i)) → (y : Fin I.na) → Fin (I.adom y) :=
    fun bb => (mergeE I).symm ((T I).symm bb, bn0)
  have hall : ∀ bb : (i : Fin (nk I)) → Fin (adomN I i),
      (∀ c ∈ (normal I).wide, c.f (fun x => a x.1) (fun y => bb y.1) ≠ 0) →
      ∀ c ∈ I.wide, c.f (fun x => a x.1) (fun y => lift bb y.1) ≠ 0 := by
    intro bb hbb c hc
    by_cases hkc : keepC I c
    · have h1 := kept_val I hD a ((T I).symm bb) bn0 c hc
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1]
      exact hbb (normW I c) (normW_mem I hc hkc)
    · rw [removed_val I hD a _ c hc hkc]
      exact hF2 c hc hkc
  have hy : 2 ≤ (I.wide.filter fun c => decide (((kE I).symm i).1 ∈ c.ascope)).length :=
    le_trans hi (count_le I i)
  have hEq := hDet a ha (lift b') (lift b'') (hall b' hb') (hall b'' hb'') _ hy
  have e1 : ∀ bb : (i : Fin (nk I)) → Fin (adomN I i), lift bb ((kE I).symm i).1 = bb i := by
    intro bb
    show (mergeE I).symm ((T I).symm bb, bn0) ((kE I).symm i).1 = bb i
    rw [merge_keep I _ bn0 _ ((kE I).symm i).2]
    conv_rhs => rw [← (T I).apply_symm_apply bb]
    rfl
  rw [← e1 b', ← e1 b'']
  exact hEq

end TWNormalProof

open TW TWNormalProof in
theorem twNormalFormR : TWNormalFormR := by
  intro I
  refine ⟨Z_eq I, rfl, ?_, determined I, ?_, ?_, ?_, totalWidth_eq I, Bw_eq I, length_le I, Z_zero I⟩
  · intro hW c hc
    obtain ⟨c0, hc0, -, rfl⟩ := mem_normal I hc
    exact hW c0 hc0
  · intro y; exact (((kE I).symm y).2).1
  · intro y
    obtain ⟨-, c, hc, hyc⟩ := ((kE I).symm y).2
    exact ⟨normW I c, normW_mem I hc (Or.inr ⟨_, hyc, ((kE I).symm y).2⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩⟩
  · intro c hc
    obtain ⟨c0, -, hk, rfl⟩ := mem_normal I hc
    rcases hk with hn | ⟨y, hy, hky⟩
    · exact Or.inl hn
    · exact Or.inr ⟨kE I ⟨y, hky⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩⟩

end PaperII.Batch5

#print axioms PaperII.Batch5.twNormalFormR
