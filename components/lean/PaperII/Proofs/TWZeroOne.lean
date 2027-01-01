/-
Proof of the step *values `0` and `1`* of thm:tandon-width (`TWZeroOneR`). Does not depend on
`TandonHyp`.
-/
import PaperII.Spec.Batch5

namespace PaperII.Batch5
namespace TWZeroOneProof

open TW PaperII.Batch2

variable (I : WideInst)

/-- The order type of `a` on the scope of the further constraint `k`. -/
noncomputable def typeOf (k : Fin I.ord.further.length) (a : Fin I.ord.n0 → ℤ) :
    Fin I.ord.n0 → Fin I.ord.n0 → Bool :=
  ltOn (I.ord.further.get k).scope (fun x => a x)

/-- The forced value of `b_{c,o}`. -/
noncomputable def beta (a : Fin I.ord.n0 → ℤ) (p : Fin (bList I).length) : ℤ :=
  if typeOf I ((bList I).get p).1 a = ((bList I).get p).2 then 1 else 0

/-- The extension of an old assignment by `⊥ = 0` and the forced `b_{c,o}`. -/
noncomputable def iota (a : Fin I.ord.n0 → ℤ) : Fin (n0' I) → ℤ := fun k =>
  if h : (k : ℕ) < I.ord.n0 then a ⟨k, h⟩
  else if h2 : (k : ℕ) = I.ord.n0 then 0
  else beta I a ⟨k - I.ord.n0 - 1, by have := k.isLt; unfold n0' at this; omega⟩

/-- The restriction to the old variables. -/
noncomputable def res (a' : Fin (n0' I) → ℤ) : Fin I.ord.n0 → ℤ := fun u => a' (old I u)

lemma old_val (u : Fin I.ord.n0) : ((old I u : Fin (n0' I)) : ℕ) = u := rfl
lemma bot_val : ((bot I : Fin (n0' I)) : ℕ) = I.ord.n0 := rfl
lemma bvar_val (p : Fin (bList I).length) : ((bvar I p : Fin (n0' I)) : ℕ) = I.ord.n0 + 1 + p := rfl

lemma old_inj : Function.Injective (old I) := by
  intro u v h; apply Fin.ext; have := congrArg Fin.val h; simpa [old_val] using this

lemma iota_old (a : Fin I.ord.n0 → ℤ) (u : Fin I.ord.n0) : iota I a (old I u) = a u := by
  simp [iota, old_val]

lemma iota_bot (a : Fin I.ord.n0 → ℤ) : iota I a (bot I) = 0 := by
  simp [iota, bot_val]

lemma iota_bvar (a : Fin I.ord.n0 → ℤ) (p : Fin (bList I).length) :
    iota I a (bvar I p) = beta I a p := by
  unfold iota
  split_ifs with h1 h2
  · exfalso; simp only [bvar_val] at h1; omega
  · exfalso; simp only [bvar_val] at h2; omega
  · congr 1; apply Fin.ext; simp only [bvar_val]; omega

lemma res_iota (a : Fin I.ord.n0 → ℤ) : res I (iota I a) = a := by
  funext u; exact iota_old I a u

/-- Every new variable is old, `⊥` or some `b_{c,o}`. -/
lemma var_cases (k : Fin (n0' I)) :
    (∃ u, k = old I u) ∨ k = bot I ∨ ∃ p, k = bvar I p := by
  by_cases h : (k : ℕ) < I.ord.n0
  · exact Or.inl ⟨⟨k, h⟩, Fin.ext rfl⟩
  · by_cases h2 : (k : ℕ) = I.ord.n0
    · exact Or.inr (Or.inl (Fin.ext h2))
    · refine Or.inr (Or.inr ⟨⟨k - I.ord.n0 - 1, ?_⟩, Fin.ext ?_⟩)
      · have := k.isLt; unfold n0' at this; omega
      · simp [bvar_val]; omega

lemma zo_lo (k : Fin (n0' I)) : (zeroOne I).ord.lo k =
    if h : (k : ℕ) < I.ord.n0 then I.ord.lo ⟨k, h⟩ else 0 := rfl
lemma zo_hi (k : Fin (n0' I)) : (zeroOne I).ord.hi k =
    if h : (k : ℕ) < I.ord.n0 then I.ord.hi ⟨k, h⟩ else if (k : ℕ) = I.ord.n0 then 0 else 1 := rfl

lemma zo_lo_old (u : Fin I.ord.n0) : (zeroOne I).ord.lo (old I u) = I.ord.lo u := by
  simp [zo_lo, old_val]
lemma zo_hi_old (u : Fin I.ord.n0) : (zeroOne I).ord.hi (old I u) = I.ord.hi u := by
  simp [zo_hi, old_val]
lemma zo_lo_bot : (zeroOne I).ord.lo (bot I) = 0 := by simp [zo_lo, bot_val]
lemma zo_hi_bot : (zeroOne I).ord.hi (bot I) = 0 := by simp [zo_hi, bot_val]
lemma zo_lo_bvar (p : Fin (bList I).length) : (zeroOne I).ord.lo (bvar I p) = 0 := by
  have : ¬ (I.ord.n0 + 1 + (p : ℕ) < I.ord.n0) := by omega
  simp [zo_lo, bvar_val, this]
lemma zo_hi_bvar (p : Fin (bList I).length) : (zeroOne I).ord.hi (bvar I p) = 1 := by
  have : ¬ (I.ord.n0 + 1 + (p : ℕ) < I.ord.n0) := by omega
  have h2 : ¬ (I.ord.n0 + 1 + (p : ℕ) = I.ord.n0) := by omega
  simp [zo_hi, bvar_val, this, h2]

lemma mem_assign_zo {a' : Fin (zeroOne I).ord.n0 → ℤ} :
    a' ∈ (zeroOne I).ord.assignments ↔
      res I a' ∈ I.ord.assignments ∧ a' (bot I) = 0 ∧ ∀ p, a' (bvar I p) = 0 ∨ a' (bvar I p) = 1 := by
  unfold OrderInst.assignments
  rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, res]
  constructor
  · intro h
    refine ⟨fun u => ?_, ?_, fun p => ?_⟩
    · have := h (old I u); rwa [zo_lo_old, zo_hi_old] at this
    · have := h (bot I); rw [zo_lo_bot, zo_hi_bot] at this; push_cast at this; omega
    · have := h (bvar I p); rw [zo_lo_bvar, zo_hi_bvar] at this; push_cast at this; omega
  · rintro ⟨h1, h2, h3⟩ k
    rcases var_cases I k with ⟨u, rfl⟩ | rfl | ⟨p, rfl⟩
    · rw [zo_lo_old, zo_hi_old]; exact h1 u
    · rw [zo_lo_bot, zo_hi_bot, h2]; simp
    · rw [zo_lo_bvar, zo_hi_bvar]; rcases h3 p with h | h <;> rw [h] <;> simp

lemma beta_01 (a : Fin I.ord.n0 → ℤ) (p) : beta I a p = 0 ∨ beta I a p = 1 := by
  unfold beta; split_ifs <;> simp

lemma iota_mem {a : Fin I.ord.n0 → ℤ} (ha : a ∈ I.ord.assignments) :
    iota I a ∈ (zeroOne I).ord.assignments := by
  refine (mem_assign_zo I (a' := iota I a)).2 ⟨?_, iota_bot I a, fun p => ?_⟩
  · rw [res_iota]; exact ha
  · rw [iota_bvar]; exact beta_01 I a p

lemma iota_inj : Function.Injective (iota I) := by
  intro a b h; rw [← res_iota I a, ← res_iota I b, h]

/-! ### The new order constraints -/

lemma mem_newScope_old (p : Fin (bList I).length) (u : Fin I.ord.n0) :
    old I u ∈ (newOrd I p).scope ↔ u ∈ (I.ord.further.get ((bList I).get p).1).scope := by
  simp only [newOrd, ocOfLt, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (⟨v, hv, he⟩ | he | he)
    · rwa [old_inj I he] at hv
    · have := congrArg Fin.val he; simp [old_val, bot_val] at this; omega
    · have := congrArg Fin.val he; simp [old_val, bvar_val] at this; omega
  · intro h; exact Or.inl ⟨u, h, rfl⟩

lemma bot_mem_newScope (p : Fin (bList I).length) : bot I ∈ (newOrd I p).scope := by
  simp [newOrd, ocOfLt]
lemma bvar_mem_newScope (p : Fin (bList I).length) : bvar I p ∈ (newOrd I p).scope := by
  simp [newOrd, ocOfLt]

lemma newOrd_f (p : Fin (bList I).length) (a' : Fin (n0' I) → ℤ) :
    (newOrd I p).f (fun x => a' x) =
      if (a' (bot I) < a' (bvar I p) ↔ typeOf I ((bList I).get p).1 (res I a') = ((bList I).get p).2)
      then 1 else 0 := by
  have hb := bot_mem_newScope I p
  have hv := bvar_mem_newScope I p
  show (if (ltOn (newOrd I p).scope (fun x => a' x) (bot I) (bvar I p) = true ↔
      ∀ u v : Fin I.ord.n0, ltOn (newOrd I p).scope (fun x => a' x) (old I u) (old I v) =
        ((bList I).get p).2 u v) then (1 : ℚ) else 0) = _
  congr 1
  apply propext
  apply Iff.iff
  · simp only [ltOn, dif_pos (And.intro hb hv), decide_eq_true_eq]
  · rw [funext_iff]
    apply forall_congr'; intro u; rw [funext_iff]; apply forall_congr'; intro v
    unfold typeOf ltOn res
    by_cases hu : u ∈ (I.ord.further.get ((bList I).get p).1).scope <;>
    by_cases hv' : v ∈ (I.ord.further.get ((bList I).get p).1).scope <;>
      simp [mem_newScope_old, hu, hv']

/-! ### Weights -/

lemma zo_weight (a' : Fin (zeroOne I).ord.n0 → ℤ) :
    (zeroOne I).ord.weight a' =
      (I.ord.cmp.map fun c => if c.holds (res I a') then (1 : ℚ) else 0).prod *
      ((List.finRange (bList I).length).map fun p => (newOrd I p).f (fun x => a' x.1)).prod := by
  unfold OrderInst.weight
  simp only [zeroOne, List.map_map]
  rfl

lemma zo_wideWeight (a' : Fin (zeroOne I).ord.n0 → ℤ) (b : (y : Fin I.na) → Fin (I.adom y)) :
    (zeroOne I).wideWeight a' b = I.wideWeight (res I a') b *
      ((List.finRange (bList I).length).map fun p =>
        (newWide I p).f (fun x => a' x.1) (fun y => b y)).prod := by
  unfold WideInst.wideWeight
  simp only [zeroOne, List.map_append, List.prod_append, List.map_map]
  rfl

lemma typeOf_mem {a : Fin I.ord.n0 → ℤ} (ha : a ∈ I.ord.assignments) (k : Fin I.ord.further.length) :
    typeOf I k a ∈ types (I.ord.further.get k).scope I.ord.lo I.ord.hi := by
  unfold types typeOf
  refine Finset.mem_image.mpr ⟨fun x => a x, ?_, rfl⟩
  unfold scopeBox
  rw [Fintype.mem_piFinset]
  intro x
  unfold OrderInst.assignments at ha
  rw [Fintype.mem_piFinset] at ha
  exact ha x

lemma valOn_typeOf {a : Fin I.ord.n0 → ℤ} (ha : a ∈ I.ord.assignments) (k : Fin I.ord.further.length) :
    valOn (I.ord.further.get k) I.ord.lo I.ord.hi (typeOf I k a) =
      (I.ord.further.get k).f (fun x => a x) := by
  have hm := typeOf_mem I ha k
  unfold types at hm
  obtain ⟨a0, ha0, he⟩ := Finset.mem_image.mp hm
  have h : ∃ a0 ∈ scopeBox (I.ord.further.get k).scope I.ord.lo I.ord.hi,
      ltOn (I.ord.further.get k).scope a0 = typeOf I k a := ⟨a0, ha0, he⟩
  unfold valOn
  rw [dif_pos h]
  apply (I.ord.further.get k).inv
  intro x x'
  have := congrFun (congrFun (Classical.choose_spec h).2 x.1) x'.1
  unfold typeOf ltOn at this
  simp only [dif_pos (And.intro x.2 x'.2), Subtype.coe_eta, decide_eq_decide] at this
  exact this

lemma beta_eq_one (a : Fin I.ord.n0 → ℤ) (p) :
    beta I a p = 1 ↔ typeOf I ((bList I).get p).1 a = ((bList I).get p).2 := by
  unfold beta; split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by norm_num), fun e => absurd e h⟩

lemma prod_newWide_iota {a : Fin I.ord.n0 → ℤ} (ha : a ∈ I.ord.assignments)
    (b : (y : Fin I.na) → Fin (I.adom y)) :
    ((List.finRange (bList I).length).map fun p =>
        (newWide I p).f (fun x => iota I a x) (fun y => b y)).prod =
      (I.ord.further.map fun c => c.f (fun x => a x)).prod := by
  let h : Fin I.ord.further.length × (Fin I.ord.n0 → Fin I.ord.n0 → Bool) → ℚ := fun ko =>
    if typeOf I ko.1 a = ko.2 then valOn (I.ord.further.get ko.1) I.ord.lo I.ord.hi ko.2 else 1
  have e1 : (fun p => (newWide I p).f (fun x => iota I a x) (fun y => b y)) =
      fun p => h ((bList I).get p) := by
    funext p
    show (if iota I a (bvar I p) = 1 then _ else _) = _
    rw [iota_bvar]
    simp only [h, beta_eq_one]
  rw [e1, show (fun p => h ((bList I).get p)) = h ∘ (bList I).get from rfl, ← List.map_map,
    List.map_get_finRange]
  unfold bList
  rw [List.flatMap, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  conv_rhs => rw [← List.map_get_finRange I.ord.further, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, List.map_map]
  rw [Finset.prod_map_toList]
  simp only [h]
  rw [Finset.prod_ite_eq, if_pos (typeOf_mem I ha k), valOn_typeOf I ha k]

lemma newOrd_iota (a : Fin I.ord.n0 → ℤ) (p : Fin (bList I).length) :
    (newOrd I p).f (fun x => iota I a x) = 1 := by
  rw [newOrd_f, iota_bot, iota_bvar, res_iota, if_pos]
  rw [← beta_eq_one]
  rcases beta_01 I a p with h | h <;> rw [h] <;> simp

/-- `iota` with the codomain of the assignments of `zeroOne I`. -/
noncomputable def iotaZ (a : Fin I.ord.n0 → ℤ) : Fin (zeroOne I).ord.n0 → ℤ := iota I a

lemma zo_weight_iota {a : Fin I.ord.n0 → ℤ} :
    (zeroOne I).ord.weight (iotaZ I a) =
      (I.ord.cmp.map fun c => if c.holds a then (1 : ℚ) else 0).prod := by
  rw [zo_weight]; unfold iotaZ; rw [res_iota]
  have : ((List.finRange (bList I).length).map fun p =>
      (newOrd I p).f (fun x => iota I a x.1)).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact newOrd_iota I a p
  rw [this, mul_one]

lemma zo_weight_zero {a' : Fin (zeroOne I).ord.n0 → ℤ} (ha : a' ∈ (zeroOne I).ord.assignments)
    (hne : (a' : Fin (n0' I) → ℤ) ≠ iota I (res I a')) : (zeroOne I).ord.weight a' = 0 := by
  obtain ⟨h1, h2, h3⟩ := (mem_assign_zo I).1 ha
  have : ∃ p, a' (bvar I p) ≠ beta I (res I a') p := by
    by_contra hc
    push_neg at hc
    apply hne
    funext k
    rcases var_cases I k with ⟨u, rfl⟩ | rfl | ⟨p, rfl⟩
    · rw [iota_old]; rfl
    · rw [iota_bot]; exact h2
    · rw [iota_bvar]; exact hc p
  obtain ⟨p, hp⟩ := this
  rw [zo_weight]
  apply mul_eq_zero_of_right
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨p, List.mem_finRange p, ?_⟩
  have := newOrd_f I p a'
  refine this.trans (if_neg ?_)
  rw [h2, ← beta_eq_one]
  rcases h3 p with h | h <;> rcases beta_01 I (res I a') p with h' | h' <;> rw [h] at hp ⊢ <;>
    rw [h'] at hp ⊢ <;> simp_all

theorem zo_Z : (zeroOne I).Z = I.Z := by
  unfold WideInst.Z
  set F : (Fin (zeroOne I).ord.n0 → ℤ) → ℚ := fun a' => ∑ b : (y : Fin I.na) → Fin (I.adom y),
    (zeroOne I).ord.weight a' * (zeroOne I).wideWeight a' b with hF
  have hsub : I.ord.assignments.image (iotaZ I) ⊆ (zeroOne I).ord.assignments := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact iota_mem I ha
  show ∑ a' ∈ (zeroOne I).ord.assignments, F a' = _
  rw [← Finset.sum_subset hsub, Finset.sum_image (f := F) (g := iotaZ I) (fun x _ y _ h => iota_inj I h)]
  · apply Finset.sum_congr rfl
    intro a ha
    simp only [hF]
    apply Finset.sum_congr rfl
    intro b _
    rw [zo_weight_iota, zo_wideWeight]; unfold iotaZ; rw [res_iota, prod_newWide_iota I ha]
    unfold OrderInst.weight
    ring
  · intro x hx hnot
    have hne : (x : Fin (n0' I) → ℤ) ≠ iota I (res I x) := by
      intro he
      apply hnot
      exact Finset.mem_image.mpr ⟨res I x, ((mem_assign_zo I).1 hx).1, he.symm⟩
    simp only [hF, zo_weight_zero I hx hne, zero_mul, Finset.sum_const_zero]

/-! ### Structural properties -/

lemma mem_zo_wide {c : WideConstraint (zeroOne I).ord.n0 (zeroOne I).na (zeroOne I).adom}
    (hc : c ∈ (zeroOne I).wide) :
    (∃ c0 ∈ I.wide, c = liftW I c0) ∨ ∃ p, c = newWide I p := by
  rcases List.mem_append.mp hc with h | h
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp h; exact Or.inl ⟨c0, hc0, rfl⟩
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h; exact Or.inr ⟨p, rfl⟩

lemma liftW_mem {c0} (hc0 : c0 ∈ I.wide) : liftW I c0 ∈ (zeroOne I).wide :=
  List.mem_append_left _ (List.mem_map_of_mem hc0)

lemma newWide_mem (p) : newWide I p ∈ (zeroOne I).wide :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange p))

lemma zo_wellFormed (hW : I.WellFormed) : (zeroOne I).WellFormed := by
  intro c hc x hx
  rcases mem_zo_wide I hc with ⟨c0, hc0, rfl⟩ | ⟨p, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [zo_lo_old, zo_hi_old]; exact hW c0 hc0 u hu
  · have : x = bvar I p := Finset.mem_singleton.mp hx
    subst this; exact ⟨zo_lo_bvar I p, zo_hi_bvar I p⟩

lemma zo_filter_len_aux (y : Fin I.na) :
    ((I.wide.map (liftW I) ++ (List.finRange (bList I).length).map (newWide I)).filter
      fun c => decide (y ∈ c.ascope)).length =
      (I.wide.filter fun c => decide (y ∈ c.ascope)).length := by
  rw [List.filter_append, List.length_append]
  have h2 : ((List.finRange (bList I).length).map (newWide I)).filter
      (fun c => decide (y ∈ c.ascope)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    simp [newWide]
  rw [h2, List.length_nil, add_zero, List.filter_map, List.length_map]
  rfl

lemma zo_filter_len (y : Fin (zeroOne I).na) :
    ((zeroOne I).wide.filter fun c => decide (y ∈ c.ascope)).length =
      (I.wide.filter fun c => decide ((show Fin I.na from y) ∈ c.ascope)).length :=
  zo_filter_len_aux I y

lemma zo_determined (hD : I.Determined) : (zeroOne I).Determined := by
  intro a' ha b b' hb hb' y hy
  refine hD (res I a') ((mem_assign_zo I).1 ha).1 b b' (fun c hc => ?_) (fun c hc => ?_) y
    (le_of_le_of_eq hy (zo_filter_len I y))
  · exact hb _ (liftW_mem I hc)
  · exact hb' _ (liftW_mem I hc)

lemma one_le_n0' : 1 ≤ n0' I := by unfold n0'; omega

lemma zo_scope_card (p : Fin (bList I).length) :
    (newOrd I p).scope.card ≤ (I.ord.further.get ((bList I).get p).1).scope.card + 2 := by
  show ((I.ord.further.get ((bList I).get p).1).scope.image (old I) ∪ {bot I, bvar I p}).card ≤ _
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
  exact (Finset.card_insert_le _ _).trans (by simp)

lemma zo_hi_le {C : ℕ} (h : ∀ x, I.ord.hi x ≤ I.ord.n0 ^ C) (k : Fin (n0' I)) :
    (zeroOne I).ord.hi k ≤ (n0' I) ^ C := by
  rcases var_cases I k with ⟨u, rfl⟩ | rfl | ⟨p, rfl⟩
  · rw [zo_hi_old]
    exact (h u).trans (Nat.pow_le_pow_left (by unfold n0'; omega) C)
  · rw [zo_hi_bot]; exact Nat.zero_le _
  · rw [zo_hi_bvar]; exact Nat.one_le_pow _ _ (one_le_n0' I)

lemma zo_inClass {B C : ℕ} (h : I.ord.InClass B C) : (zeroOne I).ord.InClass (B + 2) C := by
  refine ⟨zo_hi_le I h.1, fun cc hcc => ?_⟩
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hcc
  exact (zo_scope_card I p).trans (Nat.add_le_add_right (h.2 _ (List.get_mem _ _)) 2)

lemma zo_further01 : ∀ cc ∈ (zeroOne I).ord.further, ∀ a, cc.f a = 0 ∨ cc.f a = 1 := by
  intro cc hcc a
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hcc
  unfold newOrd ocOfLt; dsimp only; split_ifs <;> simp

lemma zo_m0 : (zeroOne I).ord.m0 = I.ord.m0 := by
  simp [OrderInst.m0, zeroOne]

lemma zo_r : (zeroOne I).ord.r = (bList I).length := by
  simp [OrderInst.r, zeroOne]

lemma bList_length : (bList I).length = ∑ k : Fin I.ord.further.length,
    (types (I.ord.further.get k).scope I.ord.lo I.ord.hi).card := by
  unfold bList
  rw [List.length_flatMap, Fin.sum_univ_def]
  simp

lemma types_card {n : ℕ} (s : Finset (Fin n)) (lo hi : Fin n → ℕ) {B : ℕ} (hs : s.card ≤ B) :
    (types s lo hi).card ≤ 3 ^ (B ^ 2) := by
  let F : (↥s × ↥s → Bool) → (Fin n → Fin n → Bool) := fun g u v =>
    if h : u ∈ s ∧ v ∈ s then g (⟨u, h.1⟩, ⟨v, h.2⟩) else false
  have hsub : types s lo hi ⊆ Finset.univ.image F := by
    intro t ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨fun xy => decide (a xy.1 < a xy.2), Finset.mem_univ _, ?_⟩
    funext u v; simp only [F, ltOn]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_coe]
  calc 2 ^ (s.card * s.card) ≤ 2 ^ (B ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [sq]; exact Nat.mul_le_mul hs hs)
    _ ≤ 3 ^ (B ^ 2) := Nat.pow_le_pow_left (by norm_num) _

lemma bList_le {B C : ℕ} (h : I.ord.InClass B C) : (bList I).length ≤ 3 ^ (B ^ 2) * I.ord.r := by
  rw [bList_length]
  calc ∑ k : Fin I.ord.further.length, (types (I.ord.further.get k).scope I.ord.lo I.ord.hi).card
      ≤ ∑ _k : Fin I.ord.further.length, 3 ^ (B ^ 2) :=
        Finset.sum_le_sum fun k _ => types_card _ _ _ (h.2 _ (List.get_mem _ _))
    _ = _ := by simp [OrderInst.r, mul_comm]

lemma bList_ge (hl : ∀ u, I.ord.lo u ≤ I.ord.hi u) : I.ord.r ≤ (bList I).length := by
  rw [bList_length]
  calc I.ord.r = ∑ _k : Fin I.ord.further.length, 1 := by simp [OrderInst.r]
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
      unfold types scopeBox
      rw [Finset.image_nonempty, Fintype.piFinset_nonempty]
      intro x
      exact Finset.nonempty_Icc.mpr (by exact_mod_cast hl x)

lemma cwidth_liftW (c0 : WideConstraint I.ord.n0 I.na I.adom) :
    (zeroOne I).cwidth (liftW I c0) = I.cwidth c0 := by
  show ((c0.iscope.image (old I)).card : ℝ) + ∑ y ∈ c0.ascope, Real.logb 2 (I.adom y) = _
  rw [Finset.card_image_of_injective _ (old_inj I)]
  rfl

lemma cwidth_newWide (p) : (zeroOne I).cwidth (newWide I p) = 1 := by
  show (({bvar I p} : Finset (Fin (n0' I))).card : ℝ) +
    ∑ y ∈ (∅ : Finset (Fin I.na)), Real.logb 2 (I.adom y) = 1
  simp

lemma zo_widths : (zeroOne I).wide.map (zeroOne I).cwidth =
    I.wide.map I.cwidth ++ (List.finRange (bList I).length).map fun _ => (1 : ℝ) := by
  have e : (zeroOne I).wide.map (zeroOne I).cwidth =
      (I.wide.map (liftW I)).map (zeroOne I).cwidth ++
        ((List.finRange (bList I).length).map (newWide I)).map (zeroOne I).cwidth :=
    List.map_append ..
  rw [e]
  congr 1
  · refine (List.map_map ..).trans (List.map_congr_left fun c _ => cwidth_liftW I c)
  · refine (List.map_map ..).trans (List.map_congr_left fun p _ => cwidth_newWide I p)

lemma zo_totalWidth : (zeroOne I).totalWidth = I.totalWidth + (bList I).length := by
  unfold WideInst.totalWidth
  rw [zo_widths, List.sum_append]
  simp

lemma le_foldr_max {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma foldr_max_le {l : List ℝ} {M : ℝ} (h0 : 0 ≤ M) (h : ∀ x ∈ l, x ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simpa using h0
  | cons a l ih =>
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma zo_Bw : Bw (zeroOne I) ≤ max (Bw I) 1 := by
  unfold Bw
  rw [zo_widths]
  apply foldr_max_le (le_trans zero_le_one (le_max_right _ _))
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact (le_foldr_max h).trans (le_max_left _ _)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact le_max_right _ _

lemma zo_NF0 (h : NF0 I) : NF0 (zeroOne I) := by
  obtain ⟨hW, hD, hA, hY, hS, hL⟩ := h
  refine ⟨zo_wellFormed I hW, zo_determined I hD, hA, fun y => ?_, fun c hc => ?_, fun k => ?_⟩
  · obtain ⟨c, hc, hy⟩ := hY y
    exact ⟨liftW I c, liftW_mem I hc, hy⟩
  · rcases mem_zo_wide I hc with ⟨c0, hc0, rfl⟩ | ⟨p, rfl⟩
    · rcases hS c0 hc0 with h | h
      · exact Or.inl (Finset.image_nonempty.mpr h)
      · exact Or.inr h
    · exact Or.inl (Finset.singleton_nonempty _)
  · rcases var_cases I k with ⟨u, rfl⟩ | rfl | ⟨p, rfl⟩
    · rw [zo_lo_old, zo_hi_old]; exact hL u
    · rw [zo_lo_bot, zo_hi_bot]
    · rw [zo_lo_bvar, zo_hi_bvar]; exact zero_le_one

/-! ### Encoding length -/
lemma arith_bound (B C c N : ℕ) (hN : 2 ≤ N) :
    N + N * (N ^ c + 2) + N ^ c * (N + 2) + N * ((B + 2) * (N + 1) + 3 * (N ^ C + 1) ^ (B + 2)) ≤
      N ^ ((c + C * (B + 2) + 2) + (7 + 2 * (B + 2) + 3 * 2 ^ (B + 2))) := by
  set E := c + C * (B + 2) + 2 with hE
  set K := 7 + 2 * (B + 2) + 3 * 2 ^ (B + 2) with hK
  have hN1 : 1 ≤ N := by omega
  have pw : ∀ a b, a ≤ b → N ^ a ≤ N ^ b := fun a b h => Nat.pow_le_pow_right hN1 h
  have hc1 : 1 ≤ N ^ c := Nat.one_le_pow _ _ hN1
  have hC1 : 1 ≤ N ^ C := Nat.one_le_pow _ _ hN1
  have t1 : N ≤ N ^ E := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ E := pw _ _ (by omega)
  have t2 : N * (N ^ c + 2) ≤ 3 * N ^ E := by
    calc N * (N ^ c + 2) ≤ N * (3 * N ^ c) := by gcongr; omega
      _ = 3 * N ^ (c + 1) := by ring
      _ ≤ 3 * N ^ E := by gcongr; omega
  have t3 : N ^ c * (N + 2) ≤ 3 * N ^ E := by
    calc N ^ c * (N + 2) ≤ N ^ c * (3 * N) := by gcongr; omega
      _ = 3 * N ^ (c + 1) := by ring
      _ ≤ 3 * N ^ E := by gcongr; omega
  have t4 : N * ((B + 2) * (N + 1)) ≤ 2 * (B + 2) * N ^ E := by
    calc N * ((B + 2) * (N + 1)) ≤ N * ((B + 2) * (2 * N)) := by gcongr; omega
      _ = 2 * (B + 2) * N ^ 2 := by ring
      _ ≤ 2 * (B + 2) * N ^ E := by gcongr; omega
  have t5 : N * (3 * (N ^ C + 1) ^ (B + 2)) ≤ 3 * 2 ^ (B + 2) * N ^ E := by
    calc N * (3 * (N ^ C + 1) ^ (B + 2)) ≤ N * (3 * (2 * N ^ C) ^ (B + 2)) := by gcongr; omega
      _ = 3 * 2 ^ (B + 2) * N ^ (C * (B + 2) + 1) := by ring
      _ ≤ 3 * 2 ^ (B + 2) * N ^ E := by gcongr; omega
  have hsum : N + N * (N ^ c + 2) + N ^ c * (N + 2) +
      N * ((B + 2) * (N + 1) + 3 * (N ^ C + 1) ^ (B + 2)) ≤ K * N ^ E := by
    rw [mul_add N]; rw [hK]; nlinarith
  calc _ ≤ K * N ^ E := hsum
    _ ≤ 2 ^ K * N ^ E := by gcongr; exact Nat.lt_two_pow_self.le
    _ ≤ N ^ K * N ^ E := by gcongr
    _ = N ^ (E + K) := by ring

lemma size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

lemma encLen_ge_sizes (u : Fin I.ord.n0) :
    Nat.size (I.ord.lo u) + Nat.size (I.ord.hi u) ≤ I.ord.encLen := by
  have h := Finset.single_le_sum (f := fun x => Nat.size (I.ord.lo x) + Nat.size (I.ord.hi x))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  unfold OrderInst.encLen
  omega

lemma encLen_ge_m0 : I.ord.m0 ≤ I.ord.encLen := by
  have : I.ord.m0 ≤ I.ord.m0 * (Nat.size I.ord.n0 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  unfold OrderInst.encLen
  omega

lemma zo_T2 : ∑ x : Fin (zeroOne I).ord.n0,
    (Nat.size ((zeroOne I).ord.lo x) + Nat.size ((zeroOne I).ord.hi x)) ≤
      n0' I * (I.ord.encLen + 2) := by
  have h : ∀ x : Fin (zeroOne I).ord.n0,
      Nat.size ((zeroOne I).ord.lo x) + Nat.size ((zeroOne I).ord.hi x) ≤ I.ord.encLen + 2 := by
    intro x
    rcases var_cases I x with ⟨u, rfl⟩ | rfl | ⟨p, rfl⟩
    · rw [zo_lo_old, zo_hi_old]; have := encLen_ge_sizes I u; omega
    · rw [zo_lo_bot, zo_hi_bot]; simp
    · rw [zo_lo_bvar, zo_hi_bvar]; simp
  calc _ ≤ ∑ _x : Fin (zeroOne I).ord.n0, (I.ord.encLen + 2) := Finset.sum_le_sum fun x _ => h x
    _ = _ := by simp; rfl

lemma zo_T2_zero (h0 : I.ord.n0 = 0) (hb : (bList I).length = 0) :
    ∑ x : Fin (zeroOne I).ord.n0,
      (Nat.size ((zeroOne I).ord.lo x) + Nat.size ((zeroOne I).ord.hi x)) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  rcases var_cases I x with ⟨u, rfl⟩ | rfl | ⟨p, rfl⟩
  · exact absurd u.isLt (by omega)
  · rw [zo_lo_bot, zo_hi_bot]; simp
  · exact absurd p.isLt (by omega)

lemma ratBits_newOrd (p : Fin (bList I).length) (a) : ratBits ((newOrd I p).f a) ≤ 3 := by
  unfold newOrd ocOfLt; dsimp only
  split_ifs <;> simp [ratBits, intBits]

lemma zo_T4 {B C : ℕ} (h : I.ord.InClass B C) :
    ((zeroOne I).ord.further.map fun (cc : OrderConstraint (zeroOne I).ord.n0 ℚ) =>
      cc.scope.card * (Nat.size (zeroOne I).ord.n0 + 1) +
        ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope =>
          Finset.Icc ((zeroOne I).ord.lo x : ℤ) ((zeroOne I).ord.hi x)),
          ratBits (cc.f a)).sum ≤
      (bList I).length * ((B + 2) * (n0' I + 1) + 3 * (n0' I ^ C + 1) ^ (B + 2)) := by
  have hcl := zo_inClass I h
  refine (List.sum_le_card_nsmul _ ((B + 2) * (n0' I + 1) + 3 * (n0' I ^ C + 1) ^ (B + 2))
    ?_).trans ?_
  · intro t ht
    obtain ⟨cc, hcc, rfl⟩ := List.mem_map.mp ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hcc
    have hsc : (newOrd I p).scope.card ≤ B + 2 := hcl.2 _ hcc
    have h1 : (newOrd I p).scope.card * (Nat.size (zeroOne I).ord.n0 + 1) ≤ (B + 2) * (n0' I + 1) :=
      Nat.mul_le_mul hsc (Nat.add_le_add_right (size_le_self _) 1)
    have h2 : ∑ a ∈ Fintype.piFinset (fun x : ↥(newOrd I p).scope =>
          Finset.Icc ((zeroOne I).ord.lo x.1 : ℤ) ((zeroOne I).ord.hi x.1)),
          ratBits ((newOrd I p).f a) ≤ 3 * (n0' I ^ C + 1) ^ (B + 2) := by
      refine (Finset.sum_le_card_nsmul _ _ 3 fun a _ => ratBits_newOrd I p a).trans ?_
      rw [smul_eq_mul, mul_comm]
      apply Nat.mul_le_mul_left
      rw [Fintype.card_piFinset]
      refine (Finset.prod_le_pow_card _ _ (n0' I ^ C + 1) fun x _ => ?_).trans ?_
      · rw [Int.card_Icc]
        have : (zeroOne I).ord.hi x.1 ≤ n0' I ^ C := hcl.1 x.1
        omega
      · rw [Finset.card_univ, Fintype.card_coe]
        exact Nat.pow_le_pow_right (by omega) hsc
    exact Nat.add_le_add h1 h2
  · rw [List.length_map]
    show (List.map (newOrd I) (List.finRange _)).length • _ ≤ _
    rw [List.length_map, List.length_finRange, smul_eq_mul]

lemma zo_encLen_bound {B C c : ℕ} (h : I.ord.InClass B C) (hc : I.ord.encLen ≤ I.ord.n0 ^ c) :
    (zeroOne I).ord.encLen ≤ n0' I ^ ((c + C * (B + 2) + 2) + (7 + 2 * (B + 2) + 3 * 2 ^ (B + 2))) := by
  have hE : I.ord.encLen ≤ n0' I ^ c :=
    hc.trans (Nat.pow_le_pow_left (by unfold n0'; omega) c)
  have e : (zeroOne I).ord.encLen = n0' I + (∑ x : Fin (zeroOne I).ord.n0,
      (Nat.size ((zeroOne I).ord.lo x) + Nat.size ((zeroOne I).ord.hi x))) +
      I.ord.m0 * (Nat.size (n0' I) + 2) +
      ((zeroOne I).ord.further.map fun (cc : OrderConstraint (zeroOne I).ord.n0 ℚ) =>
      cc.scope.card * (Nat.size (zeroOne I).ord.n0 + 1) +
        ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope =>
          Finset.Icc ((zeroOne I).ord.lo x : ℤ) ((zeroOne I).ord.hi x)),
          ratBits (cc.f a)).sum := by
    unfold OrderInst.encLen; rw [zo_m0]; rfl
  have hT4 := zo_T4 I h
  have hm := encLen_ge_m0 I
  have hlen : (bList I).length ≤ n0' I := by unfold n0'; omega
  by_cases hN : n0' I = 1
  · have h0 : I.ord.n0 = 0 := by unfold n0' at hN; omega
    have hb : (bList I).length = 0 := by unfold n0' at hN; omega
    have hE1 : I.ord.encLen ≤ 1 := by rw [h0] at hc; rcases c with _ | c <;> simp at hc ⊢ <;> omega
    have hm0 : I.ord.m0 = 0 := by
      have : I.ord.m0 * (Nat.size I.ord.n0 + 2) ≤ I.ord.encLen := by unfold OrderInst.encLen; omega
      rw [h0] at this; simp at this; omega
    rw [e, zo_T2_zero I h0 hb, hm0, hN]
    rw [hb] at hT4
    simp only [zero_mul, nonpos_iff_eq_zero] at hT4
    rw [hT4]; simp
  · have hN2 : 2 ≤ n0' I := by have := one_le_n0' I; omega
    have hT2 := zo_T2 I
    have hs := size_le_self (n0' I)
    refine le_trans ?_ (arith_bound B C c (n0' I) hN2)
    rw [e]
    have i3 : I.ord.m0 * (Nat.size (n0' I) + 2) ≤ n0' I ^ c * (n0' I + 2) :=
      Nat.mul_le_mul (hm.trans hE) (by omega)
    have i2 : n0' I * (I.ord.encLen + 2) ≤ n0' I * (n0' I ^ c + 2) := by gcongr
    have i4 : (bList I).length * ((B + 2) * (n0' I + 1) + 3 * (n0' I ^ C + 1) ^ (B + 2)) ≤
        n0' I * ((B + 2) * (n0' I + 1) + 3 * (n0' I ^ C + 1) ^ (B + 2)) := by gcongr
    omega

theorem twZeroOne : TWZeroOneR := by
  intro B C c _
  refine ⟨(c + C * (B + 2) + 2) + (7 + 2 * (B + 2) + 3 * 2 ^ (B + 2)), fun I hW hC hc => ?_⟩
  have hbl := bList_le I hC
  refine ⟨zo_Z I, zo_wellFormed I hW, zo_determined I, zo_inClass I hC,
    zo_encLen_bound I hC hc, zo_further01 I, zo_m0 I, ?_, ?_, ?_, ?_, zo_Bw I, zo_NF0 I⟩
  · rw [zo_r]
    show n0' I + (bList I).length ≤ _
    unfold n0'
    have hT : 2 * (3 ^ (B ^ 2) * I.ord.r) ≤ 2 * 3 ^ (B ^ 2) * (I.ord.n0 + I.ord.r) := by
      rw [mul_assoc]; gcongr; omega
    have e : (2 * 3 ^ (B ^ 2) + 1) * (I.ord.n0 + I.ord.r) =
        2 * 3 ^ (B ^ 2) * (I.ord.n0 + I.ord.r) + (I.ord.n0 + I.ord.r) := by ring
    omega
  · intro hl
    rw [zo_r]
    show _ ≤ n0' I + (bList I).length
    have := bList_ge I hl
    unfold n0'
    omega
  · rw [zo_totalWidth]
    have : (0 : ℝ) ≤ (bList I).length := Nat.cast_nonneg _
    linarith
  · rw [zo_totalWidth]
    have h1 : (bList I).length ≤ 3 ^ (B ^ 2) * (I.ord.n0 + I.ord.r) :=
      hbl.trans (Nat.mul_le_mul_left _ (by omega))
    have h2 : ((bList I).length : ℝ) ≤ 3 ^ (B ^ 2) * ((I.ord.n0 : ℝ) + I.ord.r) := by
      exact_mod_cast h1
    linarith

end TWZeroOneProof

theorem twZeroOneR : TWZeroOneR := TWZeroOneProof.twZeroOne

end PaperII.Batch5

#print axioms PaperII.Batch5.twZeroOneR
