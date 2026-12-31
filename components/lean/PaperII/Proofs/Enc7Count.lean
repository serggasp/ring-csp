/-
`enc:count` (Paper II, Appendix A, Part F): the earlier formal statement of `PF.EncCountM`, without
the hypothesis `lo ≤ n0^C` (kept here as `EncCountOld`), is false (`encCountOld_false`). `RedInput.Hyp` bounds only `hi ≤ n0^C`, so a variable may have the empty domain
`{lo, …, hi}` with `lo > n0^C`; then `α_v ≥ 2^D` and the digits of `α_v` seen by the pins are those of
`α_v mod 2^D`, so a consistent bit map exists without any assignment. The machinery here (consistent
bit maps, their count, key vectors) is reused for the corrected count (`lo ≤ n0^C`) in
`Enc7CountFixed.lean`.
-/
import PaperII.Proofs.Enc7Kruskal
import PaperII.Proofs.Enc7Varpi

namespace PaperII.Batch7.Proofs.Count

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

noncomputable section

section General

variable {m : ℕ} (G : SimpleGraph (Fin m)) (P : Fin m → Bool → Prop)

lemma mem_gcomp {y z : Fin m} : z ∈ Expo.gcomp G y ↔ G.Reachable y z := by
  simp [Expo.gcomp]

lemma gcomp_eq_iff {y z : Fin m} : Expo.gcomp G y = Expo.gcomp G z ↔ G.Reachable y z := by
  constructor
  · intro h
    have : z ∈ Expo.gcomp G y := by rw [h, mem_gcomp]
    exact (mem_gcomp G).1 this
  · intro h
    ext w
    rw [mem_gcomp, mem_gcomp]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- The components. -/
abbrev cps : Finset (Finset (Fin m)) := Finset.univ.image (Expo.gcomp G)

/-- The components without pins. -/
abbrev freeC : Finset (Finset (Fin m)) := (cps G).filter fun X => ¬ ∃ v ∈ X, ∃ b, P v b

/-- Good maps for one digit. -/
def GoodD (g : Fin m → Bool) : Prop := (∀ u v, G.Reachable u v → g u = g v) ∧ ∀ y b, P y b → g y = b

noncomputable def rep {X : Finset (Fin m)} (h : X ∈ cps G) : Fin m := (Finset.mem_image.1 h).choose

lemma rep_spec {X : Finset (Fin m)} (h : X ∈ cps G) : Expo.gcomp G (rep G h) = X :=
  (Finset.mem_image.1 h).choose_spec.2

lemma card_good :
    Fintype.card {g // GoodD G P g} =
      if (∀ X ∈ cps G, ¬ (∃ v ∈ X, P v false) ∨ ¬ (∃ v ∈ X, P v true))
      then 2 ^ (freeC G P).card else 0 := by
  split_ifs with hc
  · let pbit : Finset (Fin m) → Bool := fun X => decide (∃ v ∈ X, P v true)
    have hmem : ∀ y, Expo.gcomp G y ∈ cps G := fun y => Finset.mem_image_of_mem _ (Finset.mem_univ y)
    have pb : ∀ y b, (∃ v ∈ Expo.gcomp G y, P v b) → pbit (Expo.gcomp G y) = b := by
      intro y b ⟨v, hv, hP⟩
      cases b with
      | true => simp only [pbit, decide_eq_true_eq]; exact ⟨v, hv, hP⟩
      | false =>
        simp only [pbit, decide_eq_false_iff_not]
        rcases hc _ (hmem y) with h | h
        · exact absurd ⟨v, hv, hP⟩ h
        · exact h
    let e : {g // GoodD G P g} ≃ ({X // X ∈ freeC G P} → Bool) :=
      { toFun := fun g X => g.1 (rep G (Finset.mem_filter.1 X.2).1)
        invFun := fun h => ⟨fun y => if hy : Expo.gcomp G y ∈ freeC G P then h ⟨_, hy⟩
            else pbit (Expo.gcomp G y), by
          constructor
          · intro u v huv
            have : Expo.gcomp G u = Expo.gcomp G v := (gcomp_eq_iff G).2 huv
            simp only [this]
          · intro y b hP
            have hy : Expo.gcomp G y ∉ freeC G P := by
              simp only [Finset.mem_filter, not_and, not_not]
              exact fun _ => ⟨y, (mem_gcomp G).2 (SimpleGraph.Reachable.refl _), b, hP⟩
            simp only [hy, dite_false]
            exact pb y b ⟨y, (mem_gcomp G).2 (SimpleGraph.Reachable.refl _), hP⟩⟩
        left_inv := by
          intro g
          apply Subtype.ext
          funext y
          simp only
          split_ifs with hy
          · apply g.2.1
            rw [← gcomp_eq_iff, rep_spec]
          · simp only [Finset.mem_filter, hmem y, true_and, not_not] at hy
            obtain ⟨v, hv, b, hP⟩ := hy
            rw [pb y b ⟨v, hv, hP⟩, ← g.2.2 v b hP]
            exact (g.2.1 y v ((mem_gcomp G).1 hv)).symm
        right_inv := by
          intro h
          funext X
          simp only
          have hX : Expo.gcomp G (rep G (Finset.mem_filter.1 X.2).1) = X.1 := rep_spec G _
          have hm : Expo.gcomp G (rep G (Finset.mem_filter.1 X.2).1) ∈ freeC G P := by
            rw [hX]; exact X.2
          simp only [hm, dite_true]
          congr 1
          exact Subtype.ext hX }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  · simp only [not_forall, not_or, not_not] at hc
    obtain ⟨X, hX, ⟨v1, hv1, h1⟩, ⟨v2, hv2, h2⟩⟩ := hc
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun g => ?_⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hX
    have r : G.Reachable v1 v2 := ((mem_gcomp G).1 hv1).symm.trans ((mem_gcomp G).1 hv2)
    have := g.2.1 _ _ r
    rw [g.2.2 _ _ h1, g.2.2 _ _ h2] at this
    exact Bool.false_ne_true this

end General

variable {x : RedInput} {C : ℕ}

/-! ### Digits -/

lemma fd_some {q q' m : ℕ} : firstDiff x C q q' = some m ↔
    (1 ≤ m ∧ m ≤ D x C) ∧ dig x C q m ≠ dig x C q' m ∧
      ∀ m', 1 ≤ m' → m' < m → dig x C q m' = dig x C q' m' := by
  unfold firstDiff
  rw [List.find?_range'_eq_some, List.mem_range'_1]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2.1, by omega⟩, by simpa using h1, fun m' a b => by simpa using h3 m' a b⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by simpa using h2, ⟨h1.1, by omega⟩, fun m' a b => by simpa using h3 m' a b⟩

lemma fd_none {q q' : ℕ} : firstDiff x C q q' = none ↔
    ∀ m, 1 ≤ m → m ≤ D x C → dig x C q m = dig x C q' m := by
  unfold firstDiff
  rw [List.find?_eq_none]
  simp only [List.mem_range'_1, bne_iff_ne, ne_eq, not_not]
  constructor
  · intro h m h1 h2; exact h m ⟨h1, by omega⟩
  · intro h m hm; exact h m hm.1 (by omega)

lemma tb_high {q : ℕ} (hq : q < 2 ^ D x C) {i : ℕ} (hi : D x C ≤ i) : Nat.testBit q i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hi))

lemma eq_of_digits {q q' : ℕ} (hq : q < 2 ^ D x C) (hq' : q' < 2 ^ D x C)
    (h : ∀ m, 1 ≤ m → m ≤ D x C → dig x C q m = dig x C q' m) : q = q' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < D x C
  · have := h (D x C - i) (by omega) (by omega)
    unfold dig NF.digit at this
    rwa [show D x C - (D x C - i) = i by omega] at this
  · rw [tb_high hq (by omega), tb_high hq' (by omega)]

lemma fd_none_eq {q q' : ℕ} (hq : q < 2 ^ D x C) (hq' : q' < 2 ^ D x C) :
    firstDiff x C q q' = none ↔ q = q' := by
  rw [fd_none]
  exact ⟨eq_of_digits hq hq', fun h m _ _ => by rw [h]⟩

lemma lt_of_fd {q q' m : ℕ} (hq : q < 2 ^ D x C) (hq' : q' < 2 ^ D x C)
    (h : firstDiff x C q q' = some m) (hb : dig x C q m = false) : q < q' := by
  rw [fd_some] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hb' : dig x C q' m = true := by
    cases h' : dig x C q' m
    · rw [hb, h'] at h3; exact absurd rfl h3
    · rfl
  unfold dig NF.digit at hb hb'
  apply Nat.lt_of_testBit (D x C - m) hb hb'
  intro i hi
  by_cases hiD : i < D x C
  · have := h4 (D x C - i) (by omega) (by omega)
    unfold dig NF.digit at this
    rwa [show D x C - (D x C - i) = i by omega] at this
  · rw [tb_high hq (by omega), tb_high hq' (by omega)]

lemma dig_ne_flip {q q' m : ℕ} {b : Bool} (h : dig x C q m ≠ dig x C q' m) (hb : dig x C q m = b) :
    dig x C q' m = !b := by
  subst hb; cases h1 : dig x C q m <;> cases h2 : dig x C q' m <;> simp_all

lemma dn_inj {j j' : Fin (D x C)} (h : dn j = dn j') : j = j' := by
  unfold dn at h; exact Fin.ext (by omega)

lemma dn_pos (j : Fin (D x C)) : 1 ≤ dn j := by unfold dn; omega

lemma dn_le (j : Fin (D x C)) : dn j ≤ D x C := by unfold dn; have := j.2; omega

/-! ### Key vectors extending fields -/

variable (𝔣 : Fields x C)

/-- A vector of keys (numbers) extends the fields: first differences of items with their bits,
first differences with the interval ends, and the tie digits. -/
def KExt (K : Fin (n x) → ℕ) : Prop :=
  (∀ i : Fin (nI x), firstDiff x C (K ((items x).get i).1) (K ((items x).get i).2) =
      some (dn (𝔣.j i)) ∧ dig x C (K ((items x).get i).1) (dn (𝔣.j i)) = 𝔣.b i) ∧
  ∀ v, firstDiff x C (α x v) (K v) = (𝔣.bdm v).map dn ∧
    firstDiff x C (ω x v) (K v) = (𝔣.bdp v).map dn ∧
    ∀ i, NF.Dval x C + 1 ≤ i → i ≤ D x C → dig x C (K v) i = dig x C (ι x v) i

/-- The graph `Γ_{>j}`. -/
abbrev Gj (j : ℕ) : SimpleGraph (Fin (nV x)) := gr x (gt 𝔣 Finset.univ j)

/-- The pins at digit `j`. -/
def Pj (j : ℕ) (y : Fin (nV x)) (b : Bool) : Prop := (j, b) ∈ pins 𝔣 y

/-- The bit map of a key vector. -/
def chiOf (K : Fin (n x) → ℕ) : Fin (D x C) → Fin (nV x) → Bool :=
  fun j y => dig x C (K (task x y)) (dn j)

lemma const_of_adj {V : Type*} {G : SimpleGraph V} {β : Type*} (g : V → β)
    (h : ∀ a b, G.Adj a b → g a = g b) {u v : V} (hr : G.Reachable u v) : g u = g v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

lemma const_gr {K : Finset (Fin (M1 x))} {β : Type*} (g : Fin (nV x) → β)
    (h : ∀ f ∈ K, g (ends x f).1 = g (ends x f).2) {u v : Fin (nV x)}
    (hr : (gr x K).Reachable u v) : g u = g v := by
  refine const_of_adj g ?_ hr
  intro a b hab
  rw [gr_adj] at hab
  obtain ⟨_, f, hf, he | he⟩ := hab
  · have := h f hf; rw [he] at this; exact this
  · have := h f hf; rw [he] at this; exact this.symm

lemma weight_item (e : Fin (M1 x)) (h1 : 2 * nI x ≤ e) (h2 : (e : ℕ) < 3 * nI x) :
    weight 𝔣 e = dn (𝔣.j (itemOf x e ⟨h1, h2⟩)) := by
  unfold weight; rw [dif_neg (by omega), dif_pos h2]

lemma weight_dummy (e : Fin (M1 x)) (h1 : 3 * nI x ≤ e) : weight 𝔣 e = 0 := by
  unfold weight; rw [dif_neg (by omega), dif_neg (by omega)]

lemma ends_item' (e : Fin (M1 x)) (h1 : 2 * nI x ≤ e) (h2 : (e : ℕ) < 3 * nI x) :
    ends x e = (port x (itemOf x e ⟨h1, h2⟩) false, port x (itemOf x e ⟨h1, h2⟩) true) := by
  unfold ends; rw [dif_neg (by omega), dif_pos h2]

lemma task_port (i : Fin (nI x)) (s : Bool) :
    task x (port x i s) = if s then ((items x).get i).2 else ((items x).get i).1 := by
  cases s
  · exact task_port_lo x _ i (by simp [port])
  · exact task_port_hi x _ i (by simp [port])

/-- Along every edge of `Γ_{>j}`, `j ≥ 1`, the tasks' keys agree at digit `j`. -/
lemma edge_agree {K : Fin (n x) → ℕ} (hK : KExt 𝔣 K) (m : ℕ) (hm : 1 ≤ m) (f : Fin (M1 x))
    (hf : f ∈ gt 𝔣 Finset.univ m) :
    dig x C (K (task x (ends x f).1)) m = dig x C (K (task x (ends x f).2)) m := by
  simp only [gt, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  by_cases hc : (f : ℕ) < 2 * nI x
  · rw [ends_copy x f hc, (pred_spec x _ (by simp)).2]
  by_cases hi : (f : ℕ) < 3 * nI x
  · rw [weight_item 𝔣 f (by omega) hi] at hf
    rw [ends_item' f (by omega) hi, task_port, task_port]
    simp only [Bool.false_eq_true, if_false, if_true]
    have := (fd_some.1 (hK.1 (itemOf x f ⟨by omega, hi⟩)).1).2.2
    exact this m hm hf
  · rw [weight_dummy 𝔣 f (by omega)] at hf; omega

lemma chi_good {K : Fin (n x) → ℕ} (hA : 𝔣.Allowed) (hK : KExt 𝔣 K) (j : Fin (D x C)) :
    Count.GoodD (Gj 𝔣 (dn j)) (Pj 𝔣 (dn j)) (chiOf K j) := by
  constructor
  · intro u v huv
    exact const_gr (fun y => dig x C (K (task x y)) (dn j))
      (fun f hf => edge_agree 𝔣 hK (dn j) (dn_pos j) f hf) huv
  · intro y b hP
    unfold Pj pins at hP
    unfold chiOf
    by_cases hy : (y : ℕ) < n x
    · rw [dif_pos hy] at hP
      rw [task_lt x y hy]
      set v : Fin (n x) := ⟨y, hy⟩
      obtain ⟨h1, h2, h3⟩ := hK.2 v
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
        Prod.mk.injEq] at hP
      rcases hP with (((⟨i, ⟨⟨hi1, hi2⟩, hil⟩, hie, hb⟩ | hP) | ⟨i, ⟨⟨hi1, hi2⟩, hil⟩, hie, hb⟩) |
        hP) | ⟨i, ⟨hi1, hi2⟩, hie, hb⟩
      · subst hie hb
        cases hbd : 𝔣.bdm v with
        | none =>
          rw [hbd] at h1
          exact ((fd_none.1 h1) _ hi1 hi2).symm
        | some j0 =>
          rw [hbd] at h1 hil
          exact ((fd_some.1 h1).2.2 _ hi1 hil).symm
      · cases hbd : 𝔣.bdm v with
        | none => rw [hbd] at hP; simp at hP
        | some j0 =>
          rw [hbd] at hP h1
          simp only [Option.elim_some, Finset.mem_singleton, Prod.mk.injEq] at hP
          obtain ⟨he, rfl⟩ := hP
          rw [he]
          exact dig_ne_flip (fd_some.1 h1).2.1 ((hA v).1 j0 hbd)
      · subst hie hb
        cases hbd : 𝔣.bdp v with
        | none =>
          rw [hbd] at h2
          exact ((fd_none.1 h2) _ hi1 hi2).symm
        | some j0 =>
          rw [hbd] at h2 hil
          exact ((fd_some.1 h2).2.2 _ hi1 hil).symm
      · cases hbd : 𝔣.bdp v with
        | none => rw [hbd] at hP; simp at hP
        | some j0 =>
          rw [hbd] at hP h2
          simp only [Option.elim_some, Finset.mem_singleton, Prod.mk.injEq] at hP
          obtain ⟨he, rfl⟩ := hP
          rw [he]
          exact dig_ne_flip (fd_some.1 h2).2.1 ((hA v).2 j0 hbd)
      · subst hie hb
        exact h3 _ hi1 hi2
    · rw [dif_neg hy] at hP
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hP
      obtain ⟨he, hb⟩ := hP
      have hj := dn_inj he
      set i : Fin (nI x) := ⟨(y - n x) / 2, by have := y.2; have := nV_eq x; omega⟩
      obtain ⟨hfd, hbit⟩ := hK.1 i
      by_cases hpar : ((y : ℕ) - n x) % 2 = 0
      · rw [task_port_lo x y i (by simp [i]; omega)]
        rw [if_pos hpar] at hb
        rw [hj, hbit, hb]
      · rw [task_port_hi x y i (by simp [i]; omega)]
        rw [if_neg hpar] at hb
        rw [hj, hb]
        exact dig_ne_flip (fd_some.1 hfd).2.1 hbit


/-! ### Counting consistent bit maps -/

/-- Consistent bit maps. -/
def Cons (χ : Fin (D x C) → Fin (nV x) → Bool) : Prop :=
  ∀ j : Fin (D x C), GoodD (Gj 𝔣 (dn j)) (Pj 𝔣 (dn j)) (χ j)

lemma status_ne_conflict (X : Finset (Fin (nV x))) (m : ℕ) :
    Expo.status (frame 𝔣) X m ≠ .conflict ↔
      ¬ (∃ v ∈ X, Pj 𝔣 m v false) ∨ ¬ (∃ v ∈ X, Pj 𝔣 m v true) := by
  unfold Expo.status Pj
  show Expo.Status.ofFlags _ _ ≠ _ ↔ _
  by_cases h1 : ∃ v ∈ X, (m, false) ∈ pins 𝔣 v <;> by_cases h2 : ∃ v ∈ X, (m, true) ∈ pins 𝔣 v <;>
    simp [h1, h2, Expo.Status.ofFlags, frame]

lemma status_none (X : Finset (Fin (nV x))) (m : ℕ) :
    Expo.status (frame 𝔣) X m = .none ↔ ¬ ∃ v ∈ X, ∃ b, Pj 𝔣 m v b := by
  have e : (¬ ∃ v ∈ X, ∃ b, Pj 𝔣 m v b) ↔
      ¬ (∃ v ∈ X, Pj 𝔣 m v false) ∧ ¬ (∃ v ∈ X, Pj 𝔣 m v true) := by
    constructor
    · intro h; exact ⟨fun ⟨v, hv, hp⟩ => h ⟨v, hv, _, hp⟩, fun ⟨v, hv, hp⟩ => h ⟨v, hv, _, hp⟩⟩
    · rintro ⟨h1, h2⟩ ⟨v, hv, b, hp⟩
      cases b
      · exact h1 ⟨v, hv, hp⟩
      · exact h2 ⟨v, hv, hp⟩
  rw [e]
  unfold Expo.status Pj
  show Expo.Status.ofFlags _ _ = _ ↔ _
  by_cases h1 : ∃ v ∈ X, (m, false) ∈ pins 𝔣 v <;> by_cases h2 : ∃ v ∈ X, (m, true) ∈ pins 𝔣 v <;>
    simp [h1, h2, Expo.Status.ofFlags, frame]

lemma comps_Tstar (m : ℕ) : comps (gt 𝔣 (Tstar 𝔣) m) = cps (Gj 𝔣 m) := by
  unfold comps
  congr 1
  funext y
  ext z
  rw [mem_gcomp, mem_gcomp]
  exact reach_gt 𝔣 m y z

lemma Icc_eq_image : Finset.Icc 1 (D x C) = Finset.univ.image (dn (x := x) (C := C)) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨m - 1, by omega⟩, by unfold dn; simp; omega⟩
  · rintro ⟨j, rfl⟩; exact ⟨dn_pos j, dn_le j⟩

lemma card_cons : Fintype.card {χ // Cons 𝔣 χ} =
    if PinCons 𝔣 (Tstar 𝔣) then 2 ^ Fcount 𝔣 (Tstar 𝔣) else 0 := by
  have e := Fintype.card_congr (Equiv.subtypePiEquivPi
    (p := fun (j : Fin (D x C)) g => GoodD (Gj 𝔣 (dn j)) (Pj 𝔣 (dn j)) g))
  rw [Fintype.card_pi] at e
  have e2 : Fintype.card {χ // Cons 𝔣 χ} =
      ∏ i : Fin (D x C), Fintype.card { b // GoodD (Gj 𝔣 (dn i)) (Pj 𝔣 (dn i)) b } := by
    rw [← e]; exact Fintype.card_congr' rfl
  rw [e2]
  simp only [card_good]
  rw [Finset.prod_ite_zero, Finset.prod_pow_eq_pow_sum]
  have hP : PinCons 𝔣 (Tstar 𝔣) ↔ ∀ j ∈ (Finset.univ : Finset (Fin (D x C))),
      ∀ X ∈ cps (Gj 𝔣 (dn j)),
        ¬ (∃ v ∈ X, Pj 𝔣 (dn j) v false) ∨ ¬ (∃ v ∈ X, Pj 𝔣 (dn j) v true) := by
    unfold PinCons
    rw [Icc_eq_image]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, comps_Tstar, status_ne_conflict]
    exact ⟨fun h j _ a => h j a, fun h j a => h j trivial a⟩
  have hF : Fcount 𝔣 (Tstar 𝔣) = ∑ j : Fin (D x C), (freeC (Gj 𝔣 (dn j)) (Pj 𝔣 (dn j))).card := by
    unfold Fcount
    rw [Icc_eq_image, Finset.sum_image (fun a _ b _ h => dn_inj h)]
    simp only [comps_Tstar, status_none]
  rw [hF]
  by_cases h : PinCons 𝔣 (Tstar 𝔣)
  · rw [if_pos h, if_pos (hP.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hP.2 h'))]


lemma pinCons_of_kext {K : Fin (n x) → ℕ} (hA : 𝔣.Allowed) (hK : KExt 𝔣 K) :
    PinCons 𝔣 (Tstar 𝔣) := by
  by_contra h
  have hc := card_cons 𝔣
  rw [if_neg h] at hc
  have : 0 < Fintype.card {χ // Cons 𝔣 χ} :=
    Fintype.card_pos_iff.2 ⟨⟨chiOf K, fun j => chi_good 𝔣 hA hK j⟩⟩
  omega

end

/-! ### The earlier `EncCountM` is false: a domain with `lo > n0^C` -/

/-- The earlier statement of `PF.EncCountM` (before the fix of 2026-12-29), without the hypothesis
`∀ u, lo u ≤ n0^C`. -/
def EncCountOld : Prop :=
  ∀ (B C : ℕ) (x : RedInput), PFHyp B C x → ∀ 𝔣 : Fields x C, 𝔣.Allowed →
    ((NF.I1 x).assignments.filter (Extends 𝔣)).card =
      (if PinCons 𝔣 (Tstar 𝔣) then 2 ^ Fcount 𝔣 (Tstar 𝔣) else 0) ∧
    ∀ a ∈ (NF.I1 x).assignments, Extends 𝔣 a →
      wcons x a = varpi 𝔣 ∧ restrU x a = aU 𝔣 ∧ (𝔣.Dir → ∀ c ∈ NF.cmp1 x, c.holds a)

section Counter

noncomputable section

/-- The counterexample: `n0 = 2`, domains `{16, …, 0} = ∅` and `{0}`, nothing else. -/
def x0 : RedInput where
  I0 := { n0 := 2, lo := ![16, 0], hi := ![0, 0], cmp := [], further := [] }
  U := ∅
  μ' := 0

lemma x0_further : x0.I0.further = [] := rfl
lemma x0_cmp : x0.I0.cmp = [] := rfl
lemma x0_U : x0.U = ∅ := rfl

lemma x0_hyp : PFHyp 1 3 x0 := by
  refine ⟨⟨⟨fun v => ?_, fun c hc => ?_⟩, ?_, fun c hc => ?_, fun u hu => ?_⟩, fun c hc => ?_⟩
  · fin_cases v <;> simp [x0]
  · rw [x0_further] at hc; cases hc
  rotate_left
  · rw [x0_further] at hc; cases hc
  · rw [x0_U] at hu; exact absurd hu (Finset.notMem_empty u)
  · rw [x0_cmp] at hc; cases hc
  · have h16 : Nat.size 16 ≤ 6 := Nat.size_le.2 (by norm_num)
    simp only [OrderInst.encLen, x0, OrderInst.m0]
    erw [Fin.sum_univ_two]
    simp
    omega

lemma x0_Dval : NF.Dval x0 3 = 4 := by
  unfold NF.Dval; simp only [x0]; decide

/-- The digit index of a first difference (any value in `[D]`). -/
def toFin {x : RedInput} {C : ℕ} (m : ℕ) : Fin (D x C) :=
  ⟨min (m - 1) (D x C - 1), by
    have : 1 ≤ NF.Diota x := Nat.clog_pos (by norm_num) (by omega)
    have : NF.Diota x ≤ D x C := by unfold D NF.D; omega
    omega⟩

lemma dn_toFin {x : RedInput} {C : ℕ} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ D x C) :
    dn (toFin (x := x) (C := C) m) = m := by
  unfold dn toFin; simp only; omega

lemma ι_lt (x : RedInput) (C : ℕ) (v : Fin (n x)) : ι x v < 2 ^ D x C :=
  lt_of_lt_of_le ((tieRank_spec x).2.1 v)
    (Nat.pow_le_pow_right (by norm_num) (by unfold D NF.D; omega))

/-- The keys of the counterexample: the tie ranks. -/
def K0 : Fin (n x0) → ℕ := ι x0

lemma fd_K0 (i : Fin (nI x0)) : ∃ m, 1 ≤ m ∧ m ≤ D x0 3 ∧
    firstDiff x0 3 (K0 ((items x0).get i).1) (K0 ((items x0).get i).2) = some m := by
  cases h : firstDiff x0 3 (K0 ((items x0).get i).1) (K0 ((items x0).get i).2) with
  | none =>
    unfold K0 at h
    rw [fd_none_eq (ι_lt x0 3 _) (ι_lt x0 3 _)] at h
    exact absurd ((tieRank_spec x0).1 h) (item_ne x0 i)
  | some m =>
    have := (fd_some.1 h).1
    exact ⟨m, this.1, this.2, rfl⟩

/-- The fields of the counterexample. -/
def f0 : Fields x0 3 where
  j i := toFin (firstDiff x0 3 (K0 ((items x0).get i).1) (K0 ((items x0).get i).2)).get!
  b i := dig x0 3 (K0 ((items x0).get i).1)
    (dn (toFin (x := x0) (C := 3)
      (firstDiff x0 3 (K0 ((items x0).get i).1) (K0 ((items x0).get i).2)).get!))
  bdm _ := none
  bdp _ := none

lemma f0_allowed : f0.Allowed := fun v => ⟨fun j h => by simp [f0] at h, fun j h => by simp [f0] at h⟩

lemma lo1_x0 (v : Fin (n x0)) : NF.lo1 x0 v = 0 ∨ NF.lo1 x0 v = 16 := by
  have hlo : ∀ w : Fin 2, x0.I0.lo w = 0 ∨ x0.I0.lo w = 16 := by
    intro w; fin_cases w <;> simp [x0]
  unfold NF.lo1
  split_ifs
  · exact hlo _
  · exact Or.inl rfl
  · exact hlo _

lemma hi1_x0 (v : Fin (n x0)) : NF.hi1 x0 v = 0 := by
  have hhi : ∀ w : Fin 2, x0.I0.hi w = 0 := by
    intro w; fin_cases w <;> simp [x0]
  unfold NF.hi1
  split_ifs
  · exact hhi _
  · rfl
  · exact hhi _

lemma digits_eq_of_mod {x : RedInput} {C : ℕ} {q q' : ℕ} (h : q % 2 ^ D x C = q' % 2 ^ D x C) :
    firstDiff x C q q' = none := by
  rw [fd_none]
  intro m h1 h2
  unfold dig NF.digit
  have e1 := Nat.testBit_mod_two_pow q (D x C) (D x C - m)
  have e2 := Nat.testBit_mod_two_pow q' (D x C) (D x C - m)
  rw [h, e2] at e1
  simp only [show D x C - m < D x C by omega, decide_true, Bool.true_and] at e1
  exact e1.symm

lemma K0_kext : KExt f0 K0 := by
  refine ⟨fun i => ?_, fun v => ⟨?_, ?_, fun i _ _ => rfl⟩⟩
  · obtain ⟨m, h1, h2, h⟩ := fd_K0 i
    simp only [f0, h, Option.get!_some, dn_toFin h1 h2, and_true]
  · simp only [f0, Option.map_none]
    apply digits_eq_of_mod
    unfold α K0
    have hD : D x0 3 = 4 + Di x0 := by unfold D NF.D Di; rw [x0_Dval]
    rcases lo1_x0 v with h | h
    · rw [h]; simp
    · rw [h, hD, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, Nat.add_mod]
      simp
  · simp only [f0, Option.map_none]
    apply digits_eq_of_mod
    unfold ω K0
    rw [hi1_x0]; simp

lemma x0_no_assignment : ((NF.I1 x0).assignments.filter (Extends f0)).card = 0 := by
  refine Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans ?_)
  apply Nat.le_of_eq
  apply Finset.card_eq_zero.2
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  unfold OrderInst.assignments at ha
  rw [Fintype.mem_piFinset] at ha
  have := ha ⟨0, by unfold NF.I1 NF.nT; simp [x0]⟩
  simp only [Finset.mem_Icc] at this
  have h1 : (NF.I1 x0).lo ⟨0, by unfold NF.I1 NF.nT; simp [x0]⟩ = 16 := by
    simp [NF.I1, NF.lo1, x0]
  have h2 : (NF.I1 x0).hi ⟨0, by unfold NF.I1 NF.nT; simp [x0]⟩ = 0 := by
    simp [NF.I1, NF.hi1, x0]
  rw [h1, h2] at this
  omega

/-- **The earlier statement of `enc:count` is false.** For `x0` (`n0 = 2`, `C = 3`, variable `0` with the empty
domain `{16, …, 0}`, allowed since only `hi ≤ n0^C` is required), no assignment exists, but the
fields `f0` (tie-rank keys, `bd = eq`) are allowed and pin-consistent at `T*`. -/
theorem encCountOld_false : ¬ EncCountOld := by
  intro H
  obtain ⟨h, -⟩ := H 1 3 x0 x0_hyp f0 f0_allowed
  rw [x0_no_assignment, if_pos (pinCons_of_kext f0 f0_allowed K0_kext)] at h
  exact absurd h.symm (by positivity)

end

end Counter

end PaperII.Batch7.Proofs.Count
#print axioms PaperII.Batch7.Proofs.Count.encCountOld_false
