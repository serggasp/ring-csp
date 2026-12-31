/-
Paper II, Appendix A, Part G: the count of extensions (`enc:count`, first half) for a general copy
graph `CopyData` (as `Enc7Count`, `Enc7CountFixed` for Part F), on key vectors `k : Fin n → ℕ`
below `2^D` with the tie digits of `ι`: their number is `2^{F(𝔣,T*)}` if `(𝔣,T*)` is
pin-consistent and `0` otherwise (`card_keys`).
-/
import PaperII.Proofs.Enc8RecIdKruskal
import PaperII.Proofs.Enc7CountFixed

namespace PaperII.Batch8

namespace G

namespace Enc8RecId

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.Proofs PaperII.Batch7.Proofs.Count

open Classical

noncomputable section

variable {G : CopyData}

/-! ### Digits -/

lemma fd_some {q q' m : ℕ} : G.firstDiff q q' = some m ↔
    (1 ≤ m ∧ m ≤ G.D) ∧ G.dig q m ≠ G.dig q' m ∧
      ∀ m', 1 ≤ m' → m' < m → G.dig q m' = G.dig q' m' := by
  unfold CopyData.firstDiff
  rw [List.find?_range'_eq_some, List.mem_range'_1]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h2.1, by omega⟩, by simpa using h1, fun m' a b => by simpa using h3 m' a b⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by simpa using h2, ⟨h1.1, by omega⟩, fun m' a b => by simpa using h3 m' a b⟩

lemma fd_none {q q' : ℕ} : G.firstDiff q q' = none ↔
    ∀ m, 1 ≤ m → m ≤ G.D → G.dig q m = G.dig q' m := by
  unfold CopyData.firstDiff
  rw [List.find?_eq_none]
  simp only [List.mem_range'_1, bne_iff_ne, ne_eq, not_not]
  constructor
  · intro h m h1 h2; exact h m ⟨h1, by omega⟩
  · intro h m hm; exact h m hm.1 (by omega)

lemma fd_symm (q q' : ℕ) : G.firstDiff q q' = G.firstDiff q' q := by
  unfold CopyData.firstDiff; congr 1; funext j; exact bne_comm

lemma tb_high {q : ℕ} (hq : q < 2 ^ G.D) {i : ℕ} (hi : G.D ≤ i) : Nat.testBit q i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hi))

lemma eq_of_digits {q q' : ℕ} (hq : q < 2 ^ G.D) (hq' : q' < 2 ^ G.D)
    (h : ∀ m, 1 ≤ m → m ≤ G.D → G.dig q m = G.dig q' m) : q = q' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < G.D
  · have := h (G.D - i) (by omega) (by omega)
    unfold CopyData.dig NF.digit at this
    rwa [show G.D - (G.D - i) = i by omega] at this
  · rw [tb_high hq (by omega), tb_high hq' (by omega)]

lemma fd_none_eq {q q' : ℕ} (hq : q < 2 ^ G.D) (hq' : q' < 2 ^ G.D) :
    G.firstDiff q q' = none ↔ q = q' := by
  rw [fd_none]
  exact ⟨eq_of_digits hq hq', fun h m _ _ => by rw [h]⟩

lemma lt_of_fd {q q' m : ℕ} (hq : q < 2 ^ G.D) (hq' : q' < 2 ^ G.D)
    (h : G.firstDiff q q' = some m) (hb : G.dig q m = false) : q < q' := by
  rw [fd_some] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hb' : G.dig q' m = true := by
    cases h' : G.dig q' m
    · rw [hb, h'] at h3; exact absurd rfl h3
    · rfl
  unfold CopyData.dig NF.digit at hb hb'
  apply Nat.lt_of_testBit (G.D - m) hb hb'
  intro i hi
  by_cases hiD : i < G.D
  · have := h4 (G.D - i) (by omega) (by omega)
    unfold CopyData.dig NF.digit at this
    rwa [show G.D - (G.D - i) = i by omega] at this
  · rw [tb_high hq (by omega), tb_high hq' (by omega)]

lemma dig_ne_flip {q q' m : ℕ} {b : Bool} (h : G.dig q m ≠ G.dig q' m) (hb : G.dig q m = b) :
    G.dig q' m = !b := by
  subst hb; cases h1 : G.dig q m <;> cases h2 : G.dig q' m <;> simp_all

lemma dig_false_of_lt {q q' m : ℕ} (hq : q < 2 ^ G.D) (hq' : q' < 2 ^ G.D) (hlt : q < q')
    (h : G.firstDiff q q' = some m) : G.dig q m = false := by
  by_contra hb
  have hb' : G.dig q m = true := by simpa using hb
  have h2 : G.dig q' m = false := by
    have := dig_ne_flip (fd_some.1 h).2.1 hb'; simpa using this
  rw [fd_symm] at h
  have := lt_of_fd hq' hq h h2
  omega

/-! ### Key vectors extending fields -/

variable (𝔣 : G.Fields)

/-- A key vector extends the fields (first differences of items with their bits, first
differences with the interval ends) and has the tie digits of `ι`. -/
def KExt (k : Fin G.n → ℕ) : Prop :=
  (∀ i : Fin G.nI, G.firstDiff (k (G.items.get i).1) (k (G.items.get i).2) = some ((𝔣.j i : ℕ) + 1) ∧
      G.dig (k (G.items.get i).1) ((𝔣.j i : ℕ) + 1) = 𝔣.b i) ∧
  ∀ v, G.firstDiff (G.α v) (k v) = (𝔣.bdm v).map (fun j => (j : ℕ) + 1) ∧
    G.firstDiff (G.ω v) (k v) = (𝔣.bdp v).map (fun j => (j : ℕ) + 1) ∧
    ∀ i, G.Dval + 1 ≤ i → i ≤ G.D → G.dig (k v) i = G.dig (G.ι v) i

/-- The graph `Γ_{>j}`. -/
abbrev Gj (j : ℕ) : SimpleGraph (Fin G.nV) := G.gr (CopyData.gt 𝔣 Finset.univ j)

/-- The pins at digit `j`. -/
def Pj (j : ℕ) (y : Fin G.nV) (b : Bool) : Prop := (j, b) ∈ CopyData.pins 𝔣 y

omit 𝔣 in
/-- The bit map of a key vector. -/
def chiOf (k : Fin G.n → ℕ) : Fin G.D → Fin G.nV → Bool :=
  fun j y => G.dig (k (G.task y)) ((j : ℕ) + 1)

omit 𝔣 in
lemma const_gr {K : Finset (Fin G.M1)} {β : Type*} (g : Fin G.nV → β)
    (h : ∀ f ∈ K, g (G.ends f).1 = g (G.ends f).2) {u v : Fin G.nV}
    (hr : (G.gr K).Reachable u v) : g u = g v := by
  refine const_of_adj g ?_ hr
  intro a b hab
  rw [gr_adj'] at hab
  obtain ⟨_, f, hf, he | he⟩ := hab
  · have := h f hf; rw [he] at this; exact this
  · have := h f hf; rw [he] at this; exact this.symm

omit 𝔣 in
lemma task_lt (y : Fin G.nV) (h : (y : ℕ) < G.n) : G.task y = ⟨y, h⟩ := by
  unfold CopyData.task; rw [dif_pos h]

omit 𝔣 in
lemma task_port (i : Fin G.nI) (s : Bool) :
    G.task (G.port i s) = if s then (G.items.get i).2 else (G.items.get i).1 := by
  cases s
  · exact Enc8CopyGraph.CG.task_port_lo G _ i (by simp [CopyData.port])
  · exact Enc8CopyGraph.CG.task_port_hi G _ i (by simp [CopyData.port])

omit 𝔣 in
lemma ends_item' (e : Fin G.M1) (h1 : 2 * G.nI ≤ e) (h2 : (e : ℕ) < 3 * G.nI) :
    G.ends e = (G.port ⟨e - 2 * G.nI, by omega⟩ false, G.port ⟨e - 2 * G.nI, by omega⟩ true) := by
  unfold CopyData.ends; rw [dif_neg (by omega), dif_pos h2]

lemma weight_item (e : Fin G.M1) (h1 : 2 * G.nI ≤ e) (h2 : (e : ℕ) < 3 * G.nI) :
    CopyData.weight 𝔣 e = (𝔣.j ⟨e - 2 * G.nI, by omega⟩ : ℕ) + 1 := by
  unfold CopyData.weight; rw [if_neg (by omega), dif_pos h2]

lemma weight_dummy (e : Fin G.M1) (h1 : 3 * G.nI ≤ e) : CopyData.weight 𝔣 e = 0 := by
  unfold CopyData.weight; rw [if_neg (by omega), dif_neg (by omega)]

/-- Along every edge of `Γ_{>m}`, `m ≥ 1`, the tasks' keys agree at digit `m`. -/
lemma edge_agree {k : Fin G.n → ℕ} (hK : KExt 𝔣 k) (m : ℕ) (hm : 1 ≤ m) (f : Fin G.M1)
    (hf : f ∈ CopyData.gt 𝔣 Finset.univ m) :
    G.dig (k (G.task (G.ends f).1)) m = G.dig (k (G.task (G.ends f).2)) m := by
  simp only [CopyData.gt, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  by_cases hc : (f : ℕ) < 2 * G.nI
  · rw [Enc8CopyGraph.CG.ends_copy G f hc, (Enc8CopyGraph.CG.pred_spec G _ (by simp)).2]
  by_cases hi : (f : ℕ) < 3 * G.nI
  · rw [weight_item 𝔣 f (by omega) hi] at hf
    rw [ends_item' f (by omega) hi, task_port, task_port]
    simp only [Bool.false_eq_true, if_false, if_true]
    have := (fd_some.1 (hK.1 ⟨f - 2 * G.nI, by omega⟩).1).2.2
    exact this m hm hf
  · rw [weight_dummy 𝔣 f (by omega)] at hf; omega

lemma chi_good {k : Fin G.n → ℕ} (hA : 𝔣.Allowed) (hK : KExt 𝔣 k) (j : Fin G.D) :
    GoodD (Gj 𝔣 ((j : ℕ) + 1)) (Pj 𝔣 ((j : ℕ) + 1)) (chiOf k j) := by
  constructor
  · intro u v huv
    exact const_gr (fun y => G.dig (k (G.task y)) ((j : ℕ) + 1))
      (fun f hf => edge_agree 𝔣 hK _ (by omega) f hf) huv
  · intro y b hP
    unfold Pj CopyData.pins at hP
    unfold chiOf
    by_cases hy : (y : ℕ) < G.n
    · rw [dif_pos hy] at hP
      rw [task_lt y hy]
      set v : Fin G.n := ⟨y, hy⟩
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
      set i : Fin G.nI := ⟨(y - G.n) / 2, by have := y.2; have := G.nV_eq; omega⟩
      have hj : (j : ℕ) + 1 = (𝔣.j i : ℕ) + 1 := he
      obtain ⟨hfd, hbit⟩ := hK.1 i
      by_cases hpar : ((y : ℕ) - G.n) % 2 = 0
      · rw [Enc8CopyGraph.CG.task_port_lo G y i (by simp [i]; omega)]
        rw [if_pos hpar] at hb
        rw [hj, hbit, hb]
      · rw [Enc8CopyGraph.CG.task_port_hi G y i (by simp [i]; omega)]
        rw [if_neg hpar] at hb
        rw [hj, hb]
        exact dig_ne_flip (fd_some.1 hfd).2.1 hbit

/-! ### Counting consistent bit maps -/

/-- Consistent bit maps. -/
def Cons (χ : Fin G.D → Fin G.nV → Bool) : Prop :=
  ∀ j : Fin G.D, GoodD (Gj 𝔣 ((j : ℕ) + 1)) (Pj 𝔣 ((j : ℕ) + 1)) (χ j)

lemma status_ne_conflict (X : Finset (Fin G.nV)) (m : ℕ) :
    Expo.status (CopyData.frame 𝔣) X m ≠ .conflict ↔
      ¬ (∃ v ∈ X, Pj 𝔣 m v false) ∨ ¬ (∃ v ∈ X, Pj 𝔣 m v true) := by
  unfold Expo.status Pj
  by_cases h1 : ∃ v ∈ X, (m, false) ∈ CopyData.pins 𝔣 v <;>
    by_cases h2 : ∃ v ∈ X, (m, true) ∈ CopyData.pins 𝔣 v <;>
    simp [h1, h2, Expo.Status.ofFlags, CopyData.frame]

lemma status_none (X : Finset (Fin G.nV)) (m : ℕ) :
    Expo.status (CopyData.frame 𝔣) X m = .none ↔ ¬ ∃ v ∈ X, ∃ b, Pj 𝔣 m v b := by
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
  by_cases h1 : ∃ v ∈ X, (m, false) ∈ CopyData.pins 𝔣 v <;>
    by_cases h2 : ∃ v ∈ X, (m, true) ∈ CopyData.pins 𝔣 v <;>
    simp [h1, h2, Expo.Status.ofFlags, CopyData.frame]

lemma comps_Tstar (m : ℕ) :
    CopyData.comps G (CopyData.gt 𝔣 (CopyData.Tstar 𝔣) m) = cps (Gj 𝔣 m) := by
  unfold CopyData.comps
  congr 1
  funext y
  ext z
  rw [mem_gcomp, mem_gcomp]
  exact reach_gt 𝔣 m y z

omit 𝔣 in
lemma Icc_eq_image : Finset.Icc 1 G.D = Finset.univ.image (fun j : Fin G.D => (j : ℕ) + 1) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨m - 1, by omega⟩, by simp; omega⟩
  · rintro ⟨j, rfl⟩; exact ⟨by omega, by have := j.2; omega⟩

lemma card_cons : Fintype.card {χ // Cons 𝔣 χ} =
    if CopyData.PinCons 𝔣 (CopyData.Tstar 𝔣) then 2 ^ CopyData.Fcount 𝔣 (CopyData.Tstar 𝔣)
    else 0 := by
  have e := Fintype.card_congr (Equiv.subtypePiEquivPi
    (p := fun (j : Fin G.D) g => GoodD (Gj 𝔣 ((j : ℕ) + 1)) (Pj 𝔣 ((j : ℕ) + 1)) g))
  rw [Fintype.card_pi] at e
  have e2 : Fintype.card {χ // Cons 𝔣 χ} =
      ∏ i : Fin G.D, Fintype.card { b // GoodD (Gj 𝔣 ((i : ℕ) + 1)) (Pj 𝔣 ((i : ℕ) + 1)) b } := by
    rw [← e]; exact Fintype.card_congr' rfl
  rw [e2]
  simp only [card_good]
  rw [Finset.prod_ite_zero, Finset.prod_pow_eq_pow_sum]
  have hP : CopyData.PinCons 𝔣 (CopyData.Tstar 𝔣) ↔ ∀ j ∈ (Finset.univ : Finset (Fin G.D)),
      ∀ X ∈ cps (Gj 𝔣 ((j : ℕ) + 1)),
        ¬ (∃ v ∈ X, Pj 𝔣 ((j : ℕ) + 1) v false) ∨ ¬ (∃ v ∈ X, Pj 𝔣 ((j : ℕ) + 1) v true) := by
    unfold CopyData.PinCons
    rw [Icc_eq_image]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, comps_Tstar, status_ne_conflict]
    exact ⟨fun h j _ a => h j a, fun h j a => h j trivial a⟩
  have hF : CopyData.Fcount 𝔣 (CopyData.Tstar 𝔣) =
      ∑ j : Fin G.D, (freeC (Gj 𝔣 ((j : ℕ) + 1)) (Pj 𝔣 ((j : ℕ) + 1))).card := by
    unfold CopyData.Fcount
    rw [Icc_eq_image, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using h))]
    simp only [comps_Tstar, status_none]
  rw [hF]
  by_cases h : CopyData.PinCons 𝔣 (CopyData.Tstar 𝔣)
  · rw [if_pos h, if_pos (hP.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hP.2 h'))]

/-! ### The key vector of a bit map -/

omit 𝔣 in
/-- The keys read off a bit map at the anchors. -/
def Kof (χ : Fin G.D → Fin G.nV → Bool) (v : Fin G.n) : ℕ :=
  numOf G.D fun p => if h : p < G.D then χ ⟨G.D - 1 - p, by omega⟩ (G.anchor v) else false

omit 𝔣 in
lemma Kof_lt (χ : Fin G.D → Fin G.nV → Bool) (v : Fin G.n) : Kof χ v < 2 ^ G.D :=
  numOf_lt _ _

omit 𝔣 in
lemma dig_Kof' (χ : Fin G.D → Fin G.nV → Bool) (v : Fin G.n) (m : ℕ) (h1 : 1 ≤ m)
    (h2 : m ≤ G.D) : G.dig (Kof χ v) m = χ ⟨m - 1, by omega⟩ (G.anchor v) := by
  unfold CopyData.dig NF.digit Kof
  rw [testBit_numOf]
  simp only [show G.D - m < G.D by omega, decide_true, Bool.true_and, dite_true]
  congr 2
  omega

omit 𝔣 in
lemma dig_Kof (χ : Fin G.D → Fin G.nV → Bool) (v : Fin G.n) (j : Fin G.D) :
    G.dig (Kof χ v) ((j : ℕ) + 1) = χ j (G.anchor v) := by
  rw [dig_Kof' χ v _ (by omega) (by have := j.2; omega)]
  congr 2

lemma copy_sub_gt (m : ℕ) (hm : m ≤ G.D) : G.copyEdges ⊆ CopyData.gt 𝔣 Finset.univ m := by
  intro e he
  simp only [CopyData.copyEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [CopyData.gt, Finset.mem_filter, Finset.mem_univ, true_and]
  have := (weight_copy 𝔣 e).2 he
  omega

lemma chi_anchor {χ : Fin G.D → Fin G.nV → Bool} (hχ : Cons 𝔣 χ) (j : Fin G.D)
    (y : Fin G.nV) : χ j y = χ j (G.anchor (G.task y)) :=
  ((hχ j).1 _ _ (reach_mono (copy_sub_gt 𝔣 ((j : ℕ) + 1) (by have := j.2; omega))
    (reach_anchor y))).symm

lemma chiOf_Kof {χ : Fin G.D → Fin G.nV → Bool} (hχ : Cons 𝔣 χ) : chiOf (Kof χ) = χ := by
  funext j y
  unfold chiOf
  rw [dig_Kof, ← chi_anchor 𝔣 hχ]

lemma pins_port (i : Fin G.nI) (s : Bool) :
    CopyData.pins 𝔣 (G.port i s) = {((𝔣.j i : ℕ) + 1, if s then !𝔣.b i else 𝔣.b i)} := by
  unfold CopyData.pins
  have hge : ¬ ((G.port i s : Fin G.nV) : ℕ) < G.n := by
    simp only [CopyData.port]; split <;> omega
  rw [dif_neg hge]
  have h1 : (((G.port i s : Fin G.nV) : ℕ) - G.n) / 2 = i := by
    simp only [CopyData.port]; split <;> omega
  have h2 : ((((G.port i s : Fin G.nV) : ℕ) - G.n) % 2 = 0) ↔ s = false := by
    simp only [CopyData.port]; cases s <;> simp <;> omega
  have hi : (⟨(((G.port i s : Fin G.nV) : ℕ) - G.n) / 2, by have := i.2; omega⟩ : Fin G.nI) = i :=
    Fin.ext h1
  simp only [hi]
  cases s <;> simp [h2]

omit 𝔣 in
lemma anchor_lt (v : Fin G.n) : ((G.anchor v : Fin G.nV) : ℕ) < G.n := v.2

lemma pins_anchor (v : Fin G.n) :
    CopyData.pins 𝔣 (G.anchor v) =
      ((Finset.Icc 1 G.D).filter (· < (𝔣.bdm v).elim (G.D + 1) fun j => (j : ℕ) + 1)).image
          (fun i => (i, G.dig (G.α v) i)) ∪
        ((𝔣.bdm v).elim ∅ fun j => {((j : ℕ) + 1, true)}) ∪
        ((Finset.Icc 1 G.D).filter (· < (𝔣.bdp v).elim (G.D + 1) fun j => (j : ℕ) + 1)).image
          (fun i => (i, G.dig (G.ω v) i)) ∪
        ((𝔣.bdp v).elim ∅ fun j => {((j : ℕ) + 1, false)}) ∪
        ((Finset.Icc (G.Dval + 1) G.D).image fun i => (i, G.dig (G.ι v) i)) := by
  unfold CopyData.pins
  rw [dif_pos (anchor_lt v)]
  rfl

omit 𝔣 in
/-- The item edge of an item. -/
def itemEdge (i : Fin G.nI) : Fin G.M1 := ⟨2 * G.nI + i, by have := i.2; have := G.M1_eq; omega⟩

lemma itemEdge_props (i : Fin G.nI) :
    G.ends (itemEdge i) = (G.port i false, G.port i true) ∧
      CopyData.weight 𝔣 (itemEdge i) = (𝔣.j i : ℕ) + 1 := by
  have h1 : 2 * G.nI ≤ (itemEdge i : ℕ) := by simp [itemEdge]
  have h2 : (itemEdge i : ℕ) < 3 * G.nI := by simp [itemEdge]; have := i.2; omega
  have hi : (⟨(itemEdge i : ℕ) - 2 * G.nI, by omega⟩ : Fin G.nI) = i := by ext; simp [itemEdge]
  rw [ends_item' _ h1 h2, weight_item 𝔣 _ h1 h2, hi]
  exact ⟨rfl, rfl⟩

lemma m1_eq (m : ℕ) (h1 : 1 ≤ m) : ((⟨m - 1, by omega⟩ : Fin (m)) : ℕ) + 1 = m := by
  simp; omega

lemma kext_Kof {χ : Fin G.D → Fin G.nV → Bool} (hA : 𝔣.Allowed) (hχ : Cons 𝔣 χ) :
    KExt 𝔣 (Kof χ) := by
  have hpin : ∀ (j : Fin G.D) (y : Fin G.nV) (b : Bool),
      ((j : ℕ) + 1, b) ∈ CopyData.pins 𝔣 y → χ j y = b :=
    fun j y b h => (hχ j).2 y b h
  have hpin' : ∀ (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ G.D) (y : Fin G.nV) (b : Bool),
      (m, b) ∈ CopyData.pins 𝔣 y → χ ⟨m - 1, by omega⟩ y = b := by
    intro m h1 h2 y b h
    apply hpin
    have : (((⟨m - 1, by omega⟩ : Fin G.D) : ℕ) + 1) = m := by simp; omega
    rw [this]; exact h
  refine ⟨fun i => ?_, fun v => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨he, hw⟩ := itemEdge_props 𝔣 i
    have t1 := task_port (G := G) i false
    have t2 := task_port (G := G) i true
    simp only [Bool.false_eq_true, if_false, if_true] at t1 t2
    have hjD : (𝔣.j i : ℕ) + 1 ≤ G.D := by have := (𝔣.j i).2; omega
    have d1 : G.dig (Kof χ (G.items.get i).1) ((𝔣.j i : ℕ) + 1) = 𝔣.b i := by
      rw [dig_Kof, ← t1, ← chi_anchor 𝔣 hχ]
      exact hpin _ _ _ (by rw [pins_port]; simp)
    have d2 : G.dig (Kof χ (G.items.get i).2) ((𝔣.j i : ℕ) + 1) = !𝔣.b i := by
      rw [dig_Kof, ← t2, ← chi_anchor 𝔣 hχ]
      exact hpin _ _ _ (by rw [pins_port]; simp)
    refine ⟨fd_some.2 ⟨⟨by omega, hjD⟩, by rw [d1, d2]; cases 𝔣.b i <;> simp, ?_⟩, d1⟩
    intro m' h1 h2
    have hD : m' ≤ G.D := by omega
    rw [dig_Kof' χ _ m' h1 hD, dig_Kof' χ _ m' h1 hD, ← t1, ← t2, ← chi_anchor 𝔣 hχ,
      ← chi_anchor 𝔣 hχ]
    have hmem : itemEdge i ∈ CopyData.gt 𝔣 Finset.univ
        (((⟨m' - 1, by omega⟩ : Fin G.D) : ℕ) + 1) := by
      simp only [CopyData.gt, Finset.mem_filter, Finset.mem_univ, true_and, hw]
      omega
    have := adj_ends hmem
    rw [he] at this
    exact (hχ _).1 _ _ this.reachable
  · cases hb : 𝔣.bdm v with
    | none =>
      show G.firstDiff _ _ = none
      rw [fd_none]
      intro m h1 h2
      rw [dig_Kof' χ v m h1 h2]
      symm
      apply hpin' m h1 h2
      rw [pins_anchor, hb]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, by simp only [Option.elim_none]; omega⟩, rfl⟩))))
    | some j0 =>
      show G.firstDiff _ _ = some ((j0 : ℕ) + 1)
      have hj0 : (j0 : ℕ) + 1 ≤ G.D := by have := j0.2; omega
      have k1 : G.dig (Kof χ v) ((j0 : ℕ) + 1) = true := by
        rw [dig_Kof]
        apply hpin
        rw [pins_anchor, hb]; simp
      refine fd_some.2 ⟨⟨by omega, hj0⟩, by rw [k1, (hA v).1 j0 hb]; simp, ?_⟩
      intro m h1 h2
      have hD : m ≤ G.D := by omega
      rw [dig_Kof' χ v m h1 hD]
      symm
      apply hpin' m h1 hD
      rw [pins_anchor, hb]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨h1, hD⟩, by simp only [Option.elim_some]; omega⟩, rfl⟩))))
  · cases hb : 𝔣.bdp v with
    | none =>
      show G.firstDiff _ _ = none
      rw [fd_none]
      intro m h1 h2
      rw [dig_Kof' χ v m h1 h2]
      symm
      apply hpin' m h1 h2
      rw [pins_anchor, hb]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, by simp only [Option.elim_none]; omega⟩, rfl⟩)))
    | some j0 =>
      show G.firstDiff _ _ = some ((j0 : ℕ) + 1)
      have hj0 : (j0 : ℕ) + 1 ≤ G.D := by have := j0.2; omega
      have k1 : G.dig (Kof χ v) ((j0 : ℕ) + 1) = false := by
        rw [dig_Kof]
        apply hpin
        rw [pins_anchor, hb]; simp
      refine fd_some.2 ⟨⟨by omega, hj0⟩, by rw [k1, (hA v).2 j0 hb]; simp, ?_⟩
      intro m h1 h2
      have hD : m ≤ G.D := by omega
      rw [dig_Kof' χ v m h1 hD]
      symm
      apply hpin' m h1 hD
      rw [pins_anchor, hb]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨h1, hD⟩, by simp only [Option.elim_some]; omega⟩, rfl⟩)))
  · intro m h1 h2
    have h1' : 1 ≤ m := by omega
    rw [dig_Kof' χ v m h1' h2]
    apply hpin' m h1' h2
    rw [pins_anchor]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩)

lemma le_of_kext (hαω : ∀ v, G.α v < 2 ^ G.D ∧ G.ω v < 2 ^ G.D) (hA : 𝔣.Allowed)
    {k : Fin G.n → ℕ} (hK : KExt 𝔣 k) (hKlt : ∀ v, k v < 2 ^ G.D) (v : Fin G.n) :
    G.α v ≤ k v ∧ k v ≤ G.ω v := by
  obtain ⟨ha, hw⟩ := hαω v
  obtain ⟨h1, h2, -⟩ := hK.2 v
  constructor
  · cases hb : 𝔣.bdm v with
    | none =>
      rw [hb] at h1
      have h1' : G.firstDiff (G.α v) (k v) = none := h1
      rw [fd_none_eq ha (hKlt v)] at h1'; exact h1'.le
    | some j0 =>
      rw [hb] at h1
      replace h1 : G.firstDiff (G.α v) (k v) = some ((j0 : ℕ) + 1) := h1
      exact (lt_of_fd ha (hKlt v) h1 ((hA v).1 j0 hb)).le
  · cases hb : 𝔣.bdp v with
    | none =>
      rw [hb] at h2
      have h2' : G.firstDiff (G.ω v) (k v) = none := h2
      rw [fd_none_eq hw (hKlt v)] at h2'; exact h2'.symm.le
    | some j0 =>
      rw [hb] at h2
      replace h2 : G.firstDiff (G.ω v) (k v) = some ((j0 : ℕ) + 1) := h2
      have hne := (fd_some.1 h2).2.1
      have k : G.dig (k v) ((j0 : ℕ) + 1) = false := by
        have := dig_ne_flip hne ((hA v).2 j0 hb); simpa using this
      rw [fd_symm] at h2
      exact (lt_of_fd (hKlt v) hw h2 k).le

omit 𝔣 in
/-- The key vectors: below `2^D`, with the tie digits of `ι`. -/
def keys (G : CopyData) : Finset (Fin G.n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (2 ^ G.D)).filter fun k =>
    ∀ v i, G.Dval + 1 ≤ i → i ≤ G.D → G.dig (k v) i = G.dig (G.ι v) i

omit 𝔣 in
lemma mem_keys {k : Fin G.n → ℕ} : k ∈ keys G ↔ (∀ v, k v < 2 ^ G.D) ∧
    ∀ v i, G.Dval + 1 ≤ i → i ≤ G.D → G.dig (k v) i = G.dig (G.ι v) i := by
  unfold keys
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range]

lemma kext_iff {k : Fin G.n → ℕ} (hαω : ∀ v, G.α v < 2 ^ G.D ∧ G.ω v < 2 ^ G.D)
    (hA : 𝔣.Allowed) (hk : k ∈ keys G) : G.Extends 𝔣 k ↔ KExt 𝔣 k := by
  constructor
  · intro h
    exact ⟨h.1, fun v => ⟨(h.2 v).2.2.1, (h.2 v).2.2.2, (mem_keys.1 hk).2 v⟩⟩
  · intro h
    exact ⟨h.1, fun v => ⟨(le_of_kext 𝔣 hαω hA h (mem_keys.1 hk).1 v).1,
      (le_of_kext 𝔣 hαω hA h (mem_keys.1 hk).1 v).2, (h.2 v).1, (h.2 v).2.1⟩⟩

/-- **The count of extensions** for a general copy graph. -/
theorem card_keys (hαω : ∀ v, G.α v < 2 ^ G.D ∧ G.ω v < 2 ^ G.D) (hA : 𝔣.Allowed) :
    ((keys G).filter (G.Extends 𝔣)).card =
      if CopyData.PinCons 𝔣 (CopyData.Tstar 𝔣) then 2 ^ CopyData.Fcount 𝔣 (CopyData.Tstar 𝔣)
      else 0 := by
  rw [← card_cons 𝔣, Fintype.card_subtype]
  apply Finset.card_bij (fun k _ => chiOf k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact fun j => chi_good 𝔣 hA ((kext_iff 𝔣 hαω hA hk.1).1 hk.2) j
  · intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_filter] at hk1 hk2
    funext v
    apply eq_of_digits ((mem_keys.1 hk1.1).1 v) ((mem_keys.1 hk2.1).1 v)
    intro m h1 h2
    have := congrFun (congrFun heq ⟨m - 1, by omega⟩) (G.anchor v)
    unfold chiOf at this
    rw [Enc8CopyGraph.CG.task_anchor] at this
    rwa [show (((⟨m - 1, by omega⟩ : Fin G.D) : ℕ) + 1) = m by simp; omega] at this
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hK := kext_Kof 𝔣 hA hχ
    have hk : Kof χ ∈ keys G := mem_keys.2 ⟨Kof_lt χ, fun v => (hK.2 v).2.2⟩
    refine ⟨Kof χ, Finset.mem_filter.2 ⟨hk, (kext_iff 𝔣 hαω hA hk).2 hK⟩, chiOf_Kof 𝔣 hχ⟩

end

end Enc8RecId

end G

end PaperII.Batch8
