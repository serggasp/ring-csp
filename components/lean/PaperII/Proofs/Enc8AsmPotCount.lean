/-
Paper II, Appendix A, Part G, `enc:assembly` (support): the numbers of candidate neighbours of each
level and the weighted degree bound of `Γ^pot(𝔟)`.
-/
import PaperII.Proofs.Enc8AsmPotNb

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8.G.Enc8AsmPot

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

variable (x) in
/-- The bound on the potential hosted ports of a task and a level. -/
def Ni (i : ℕ) : ℕ := 4 * tStd i * 2 ^ ((2 * (params x).lam + 1) * (2 * 4 ^ i))

lemma ball_card (hb : b ∈ extBranches (keyData x C) (params x)) (y : Fin (keyData x C).n) (i : ℕ) :
    (univ.filter fun z => (undir (G0 (params x) b)).edist y z ≤ 2 * 4 ^ i).card ≤
      2 ^ ((2 * (params x).lam + 1) * (2 * 4 ^ i)) := by
  have h := Enc8PayloadG.card_ball_le (N := x.Ngen) hb (2 * 4 ^ i) y
  refine le_trans (card_le_card fun z hz => ?_) h
  unfold ball
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  exact hz

lemma potTask_hosted {w : V6} (h2 : w.1 = 2) : potTask x C w = w.2.2.2.2.2 := by
  unfold potTask; rw [if_neg (by omega), if_neg (by omega)]

lemma card_Htask (hb : b ∈ extBranches (keyData x C) (params x)) (v i : ℕ) :
    ((Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧ potTask x C w = v).card ≤ Ni x i := by
  by_cases hv : v < (keyData x C).n
  · set v' : Fin (keyData x C).n := ⟨v, hv⟩
    set S := ((range 4 ×ˢ Icc 1 ((params x).t i)) ×ˢ
      (univ.filter fun y => (undir (G0 (params x) b)).edist v' y ≤ 2 * 4 ^ i)).image
        fun q : (ℕ × ℕ) × Fin (keyData x C).n => ((2, i, q.1.1, (q.2 : ℕ), q.1.2, v) : V6)
    have hsub : ((Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧ potTask x C w = v) ⊆ S := by
      intro w hw
      obtain ⟨hwV, h2, hi, ht⟩ := mem_filter.1 hw
      obtain ⟨y, z, hy, hz, hρ, hk1, hk2, hd⟩ := vpot_hosted hwV h2
      rw [potTask_hosted h2] at ht
      have hzv : z = v' := Fin.ext (by rw [← hz, ht])
      refine mem_image.2 ⟨((w.2.2.1, w.2.2.2.2.1), y), ?_, ?_⟩
      · simp only [mem_product, mem_range, mem_Icc, mem_filter, mem_univ, true_and]
        refine ⟨⟨hρ, hk1, hi ▸ hk2⟩, ?_⟩
        rw [SimpleGraph.edist_comm, ← hzv]; rw [hi] at hd; exact hd
      · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := w
        simp only at h2 hi hy ht ⊢
        rw [h2, hi, hy, ht]
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]
    unfold Ni
    have := ball_card hb v' i
    show 4 * tStd i * _ ≤ _
    exact Nat.mul_le_mul_left _ this
  · have : ((Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧ potTask x C w = v) = ∅ := by
      ext w
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hwV h2 _ ht
      obtain ⟨y, z, -, hz, -⟩ := vpot_hosted hwV h2
      rw [potTask_hosted h2, hz] at ht
      exact hv (ht ▸ z.2)
    rw [this]; exact Nat.zero_le _

lemma card_Hfam (hb : b ∈ extBranches (keyData x C) (params x)) (u : V6) (i : ℕ) :
    ((Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧
      (w.2.2.1 = u.2.2.1 ∧ w.2.2.2.1 = u.2.2.2.1 ∧ w.2.2.2.2.1 = u.2.2.2.2.1)).card ≤
      2 ^ ((2 * (params x).lam + 1) * (2 * 4 ^ i)) := by
  by_cases hv : u.2.2.2.1 < (keyData x C).n
  · set y0 : Fin (keyData x C).n := ⟨u.2.2.2.1, hv⟩
    set S := (univ.filter fun z => (undir (G0 (params x) b)).edist y0 z ≤ 2 * 4 ^ i).image
      fun z : Fin (keyData x C).n => ((2, i, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, (z : ℕ)) : V6)
    have hsub : ((Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧
        (w.2.2.1 = u.2.2.1 ∧ w.2.2.2.1 = u.2.2.2.1 ∧ w.2.2.2.2.1 = u.2.2.2.2.1)) ⊆ S := by
      intro w hw
      obtain ⟨hwV, h2, hi, e3, e4, e5⟩ := mem_filter.1 hw
      obtain ⟨y, z, hy, hz, -, -, -, hd⟩ := vpot_hosted hwV h2
      have hyv : y = y0 := Fin.ext (by rw [← hy, e4])
      refine mem_image.2 ⟨z, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [← hyv]; rw [hi] at hd; exact hd
      · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := w
        simp only at h2 hi e3 e4 e5 hz ⊢
        rw [h2, hi, e3, e4, e5, hz]
    exact (card_le_card hsub).trans (card_image_le.trans (ball_card hb y0 i))
  · have : ((Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧
        (w.2.2.1 = u.2.2.1 ∧ w.2.2.2.1 = u.2.2.2.1 ∧ w.2.2.2.2.1 = u.2.2.2.2.1)) = ∅ := by
      ext w
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hwV h2 _ _ e4 _
      obtain ⟨y, z, hy, -⟩ := vpot_hosted hwV h2
      exact hv (e4 ▸ hy ▸ y.2)
    rw [this]; exact Nat.zero_le _

lemma card_Hpart (hb : b ∈ extBranches (keyData x C) (params x)) (u : V6) (i : ℕ) :
    (Hpart b u i).card ≤ 2 * Ni x i + 1 := by
  set A := (Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧ potTask x C w = potTask x C u
  set F := (Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧
    (w.2.2.1 = u.2.2.1 ∧ w.2.2.2.1 = u.2.2.2.1 ∧ w.2.2.2.2.1 = u.2.2.2.2.1)
  have hsub : Hpart b u i ⊆ A ∪ {owner u} ∪ F := by
    intro w hw
    obtain ⟨hwV, h2, hi, h⟩ := mem_filter.1 hw
    rcases h with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hwV, h2, hi, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.2 h))
    · exact mem_union_right _ (mem_filter.2 ⟨hwV, h2, hi, h⟩)
  have h1 : A.card ≤ Ni x i :=
    (card_le_card fun w hw => mem_filter.2 (mem_filter.1 hw)).trans (card_Htask hb (potTask x C u) i)
  have h3 : F.card ≤ 2 ^ ((2 * (params x).lam + 1) * (2 * 4 ^ i)) :=
    (card_le_card fun w hw => mem_filter.2 (mem_filter.1 hw)).trans (card_Hfam hb u i)
  have h4 : 2 ^ ((2 * (params x).lam + 1) * (2 * 4 ^ i)) ≤ Ni x i := by
    unfold Ni
    have : 1 ≤ 4 * tStd i := by have : 1 ≤ tStd i := Nat.one_le_two_pow; omega
    exact Nat.le_mul_of_pos_left _ this
  have h5 : (A ∪ {owner u}).card ≤ A.card + 1 :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_singleton (owner u)).le _)
  have h6 := card_union_le (A ∪ {owner u}) F
  exact (card_le_card hsub).trans (by omega)

lemma sum_union_le' {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ A ∪ B, f a ≤ ∑ a ∈ A, f a + ∑ a ∈ B, f a := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have : 0 ≤ ∑ a ∈ A ∩ B, f a := sum_nonneg fun a _ => hf a
  linarith

lemma sum_biUnion_le' {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sum_union_le' _ _ f hf).trans (by linarith)

lemma card_light (u : V6) : (light x C u).card ≤ 7 := by
  unfold light
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  simp

lemma lam_pos' (x : RedInput) : 1 ≤ (params x).lam := by
  show 1 ≤ Nat.clog 2 (2 * ell x.Ngen)
  have : 1 ≤ ell x.Ngen := by unfold ell; exact Nat.clog_pos (by norm_num) (by omega)
  exact Nat.clog_pos (by norm_num) (by omega)

lemma Ni_num (i : ℕ) : (2 * Ni x i + 1) * 2 ^ (i + 3) ≤ 2 ^ (17 * (params x).lam * 4 ^ i) := by
  have hl := lam_pos' x
  set lm := (params x).lam
  set q := 4 ^ i
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
  have h2i : 2 ^ i ≤ q := Nat.pow_le_pow_left (by norm_num) i
  have hi : i ≤ q := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have hlq : q ≤ lm * q := Nat.le_mul_of_pos_left _ (by omega)
  have hN1 : 1 ≤ Ni x i := by
    unfold Ni
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) Nat.one_le_two_pow) Nat.one_le_two_pow
  have e : 4 * Ni x i * 2 ^ (i + 3) = 2 ^ ((2 ^ i + i + 1) + (2 * lm + 1) * (2 * q) + i + 7) := by
    unfold Ni tStd
    simp only [pow_add, pow_succ]; ring
  calc (2 * Ni x i + 1) * 2 ^ (i + 3) ≤ 4 * Ni x i * 2 ^ (i + 3) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = _ := e
    _ ≤ 2 ^ (17 * lm * q) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have e1 : (2 * lm + 1) * (2 * q) = 4 * (lm * q) + 2 * q := by ring
        have e2 : 17 * lm * q = 17 * (lm * q) := by ring
        rw [e1, e2]; omega

lemma potMass_pos (w : V6) : 1 ≤ potMass w := by
  unfold potMass; split_ifs
  · exact Nat.one_le_pow _ _ (by norm_num)
  · exact le_rfl

/-- Abstract weighted degree bound. -/
lemma wsum_abs {α : Type*} [DecidableEq α] (L : Finset α) (h : ℕ) (H : ℕ → Finset α)
    (m : α → ℕ) (hm1 : ∀ a, 1 ≤ m a) (hL : L.card ≤ 7)
    (hHm : ∀ i a, a ∈ H i → m a = 4 ^ i) (c : ℕ → ℕ) (hc : ∀ i, (H i).card ≤ c i)
    (X : ℝ) (hX : 28 ≤ X) (hcX : ∀ i, ((c i : ℕ) : ℝ) * 2 ^ (i + 3) ≤ X ^ (4 ^ i)) (D : ℕ) :
    ∑ w ∈ (L ∪ (range h).biUnion H).filter (fun w => m w ≤ D), X ^ (D - m w) ≤
      3 / 4 * X ^ D := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hf : ∀ w : α, (0 : ℝ) ≤ X ^ (D - m w) := fun w => by positivity
  rcases Nat.eq_zero_or_pos D with hD | hD
  · have : (L ∪ (range h).biUnion H).filter (fun w => m w ≤ D) = ∅ := by
      ext w; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _; have := hm1 w; omega
    rw [this, sum_empty]; positivity
  rw [filter_union, filter_biUnion]
  refine (sum_union_le' _ _ _ hf).trans ?_
  have hL' : ∑ w ∈ L.filter (fun w => m w ≤ D), X ^ (D - m w) ≤ 7 * X ^ (D - 1) := by
    calc _ ≤ ∑ w ∈ L, X ^ (D - 1) := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => hf w).trans ?_
          exact sum_le_sum fun w _ => pow_le_pow_right₀ hX1 (by have := hm1 w; omega)
      _ = L.card * X ^ (D - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 7 * X ^ (D - 1) := by
          gcongr
          exact_mod_cast hL
  have hH : ∀ i ∈ range h, ∑ w ∈ (H i).filter (fun w => m w ≤ D), X ^ (D - m w) ≤
      X ^ D * (1 / 2) ^ (i + 3) := by
    intro i _
    have hm : ∀ w ∈ (H i).filter (fun w => m w ≤ D), m w = 4 ^ i :=
      fun w hw => hHm i w (mem_filter.1 hw).1
    by_cases h4 : 4 ^ i ≤ D
    · rw [sum_congr rfl fun w hw => by rw [hm w hw], sum_const, nsmul_eq_mul]
      have hcd : (((H i).filter (fun w => m w ≤ D)).card : ℝ) ≤ c i := by
        exact_mod_cast (card_le_card (filter_subset _ _)).trans (hc i)
      have hXD : X ^ D = X ^ (4 ^ i) * X ^ (D - 4 ^ i) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℝ) ≤ X ^ (D - 4 ^ i) := by positivity
      rw [hXD]
      have e : X ^ (4 ^ i) * X ^ (D - 4 ^ i) * (1 / 2) ^ (i + 3) =
          (X ^ (4 ^ i) / 2 ^ (i + 3)) * X ^ (D - 4 ^ i) := by
        rw [one_div, inv_pow, div_eq_mul_inv]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hpos
      have h2 : (0 : ℝ) < 2 ^ (i + 3) := by positivity
      rw [le_div_iff₀ h2]
      calc (((H i).filter (fun w => m w ≤ D)).card : ℝ) * 2 ^ (i + 3) ≤ c i * 2 ^ (i + 3) := by
            gcongr
        _ ≤ _ := hcX i
    · have : (H i).filter (fun w => m w ≤ D) = ∅ := by
        ext w
        simp only [Finset.notMem_empty, iff_false]
        intro hw
        exact h4 (hm w hw ▸ (mem_filter.1 hw).2)
      rw [this, sum_empty]; positivity
  have hG : ∑ i ∈ range h, X ^ D * (1 / 2 : ℝ) ^ (i + 3) ≤ X ^ D / 4 := by
    have hg := sum_geometric_two_le h
    have e : ∑ i ∈ range h, X ^ D * (1 / 2 : ℝ) ^ (i + 3) =
        X ^ D / 8 * ∑ i ∈ range h, (1 / 2 : ℝ) ^ i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [pow_add]; ring
    rw [e]
    have : (0 : ℝ) ≤ X ^ D / 8 := by positivity
    nlinarith
  have hLD : 7 * X ^ (D - 1) ≤ X ^ D / 4 := by
    have e : X ^ D = X * X ^ (D - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e]
    have : (0 : ℝ) ≤ X ^ (D - 1) := by positivity
    nlinarith
  calc _ ≤ 7 * X ^ (D - 1) + ∑ i ∈ range h,
        ∑ w ∈ (H i).filter (fun w => m w ≤ D), X ^ (D - m w) :=
        add_le_add hL' (sum_biUnion_le' _ _ _ hf)
    _ ≤ 7 * X ^ (D - 1) + ∑ i ∈ range h, X ^ D * (1 / 2) ^ (i + 3) :=
        add_le_add le_rfl (sum_le_sum hH)
    _ ≤ 3 / 4 * X ^ D := by
        have : (0 : ℝ) ≤ X ^ D := by positivity
        linarith

lemma X28' (l : ℕ) (hl : 1 ≤ l) : (28 : ℝ) ≤ ((2 ^ (17 * l) : ℕ) : ℝ) := by
  have h1 : (2 : ℝ) ^ 17 ≤ (2 : ℝ) ^ (17 * l) := pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  have : (28 : ℝ) ≤ 2 ^ 17 := by norm_num
  linarith

lemma X28 (x : RedInput) : (28 : ℝ) ≤ ((2 ^ (17 * (params x).lam) : ℕ) : ℝ) :=
  X28' _ (lam_pos' x)

lemma cX' (l c i : ℕ) (h : c * 2 ^ (i + 3) ≤ 2 ^ (17 * l * 4 ^ i)) :
    ((c : ℕ) : ℝ) * 2 ^ (i + 3) ≤ (((2 ^ (17 * l) : ℕ) : ℝ)) ^ (4 ^ i) := by
  have h' : ((c * 2 ^ (i + 3) : ℕ) : ℝ) ≤ ((2 ^ (17 * l * 4 ^ i) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  rw [← pow_mul]; exact h'

lemma cX (i : ℕ) : (((2 * Ni x i + 1 : ℕ)) : ℝ) * 2 ^ (i + 3) ≤
    (((2 ^ (17 * (params x).lam) : ℕ) : ℝ)) ^ (4 ^ i) :=
  cX' _ _ i (Ni_num (x := x) i)

lemma hostMass {u : V6} (i : ℕ) (a : V6) (ha : a ∈ Hpart b u i) :
    potMass a = 4 ^ i := by
  obtain ⟨-, h2, hi, -⟩ := mem_filter.1 ha
  unfold potMass; rw [if_pos h2, hi]

/-- **The weighted degree bound.** -/
theorem wsum (hb : b ∈ extBranches (keyData x C) (params x)) (u : V6) (D : ℕ) :
    ∑ w ∈ (Nb b u).filter (fun w => potMass w ≤ D),
      ((2 ^ (17 * (params x).lam) : ℕ) : ℝ) ^ (D - potMass w) ≤
      3 / 4 * ((2 ^ (17 * (params x).lam) : ℕ) : ℝ) ^ D :=
  wsum_abs (light x C u) (params x).h (Hpart b u) potMass potMass_pos (card_light u)
    hostMass (fun i => 2 * Ni x i + 1) (card_Hpart hb u)
    _ (X28 x) cX D

end

end PaperII.Batch8.G.Enc8AsmPot
