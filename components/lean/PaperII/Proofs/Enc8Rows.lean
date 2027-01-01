/-
Paper II, Appendix A, Part G, `enc:rows`: the rows `𝒮_𝔟` chosen by the potential `Φ_rw`
(`G.RowsM`).
-/
import PaperII.Proofs.Enc8RecCount
import PaperII.Proofs.Enc8Blocks

namespace PaperII.Batch8

namespace G

namespace Enc8Rows

open Finset

open Classical

/-! ### Generic counting -/

section Generic

variable {α : Type} [Fintype α]

/-- The number of `c : Fin d → α` with an even number of coordinates in `Q`. -/
lemma two_mul_card_even (d : ℕ) (Q : α → Prop) :
    (2 * ((univ : Finset (Fin d → α)).filter fun c => Even (univ.filter fun j => Q (c j)).card).card : ℤ) =
      (Fintype.card α : ℤ) ^ d + ((Fintype.card α : ℤ) - 2 * (univ.filter Q).card) ^ d := by
  have h1 : ∑ c : Fin d → α, ∏ j, (if Q (c j) then (-1 : ℤ) else 1) =
      ((Fintype.card α : ℤ) - 2 * (univ.filter Q).card) ^ d := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) (a : α) => if Q a then (-1 : ℤ) else 1), prod_const,
      card_univ, Fintype.card_fin]
    congr 1
    rw [sum_ite, sum_const, sum_const]
    have := card_filter_add_card_filter_not (s := (univ : Finset α)) Q
    rw [card_univ] at this
    simp only [nsmul_eq_mul, mul_neg, mul_one]
    have e : ((univ.filter fun a => ¬ Q a).card : ℤ) = Fintype.card α - (univ.filter Q).card := by
      rw [← this]; push_cast; ring
    rw [e]; ring
  have h2 : ∀ c : Fin d → α, ∏ j, (if Q (c j) then (-1 : ℤ) else 1) =
      if Even (univ.filter fun j => Q (c j)).card then 1 else -1 := by
    intro c
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    split_ifs with h
    · exact h.neg_one_pow
    · exact (Nat.not_even_iff_odd.1 h).neg_one_pow
  simp only [h2] at h1
  rw [sum_ite, sum_const, sum_const] at h1
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin d → α)))
    fun c => Even (univ.filter fun j => Q (c j)).card
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
  simp only [nsmul_eq_mul, mul_neg, mul_one] at h1
  have e : (((univ : Finset (Fin d → α)).filter fun c => ¬ Even (univ.filter fun j => Q (c j)).card).card : ℤ) =
      (Fintype.card α : ℤ) ^ d - ((univ : Finset (Fin d → α)).filter fun c => Even (univ.filter fun j => Q (c j)).card).card := by
    have := congrArg (fun n : ℕ => (n : ℤ)) this
    push_cast at this; linarith
  rw [e] at h1
  linarith

/-- The parity of a sum is the parity of the number of odd terms. -/
lemma even_sum_iff {β : Type} (F : Finset β) (f : β → ℕ) :
    Even (∑ p ∈ F, f p) ↔ Even (F.filter fun p => Odd (f p)).card := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [sum_insert ha, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun h' => ha (mem_filter.1 h').1), Nat.even_add, ih,
        Nat.even_add_one]
      simp only [Nat.not_even_iff_odd.symm] at h
      tauto
    · rw [Nat.even_add, ih]
      simp only [Nat.not_odd_iff_even] at h
      tauto

/-- `2(M-W)^d ≤ M^d` when `k ≤ W ≤ M` and `dk ≥ M`. -/
lemma two_pow_le (M W k d : ℕ) (hk : 1 ≤ k) (hkW : k ≤ W) (hWM : W ≤ M) (hd : M ≤ d * k) :
    2 * (M - W) ^ d ≤ M ^ d := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have key : ((M - W : ℕ) : ℝ) ^ d ≤ (M : ℝ) ^ d * Real.exp (-1) := by
    have h1 : ((M - W : ℕ) : ℝ) ≤ M * Real.exp (-(k : ℝ) / M) := by
      have := Real.add_one_le_exp (-(k : ℝ) / M)
      have h2 : ((M - W : ℕ) : ℝ) ≤ M * (-(k : ℝ) / M + 1) := by
        rw [mul_add, mul_div_assoc', mul_comm (M : ℝ) (-(k : ℝ)), mul_div_assoc, div_self hM.ne']
        push_cast [hWM]
        have : (k : ℝ) ≤ W := by exact_mod_cast hkW
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left this hM.le)
    calc ((M - W : ℕ) : ℝ) ^ d ≤ (M * Real.exp (-(k : ℝ) / M)) ^ d :=
          pow_le_pow_left₀ (by positivity) h1 d
      _ = (M : ℝ) ^ d * Real.exp (-(d * k : ℝ) / M) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ (M : ℝ) ^ d * Real.exp (-1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.2
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hM, one_mul]
          exact_mod_cast hd
  have he : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have : (2 * (M - W) ^ d : ℕ) ≤ (M ^ d : ℝ) := by
    push_cast
    have := mul_le_mul_of_nonneg_left he.le (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ d)
    linarith
  exact_mod_cast this

/-- `(1 + 2/k)^k ≤ 8`. -/
lemma one_add_pow_le (k : ℕ) (hk : 1 ≤ k) : (1 + 2 / (k : ℚ)) ^ k ≤ 8 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h : ((1 + 2 / (k : ℚ)) ^ k : ℚ) = ((1 + 2 / (k : ℝ)) ^ k : ℝ) := by push_cast; rfl
  have h2 : ((1 + 2 / (k : ℝ)) ^ k : ℝ) ≤ 8 := by
    calc (1 + 2 / (k : ℝ)) ^ k ≤ Real.exp (2 / k) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          have := Real.add_one_le_exp (2 / (k : ℝ)); linarith
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 8 := by
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [this]
          have := Real.exp_one_lt_d9
          have := Real.exp_pos 1
          nlinarith
  exact_mod_cast (h ▸ h2 : _)

end Generic

/-! ### Positions and candidates -/

section Cands

variable {K : KeyData} {P : GParams} (b : ExtBranch K)

lemma posList_perm : (posList (P := P) b).Perm (G0 P b).toList := List.mergeSort_perm _ _

lemma posList_length : (posList (P := P) b).length = M0 P b := by
  rw [(posList_perm b).length_eq, length_toList]; rfl

lemma posList_nodup : (posList (P := P) b).Nodup := (posList_perm b).nodup_iff.2 (nodup_toList _)

/-- The `i`-th position of `posList`. -/
noncomputable def pos (i : Fin (M0 P b)) : Fin K.n × Fin K.n :=
  (posList (P := P) b)[i.1]'(by rw [posList_length]; exact i.2)

variable {b}

lemma pos_mem (i : Fin (M0 P b)) : pos b i ∈ G0 P b := by
  have : pos b i ∈ posList (P := P) b := List.getElem_mem _
  rw [(posList_perm b).mem_iff, mem_toList] at this
  exact this

lemma pos_inj : Function.Injective (pos (P := P) b) := by
  intro i j h
  exact Fin.ext ((posList_nodup b).getElem_inj_iff.1 h)

lemma pos_surj {p : Fin K.n × Fin K.n} (hp : p ∈ G0 P b) : ∃ i, pos (P := P) b i = p := by
  rw [← mem_toList, ← (posList_perm b).mem_iff, List.mem_iff_getElem] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨⟨i, by rwa [posList_length] at hi⟩, rfl⟩

lemma getElem?_iff (i : Fin (M0 P b)) (p : Fin K.n × Fin K.n) :
    (posList (P := P) b)[i.1]? = some p ↔ pos b i = p := by
  rw [List.getElem?_eq_getElem (by rw [posList_length]; exact i.2), Option.some_inj]; rfl

/-- The number of pairs of `c` naming `p` with coefficient `1`. -/
noncomputable def cnt (c : Cand (P := P) b) (p : Fin K.n × Fin K.n) : ℕ :=
  (univ.filter fun j => pos b (c j).1 = p ∧ (c j).2 = true).card

lemma mem_candRow (c : Cand (P := P) b) (p : Fin K.n × Fin K.n) :
    p ∈ candRow (P := P) b c ↔ p ∈ G0 P b ∧ Odd (cnt c p) := by
  unfold candRow cnt
  simp only [mem_filter, getElem?_iff]

lemma candRow_sub (c : Cand (P := P) b) : candRow (P := P) b c ⊆ G0 P b :=
  fun p hp => ((mem_candRow c p).1 hp).1

lemma card_candRow (c : Cand (P := P) b) : (candRow (P := P) b c).card ≤ dc (P := P) b := by
  have : candRow (P := P) b c ⊆ univ.image fun j => pos b (c j).1 := by
    intro p hp
    obtain ⟨-, hodd⟩ := (mem_candRow c p).1 hp
    obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero (fun h => by simp [h] at hodd) : 0 < cnt c p)
    exact mem_image.2 ⟨j, mem_univ _, ((mem_filter.1 hj).2).1⟩
  exact (card_le_card this).trans (card_image_le.trans (by simp))

/-- The coordinate predicate of `𝔯`. -/
def Qr (r : ORec K P) (a : Fin (M0 P b) × Bool) : Prop := a.2 = true ∧ ZFail b r (pos b a.1)

lemma card_Qr (r : ORec K P) : (univ.filter (Qr (b := b) r)).card = zcount b r := by
  unfold zcount
  refine card_bij (fun a _ => pos b a.1) ?_ ?_ ?_
  · intro a ha
    exact mem_filter.2 ⟨pos_mem _, ((mem_filter.1 ha).2).2⟩
  · rintro ⟨i, x⟩ hi ⟨j, y⟩ hj h
    have hx := ((mem_filter.1 hi).2).1
    have hy := ((mem_filter.1 hj).2).1
    simp only at hx hy h
    rw [pos_inj h, hx, hy]
  · intro p hp
    obtain ⟨hp, hz⟩ := mem_filter.1 hp
    obtain ⟨i, rfl⟩ := pos_surj hp
    exact ⟨(i, true), mem_filter.2 ⟨mem_univ _, rfl, hz⟩, rfl⟩

lemma passes_iff (r : ORec K P) (c : Cand (P := P) b) :
    Passes b r (candRow (P := P) b c) ↔ Even (univ.filter fun j => Qr (b := b) r (c j)).card := by
  have h1 : ∑ p ∈ candRow (P := P) b c, zbit b r p =
      ((G0 P b).filter fun p => ZFail b r p ∧ Odd (cnt c p)).card := by
    unfold zbit
    rw [sum_boole, Nat.cast_id]
    apply congrArg Finset.card
    ext p
    simp only [mem_filter, mem_candRow]
    tauto
  have h2 : (univ.filter fun j => Qr (b := b) r (c j)).card =
      ∑ p ∈ (G0 P b).filter (fun p => ZFail b r p), cnt c p := by
    rw [card_eq_sum_card_fiberwise (f := fun j => pos b (c j).1)]
    · refine sum_congr rfl fun p hp => ?_
      unfold cnt
      apply congrArg Finset.card
      ext j
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [mem_univ, true_and, Qr]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨h1, h2 ▸ (mem_filter.1 hp).2⟩, h2⟩
    · intro j hj
      rw [Finset.mem_coe, mem_filter] at hj
      rw [Finset.mem_coe]
      simp only [mem_univ, true_and, Qr] at hj
      obtain ⟨h1, h2⟩ := hj
      exact mem_filter.2 ⟨pos_mem _, h2⟩
  unfold Passes
  rw [h1, h2, even_sum_iff, filter_filter]

lemma zcount_le (r : ORec K P) : zcount b r ≤ M0 P b := card_filter_le _ _

lemma dc_mul (hk : 1 ≤ P.kstar) : M0 P b ≤ dc (P := P) b * P.kstar ∧
    dc (P := P) b * P.kstar ≤ M0 P b + P.kstar - 1 := by
  unfold dc
  have h1 := Nat.div_add_mod (M0 P b + P.kstar - 1) P.kstar
  have h2 := Nat.mod_lt (M0 P b + P.kstar - 1) (show P.kstar > 0 by omega)
  rw [mul_comm] at h1
  generalize (M0 P b + P.kstar - 1) / P.kstar * P.kstar = m at h1 ⊢
  omega

lemma card_cand : Fintype.card (Cand (P := P) b) = (2 * M0 P b) ^ dc (P := P) b := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring_nf

/-- A record with `|z(𝔯)| ≥ k_*` passes at most `3/4` of the candidate rows. -/
lemma pass_count (r : ORec K P) (hk : 1 ≤ P.kstar) (hW : P.kstar ≤ zcount b r) :
    4 * ((univ : Finset (Cand (P := P) b)).filter fun c => Passes b r (candRow (P := P) b c)).card ≤
      3 * (2 * M0 P b) ^ dc (P := P) b := by
  have e : ((univ : Finset (Cand (P := P) b)).filter fun c => Passes b r (candRow (P := P) b c)) =
      (univ : Finset (Cand (P := P) b)).filter fun c =>
        Even (univ.filter fun j => Qr (b := b) r (c j)).card := by
    ext c; simp only [mem_filter, mem_univ, true_and, passes_iff]
  rw [e]
  have h := two_mul_card_even (α := Fin (M0 P b) × Bool) (dc (P := P) b) (Qr (b := b) r)
  rw [card_Qr] at h
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  push_cast at h
  have hWM := zcount_le (b := b) r
  have h2 := two_pow_le (M0 P b) (zcount b r) P.kstar (dc (P := P) b) hk hW hWM (dc_mul hk).1
  have h3 : ((2 * (M0 P b - zcount b r) ^ dc (P := P) b : ℕ) : ℤ) ≤ ((M0 P b ^ dc (P := P) b : ℕ) : ℤ) := by
    exact_mod_cast h2
  push_cast [hWM] at h3
  have h4 : ((M0 P b : ℤ) * 2 - 2 * zcount b r) ^ dc (P := P) b =
      2 ^ dc (P := P) b * ((M0 P b : ℤ) - zcount b r) ^ dc (P := P) b := by
    rw [← mul_pow]; ring_nf
  rw [h4] at h
  have h5 : (0 : ℤ) ≤ 2 ^ dc (P := P) b := by positivity
  have h6 := mul_le_mul_of_nonneg_left h3 h5
  have : ((4 * ((univ : Finset (Cand (P := P) b)).filter fun c =>
      Even (univ.filter fun j => Qr (b := b) r (c j)).card).card : ℕ) : ℤ) ≤
      ((3 * (2 * M0 P b) ^ dc (P := P) b : ℕ) : ℤ) := by
    push_cast
    rw [mul_pow]
    have e2 : ((M0 P b : ℤ) * 2) ^ dc (P := P) b = 2 ^ dc (P := P) b * (M0 P b : ℤ) ^ dc (P := P) b := by ring
    rw [e2] at h
    nlinarith
  exact_mod_cast this

/-- A position lies in at most `1/k_*` of the candidate rows. -/
lemma in_count (p : Fin K.n × Fin K.n) (hk : 1 ≤ P.kstar) (hM : P.kstar ≤ M0 P b) :
    P.kstar * ((univ : Finset (Cand (P := P) b)).filter fun c => p ∈ candRow (P := P) b c).card ≤
      (2 * M0 P b) ^ dc (P := P) b := by
  by_cases hp : p ∈ G0 P b
  · obtain ⟨i0, rfl⟩ := pos_surj hp
    have hsub : ((univ : Finset (Cand (P := P) b)).filter fun c => pos b i0 ∈ candRow (P := P) b c) ⊆
        univ.biUnion fun j => (univ : Finset (Cand (P := P) b)).filter fun c => c j = (i0, true) := by
      intro c hc
      obtain ⟨-, hodd⟩ := (mem_candRow c _).1 (mem_filter.1 hc).2
      obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero (fun h => by simp [h] at hodd) :
        0 < cnt c (pos b i0))
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hj
      refine mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [← pos_inj h1, ← h2]
    have hcard : ∀ j : Fin (dc (P := P) b), ((univ : Finset (Cand (P := P) b)).filter
        fun c => c j = (i0, true)).card = (2 * M0 P b) ^ (dc (P := P) b - 1) := by
      intro j
      have := Fintype.card_filter_piFinset_const (univ : Finset (Fin (M0 P b) × Bool)) j (i0, true)
      rw [Fintype.piFinset_univ] at this
      rw [this, ite_eq_left (mem_univ _), card_univ, Fintype.card_fin]
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring_nf
    have h1 := (card_le_card hsub).trans card_biUnion_le
    rw [sum_congr rfl fun j _ => hcard j, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    obtain ⟨hd1, hd2⟩ := dc_mul (b := b) hk
    have hd : 1 ≤ dc (P := P) b := by
      by_contra h; push Not at h
      have : dc (P := P) b = 0 := by omega
      rw [this] at hd1; omega
    have hkd : P.kstar * dc (P := P) b ≤ 2 * M0 P b := by rw [mul_comm]; omega
    calc P.kstar * _ ≤ P.kstar * (dc (P := P) b * (2 * M0 P b) ^ (dc (P := P) b - 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = (P.kstar * dc (P := P) b) * (2 * M0 P b) ^ (dc (P := P) b - 1) := by ring
      _ ≤ (2 * M0 P b) * (2 * M0 P b) ^ (dc (P := P) b - 1) := Nat.mul_le_mul_right _ hkd
      _ = (2 * M0 P b) ^ dc (P := P) b := by
          rw [← pow_succ']; congr 1; omega
  · have : ((univ : Finset (Cand (P := P) b)).filter fun c => p ∈ candRow (P := P) b c) = ∅ := by
      ext c; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hp (candRow_sub c h)
    rw [this]; simp

end Cands

/-! ### The potential -/

section Potential

variable {K : KeyData} {P : GParams} {b : ExtBranch K}

variable (b) in
/-- `Φ_rw(𝒮)`. -/
noncomputable def Phi (S : List (Row K)) : ℚ :=
  (4 / 3 : ℚ) ^ S.length * (trialCount (P := P) b S : ℚ) / 2 ^ Hb (P := P) b +
    (∑ p ∈ G0 P b, (2 : ℚ) ^ load S p) / ((M0 P b : ℚ) * (1 + 2 / (P.kstar : ℚ)) ^ S.length)

lemma phiRw_eq (S : List (Row K)) (ς : Row K) : phiRw (P := P) b S ς = Phi (P := P) b (S ++ [ς]) := by
  simp only [phiRw, Phi, List.length_append, List.length_singleton]

lemma trialCount_append (S : List (Row K)) (ς : Row K) :
    trialCount (P := P) b (S ++ [ς]) = ∑ r ∈ (recs (P := P) b).filter (fun r => ∀ ς ∈ S, Passes b r ς),
      if Passes b r ς then (zcount b r).choose P.kstar else 0 := by
  unfold trialCount
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  simp only [List.forall_mem_append, List.forall_mem_singleton]
  split_ifs <;> tauto

lemma load_append (S : List (Row K)) (ς : Row K) (p : Fin K.n × Fin K.n) :
    load (S ++ [ς]) p = load S p + if p ∈ ς then 1 else 0 := by
  unfold load
  rw [List.countP_append, List.countP_singleton]
  simp

lemma mean_trial (S : List (Row K)) (hk : 1 ≤ P.kstar) :
    4 * ∑ c : Cand (P := P) b, trialCount (P := P) b (S ++ [candRow (P := P) b c]) ≤
      3 * (2 * M0 P b) ^ dc (P := P) b * trialCount (P := P) b S := by
  simp only [trialCount_append]
  rw [sum_comm, mul_sum, trialCount, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  by_cases hW : P.kstar ≤ zcount b r
  · have := pass_count r hk hW
    calc 4 * (_ * (zcount b r).choose P.kstar) = (4 * _) * (zcount b r).choose P.kstar := by ring
      _ ≤ (3 * (2 * M0 P b) ^ dc (P := P) b) * (zcount b r).choose P.kstar :=
          Nat.mul_le_mul_right _ this
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma mean_load (S : List (Row K)) (p : Fin K.n × Fin K.n) (hk : 1 ≤ P.kstar) (hM : P.kstar ≤ M0 P b) :
    ∑ c : Cand (P := P) b, (2 : ℚ) ^ load (S ++ [candRow (P := P) b c]) p ≤
      ((2 * M0 P b) ^ dc (P := P) b : ℚ) * (1 + 1 / P.kstar) * 2 ^ load S p := by
  have e : ∀ c : Cand (P := P) b, (2 : ℚ) ^ load (S ++ [candRow (P := P) b c]) p =
      2 ^ load S p + if p ∈ candRow (P := P) b c then (2 : ℚ) ^ load S p else 0 := by
    intro c; rw [load_append]; split_ifs <;> ring
  simp only [e]
  rw [sum_add_distrib, sum_const, ← sum_filter, sum_const, card_univ, card_cand]
  have h := in_count (b := b) p hk hM
  have hkQ : (0 : ℚ) < P.kstar := by exact_mod_cast hk
  have h' : ((univ : Finset (Cand (P := P) b)).filter fun c => p ∈ candRow (P := P) b c).card ≤
      ((2 * M0 P b) ^ dc (P := P) b : ℚ) / P.kstar := by
    rw [le_div_iff₀ hkQ]; rw [mul_comm]; exact_mod_cast h
  simp only [nsmul_eq_mul]
  have h2 : (0 : ℚ) ≤ 2 ^ load S p := by positivity
  push_cast at h' ⊢
  have := mul_le_mul_of_nonneg_right h' h2
  rw [mul_add, mul_one, add_mul]
  have e2 : ((2 * (M0 P b : ℚ)) ^ dc (P := P) b * (1 / P.kstar)) * 2 ^ load S p =
      (2 * (M0 P b : ℚ)) ^ dc (P := P) b / P.kstar * 2 ^ load S p := by ring
  linarith

lemma mean_phi (S : List (Row K)) (hk : 1 ≤ P.kstar) (hM : P.kstar ≤ M0 P b) :
    ∑ c : Cand (P := P) b, Phi (P := P) b (S ++ [candRow (P := P) b c]) ≤
      ((2 * M0 P b) ^ dc (P := P) b : ℚ) * Phi (P := P) b S := by
  set T : ℚ := ((2 * M0 P b) ^ dc (P := P) b : ℚ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hkQ : (1 : ℚ) ≤ P.kstar := by exact_mod_cast hk
  have hMQ : (0 : ℚ) < M0 P b := by exact_mod_cast (show 0 < M0 P b by omega)
  set n := S.length
  set q : ℚ := 1 + 2 / (P.kstar : ℚ) with hq
  have hq1 : 1 ≤ q := by rw [hq]; have : (0 : ℚ) ≤ 2 / P.kstar := by positivity
                         linarith
  have hqp : 0 < q := by linarith
  unfold Phi
  simp only [List.length_append, List.length_singleton]
  rw [sum_add_distrib]
  -- the trial term
  have h1 : ∑ c : Cand (P := P) b, (4 / 3 : ℚ) ^ (n + 1) *
      (trialCount (P := P) b (S ++ [candRow (P := P) b c]) : ℚ) / 2 ^ Hb (P := P) b ≤
      T * ((4 / 3 : ℚ) ^ n * (trialCount (P := P) b S : ℚ) / 2 ^ Hb (P := P) b) := by
    rw [← sum_div, ← mul_sum]
    have hm := mean_trial (b := b) S hk
    have hm' : (4 : ℚ) * ∑ c : Cand (P := P) b, (trialCount (P := P) b (S ++ [candRow (P := P) b c]) : ℚ) ≤
        3 * T * trialCount (P := P) b S := by rw [hT]; exact_mod_cast hm
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    have h43 : (0 : ℚ) ≤ (4 / 3) ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hm' h43
    calc (4 / 3 : ℚ) ^ (n + 1) * ∑ c : Cand (P := P) b,
          (trialCount (P := P) b (S ++ [candRow (P := P) b c]) : ℚ) =
          (4 / 3) ^ n * (4 * ∑ c : Cand (P := P) b,
            (trialCount (P := P) b (S ++ [candRow (P := P) b c]) : ℚ)) / 3 := by ring
      _ ≤ (4 / 3) ^ n * (3 * T * trialCount (P := P) b S) / 3 := by gcongr
      _ = T * ((4 / 3) ^ n * trialCount (P := P) b S) := by ring
  -- the load term
  have h2 : ∑ c : Cand (P := P) b, (∑ p ∈ G0 P b, (2 : ℚ) ^ load (S ++ [candRow (P := P) b c]) p) /
      ((M0 P b : ℚ) * q ^ (n + 1)) ≤
      T * ((∑ p ∈ G0 P b, (2 : ℚ) ^ load S p) / ((M0 P b : ℚ) * q ^ n)) := by
    rw [← sum_div, sum_comm]
    have hs : ∑ p ∈ G0 P b, ∑ c : Cand (P := P) b, (2 : ℚ) ^ load (S ++ [candRow (P := P) b c]) p ≤
        ∑ p ∈ G0 P b, T * (1 + 1 / P.kstar) * 2 ^ load S p :=
      sum_le_sum fun p _ => mean_load S p hk hM
    rw [← mul_sum] at hs
    have hden : (0 : ℚ) < (M0 P b : ℚ) * q ^ (n + 1) := by positivity
    rw [div_le_iff₀ hden]
    refine hs.trans ?_
    have hS0 : (0 : ℚ) ≤ ∑ p ∈ G0 P b, (2 : ℚ) ^ load S p := by positivity
    have hle : 1 + 1 / (P.kstar : ℚ) ≤ q := by
      rw [hq]; have : 1 / (P.kstar : ℚ) ≤ 2 / P.kstar := by gcongr; norm_num
      linarith
    have e : T * ((∑ p ∈ G0 P b, (2 : ℚ) ^ load S p) / ((M0 P b : ℚ) * q ^ n)) *
        ((M0 P b : ℚ) * q ^ (n + 1)) = T * q * ∑ p ∈ G0 P b, (2 : ℚ) ^ load S p := by
      field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hle hT0
    exact mul_le_mul_of_nonneg_right this hS0
  rw [mul_add]
  exact add_le_add h1 h2

lemma step (S : List (Row K)) (hk : 1 ≤ P.kstar) (hM : P.kstar ≤ M0 P b) :
    ∃ c, rowStep (P := P) b S = S ++ [candRow (P := P) b c] ∧
      Phi (P := P) b (rowStep (P := P) b S) ≤ Phi (P := P) b S := by
  have hM0 : 0 < M0 P b := by omega
  set f : Cand (P := P) b → ℚ := fun c => phiRw (P := P) b S (candRow (P := P) b c) with hf
  cases h : ((univ : Finset (Cand (P := P) b)).toList.argmin f) with
  | none =>
    exfalso
    have := List.argmin_eq_none.1 h
    have hm : (fun _ => ((⟨0, hM0⟩ : Fin (M0 P b)), true) : Cand (P := P) b) ∈
        (univ : Finset (Cand (P := P) b)).toList := mem_toList.2 (mem_univ _)
    rw [this] at hm; simp at hm
  | some c =>
    have hr : rowStep (P := P) b S = S ++ [candRow (P := P) b c] := by
      simp only [rowStep, ← hf, h]
    refine ⟨c, hr, ?_⟩
    rw [hr]
    have hmin : ∀ c', f c ≤ f c' := fun c' =>
      List.le_of_mem_argmin (mem_toList.2 (mem_univ c')) h
    have hs : ∑ _c' : Cand (P := P) b, f c ≤ ∑ c' : Cand (P := P) b, f c' :=
      sum_le_sum fun c' _ => hmin c'
    rw [sum_const, card_univ, card_cand, nsmul_eq_mul] at hs
    simp only [hf, phiRw_eq] at hs
    have hm := mean_phi (b := b) S hk hM
    have hT : (0 : ℚ) < ((2 * M0 P b) ^ dc (P := P) b : ℕ) := by
      exact_mod_cast pow_pos (by omega) _
    have := hs.trans hm
    push_cast at this hT
    exact le_of_mul_le_mul_left this hT

/-- The `j`-th set of rows of the procedure. -/
noncomputable def Sj (b : ExtBranch K) (j : ℕ) : List (Row K) := (rowStep (P := P) b)^[j] []

lemma iter (hk : 1 ≤ P.kstar) (hM : P.kstar ≤ M0 P b) : ∀ j, (Sj (P := P) b j).length = j ∧
    Phi (P := P) b (Sj (P := P) b j) ≤ Phi (P := P) b [] ∧ ∀ ς ∈ Sj (P := P) b j, ∃ c, ς = candRow (P := P) b c
  | 0 => by simp [Sj]
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := iter hk hM j
    obtain ⟨c, hc, hle⟩ := step (b := b) (Sj (P := P) b j) hk hM
    have e : Sj (P := P) b (j + 1) = rowStep (P := P) b (Sj (P := P) b j) := by
      simp only [Sj, Function.iterate_succ_apply']
    rw [e]
    refine ⟨by rw [hc]; simp [h1], hle.trans h2, ?_⟩
    rw [hc]
    intro ς hς
    rcases List.mem_append.1 hς with h | h
    · exact h3 ς h
    · exact ⟨c, List.mem_singleton.1 h⟩

lemma trial_nil_le (hb : b ∈ extBranches K P) (ht : ∀ i, 1 ≤ P.t i) :
    trialCount (P := P) b [] ≤ 2 ^ Hb (P := P) b := by
  unfold trialCount
  have e : (recs (P := P) b).filter (fun r => ∀ ς ∈ ([] : List (Row K)), Passes b r ς) = recs (P := P) b := by
    ext r; simp
  rw [e]
  have h1 : ∀ r ∈ recs (P := P) b, (zcount b r).choose P.kstar ≤ (M0 P b + 1) ^ P.kstar := fun r _ =>
    (Nat.choose_le_choose _ (zcount_le r)).trans ((Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (by omega) _))
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, smul_eq_mul, Hb, pow_add]
  refine Nat.mul_le_mul ((Enc8RecCount.card_recs hb ht).trans (Nat.pow_le_pow_right (by norm_num) ?_))
    (Enc8RecCount.pow_le_two_pow_clog _ _)
  unfold Hrec; omega

lemma phi_nil (hb : b ∈ extBranches K P) (ht : ∀ i, 1 ≤ P.t i) (hM : 1 ≤ M0 P b) :
    Phi (P := P) b [] ≤ 2 := by
  unfold Phi
  simp only [List.length_nil, pow_zero, one_mul, mul_one, load, List.countP_nil, sum_const]
  have hMQ : (0 : ℚ) < M0 P b := by exact_mod_cast hM
  have h1 : ((G0 P b).card • (1 : ℚ)) / (M0 P b : ℚ) = 1 := by
    rw [nsmul_eq_mul, mul_one]; exact div_self hMQ.ne'
  rw [h1]
  have h2 : (trialCount (P := P) b [] : ℚ) ≤ 2 ^ Hb (P := P) b := by exact_mod_cast trial_nil_le hb ht
  have h3 : (trialCount (P := P) b [] : ℚ) / 2 ^ Hb (P := P) b ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h2
  linarith

end Potential

/-! ### Conclusions (a)-(c) -/

lemma load_le_of (L M j k : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (h : (2 : ℚ) ^ L ≤ 2 * M * (1 + 2 / (k : ℚ)) ^ j) : L ≤ 1 + Nat.clog 2 M + 3 * j / k := by
  set c := Nat.clog 2 M
  have hM2 : (M : ℚ) ≤ 2 ^ c := by exact_mod_cast Nat.le_pow_clog (by norm_num) M
  have h8 := one_add_pow_le k hk
  have hq : (0 : ℚ) ≤ 1 + 2 / (k : ℚ) := by positivity
  have h1 : ((2 : ℚ) ^ L) ^ k ≤ (2 * 2 ^ c) ^ k * 8 ^ j := by
    calc ((2 : ℚ) ^ L) ^ k ≤ (2 * M * (1 + 2 / (k : ℚ)) ^ j) ^ k :=
          pow_le_pow_left₀ (by positivity) h k
      _ = (2 * M) ^ k * ((1 + 2 / (k : ℚ)) ^ k) ^ j := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j]
      _ ≤ (2 * 2 ^ c) ^ k * 8 ^ j := by
          gcongr
  have h2 : (2 : ℚ) ^ (L * k) ≤ 2 ^ ((1 + c) * k + 3 * j) := by
    have e1 : ((2 : ℚ) ^ L) ^ k = 2 ^ (L * k) := by rw [← pow_mul]
    have e2 : (2 * (2 : ℚ) ^ c) ^ k * 8 ^ j = 2 ^ ((1 + c) * k + 3 * j) := by
      rw [pow_add, pow_mul, pow_mul, pow_add, pow_one]; norm_num
    rw [← e1, ← e2]; exact h1
  have h3 : L * k ≤ (1 + c) * k + 3 * j :=
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).1 h2
  have h4 : (L - (1 + c)) * k ≤ 3 * j := by rw [Nat.sub_mul]; omega
  have h5 : L - (1 + c) ≤ 3 * j / k := (Nat.le_div_iff_mul_le (by omega)).2 h4
  omega

section Concl

variable {K : KeyData} {P : GParams} {b : ExtBranch K}

lemma load_Sj (hb : b ∈ extBranches K P) (ht : ∀ i, 1 ≤ P.t i) (hk : 1 ≤ P.kstar)
    (hM : P.kstar ≤ M0 P b) (j : ℕ) (p : Fin K.n × Fin K.n) :
    load (Sj (P := P) b j) p ≤ 1 + Nat.clog 2 (M0 P b) + 3 * j / P.kstar := by
  obtain ⟨h1, h2, h3⟩ := iter (b := b) hk hM j
  by_cases hp : p ∈ G0 P b
  · apply load_le_of _ _ _ _ hk (by omega)
    have hphi := h2.trans (phi_nil hb ht (by omega))
    unfold Phi at hphi
    rw [h1] at hphi
    have hMQ : (0 : ℚ) < M0 P b := by exact_mod_cast (show 0 < M0 P b by omega)
    have hden : (0 : ℚ) < (M0 P b : ℚ) * (1 + 2 / (P.kstar : ℚ)) ^ j := by positivity
    have hA : (0 : ℚ) ≤ (4 / 3 : ℚ) ^ j * (trialCount (P := P) b (Sj (P := P) b j) : ℚ) /
        2 ^ Hb (P := P) b := by positivity
    have hB : (2 : ℚ) ^ load (Sj (P := P) b j) p ≤ ∑ q ∈ G0 P b, (2 : ℚ) ^ load (Sj (P := P) b j) q :=
      single_le_sum (f := fun q => (2 : ℚ) ^ load (Sj (P := P) b j) q) (fun _ _ => by positivity) hp
    have hC : (∑ q ∈ G0 P b, (2 : ℚ) ^ load (Sj (P := P) b j) q) /
        ((M0 P b : ℚ) * (1 + 2 / (P.kstar : ℚ)) ^ j) ≤ 2 := by linarith
    rw [div_le_iff₀ hden] at hC
    linarith
  · have : load (Sj (P := P) b j) p = 0 := by
      unfold load
      rw [List.countP_eq_zero]
      intro ς hς
      obtain ⟨c, rfl⟩ := h3 ς hς
      simpa using fun h => hp (candRow_sub c h)
    rw [this]; exact Nat.zero_le _

lemma trial_zero (hb : b ∈ extBranches K P) (ht : ∀ i, 1 ≤ P.t i) (hk : 1 ≤ P.kstar)
    (hM : P.kstar ≤ M0 P b) : trialCount (P := P) b (Sj (P := P) b (nrw (P := P) b)) = 0 := by
  obtain ⟨h1, h2, -⟩ := iter (b := b) hk hM (nrw (P := P) b)
  have hphi := h2.trans (phi_nil hb ht (by omega))
  unfold Phi at hphi
  rw [h1] at hphi
  have hn : nrw (P := P) b = 3 * (Hb (P := P) b + 2) := by simp only [nrw, hM, ite_true]
  by_contra hC
  have hC1 : (1 : ℚ) ≤ trialCount (P := P) b (Sj (P := P) b (nrw (P := P) b)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hC
  have hB : (0 : ℚ) ≤ (∑ q ∈ G0 P b, (2 : ℚ) ^ load (Sj (P := P) b (nrw (P := P) b)) q) /
      ((M0 P b : ℚ) * (1 + 2 / (P.kstar : ℚ)) ^ nrw (P := P) b) := by positivity
  set H := Hb (P := P) b
  have hA : (4 / 3 : ℚ) ^ nrw (P := P) b / 2 ^ H ≤ 2 := by
    have : (4 / 3 : ℚ) ^ nrw (P := P) b * 1 / 2 ^ H ≤
        (4 / 3 : ℚ) ^ nrw (P := P) b * (trialCount (P := P) b (Sj (P := P) b (nrw (P := P) b)) : ℚ) / 2 ^ H := by
      gcongr
    rw [mul_one] at this; linarith
  rw [div_le_iff₀ (by positivity), hn, pow_mul] at hA
  have h64 : (2 : ℚ) ≤ (4 / 3) ^ 3 := by norm_num
  have : (2 : ℚ) ^ (H + 2) ≤ ((4 / 3) ^ 3) ^ (H + 2) := pow_le_pow_left₀ (by norm_num) h64 _
  rw [pow_add] at this
  have : (0 : ℚ) < 2 ^ H := by positivity
  nlinarith

end Concl

/-- The first conjunct of `RowsM`. -/
theorem rows_exact : ∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P,
    (rowsOf (P := P) b).length = nrw (P := P) b ∧
    (∀ r ∈ recs (P := P) b, (∀ ς ∈ rowsOf (P := P) b, Passes b r ς) → zcount b r < P.kstar) ∧
    (∀ r ∈ recs (P := P) b, zcount b r = 0 → ∀ ς ∈ rowsOf (P := P) b, Passes b r ς) ∧
    (∀ ς ∈ rowsOf (P := P) b, ς.card ≤ dc (P := P) b) ∧
    (∀ p, load (rowsOf (P := P) b) p ≤ ldMax (P := P) b) ∧
    (∀ S ∈ evaluated (P := P) b, S.length ≤ nrw (P := P) b ∧ ∀ p, load S p ≤ ldMax (P := P) b) ∧
    Fintype.card (Cand (P := P) b) ≤ (2 * M0 P b) ^ dc (P := P) b := by
  intro K P _ hP b hb
  obtain ⟨-, ht, hk, -⟩ := hP
  have hcard : Fintype.card (Cand (P := P) b) ≤ (2 * M0 P b) ^ dc (P := P) b := (card_cand (b := b)).le
  by_cases hM : P.kstar ≤ M0 P b
  · have hR : rowsOf (P := P) b = Sj (P := P) b (nrw (P := P) b) := rfl
    obtain ⟨h1, -, h3⟩ := iter (b := b) hk hM (nrw (P := P) b)
    have hdiv : ∀ j ≤ nrw (P := P) b, 3 * j / P.kstar ≤ (3 * nrw (P := P) b + P.kstar - 1) / P.kstar :=
      fun j hj => Nat.div_le_div_right (by omega)
    rw [hR]
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_, hcard⟩
    · intro r hr hpass
      have h0 := trial_zero hb ht hk hM
      unfold trialCount at h0
      have := (sum_eq_zero_iff.1 h0) r (mem_filter.2 ⟨hr, hpass⟩)
      exact Nat.choose_eq_zero_iff.1 this
    · intro r _ hz ς hς
      obtain ⟨c, rfl⟩ := h3 ς hς
      unfold Passes
      have : ∑ p ∈ candRow (P := P) b c, zbit b r p = 0 := by
        refine sum_eq_zero fun p hp => ?_
        have hp0 := candRow_sub c hp
        unfold zcount at hz
        have : ¬ ZFail b r p := fun hf => by
          rw [card_eq_zero] at hz
          have := mem_filter.2 ⟨hp0, hf⟩
          rw [hz] at this; simp at this
        simp [zbit, this]
      rw [this]; exact ⟨0, rfl⟩
    · intro ς hς
      obtain ⟨c, rfl⟩ := h3 ς hς
      exact card_candRow c
    · intro p
      have := load_Sj hb ht hk hM (nrw (P := P) b) p
      have := hdiv _ le_rfl
      unfold ldMax; omega
    · rintro S ⟨j, hj, c, rfl⟩
      have hj1 := (iter (b := b) hk hM j).1
      refine ⟨by simp only [List.length_append, List.length_singleton, Sj] at hj1 ⊢; omega, fun p => ?_⟩
      have e : (rowStep (P := P) b)^[j] [] = Sj (P := P) b j := rfl
      rw [e, load_append]
      have := load_Sj hb ht hk hM j p
      have := hdiv j hj.le
      unfold ldMax
      split_ifs <;> omega
  · have hn : nrw (P := P) b = 0 := by simp only [nrw, hM, ite_false]
    have hR : rowsOf (P := P) b = [] := by simp only [rowsOf, hn, Function.iterate_zero, id]
    rw [hR, hn]
    refine ⟨rfl, fun r _ _ => lt_of_le_of_lt (zcount_le r) (by omega), fun _ _ _ _ h => by simp at h,
      fun _ h => by simp at h, fun p => by simp [load], ?_, hcard⟩
    rintro S ⟨j, hj, -⟩
    rw [hn] at hj; omega

set_option maxHeartbeats 1000000 in
/-- The second conjunct of `RowsM`. -/
theorem rows_orders : ∀ cK : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (N : ℕ), K.Good → 1 ≤ N →
    (K.n : ℝ) ≤ 2 * N + 1 → (K.r' : ℝ) ≤ cK * N → (K.D : ℝ) ≤ cK * ell N →
    let P := GParams.std (ell N) N
    ∀ b ∈ extBranches K P,
      (ldMax (P := P) b : ℝ) ≤ c * ell N * lam N ∧
      ((nrw (P := P) b * (2 * M0 P b) ^ dc (P := P) b : ℕ) : ℝ) ≤ 2 ^ ((ell N : ℝ) ^ c) := by
  intro cK
  obtain ⟨c1, hc1, hnum⟩ := Enc8Numbers.numbers_core cK
  set A : ℕ := ⌈c1⌉₊
  set B : ℕ := 3 * A + 42
  refine ⟨(3 * B + 22 : ℕ), by positivity, ?_⟩
  intro K N _ hN hn hr hD P b hb
  set ℓ := ell N
  set L := lam N
  have hℓ2 : 2 ≤ ℓ := Enc8Numbers.ell_ge hN
  have hL2 : 2 ≤ L := Enc8Numbers.lam_ge hN
  have hLℓ : L ≤ ℓ := by
    show Nat.clog 2 (2 * ell N) ≤ ell N
    rw [Nat.clog_le_iff_le_pow (by norm_num)]; exact Enc8Numbers.two_mul_le_two_pow _
  have hNℓ : N + 2 ≤ 2 ^ ℓ := Enc8Numbers.N_le_ell
  have hℓN : ℓ ≤ N + 2 := Enc8Blocks.clog_lt_self _
  have hnN : K.n ≤ 2 * N + 1 := by exact_mod_cast hn
  -- `k_*`
  have hkdef : P.kstar = (N + ℓ - 1) / ℓ := rfl
  have hk1 : P.kstar * ℓ ≤ N + ℓ - 1 := hkdef ▸ Nat.div_mul_le_self _ _
  have hk2 : N ≤ P.kstar * ℓ := by
    have h1 := Nat.div_add_mod (N + ℓ - 1) ℓ
    have h2 := Nat.mod_lt (N + ℓ - 1) (show ℓ > 0 by omega)
    rw [← hkdef, mul_comm] at h1
    generalize P.kstar * ℓ = m at h1 ⊢
    omega
  have hk : 1 ≤ P.kstar := by
    by_contra h; push Not at h
    have : P.kstar = 0 := by omega
    rw [this] at hk2; omega
  have hkN : P.kstar ≤ N := by
    have : P.kstar * 2 ≤ P.kstar * ℓ := Nat.mul_le_mul_left _ hℓ2
    omega
  -- `M_0`
  have hM0 : M0 P b ≤ (2 * N + 1) * ℓ ^ 2 :=
    (Enc8Blocks.M0_le hb).trans (Nat.mul_le_mul_right _ hnN)
  have h2M : 2 * M0 P b ≤ 2 ^ (4 * ℓ) := by
    have h1 : 2 * N + 1 < 2 ^ (ℓ + 1) := by rw [pow_succ]; omega
    have h2 : ℓ ^ 2 ≤ 2 ^ (2 * ℓ) := by
      have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := ℓ)).le 2
      rwa [← pow_mul, mul_comm] at this
    have h3 : 2 * ((2 * N + 1) * ℓ ^ 2) ≤ 2 * 2 ^ (ℓ + 1) * 2 ^ (2 * ℓ) := by
      have := Nat.mul_le_mul h1.le h2
      nlinarith
    calc 2 * M0 P b ≤ 2 * 2 ^ (ℓ + 1) * 2 ^ (2 * ℓ) := by omega
      _ = 2 ^ (3 * ℓ + 2) := by rw [← pow_succ', ← pow_add]; ring_nf
      _ ≤ 2 ^ (4 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hclog : Nat.clog 2 (M0 P b + 1) ≤ 4 * ℓ := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have : 1 ≤ M0 P b ∨ M0 P b = 0 := by omega
    rcases this with h | h
    · omega
    · rw [h]; exact Nat.one_le_two_pow
  have hclog' : Nat.clog 2 (M0 P b) ≤ 4 * ℓ := (Nat.clog_mono_right 2 (by omega)).trans hclog
  -- `H_rec`
  have hHrecR : (Hrec K P : ℝ) ≤ c1 * N * L := (hnum K N hN hn hr hD).2.2.2.2.2.2.2.2.2.2
  have hHrec : Hrec K P ≤ A * (N * L) := by
    have hA : c1 ≤ A := Nat.le_ceil _
    have : (Hrec K P : ℝ) ≤ A * (N * L) := by
      have : (0 : ℝ) ≤ N * L := by positivity
      calc (Hrec K P : ℝ) ≤ c1 * N * L := hHrecR
        _ = c1 * (N * L) := by ring
        _ ≤ A * (N * L) := mul_le_mul_of_nonneg_right hA this
    exact_mod_cast this
  -- `n_rw`
  have hNL : 2 * N ≤ N * L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hL2
  have hnrw : nrw (P := P) b ≤ B * (N * L) := by
    have h1 := Enc8Blocks.nrw_le (P := P) b
    have h2 : P.kstar * Nat.clog 2 (M0 P b + 1) ≤ 12 * N := by
      calc P.kstar * Nat.clog 2 (M0 P b + 1) ≤ P.kstar * (4 * ℓ) := Nat.mul_le_mul_left _ hclog
        _ = 4 * (P.kstar * ℓ) := by ring
        _ ≤ 12 * N := by omega
    have e : B * (N * L) = 3 * (A * (N * L)) + 42 * (N * L) := by ring
    omega
  refine ⟨?_, ?_⟩
  · -- `ld_max`
    have hdiv : (3 * nrw (P := P) b + P.kstar - 1) / P.kstar ≤ 3 * B * (ℓ * L) + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have : 3 * nrw (P := P) b ≤ 3 * B * (ℓ * L) * P.kstar := by
        calc 3 * nrw (P := P) b ≤ 3 * B * (N * L) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hnrw
          _ ≤ 3 * B * ((P.kstar * ℓ) * L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk2)
          _ = 3 * B * (ℓ * L) * P.kstar := by ring
      have e : P.kstar * (3 * B * (ℓ * L) + 1) = 3 * B * (ℓ * L) * P.kstar + P.kstar := by ring
      omega
    have hℓL : 2 * ℓ ≤ ℓ * L := Nat.mul_le_mul_left _ hL2 |>.trans_eq' (by ring)
    have hld : ldMax (P := P) b ≤ (3 * B + 22) * (ℓ * L) := by
      unfold ldMax
      have e : (3 * B + 22) * (ℓ * L) = 3 * B * (ℓ * L) + 22 * (ℓ * L) := by ring
      omega
    have : (ldMax (P := P) b : ℝ) ≤ ((3 * B + 22 : ℕ) : ℝ) * (ℓ * L : ℕ) := by exact_mod_cast hld
    push_cast at this ⊢
    linarith
  · -- the number of evaluations
    have hdc : dc (P := P) b ≤ 4 * ℓ ^ 3 := by
      obtain ⟨-, h2⟩ := dc_mul (b := b) hk
      have h3 : dc (P := P) b * N ≤ dc (P := P) b * P.kstar * ℓ := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk2
      have h4 : dc (P := P) b * P.kstar * ℓ ≤ ((2 * N + 1) * ℓ ^ 2 + N) * ℓ :=
        Nat.mul_le_mul_right _ (by omega)
      have h5 : ((2 * N + 1) * ℓ ^ 2 + N) * ℓ ≤ 4 * ℓ ^ 3 * N := by
        have : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ (by omega)
        have e : 4 * ℓ ^ 3 * N = 2 * N * ℓ ^ 2 * ℓ + 2 * N * ℓ ^ 2 * ℓ := by ring
        have e2 : ((2 * N + 1) * ℓ ^ 2 + N) * ℓ = 2 * N * ℓ ^ 2 * ℓ + (ℓ ^ 2 + N) * ℓ := by ring
        have : ℓ ^ 2 + N ≤ 2 * N * ℓ ^ 2 := by nlinarith
        rw [e, e2]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
      exact Nat.le_of_mul_le_mul_right (h3.trans (h4.trans h5)) (by omega : 0 < N)
    have hpow : (2 * M0 P b) ^ dc (P := P) b ≤ 2 ^ (16 * ℓ ^ 4) := by
      calc (2 * M0 P b) ^ dc (P := P) b ≤ (2 ^ (4 * ℓ)) ^ (4 * ℓ ^ 3) := by
            rcases Nat.eq_zero_or_pos (2 * M0 P b) with h | h
            · rw [h]
              rcases Nat.eq_zero_or_pos (dc (P := P) b) with h' | h'
              · rw [h', pow_zero]; exact Nat.one_le_pow _ _ (Nat.one_le_two_pow)
              · rw [zero_pow h'.ne']; exact Nat.zero_le _
            · exact (Nat.pow_le_pow_left h2M _).trans (Nat.pow_le_pow_right Nat.one_le_two_pow hdc)
        _ = 2 ^ (16 * ℓ ^ 4) := by rw [← pow_mul]; ring_nf
    have hnrw2 : nrw (P := P) b ≤ 2 ^ (B + 2 * ℓ) := by
      have hB : B ≤ 2 ^ B := (Nat.lt_two_pow_self).le
      have hN' : N ≤ 2 ^ ℓ := by omega
      have hL' : L ≤ 2 ^ ℓ := hLℓ.trans (Nat.lt_two_pow_self).le
      calc nrw (P := P) b ≤ B * (N * L) := hnrw
        _ ≤ 2 ^ B * (2 ^ ℓ * 2 ^ ℓ) := Nat.mul_le_mul hB (Nat.mul_le_mul hN' hL')
        _ = 2 ^ (B + 2 * ℓ) := by rw [← pow_add, ← pow_add]; ring_nf
    have hℓ4 : 1 ≤ ℓ ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hℓ' : ℓ ≤ ℓ ^ 4 := by
      calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have htot : nrw (P := P) b * (2 * M0 P b) ^ dc (P := P) b ≤ 2 ^ ((B + 18) * ℓ ^ 4) := by
      calc nrw (P := P) b * (2 * M0 P b) ^ dc (P := P) b ≤ 2 ^ (B + 2 * ℓ) * 2 ^ (16 * ℓ ^ 4) :=
            Nat.mul_le_mul hnrw2 hpow
        _ = 2 ^ (B + 2 * ℓ + 16 * ℓ ^ 4) := by rw [← pow_add]
        _ ≤ 2 ^ ((B + 18) * ℓ ^ 4) := by
            apply Nat.pow_le_pow_right (by norm_num)
            have : B ≤ B * ℓ ^ 4 := Nat.le_mul_of_pos_right _ (by omega)
            have e : (B + 18) * ℓ ^ 4 = B * ℓ ^ 4 + 18 * ℓ ^ 4 := by ring
            omega
    have hexp : (B + 18) * ℓ ^ 4 ≤ ℓ ^ (3 * B + 22) := by
      have h1 : B + 18 ≤ ℓ ^ (B + 18) :=
        (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hℓ2 _)
      calc (B + 18) * ℓ ^ 4 ≤ ℓ ^ (B + 18) * ℓ ^ 4 := Nat.mul_le_mul_right _ h1
        _ = ℓ ^ (B + 22) := by rw [← pow_add]
        _ ≤ ℓ ^ (3 * B + 22) := Nat.pow_le_pow_right (by omega) (by omega)
    have := htot.trans (Nat.pow_le_pow_right (by norm_num) hexp)
    have hR : ((nrw (P := P) b * (2 * M0 P b) ^ dc (P := P) b : ℕ) : ℝ) ≤
        ((2 ^ ℓ ^ (3 * B + 22) : ℕ) : ℝ) := by exact_mod_cast this
    refine hR.trans (le_of_eq ?_)
    rw [Real.rpow_natCast]
    push_cast
    rw [← Real.rpow_natCast 2 (ℓ ^ (3 * B + 22))]
    push_cast; rfl

/-- **`enc:rows`** (`RowsM`). -/
theorem rowsM : RowsM := ⟨rows_exact, rows_orders⟩

end Enc8Rows

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8Rows.rowsM
