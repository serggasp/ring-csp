module

public import RingCSP.UnifSeg.SZDefs
public import RingCSP.Unif.UZAmpOK

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

theorem ksS_succ (x0 j : ℕ) :
    ksS x0 (j + 1) = (Khat x0 (j + 1), ghat x0 (j + 1), lam0 x0 (j + 1)) :: ksS x0 j := by
  simp [ksS, List.range_succ, List.reverse_append]

private theorem SZAmpOK_ksS_head (x0 j : ℕ) :
    ksS x0 j = (Khat x0 j, ghat x0 j, lam0 x0 j) ::
      (List.range j).reverse.map fun i => (Khat x0 i, ghat x0 i, lam0 x0 i) := by
  cases j with
  | zero => simp [ksS]
  | succ j => rw [ksS_succ]; simp [ksS]

theorem hL0_ksS (x0 j : ℕ) : hL0 (ksS x0 j) = lam0 x0 j := by
  rw [SZAmpOK_ksS_head]
  simp [hL0]

theorem ampOKS_ksS (x0 j : ℕ) (hx : 1 ≤ x0) (fr : SFrame) (hK : fr.K = Khat x0 (j + 1))
    (hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b) : ampOKS (ksS x0 j) fr = true := by
  have h2 := two_le_Khat x0 j hx
  have hgK := Khat_le_ghat x0 j
  have hsq : fr.K = ghat x0 j * ghat x0 j := by rw [hK, Khat_succ]
  rw [SZAmpOK_ksS_head]
  simp only [ampOKS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨by omega, by omega⟩, hsq⟩, ?_⟩
  rintro ⟨a, b⟩ he
  obtain ⟨hab, hb⟩ := (mem_pairs _ _ _).1 he
  show 0 < fr.d a b
  have := hpos a b hab hb
  omega

theorem SFrame.d_comm (fr : SFrame) (a b : ℕ) : fr.d a b = fr.d b a := by
  unfold SFrame.d CG.cdProd edgesOver
  congr 1
  congr 1
  apply List.filter_congr
  intro e _
  simp only [or_comm]

theorem one_le_lamFrS (fr : SFrame) : 1 ≤ lamFrS fr := by
  unfold lamFrS lamOf
  exact le_max_left _ _

private theorem SZAmpOK_foldr_le (l : List ℕ) (n : ℕ) (h : ∀ x ∈ l, x ≤ n) :
    l.foldr max 0 ≤ n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem lamFrS_le (fr : SFrame) (lam : ℕ) (hlam : 1 ≤ lam)
    (hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ lam) : lamFrS fr ≤ lam := by
  have hmax : maxTable (offTable fr.K fr.d) ≤ 2 ^ lam := by
    unfold maxTable
    apply SZAmpOK_foldr_le
    intro r hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
    unfold offTable at hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow
    apply SZAmpOK_foldr_le
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    have ha' := List.mem_range.1 ha
    have hb' := List.mem_range.1 hb
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      exact Nat.one_le_two_pow
    · simp only [hab, ite_false]
      rcases lt_or_gt_of_ne hab with h | h
      · exact hle a b h hb'
      · rw [fr.d_comm]
        exact hle b a h ha'
  have hc : Nat.clog 2 (maxTable (offTable fr.K fr.d)) ≤ lam :=
    Nat.clog_le_of_le_pow hmax
  unfold lamFrS lamOf
  exact max_le hlam hc

theorem padOK_succ (cp x0 j : ℕ) (pad : List Unit) (h : PadOK cp x0 (j + 1) pad) :
    PadOK cp x0 j pad ∧ 2 ^ (cp * lam0 x0 j) ≤ pad.length := by
  unfold PadOK at h ⊢
  exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

theorem padOK_padTop (cp x0 j : ℕ) : PadOK cp x0 j (padTop x0 cp j) := by
  unfold PadOK padTop
  intro i hi
  rw [List.length_replicate]
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.mul_le_mul_left
  unfold lam0
  apply Nat.pow_le_pow_right (by norm_num)
  omega

end RingCSP.UnifSeg
