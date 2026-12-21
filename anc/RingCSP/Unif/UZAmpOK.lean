module

public import RingCSP.Unif.UZDefs
public import RingCSP.Unif.PcUSpec
public import RingCSP.Rcsp.SqrtParams
public import RingCSP.Alg.RectList

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

theorem ksU_succ (x0 j : ℕ) :
    ksU x0 (j + 1) = (Khat x0 (j + 1), ghat x0 (j + 1)) :: ksU x0 j := by
  simp [ksU, List.range_succ, List.reverse_append]

private theorem UZAmpOK_ksU_head (x0 j : ℕ) :
    ksU x0 j = (Khat x0 j, ghat x0 j) :: (List.range j).reverse.map fun i => (Khat x0 i, ghat x0 i) := by
  cases j with
  | zero => simp [ksU]
  | succ j => rw [ksU_succ]; simp [ksU]

theorem ampOKU_ksU (x0 j : ℕ) (hx : 1 ≤ x0) (fr : UFrame) (hK : fr.K = Khat x0 (j + 1))
    (hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b) : ampOKU (ksU x0 j) fr = true := by
  have h2 := two_le_Khat x0 j hx
  have hgK := Khat_le_ghat x0 j
  have hsq : fr.K = ghat x0 j * ghat x0 j := by rw [hK, Khat_succ]
  rw [UZAmpOK_ksU_head]
  simp only [ampOKU, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨by omega, by omega⟩, hsq⟩, ?_⟩
  rintro ⟨a, b⟩ he
  obtain ⟨hab, hb⟩ := (mem_pairs _ _ _).1 he
  show 0 < fr.d a b
  have := hpos a b hab hb
  omega

theorem UFrame.d_comm (fr : UFrame) (a b : ℕ) : fr.d a b = fr.d b a := by
  unfold UFrame.d CG.cdProd edgesOver
  congr 1
  congr 1
  apply List.filter_congr
  intro e _
  simp only [or_comm]

theorem one_le_lamFr (fr : UFrame) : 1 ≤ lamFr fr := by
  unfold lamFr lamOf
  exact le_max_left _ _

private theorem UZAmpOK_foldr_le (l : List ℕ) (n : ℕ) (h : ∀ x ∈ l, x ≤ n) :
    l.foldr max 0 ≤ n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem lamFr_le (fr : UFrame) (lam : ℕ) (hlam : 1 ≤ lam)
    (hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ lam) : lamFr fr ≤ lam := by
  have hmax : maxTable (offTable fr.K fr.d) ≤ 2 ^ lam := by
    unfold maxTable
    apply UZAmpOK_foldr_le
    intro r hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
    unfold offTable at hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow
    apply UZAmpOK_foldr_le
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
  unfold lamFr lamOf
  exact max_le hlam hc

/-- The machine's tables satisfy `lem:pieces` with one pair of constants. -/
theorem tab_props (c1 : ℕ) (hc1 : C1OK c1) : ∃ c₀ DP : ℕ, ∀ lam : ℕ, 1 ≤ lam →
    (piecesTab c1 lam).lam = lam ∧
    PiecesProps c₀ DP lam (piecesTab c1 lam).N (piecesTab c1 lam).Af (piecesTab c1 lam).crf
      (piecesTab c1 lam).ccf (piecesTab c1 lam).frf (piecesTab c1 lam).hrf (piecesTab c1 lam).fcf
      (piecesTab c1 lam).hcf := by
  obtain ⟨c₀, DP, hU⟩ := piecesU_props
  refine ⟨c₀, DP, fun lam hlam => ⟨rfl, ?_⟩⟩
  exact PTab.props_of_eqU (piecesTab c1 lam) (hc1 lam hlam) (hU lam hlam)

end RingCSP.Unif
