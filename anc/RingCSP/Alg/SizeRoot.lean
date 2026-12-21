module

public import RingCSP.Alg.SizeAmp
public import RingCSP.Alg.SizeGen
public import RingCSP.Rcsp.GeneralExplicit

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

/-! ### The numbers `L`, `B`, `m` -/

private theorem SizeRoot_dedup_pos (cl : List (ℕ × Bool)) (h : cl ≠ []) :
    1 ≤ ((cl.map Prod.fst).dedup).length := by
  rw [Nat.one_le_iff_ne_zero, Ne, List.length_eq_zero_iff, List.dedup_eq_nil, List.map_eq_nil_iff]
  exact h

private theorem SizeRoot_foldr_max_le_sum : ∀ l : List ℕ, l.foldr max 0 ≤ l.sum
  | [] => le_rfl
  | x :: l => by
    have := SizeRoot_foldr_max_le_sum l
    simp only [List.foldr_cons, List.sum_cons]
    omega

private theorem SizeRoot_foldr_max_le (k : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x ≤ k) → l.foldr max 0 ≤ k
  | [] => fun _ => Nat.zero_le _
  | x :: l => fun h => by
    have h1 := SizeRoot_foldr_max_le k l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h x List.mem_cons_self
    simp only [List.foldr_cons]
    omega

theorem length_le_totalLen (G : RCNF) (hne : ∀ cl ∈ G, cl ≠ []) :
    G.length ≤ totalLen G.scopes := by
  unfold totalLen RCNF.scopes
  induction G with
  | nil => simp
  | cons cl G ih =>
    have h1 := SizeRoot_dedup_pos cl (hne cl List.mem_cons_self)
    have h2 := ih (fun c hc => hne c (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem one_le_totalLen (G : RCNF) (hne : ∀ cl ∈ G, cl ≠ []) (hm : G ≠ []) :
    1 ≤ totalLen G.scopes := by
  have := length_le_totalLen G hne
  have : 1 ≤ G.length := List.length_pos_iff.2 hm
  omega

theorem one_le_maxLen (G : RCNF) (hne : ∀ cl ∈ G, cl ≠ []) (hm : G ≠ []) :
    1 ≤ maxLen G.scopes := by
  obtain ⟨cl, G', rfl⟩ := List.exists_cons_of_ne_nil hm
  have h1 := SizeRoot_dedup_pos cl (hne cl List.mem_cons_self)
  unfold maxLen RCNF.scopes
  simp only [List.map_cons, List.foldr_cons]
  omega

theorem maxLen_le_totalLen (G : RCNF) : maxLen G.scopes ≤ totalLen G.scopes := by
  exact SizeRoot_foldr_max_le_sum _

theorem maxLen_le (G : RCNF) (k : ℕ) (hk : ∀ cl ∈ G, cl.length ≤ k) :
    maxLen G.scopes ≤ k := by
  unfold maxLen RCNF.scopes
  apply SizeRoot_foldr_max_le
  intro x hx
  simp only [List.map_map, List.mem_map, Function.comp] at hx
  obtain ⟨cl, hcl, rfl⟩ := hx
  exact ((List.dedup_sublist _).length_le.trans (List.length_map _).le).trans (hk cl hcl)

/-! ### The root -/

/-- The classes of the general frame for a grouping of score `≤ 2^λ`. -/
theorem gen_class_le (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n)
    (hne : ∀ cl ∈ G, cl ≠ []) (hm : G ≠ []) (K k : ℕ) (hK : 1 ≤ K) (lam : ℕ)
    (hscore : (genFrame G K k).score ≤ 2 ^ lam) (A : ℕ) (hA : A < K) (z : List ℕ) :
    tsz (Node.classSum (genFrame G K k) [] A z) ≤
      gT lam (K ^ 6) (t2 (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) (K ^ 6) G.length) := by
  have hsc := frame_bounds_of_score _ lam hscore
  have hK' : (genFrame G K k).K = K := genFrame_K G K k
  have hg : (genFrame G K k).g = K ^ 6 := genFrame_g G K k
  have hdiag := hsc.2 A (by rw [hK']; exact hA)
  have hmem : (members (genFrame G K k).g (genFrame G K k).piF A).length ≤ K ^ 6 := by
    rw [members, hg]; exact (List.length_filter_le _ _).trans (by simp)
  have hpl : (listOf (K ^ 6) (groupMap (K ^ 6) K k)).length = K ^ 6 := by simp [listOf]
  have hline : ∀ a w, a ∈ members (genFrame G K k).g (genFrame G K k).piF A →
      tsz (Node.lineSum (genFrame G K k) [] a w) ≤
        t2 (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) (K ^ 6) G.length := by
    intro a w ha
    have ha' : a < (listOf (K ^ 6) (groupMap (K ^ 6) K k)).length := by
      have := (List.mem_filter.mp ha).1
      rw [List.mem_range, hg] at this
      rw [hpl]; exact this
    have h := gen_lineSum_le n G hwf hcov hne hm K _ (by rw [hpl]; exact pow_pos (by omega) 6)
      [] a ha' w
    rw [hpl] at h
    exact h
  have hc := tsz_classSum_le _ [] A z _ hline
  refine hc.trans ?_
  unfold gT
  generalize ⌈(2 : ℝ) ^ ((lam : ℝ) / 2)⌉₊ = c at hdiag ⊢
  generalize (genFrame G K k).d A A = dA at hdiag ⊢
  generalize (members (genFrame G K k).g (genFrame G K k).piF A).length = M at hmem ⊢
  generalize t2 (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) (K ^ 6) G.length = R
  generalize K ^ 6 = g at hmem ⊢
  have h1 : dA * (1 + M * R) ≤ c * (1 + g * R) :=
    Nat.mul_le_mul hdiag (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmem) 1)
  nlinarith [Nat.zero_le (c * g * R), Nat.zero_le (c * g), Nat.zero_le c]

/-- **The size of the tree of `G` at level `j`.** -/
theorem tsz_rootJ_le (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n)
    (hne : ∀ cl ∈ G, cl ≠ []) (hm : G ≠ []) (j : ℕ) :
    tsz (rootJ G j) ≤ Kseq j ^ (Kseq j ^ 6) + 1 +
      generalCost j (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) G.length := by
  have hK2 : 2 ≤ Kseq j :=
    le_trans (le_trans (by norm_num) (Nat.le_self_pow (Nat.succ_ne_zero j) 256)) (Kseq_ge j)
  obtain ⟨ks, hks⟩ : ∃ ks, ksOf j = Kseq j :: ks := by
    cases j with
    | zero => exact ⟨[], ksOf_zero⟩
    | succ j => exact ⟨ksOf j, ksOf_succ j⟩
  have hks' : (ksOf j).tail = ks := by rw [hks]; rfl
  set P0 := listOf (Kseq j ^ 6) (groupMap (Kseq j ^ 6) (Kseq j) 0) with hP0
  have hpl : P0.length = Kseq j ^ 6 := by simp [hP0, listOf]
  have hg : 0 < P0.length := by rw [hpl]; exact pow_pos (by omega) 6
  have hW := gen_W n G hwf hcov hne hm (Kseq j) P0 hg
  have hP := fun a ha => gen_P n G hwf hcov hne hm (Kseq j) P0 hg a ha
  simp only [hpl] at hW hP
  obtain ⟨k₀, hk₀, hk₀s⟩ := exists_good_grouping (Kseq j ^ 6) (Kseq j) (by omega)
    (genFrame G (Kseq j) 0).lineD (fun a b _ _ => gen_lineD_pos G (Kseq j) P0 a b) _ _ hW hP
  set lam := gLam (Kseq j) (2 * (totalLen G.scopes : ℝ))
    (2 * tau (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) (Kseq j ^ 6)) (Kseq j ^ 6) with hlam
  have hk₀score : (genFrame G (Kseq j) k₀).score ≤ 2 ^ lam := by
    rw [genFrame_score]; exact hk₀s
  show tsz (Node.root (ksOf j) G) ≤ _
  rw [hks]
  refine tsz_root_le (Kseq j) ks G (by omega) k₀ hk₀ _ ?_
  intro k _ hsk
  have hscore := hsk.trans hk₀score
  have hb := frame_bounds_of_score _ lam hscore
  have hKk : (genFrame G (Kseq j) k).K = Kseq j := genFrame_K G (Kseq j) k
  have hT := tach_all j lam (le_max_left _ _) (genFrame G (Kseq j) k) [] hKk
    (fun a b _ _ => frame_d_pos _ (fun a b _ _ => gen_lineD_pos G (Kseq j) _ a b) a b) hb.1
    (gT lam (Kseq j ^ 6)
      (t2 (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) (Kseq j ^ 6) G.length))
    (fun A z hA => by
      have := gen_class_le n G hwf hcov hne hm (Kseq j) k (by omega) lam hscore A
        (hKk ▸ hA) z
      exact this)
  rw [hks'] at hT
  refine hT.trans ?_
  unfold generalCost
  rw [← hlam, mul_comm]
  exact Nat.le_add_right _ _

/-- **The explicit bound.** -/
theorem tsz_rootJ_explicit (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n)
    (hne : ∀ cl ∈ G, cl ≠ []) (hm : G ≠ []) (j : ℕ) :
    (tsz (rootJ G j) : ℝ) ≤ (Kseq j : ℝ) ^ (Kseq j ^ 6) + 1 +
      (2 : ℝ) ^ ((3 * eseq j + 2 / (Kseq j : ℝ) ^ 2) * (totalLen G.scopes : ℝ) +
          8 * (Kseq j : ℝ) ^ 5 * (maxLen G.scopes : ℝ)) *
        ((totalLen G.scopes : ℝ) + 1) ^ 2 := by
  have h := tsz_rootJ_le n G hwf hcov hne hm j
  have hL : (1 : ℝ) ≤ (totalLen G.scopes : ℝ) := by exact_mod_cast one_le_totalLen G hne hm
  have hB : (1 : ℝ) ≤ (maxLen G.scopes : ℝ) := by exact_mod_cast one_le_maxLen G hne hm
  have hmL : (G.length : ℝ) ≤ (totalLen G.scopes : ℝ) := by
    exact_mod_cast length_le_totalLen G hne
  have ha := general_arith_explicit j _ _ _ hL hB hmL
  have h' : (tsz (rootJ G j) : ℝ) ≤ (Kseq j : ℝ) ^ (Kseq j ^ 6) + 1 +
      (generalCost j (totalLen G.scopes : ℝ) (maxLen G.scopes : ℝ) G.length : ℝ) := by
    exact_mod_cast h
  linarith

/-- **The explicit bound for clauses of width `≤ k`** (`m` clauses, so `L ≤ k m`, `B ≤ k`). -/
theorem tsz_rootJ_kcnf (n : ℕ) (G : RCNF) (hwf : G.WF n) (hcov : G.Covers n)
    (hne : ∀ cl ∈ G, cl ≠ []) (hm : G ≠ []) (k : ℕ) (hk : ∀ cl ∈ G, cl.length ≤ k) (j : ℕ) :
    (tsz (rootJ G j) : ℝ) ≤ (Kseq j : ℝ) ^ (Kseq j ^ 6) + 1 +
      (2 : ℝ) ^ ((3 * eseq j + 2 / (Kseq j : ℝ) ^ 2) * ((k * G.length : ℕ) : ℝ) +
          8 * (Kseq j : ℝ) ^ 5 * (k : ℝ)) *
        (((k * G.length : ℕ) : ℝ) + 1) ^ 2 := by
  have h := tsz_rootJ_explicit n G hwf hcov hne hm j
  have hL : (totalLen G.scopes : ℝ) ≤ ((k * G.length : ℕ) : ℝ) := by
    exact_mod_cast RCNF.totalLen_le G k hk
  have hB : (maxLen G.scopes : ℝ) ≤ (k : ℝ) := by exact_mod_cast maxLen_le G k hk
  have ha : 0 ≤ 3 * eseq j + 2 / (Kseq j : ℝ) ^ 2 := by
    have := eseq_pos j; positivity
  have hb : (0 : ℝ) ≤ 8 * (Kseq j : ℝ) ^ 5 := by positivity
  have hL0 : (0 : ℝ) ≤ (totalLen G.scopes : ℝ) := Nat.cast_nonneg _
  have he : (2 : ℝ) ^ ((3 * eseq j + 2 / (Kseq j : ℝ) ^ 2) * (totalLen G.scopes : ℝ) +
          8 * (Kseq j : ℝ) ^ 5 * (maxLen G.scopes : ℝ)) ≤
      (2 : ℝ) ^ ((3 * eseq j + 2 / (Kseq j : ℝ) ^ 2) * ((k * G.length : ℕ) : ℝ) +
          8 * (Kseq j : ℝ) ^ 5 * (k : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_le_mul_of_nonneg_left hL ha
    have := mul_le_mul_of_nonneg_left hB hb
    linarith
  have hsq : ((totalLen G.scopes : ℝ) + 1) ^ 2 ≤ (((k * G.length : ℕ) : ℝ) + 1) ^ 2 := by
    apply pow_le_pow_left₀ (by linarith); linarith
  have hprod := mul_le_mul he hsq (by positivity) (by positivity)
  linarith

end RingCSP.Alg
