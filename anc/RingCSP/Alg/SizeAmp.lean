module

public import RingCSP.Alg.SizeBase
public import RingCSP.Alg.SizeGroup
public import RingCSP.Alg.SizeAmpLine
public import RingCSP.Alg.RateChoice
public import RingCSP.Rcsp.AmpArith
public import RingCSP.Rcsp.IterArith

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

private theorem SizeAmp_ksOf_cons (j : ℕ) : ∃ ks, ksOf j = Kseq j :: ks := by
  cases j with
  | zero => exact ⟨[], ksOf_zero⟩
  | succ j => exact ⟨ksOf j, ksOf_succ j⟩

private theorem SizeAmp_two_le (j : ℕ) : 2 ≤ Kseq j :=
  le_trans (le_trans (by norm_num) (Nat.le_self_pow (Nat.succ_ne_zero j) 256)) (Kseq_ge j)

theorem nRect_add_le (j : ℕ) : nRect (Kseq j ^ 6) + Kseq j ^ 7 ≤ (Kseq j ^ 6) ^ 4 := by
  have h1 := nRect_le (Kseq j ^ 6)
  have hK : 2 ≤ Kseq j := SizeAmp_two_le j
  have h17 : 4 ≤ Kseq j ^ 17 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hK 17)
  have h2 : 4 * Kseq j ^ 7 ≤ Kseq j ^ 7 * Kseq j ^ 17 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ h17
  have h3 : (Kseq j ^ 6) ^ 4 = Kseq j ^ 7 * Kseq j ^ 17 := by ring
  have h4 : 3 * Kseq j ^ 7 ≤ 3 * (Kseq j ^ 7 * Kseq j ^ 17) := by
    have : Kseq j ^ 7 ≤ Kseq j ^ 7 * Kseq j ^ 17 :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

/-- The floor of `TAch (j+1)` in the form of the right-hand side of `amp_arith`. -/
theorem kseq_eseq_succ (j lam : ℕ) :
    kseq (j + 1) * (2 : ℝ) ^ (eseq (j + 1) * (Kseq (j + 1) : ℝ) ^ 2 * lam) =
      kseq j * (2 : ℝ) ^ (2 * ((Kseq j ^ 12 : ℕ) : ℝ) ^ 2) *
        (2 : ℝ) ^ (((rho + 3 / (Kseq j : ℝ)) * eseq j + 1 / (Kseq j : ℝ)) *
          ((Kseq j ^ 12 : ℕ) : ℝ) ^ 2 * lam) := by
  simp only [kseq, eseq, Kseq]

theorem ampOK_ksOf (j : ℕ) (fr : Frame) (hK : fr.K = Kseq (j + 1))
    (hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b) : ampOK (ksOf j) fr = true := by
  obtain ⟨ks, hks⟩ := SizeAmp_ksOf_cons j
  rw [hks]
  simp only [ampOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨le_trans (by norm_num) (SizeAmp_two_le j), ?_⟩, ?_⟩
  · rw [hK, Kseq]; ring
  · intro e he
    obtain ⟨a, b⟩ := e
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Prod.mk.injEq] at he
    obtain ⟨a', ha', b', ⟨hb', hab⟩, h1, h2⟩ := he
    subst h1; subst h2
    exact hpos _ _ hab hb'

/-- The lines of an amplification frame below a level-`j+1` frame (S04a, transported). -/
private theorem SizeAmp_lines (j s k : ℕ) (fr : Frame) (lam : ℕ) (hlam : 1 ≤ lam)
    (hK : fr.K = Kseq (j + 1)) (hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b)
    (hle : ∀ a b, a < fr.K → b < fr.K → fr.d a b ≤ 2 ^ lam) :
    (∀ a b, a < b → b < Kseq j ^ 6 → 1 ≤ (sigFrame (ksOf j) s fr k).lineD a b) ∧
    (∑ a ∈ Finset.range (Kseq j ^ 6), ∑ b ∈ (Finset.range (Kseq j ^ 6)).erase a,
        Real.logb 2 ((sigFrame (ksOf j) s fr k).lineD (min a b) (max a b)) ≤
      (rho * ((Kseq j ^ 6 : ℕ) : ℝ) ^ 4 + ((Kseq j ^ 6 : ℕ) : ℝ) ^ 3) * lam) ∧
    (∀ a < Kseq j ^ 6, ∑ b ∈ (Finset.range (Kseq j ^ 6)).erase a,
        Real.logb 2 ((sigFrame (ksOf j) s fr k).lineD (min a b) (max a b)) ≤
      ((Kseq j ^ 6 : ℕ) : ℝ) ^ 3 * lam) := by
  set P : List ℕ := listOf ((ksOf j).headD 0 ^ 6)
    (groupMap ((ksOf j).headD 0 ^ 6) ((ksOf j).headD 0) k) with hPdef
  have hP : P.length = Kseq j ^ 6 := by
    rw [hPdef, listOf, List.length_map, List.length_range, ksOf_headD]
  have hKP : fr.K = P.length * P.length := by rw [hP, hK, Kseq]; ring
  have hpos' : ∀ a b, a < b → b < P.length * P.length → 1 ≤ fr.d a b :=
    fun a b h1 h2 => hpos a b h1 (hKP ▸ h2)
  have hle' : ∀ a b, a < P.length * P.length → b < P.length * P.length → fr.d a b ≤ 2 ^ lam :=
    fun a b h1 h2 => hle a b (hKP ▸ h1) (hKP ▸ h2)
  refine ⟨fun a b hab hb => ?_, ?_, fun a ha => ?_⟩
  · have h := amp_lineD_pos fr.d s ((ksOf j).headD 0) P lam hlam hpos' a b hab (hP ▸ hb)
    rw [← hKP] at h
    exact h
  · have h := amp_W fr.d s ((ksOf j).headD 0) P lam hlam hpos' hle'
    rw [← hKP, hP] at h
    exact h
  · have h := amp_P fr.d s ((ksOf j).headD 0) P lam hlam hpos' hle' a (hP ▸ ha)
    rw [← hKP, hP] at h
    exact h

/-- The classes of an amplification frame whose grouping has score `≤ 2^λ'`. -/
theorem amp_class_le (j : ℕ) (s k : ℕ) (fr : Frame) (ctx : Ctx) (lam lam' : ℕ) (hlam : 1 ≤ lam)
    (hK : fr.K = Kseq (j + 1)) (hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b)
    (hle : ∀ a b, a < fr.K → b < fr.K → fr.d a b ≤ 2 ^ lam) (t : ℕ)
    (ht : ∀ A z, A < fr.K → tsz (Node.oracleNode (fr :: ctx) A z) ≤ t)
    (hscore : (sigFrame (ksOf j) s fr k).score ≤ 2 ^ lam') (A : ℕ) (hA : A < Kseq j)
    (z : List ℕ) :
    tsz (Node.classSum (sigFrame (ksOf j) s fr k) (fr :: ctx) A z) + 2 ≤
      (t + 2) * (gT lam' (Kseq j ^ 6) (Grid.tRow (Kseq j ^ 6) lam) + 2) := by
  have hsc := frame_bounds_of_score _ lam' hscore
  have hK' : (sigFrame (ksOf j) s fr k).K = Kseq j := by rw [sigFrame_K, ksOf_headD]
  have hg : (sigFrame (ksOf j) s fr k).g = Kseq j ^ 6 := by rw [sigFrame_g, ksOf_headD]
  have hdiag := hsc.2 A (hK' ▸ hA)
  have hmem : (members (sigFrame (ksOf j) s fr k).g (sigFrame (ksOf j) s fr k).piF A).length ≤
      Kseq j ^ 6 := by
    rw [members, hg]; exact (List.length_filter_le _ _).trans (by simp)
  set P : List ℕ := listOf ((ksOf j).headD 0 ^ 6)
    (groupMap ((ksOf j).headD 0 ^ 6) ((ksOf j).headD 0) k) with hPdef
  have hP : P.length = Kseq j ^ 6 := by rw [hPdef, listOf, List.length_map, List.length_range, ksOf_headD]
  have hKP : fr.K = P.length * P.length := by rw [hP, hK, Kseq]; ring
  have hline : ∀ a w, a ∈ members (sigFrame (ksOf j) s fr k).g
      (sigFrame (ksOf j) s fr k).piF A →
      tsz (Node.lineSum (sigFrame (ksOf j) s fr k) (fr :: ctx) a w) ≤
        (t + 2) * Grid.tRow (Kseq j ^ 6) lam := by
    intro a w ha
    have ha' : a < P.length := by
      have := (List.mem_filter.mp ha).1
      rw [List.mem_range] at this
      exact this
    have h := amp_lineSum_le fr.d s ((ksOf j).headD 0) P lam hlam
      (fun a b h1 h2 => hpos a b h1 (hKP ▸ h2))
      (fun a b h1 h2 => hle a b (hKP ▸ h1) (hKP ▸ h2)) (fr :: ctx) t
      (fun A z hA => ht A z (hKP ▸ hA)) a ha' w
    rw [← hKP, hP] at h
    exact h
  have hc := tsz_classSum_le _ (fr :: ctx) A z _ hline
  refine (Nat.add_le_add_right hc 2).trans ?_
  unfold gT
  generalize ⌈(2 : ℝ) ^ ((lam' : ℝ) / 2)⌉₊ = c at hdiag ⊢
  generalize (sigFrame (ksOf j) s fr k).d A A = dA at hdiag ⊢
  generalize (members (sigFrame (ksOf j) s fr k).g (sigFrame (ksOf j) s fr k).piF A).length = m
    at hmem ⊢
  generalize Grid.tRow (Kseq j ^ 6) lam = R
  generalize Kseq j ^ 6 = g at hmem ⊢
  have h1 : dA * (1 + m * ((t + 2) * R)) ≤ c * (1 + g * ((t + 2) * R)) :=
    Nat.mul_le_mul hdiag (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmem) 1)
  nlinarith [Nat.zero_le (c * g * R), Nat.zero_le (c * g), Nat.zero_le c, Nat.zero_le t]

/-- **The amplification step.** -/
theorem tach_succ (j : ℕ) (h : TAch j) : TAch (j + 1) := by
  intro lam hlam fr ctx hK hpos hle t ht
  rw [ksOf_tail_succ]
  have hok := ampOK_ksOf j fr hK hpos
  have hK2 : 2 ≤ Kseq j := SizeAmp_two_le j
  obtain ⟨ks, hks⟩ := SizeAmp_ksOf_cons j
  have hks' : ks = (ksOf j).tail := by rw [hks]; rfl
  -- the parameters after grouping
  obtain ⟨lam', hlam'⟩ : ∃ lam', lam' = gLam (Kseq j)
      ((rho * ((Kseq j ^ 6 : ℕ) : ℝ) ^ 4 + ((Kseq j ^ 6 : ℕ) : ℝ) ^ 3) * lam)
      (((Kseq j ^ 6 : ℕ) : ℝ) ^ 3 * lam) (Kseq j ^ 6) := ⟨_, rfl⟩
  have h1lam' : 1 ≤ lam' := by rw [hlam']; exact le_max_left _ _
  obtain ⟨F, hF⟩ : ∃ F, F = ⌊kseq j * (2 : ℝ) ^ (eseq j * (Kseq j : ℝ) ^ 2 * lam')⌋₊ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = F * (gT lam' (Kseq j ^ 6) (Grid.tRow (Kseq j ^ 6) lam) + 2) :=
    ⟨_, rfl⟩
  have hAT : Grid.ampTerm (Kseq j) (Kseq j ^ 6) lam (eseq j) (kseq j) = X + 2 := by
    rw [hX, hF, hlam']; rfl
  -- one piece choice
  have hsig : ∀ s < 2 ^ nRect ((ksOf j).headD 0 ^ 6),
      tsz (Node.sigma (ksOf j) s (fr :: ctx)) ≤ 2 ^ (Kseq j ^ 7) + (t + 2) * X := by
    intro s _
    have hL0 := SizeAmp_lines j s 0 fr lam hlam hK hpos hle
    obtain ⟨k₀, hk₀, hk₀s⟩ := exists_good_grouping (Kseq j ^ 6) (Kseq j) (by omega)
      (sigFrame (ksOf j) s fr 0).lineD hL0.1 _ _ hL0.2.1 hL0.2.2
    have hs0 := sigFrame_score (ksOf j) s fr k₀
    rw [ksOf_headD] at hs0
    have hk₀score : (sigFrame (ksOf j) s fr k₀).score ≤ 2 ^ lam' := by
      rw [hs0, hlam']; exact hk₀s
    rw [hks]
    refine (tsz_sigma_le (Kseq j) ks s fr ctx (by omega) k₀ hk₀ ((t + 2) * X) ?_).trans ?_
    · intro k _ hsk
      rw [← hks] at hsk ⊢
      rw [hks']
      have hscore : (sigFrame (ksOf j) s fr k).score ≤ 2 ^ lam' := hsk.trans hk₀score
      have hb := frame_bounds_of_score _ lam' hscore
      have hKk : (sigFrame (ksOf j) s fr k).K = Kseq j := by rw [sigFrame_K, ksOf_headD]
      have hgk : (sigFrame (ksOf j) s fr k).g = Kseq j ^ 6 := by rw [sigFrame_g, ksOf_headD]
      have hLk := SizeAmp_lines j s k fr lam hlam hK hpos hle
      have hT := h lam' h1lam' (sigFrame (ksOf j) s fr k) (fr :: ctx) hKk
        (fun a b _ _ => frame_d_pos _ (fun a b hab hb => hLk.1 a b hab (hgk ▸ hb)) a b) hb.1
        ((t + 2) * (gT lam' (Kseq j ^ 6) (Grid.tRow (Kseq j ^ 6) lam) + 2) - 2)
        (fun A z hA => by
          have := amp_class_le j s k fr ctx lam lam' hlam hK hpos hle t ht hscore A
            (hKk ▸ hA) z
          show tsz (Node.classSum _ (fr :: ctx) A z) ≤ _
          omega)
      rw [← hF] at hT
      refine hT.trans (le_of_eq ?_)
      have h2 : 2 ≤ (t + 2) * (gT lam' (Kseq j ^ 6) (Grid.tRow (Kseq j ^ 6) lam) + 2) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      rw [Nat.sub_add_cancel h2, hX]
      ring
    · have := scan_le j
      omega
  have hz := tsz_znf_amp_le (ksOf j) fr ctx hok _ hsig
  rw [ksOf_headD] at hz
  refine hz.trans ?_
  rw [kseq_eseq_succ]
  have ha := amp_arith (Kseq j) hK2 lam hlam (eseq j) (kseq j) (eseq_pos j) (eseq_le_one j)
    (one_le_kseq j) (nRect (Kseq j ^ 6) + Kseq j ^ 7) (nRect_add_le j)
  rw [hAT] at ha
  refine le_trans ?_ (Nat.mul_le_mul_left (t + 2) ha)
  rw [pow_add]
  generalize 2 ^ nRect (Kseq j ^ 6) = a
  have hb : 1 ≤ 2 ^ (Kseq j ^ 7) := Nat.one_le_two_pow
  generalize 2 ^ (Kseq j ^ 7) = b at hb ⊢
  nlinarith [Nat.zero_le (a * b * X), Nat.zero_le (a * X), Nat.zero_le (a * b), Nat.zero_le t,
    Nat.zero_le (a * X * t), Nat.zero_le (a * b * t), Nat.zero_le (a * b * X * t)]

/-- **The size invariant at every level.** -/
theorem tach_all (j : ℕ) : TAch j := by
  induction j with
  | zero => exact tach_zero
  | succ j ih => exact tach_succ j ih

end RingCSP.Alg
