module

public import RingCSP.Unif.UZComb
public import RingCSP.Unif.UZGroup
public import RingCSP.Unif.UNBlock
public import RingCSP.Unif.UNRtCard
public import RingCSP.Rcsp.GeneralS
public import RingCSP.Rcsp.Grouping
public import RingCSP.Rcsp.GroupSolveS
public import RingCSP.Alg.CMergeZ

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

private theorem UZGen_Khat_pos (x0 : ℕ) : ∀ j, 1 ≤ Khat x0 j
  | 0 => Nat.one_le_two_pow
  | j + 1 => by
    simp only [Khat]
    exact Nat.one_le_pow _ _ (Nat.mul_pos (by positivity) (UZGen_Khat_pos x0 j))

private theorem UZGen_groupMap_lt (g K k a : ℕ) (hK : 1 ≤ K) (ha : a < g) :
    groupMap g K k a < K := by
  have h := mrDigit_lt (List.replicate g K) k a (by simp [ha]; omega)
  simpa [groupMap, ha] using h

private theorem UZGen_d_pos (S : Shape) (x : ℕ) : 1 ≤ (sdata S).d x := by
  unfold SData.d sdata
  by_cases hx : x < S.n
  · rw [List.getD_eq_getElem _ _ (by simpa using hx)]
    simp only [List.getElem_ofFn]
    exact S.dom_pos _
  · rw [List.getD_eq_default _ _ (by simpa using hx)]

private theorem UZGen_edgeS_pos (S : Shape) (a b : ℕ) : 1 ≤ edgeS (sdata S) a b := by
  unfold edgeS
  refine List.prod_pos (R := ℕ) fun x hx => ?_
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  exact UZGen_d_pos S y

private theorem UZGen_cdProd_pos (N : ℕ) (d : ℕ → ℕ → ℕ) (hd : ∀ a b, 1 ≤ d a b) (μ : ℕ → ℕ)
    (A B : ℕ) : 1 ≤ (shapeCG N d).cdProd μ A B := by
  unfold CG.cdProd
  refine List.prod_pos (R := ℕ) fun x hx => ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
  exact hd _ _

private theorem UZGen_sum_erase (g : ℕ) (f : ℕ → ℕ → ℝ) (a : Fin g) :
    ∑ b ∈ (Finset.range g).erase a.1, f a b = ∑ b ∈ Finset.univ.erase a, f a b := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.2 a.2), Finset.sum_erase_eq_sub (Finset.mem_univ a),
    Fin.sum_univ_eq_sum_range (fun b => f a b)]

private theorem UZGen_sum_fin (g : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a, f a b =
      ∑ a : Fin g, ∑ b ∈ Finset.univ.erase a, f a b := by
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ (Finset.range g).erase a, f a b)]
  exact Finset.sum_congr rfl fun a _ => UZGen_sum_erase g f a

private theorem UZGen_bridge (S : Shape) (g : ℕ) (hg : 0 < g) (N : ℕ) (hN : N = S.m)
    (d : ℕ → ℕ → ℕ)
    (hd : ∀ a b : Fin S.m, a < b → d a b = Fintype.card ((RT.rtGI S).D s(a, b)))
    (μ : ℕ → ℕ) (hμ : ∀ c : Fin S.m, μ c = (RT.blockOf S g hg c).val)
    (hμN : ∀ a < N, μ a < g) (A B : Fin g) :
    (shapeCG N d).cdProd μ A B =
      Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D s(A, B)) := by
  subst hN
  refine (CG.cmerge_d_card (shapeCG S.m d) g μ hμN A B).trans ?_
  have hπ : ∀ e : Sym2 (Fin S.m),
      e.map (fun a : Fin S.m => (⟨μ a, hμN a a.2⟩ : Fin g)) = e.map (RT.blockOf S g hg) := fun e => by
    congr 1; exact funext fun a => Fin.ext (hμ a)
  erw [GI.card_merge_D, GI.card_merge_D]
  show ∏ e : {e : {e : Sym2 (Fin S.m) // ¬ e.IsDiag} //
      e.1.map (fun a : Fin S.m => (⟨μ a, hμN a a.2⟩ : Fin g)) = s(A, B)},
      Fintype.card (Fin (toSym2 S.m d e.1.1)) =
    ∏ e : {e : {e : Sym2 (RT.rtGI S).ι // ¬ e.IsDiag} // e.1.map (RT.blockOf S g hg) = s(A, B)},
      Fintype.card ((RT.rtGI S).D e.1.1)
  refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun e => by rw [hπ]) _ _ fun x => ?_
  obtain ⟨⟨e, he⟩, _⟩ := x
  induction e using Sym2.ind with
  | h a b =>
    show Fintype.card (Fin (toSym2 S.m d s(a, b))) = Fintype.card ((RT.rtGI S).D s(a, b))
    rw [Fintype.card_fin]
    show d (min a.1 b.1) (max a.1 b.1) = _
    have hab : a ≠ b := fun h => he (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left (Fin.lt_def.1 h).le, max_eq_right (Fin.lt_def.1 h).le]
      exact hd a b h
    · rw [min_eq_right (Fin.lt_def.1 h).le, max_eq_left (Fin.lt_def.1 h).le, hd b a h]
      exact congrArg (fun e => Fintype.card ((RT.rtGI S).D e)) Sym2.eq_swap

private theorem UZGen_cProd_le (S : Shape) (c : Fin S.m) :
    cProd (sdata S) c ≤ ⌈(2 : ℝ) ^ S.maxWidth⌉₊ := by
  rw [cProd_card]
  have hA : Fintype.card (S.Assign (S.scope c)) = ∏ x ∈ S.scope c, S.dom x := by
    simp only [Shape.Assign, Fintype.card_pi, Fintype.card_fin]
    exact Finset.prod_coe_sort (S.scope c) (fun x => S.dom x)
  have hAr : (Fintype.card (S.Assign (S.scope c)) : ℝ) = (2 : ℝ) ^ S.cwidth c := by
    rw [hA, Shape.cwidth, Real.rpow_sum_of_pos (by norm_num)]
    push_cast
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Shape.width, Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast S.dom_pos x)]
  have h2 : (2 : ℝ) ^ S.cwidth c ≤ 2 ^ S.maxWidth :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_ciSup (Set.finite_range _).bddAbove c)
  have h3 : (Fintype.card (S.Assign (S.scope c)) : ℝ) ≤ ⌈(2 : ℝ) ^ S.maxWidth⌉₊ := by
    rw [hAr]; exact h2.trans (Nat.le_ceil _)
  exact_mod_cast h3

private theorem UZGen_ksU (x0 j : ℕ) : ksU x0 j = (Khat x0 j, ghat x0 j) :: (ksU x0 j).tail := by
  simp [ksU, List.range_succ]

/-- **Z04.** -/
theorem uwz_root_le_general (c1 x0 j : ℕ) {e D : ℝ} (hA : ZAch c1 x0 j e D) (S : Shape)
    (hS : S.Reduced) :
    uwz c1 (.root (ksU x0 j) (sdata S)) ≤
      Khat x0 j ^ (Khat x0 j ^ 6) + 1 +
        generalCostG (Khat x0 j) e D S.totalWidth S.maxWidth S.m := by
  set K := Khat x0 j with hKdef
  have hK : 1 ≤ K := UZGen_Khat_pos x0 j
  set g := K ^ 6 with hgdef
  have hg : 0 < g := pow_pos (by omega) 6
  set sd := sdata S with hsd
  set L := S.totalWidth
  set B := S.maxWidth
  have hN : sd.sc.length = S.m := by simp [hsd, sdata]
  set Dl := (shapeCG sd.sc.length (edgeS sd)).cdProd (blockS g sd) with hDl
  have hLine : ∀ k, (genFrameU sd K k).lineD = Dl := fun k => by
    show (shapeCG sd.sc.length (edgeS sd)).cdProd
      (blockS (listOf (K ^ 6) (groupMap (K ^ 6) K k)).length sd) = Dl
    simp [listOf, hDl, hgdef]
  have hbr : ∀ A B : Fin g, Dl A B =
      Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D s(A, B)) :=
    UZGen_bridge S g hg _ hN (edgeS sd) (fun a b hab => edgeS_card S a b (ne_of_lt hab))
      (blockS g sd) (fun c => blockS_eq_blockOf S hS g hg c) (fun a _ => blockS_lt g hg sd a)
  have hbr2 : ∀ a b : Fin g, Dl (min a.1 b.1) (max a.1 b.1) =
      Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D s(a, b)) := by
    intro a b
    rcases le_total a b with h | h
    · rw [min_eq_left (Fin.le_def.1 h), max_eq_right (Fin.le_def.1 h)]
      exact hbr a b
    · rw [min_eq_right (Fin.le_def.1 h), max_eq_left (Fin.le_def.1 h), hbr b a]
      exact congrArg (fun E => Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D E))
        Sym2.eq_swap
  have hDpos : ∀ a b, 1 ≤ Dl a b :=
    UZGen_cdProd_pos _ _ (UZGen_edgeS_pos S) _
  have hW : ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a,
      Real.logb 2 (Dl (min a b) (max a b)) ≤ 2 * L := by
    rw [UZGen_sum_fin g (fun a b => Real.logb 2 (Dl (min a b) (max a b)))]
    simp only [hbr2]
    exact RT.blocks_W S g hg hS
  have hP : ∀ a < g, ∑ b ∈ (Finset.range g).erase a,
      Real.logb 2 (Dl (min a b) (max a b)) ≤ 2 * tau L B g := by
    intro a ha
    rw [UZGen_sum_erase g (fun a b => Real.logb 2 (Dl (min a b) (max a b))) ⟨a, ha⟩]
    have h' : ∀ b : Fin g, Dl (min a b.1) (max a b.1) =
        Fintype.card (((RT.rtGI S).merge (RT.blockOf S g hg)).D s(⟨a, ha⟩, b)) :=
      fun b => hbr2 ⟨a, ha⟩ b
    simp only [h']
    exact RT.blocks_P S g hg hS ⟨a, ha⟩
  obtain ⟨k, -, hks⟩ := exists_good_grouping g K hK Dl (fun a b _ _ => hDpos a b) _ _ hW hP
  set lam := gLam K (2 * L) (2 * tau L B g) g with hlam
  obtain ⟨k₀, hk₀, hk₀s⟩ := exists_gen_candidate sd K hK (groupMap g K k)
    (fun a ha => UZGen_groupMap_lt g K k a hK ha)
  rw [hLine 0] at hk₀s
  have hk₀score : (genFrameU sd K k₀).score ≤ 2 ^ lam := hk₀s ▸ hks
  conv_lhs => rw [UZGen_ksU]
  refine uwz_root_le c1 K (ghat x0 j) (ksU x0 j).tail sd hK k₀ hk₀ _ ?_
  intro k' _ hsk
  have hscore : (genFrameU sd K k').score ≤ 2 ^ lam := hsk.trans hk₀score
  set fr := genFrameU sd K k' with hfr
  have hfrK : fr.K = K := rfl
  have hfrg : fr.g = g := by simp [hfr, genFrameU, UFrame.g, UFrame.pi, listOf, hgdef]
  have hfrD : fr.lineD = Dl := hLine k'
  have hmemN : ∀ a v, v ∈ members fr.bN fr.mu a → v < S.m := by
    intro a v hv
    have := (List.mem_filter.1 hv).1
    rw [List.mem_range] at this
    rw [← hN]; exact this
  have hmemL : ∀ a, (members fr.bN fr.mu a).length ≤ S.m := by
    intro a
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range]; exact hN.le
  have hline : ∀ a w, a < g → uwz c1 (.lineSum fr [] a w) ≤ t2 L B g S.m := by
    intro a w ha
    refine (uwz_lineSum_le c1 fr [] a w (1 + ⌈(2 : ℝ) ^ B⌉₊) ?_).trans ?_
    · intro v w' hv
      show uwz c1 (.rtSumS sd v w') ≤ _
      rw [uwz_rtSumS]
      have := UZGen_cProd_le S ⟨v, hmemN a v hv⟩
      exact Nat.add_le_add_left this 1
    · have hd : fr.lineD a a ≤ ⌈(2 : ℝ) ^ tau L B g⌉₊ := by
        rw [hfrD]
        have h1 := hbr ⟨a, ha⟩ ⟨a, ha⟩
        have h2 := RT.bk_innerAsg_card_le S g hg hS ⟨a, ha⟩
        erw [GI.card_innerAsg] at h2
        erw [GI.card_merge_D] at h1
        rw [h1]; exact h2
      have hm := hmemL a
      unfold t2 t1
      generalize fr.lineD a a = DA at hd ⊢
      generalize (members fr.bN fr.mu a).length = M at hm ⊢
      generalize ⌈(2 : ℝ) ^ tau L B g⌉₊ = C at hd ⊢
      generalize ⌈(2 : ℝ) ^ B⌉₊ = C'
      have h5 : 1 + M * (1 + C') ≤ S.m * (2 * C' + 1 + 1) + 2 := by
        have : M * (1 + C') ≤ S.m * (1 + C') := Nat.mul_le_mul_right _ hm
        nlinarith
      have h6 : DA * (1 + M * (1 + C')) ≤ C * (S.m * (2 * C' + 1 + 1) + 2) :=
        Nat.mul_le_mul hd h5
      omega
  refine (hA lam (le_max_left _ _) fr [] hfrK ?_ (gT lam g (t2 L B g S.m)) ?_).trans
    (le_of_eq rfl)
  · intro a b hab hb
    refine ⟨?_, (d_le_of_score fr lam hscore a b (by omega) hb).1 (ne_of_lt hab)⟩
    show 1 ≤ (shapeCG fr.g fr.lineD).cdProd fr.piF a b
    exact UZGen_cdProd_pos _ _ (fun a b => hfrD ▸ hDpos a b) _ _ _
  · intro A z hA'
    show uwz c1 (.classSum fr [] A z) ≤ _
    refine (uwz_classSum_le c1 fr [] A z (t2 L B g S.m) fun a w ha => ?_).trans ?_
    · have := (List.mem_filter.1 ha).1
      rw [List.mem_range, hfrg] at this
      exact hline a w this
    · have hdiag := (d_le_of_score fr lam hscore A A hA' hA').2 rfl
      have hmem : (members fr.g fr.piF A).length ≤ g := by
        refine (List.length_filter_le _ _).trans ?_
        rw [List.length_range, hfrg]
      unfold gT
      generalize ⌈(2 : ℝ) ^ ((lam : ℝ) / 2)⌉₊ = c at hdiag ⊢
      generalize fr.d A A = dA at hdiag ⊢
      generalize (members fr.g fr.piF A).length = M at hmem ⊢
      generalize t2 L B g S.m = R
      have h1 : dA * (1 + M * R) ≤ c * (1 + g * R) :=
        Nat.mul_le_mul hdiag (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmem) 1)
      nlinarith [Nat.zero_le (c * g * R), Nat.zero_le (c * g), Nat.zero_le c]

end RingCSP.Unif
