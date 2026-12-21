module

public import RingCSP.UnifSeg.SZAmpOK
public import RingCSP.UnifSeg.SZAmpLineClass
public import RingCSP.UnifSeg.SZBase
public import RingCSP.UnifSeg.AmpSegU
public import RingCSP.UnifSeg.SEhat
public import RingCSP.UnifSeg.SStab
public import RingCSP.UnifSeg.SegProps
public import RingCSP.Unif.UZStep

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private theorem SZStep_foldr_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem SZStep_le_foldr (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem SZStep_d_le (fr : SFrame) (a b : ℕ) (hab : a < b) (hb : b < fr.K) :
    fr.d a b ≤ 2 ^ lamFrS fr := by
  have h : fr.d a b ≤ maxTable (offTable fr.K fr.d) := by
    unfold maxTable offTable
    refine le_trans ?_ (SZStep_le_foldr _ (((List.range fr.K).map
      (fun b => if a = b then 1 else fr.d a b)).foldr max 0) ?_)
    · have := SZStep_le_foldr ((List.range fr.K).map (fun b => if a = b then 1 else fr.d a b))
        (if a = b then 1 else fr.d a b) (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩)
      simpa [show a ≠ b by omega] using this
    · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
      exact ⟨a, by omega, rfl⟩
  refine h.trans ((Nat.le_pow_clog (b := 2) (by norm_num) _).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

private theorem SZStep_ksS (x0 j : ℕ) :
    ksS x0 j = (Khat x0 j, ghat x0 j, lam0 x0 j) :: (ksS x0 j).tail := by
  cases j with
  | zero => simp [ksS]
  | succ j => rw [ksS_succ]; rfl

/-- **Z08.** -/
theorem zachS_step (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ c₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ cp x0, x1S c₀ ≤ x0 → ∀ (j : ℕ) (e D : ℝ), 0 ≤ e → e ≤ 1 → 0 ≤ D →
      ZAchS c1 cp x0 j e D →
      ZAchS c1 cp x0 (j + 1)
        ((1 / Real.sqrt 2 + 8 * zeta j + qC c₀ x0 j) * e + 4 / (Khat x0 j : ℝ) + qC c₀ x0 j)
        (C * (ghat x0 j : ℝ) ^ 4 * (D + 1)) := by
  obtain ⟨c₀, DP, hSt⟩ := stabOf_props c1 hc1
  obtain ⟨C, hC, hAr⟩ := ampSegU_arith c₀
  refine ⟨c₀, C, hC, ?_⟩
  intro cp x0 hx j e D he0 he1 hD hA
  have hx24 : 24 ≤ x0 := le_trans (le_max_left _ _) hx
  have hxc : c₀ + 1 ≤ x0 := le_trans (le_max_right _ _) hx
  intro lam hlam fr ctx pad hK hd hpad t ht
  rw [ksS_succ]
  simp only [List.tail_cons]
  obtain ⟨hpadj, hpadlen⟩ := padOK_succ cp x0 j pad hpad
  set K' := Khat x0 j with hK'def
  set g := ghat x0 j with hgdef
  set l0 := lam0 x0 j with hl0def
  have hl01 : 1 ≤ l0 := Nat.one_le_two_pow
  have hK'2 : 2 ≤ K' := two_le_Khat x0 j (by omega)
  have hKg : K' ≤ g := Khat_le_ghat x0 j
  have hg2 : 2 ≤ g := le_trans hK'2 hKg
  have hfrK : fr.K = g * g := by rw [hK, Khat_succ]
  have hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b := fun a b h1 h2 => (hd a b h1 h2).1
  have hok : ampOKS (ksS x0 j) fr = true := ampOKS_ksS x0 j (by omega) fr hK hpos
  set lam₀ := lamFrS fr with hlam₀
  have hlam₀1 : 1 ≤ lam₀ := one_le_lamFrS fr
  have hlam₀le : lam₀ ≤ lam := lamFrS_le fr lam hlam fun a b h1 h2 => (hd a b h1 h2).2
  have hks : ksS x0 j = (K', g, l0) :: (ksS x0 j).tail := SZStep_ksS x0 j
  have hL0e : hL0 (ksS x0 j) = l0 := hL0_ksS x0 j
  have hGe : hG (ksS x0 j) = g := by rw [hks]; rfl
  set st := stabOf c1 cp pad lam₀ l0 with hstdef
  obtain ⟨hstl, hstm, hPM, hPL, hRM, hRL⟩ := hSt cp pad lam₀ l0 hlam₀1 hl01 hpadlen
  have hmu1 : 1 ≤ st.mu := by rw [hstm]; exact segLen_pos _ _
  have hml : st.mu ≤ st.lam := by rw [hstm, hstl]; exact segLen_le l0 hlam₀1
  have hstl1 : 1 ≤ st.lam := by rw [hstl]; exact hlam₀1
  have hp := segProps st hstl1 hmu1 hml hPM hPL
  have hc : ∀ θ, ((st.crC θ + st.ccC θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * st.lam + ExW c₀ st.lam l0 :=
    segC_le st hl01 hstl1 (by rw [hstm, hstl]) hRM hRL
  obtain ⟨hvA, hvFr, hvHr, hvFc, hvHc⟩ := segVal_bd st hstl1 hmu1 hml hPM hPL
  have h1bd : (1 : ℤ) ≤ 2 ^ 2 ^ ((c₀ + 1) * st.lam) := one_le_pow₀ (by norm_num)
  have hv : ∀ s q a b ℓ, |LfS' (tableOf fr.K fr.d) st g s q a b ℓ| ≤ 2 ^ 2 ^ ((c₀ + 1) * st.lam) ∧
      |RfS' (tableOf fr.K fr.d) st g s q a b ℓ| ≤ 2 ^ 2 ^ ((c₀ + 1) * st.lam) := by
    intro s q a b ℓ
    have h01 : ∀ P : Prop, [Decidable P] →
        |(if P then (1 : ℤ) else 0)| ≤ 2 ^ 2 ^ ((c₀ + 1) * st.lam) := by
      intro P _
      split_ifs
      · simpa using h1bd
      · simp only [abs_zero]; positivity
    constructor
    · unfold LfS'
      by_cases h1 : cS' st g s q ≤ 2 * st.lam
      · simp only [h1, ↓reduceIte]
        by_cases h2 : oS' st g s = true
        · simp only [h2, ↓reduceIte]; exact hvFr _ _ _ _
        · simp only [h2]; exact hvFc _ _ _ _
      · simp only [h1, ↓reduceIte]; exact h01 _
    · unfold RfS'
      by_cases h1 : cS' st g s q ≤ 2 * st.lam
      · simp only [h1, ↓reduceIte]
        by_cases h2 : oS' st g s = true
        · simp only [h2, ↓reduceIte]; exact hvHr _ _ _ _
        · simp only [h2]; exact hvHc _ _ _ _
      · simp only [h1, ↓reduceIte]
        by_cases h3 : ℓ < d1N g (tbl (tableOf fr.K fr.d)) q * d2N g (tbl (tableOf fr.K fr.d)) q
        · simp only [h3, ↓reduceIte]
          by_cases h2 : oS' st g s = true
          · simp only [h2, ↓reduceIte]; exact hvA _ _ _ _ _
          · simp only [h2]; exact hvA _ _ _ _ _
        · simp only [h3, ↓reduceIte, abs_zero]; positivity
  have hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ st.lam := by
    intro a b h1 h2; rw [hstl]; exact SZStep_d_le fr a b h1 h2
  set ks' := (ksS x0 j).tail with hks'
  have ht' : ∀ A z, A < g * g → uwzS c1 cp (SNode.oracleNode (fr :: ctx) A z) ≤ t := by
    intro A z hA'; exact ht A z (by rw [hfrK]; exact hA')
  set tc := costS K' e D (lamC (WampS g st.lam l0 c₀) (Pamp g st.lam) g K' (zeta j))
    (tC (WampS g st.lam l0 c₀) (Pamp g st.lam) g K' (zeta j) ((t + 2) * lineT g st.lam (c₀ + 1)))
    with htc
  have hsig : ∀ s < (stabOf c1 cp pad (lamFrS fr) (hL0 (ksS x0 j))).NC ^ nRect (hG (ksS x0 j)),
      uwzS c1 cp (.sigma (ksS x0 j) pad (stabOf c1 cp pad (lamFrS fr) (hL0 (ksS x0 j))) s
        (fr :: ctx)) ≤ K' ^ g + 1 + tc := by
    intro s _
    rw [hL0e]
    obtain ⟨k₀, hk₀, hcl⟩ := ampS_class c1 cp fr g K' l0 ks' st s hg2 hfrK hstl1 hl01 hpos hle
      hp hc (hv s) hK'2 hKg (zeta j) (zeta_pos j) (le_trans (zeta_le j) (by norm_num))
      (G2_ghat x0 j hx24) ctx t ht'
    rw [hks]
    refine uwzS_sigma_le c1 cp K' g l0 ks' pad st s fr ctx (by omega) k₀ hk₀ tc ?_
    intro k hk hsc
    obtain ⟨hdk, htk⟩ := hcl k hk hsc
    have hKk : (ampFrameS ((K', g, l0) :: ks') st s fr k).K = K' := rfl
    exact hA _ (le_max_left _ _) (ampFrameS ((K', g, l0) :: ks') st s fr k) (fr :: ctx) pad hKk
      (fun A B h1 h2 => hdk A B h1 (by rw [hKk] at h2; exact h2)) hpadj _
      (fun A z h => htk A z (by rw [hKk] at h; exact h))
  have hmain := uwzS_znf_amp_le c1 cp (ksS x0 j) pad fr ctx hok _ hsig
  rw [hL0e, hGe] at hmain
  refine hmain.trans ?_
  have hNC : st.NC ^ nRect g = st.NB ^ (nSeg st.lam (segLen st.lam l0) * nRect g) := by
    rw [STab.NC, ← pow_mul, STab.ns, hstm, hstl]
  have hn : st.NB ≤ (2 * segLen st.lam l0) ^ c₀ := by
    have := NB_le st hmu1 hml hPM hPL
    rw [hstm] at this; rw [hstl]; exact this
  rw [hNC, Khat_succ]
  have := hAr K' g st.lam lam l0 st.NB e D (zeta j) hK'2 hKg hstl1 hl01 he0 he1 hD (zeta_pos j)
    (zeta_le j) (G1_ghat x0 j hx24) (by exact_mod_cast G3_ghat x0 j (c₀ + 1) hxc) hn
    (by rw [hstl]; exact hlam₀le) t
  exact this

theorem zachS_seq (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ c₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ cp x0, x1S c₀ ≤ x0 → ∀ j,
      ZAchS c1 cp x0 j (ehatS c₀ x0 j) (Dhat x0 C j) := by
  obtain ⟨c₀, C, hC1, hstep⟩ := zachS_step c1 hc1
  refine ⟨c₀, C, hC1, ?_⟩
  intro cp x0 hx j
  have hC0 : 0 ≤ C := by linarith
  induction j with
  | zero => exact zachS_zero c1 cp x0
  | succ j ih =>
    exact hstep cp x0 hx j _ _ (ehatS_pos c₀ x0 j).le (ehatS_le_one c₀ x0 j hx)
      (Dhat_nonneg x0 C hC0 j) ih

end RingCSP.UnifSeg
