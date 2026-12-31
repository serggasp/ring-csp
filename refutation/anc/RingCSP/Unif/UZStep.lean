module

public import RingCSP.Unif.UZAmpOK
public import RingCSP.Unif.UZAmpClass
public import RingCSP.Unif.UZArith
public import RingCSP.Unif.UZComb
public import RingCSP.Rcsp.SqrtParams
public import RingCSP.Rcsp.SqrtParams2

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

private theorem UZStep_foldr_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem UZStep_le_foldr (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem UZStep_le_maxTable (N : ℕ) (d : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < N)
    (hb : b < N) : d a b ≤ maxTable (tableOf N d) := by
  unfold maxTable tableOf
  refine le_trans ?_ (UZStep_le_foldr _ (((List.range N).map (d a)).foldr max 0) ?_)
  · exact UZStep_le_foldr _ _ (List.mem_map.2 ⟨b, List.mem_range.2 hb, rfl⟩)
  · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply]
    exact ⟨a, ha, rfl⟩

private theorem UZStep_d_le (fr : UFrame) (a b : ℕ) (hab : a < b) (hb : b < fr.K) :
    fr.d a b ≤ 2 ^ lamFr fr := by
  have h := UZStep_le_maxTable fr.K (fun a b => if a = b then 1 else fr.d a b) a b
    (by omega) hb
  simp only [show a ≠ b by omega, ite_false] at h
  refine h.trans ((Nat.le_pow_clog (b := 2) (by norm_num) _).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

private theorem UZStep_ksU (x0 j : ℕ) :
    ksU x0 j = (Khat x0 j, ghat x0 j) :: (ksU x0 j).tail := by
  cases j with
  | zero => rfl
  | succ j => rw [ksU_succ]; rfl

/-- **Z05f.** -/
theorem zach_step (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ x₁ : ℕ, ∀ x0, x₁ ≤ x0 → ∀ (j : ℕ) (e D : ℝ), 0 ≤ e → e ≤ 1 → 0 ≤ D →
      ZAch c1 x0 j e D →
      ZAch c1 x0 (j + 1) ((1 / Real.sqrt 2 + 8 * zeta j) * e + 4 / (Khat x0 j : ℝ))
        (C * (ghat x0 j : ℝ) ^ 4 * (D + 1)) := by
  obtain ⟨c₀, DP, hTab⟩ := tab_props c1 hc1
  obtain ⟨C, hC, hAr⟩ := ampU_arith c₀ DP
  refine ⟨C, hC, max 24 c₀, ?_⟩
  intro x0 hx j e D he0 he1 hD hA
  have hx24 : 24 ≤ x0 := le_trans (le_max_left _ _) hx
  have hxc : c₀ ≤ x0 := le_trans (le_max_right _ _) hx
  intro lam hlam fr ctx hK hd t ht
  rw [ksU_succ]
  simp only [List.tail_cons]
  set K' := Khat x0 j with hK'def
  set g := ghat x0 j with hgdef
  have hK'2 : 2 ≤ K' := two_le_Khat x0 j (by omega)
  have hKg : K' ≤ g := Khat_le_ghat x0 j
  have hg2 : 2 ≤ g := le_trans hK'2 hKg
  have hfrK : fr.K = g * g := by rw [hK, Khat_succ]
  have hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b := fun a b h1 h2 => (hd a b h1 h2).1
  have hok : ampOKU (ksU x0 j) fr = true := ampOKU_ksU x0 j (by omega) fr hK hpos
  set lam₀ := lamFr fr with hlam₀
  have hlam₀1 : 1 ≤ lam₀ := one_le_lamFr fr
  have hlam₀le : lam₀ ≤ lam := lamFr_le fr lam hlam fun a b h1 h2 => (hd a b h1 h2).2
  set tab := piecesTab c1 lam₀ with htabdef
  obtain ⟨htl, hp⟩ := hTab lam₀ hlam₀1
  have hp' : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf
      tab.hcf := by rw [htl]; exact hp
  have htl1 : 1 ≤ tab.lam := by rw [htl]; exact hlam₀1
  have hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ tab.lam := by
    intro a b h1 h2; rw [htl]; exact UZStep_d_le fr a b h1 h2
  have hhead : (ksU x0 j).headD (0, 0) = (K', g) := by
    rw [UZStep_ksU]; rfl
  set ks' := (ksU x0 j).tail with hks'
  have hks : ksU x0 j = (K', g) :: ks' := UZStep_ksU x0 j
  have ht' : ∀ A z, A < g * g → uwz c1 (UNode.oracleNode (fr :: ctx) A z) ≤ t := by
    intro A z hA'; exact ht A z (by rw [hfrK]; exact hA')
  set tc := costS K' e D (lamC (Wamp g tab.lam DP) (Pamp g tab.lam) g K' (zeta j))
    (tC (Wamp g tab.lam DP) (Pamp g tab.lam) g K' (zeta j) ((t + 2) * lineT g tab.lam c₀))
    with htc
  have hsig : ∀ s < tab.N ^ nRect ((ksU x0 j).headD (0, 0)).2,
      uwz c1 (UNode.sigma (ksU x0 j) tab s (fr :: ctx)) ≤ K' ^ g + 1 + tc := by
    intro s _
    obtain ⟨k₀, hk₀, hcl⟩ := ampU_class c1 fr g K' ks' tab s hg2 hfrK htl1 hpos hle hp' hK'2 hKg
      (zeta j) (zeta_pos j) (le_trans (zeta_le j) (by norm_num)) (G2_ghat x0 j hx24) ctx t ht'
    rw [hks]
    refine uwz_sigma_le c1 K' g ks' tab s fr ctx (by omega) k₀ hk₀ tc ?_
    intro k hk hsc
    obtain ⟨hdk, htk⟩ := hcl k hk hsc
    have hKk : (ampFrame ((K', g) :: ks') tab s fr k).K = K' := rfl
    exact hA _ (le_max_left _ _) (ampFrame ((K', g) :: ks') tab s fr k) (fr :: ctx) hKk
      (fun A B h1 h2 => hdk A B h1 (by rw [hKk] at h2; exact h2)) _
      (fun A z h => htk A z (by rw [hKk] at h; exact h))
  have hmain := uwz_znf_amp_le c1 (ksU x0 j) fr ctx hok _ hsig
  rw [hhead] at hmain
  refine hmain.trans ?_
  rw [Khat_succ]
  have := hAr K' g tab.lam lam tab.N e D (zeta j) hK'2 hKg htl1 he0 he1 hD (zeta_pos j)
    (zeta_le j) (G1_ghat x0 j hx24) (G3_ghat x0 j c₀ hxc) hp'.n_le (by rw [htl]; exact hlam₀le) t
  simpa only [add_assoc] using this

end RingCSP.Unif
