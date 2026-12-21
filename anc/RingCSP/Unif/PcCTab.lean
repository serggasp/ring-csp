module

public import RingCSP.Unif.PcCMod

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-! Private helpers (prefixed `PcCTab_`). -/

private theorem PcCTab_len {α : Type} (n L : ℕ) (g : ℕ → List α)
    (hg : ∀ i < n, (g i).length = L) :
    ((List.range n).flatMap g).length = n * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
      ih (fun i hi => hg i (by omega))]
    simp [hg n (by omega)]
    ring

private theorem PcCTab_getD {α : Type} (n L : ℕ) (g : ℕ → List α)
    (hg : ∀ i < n, (g i).length = L) (i j : ℕ) (hi : i < n) (hj : j < L) (d : α) :
    ((List.range n).flatMap g).getD (i * L + j) d = (g i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range n).flatMap g).length = n * L :=
      PcCTab_len n L g (fun i hi => hg i (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact ih (fun k hk => hg k (by omega)) h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega)]
      simp [hlen]

private theorem PcCTab_getD_map {α : Type} (N θ : ℕ) (f : ℕ → α) (d : α) (h : θ < N) :
    ((List.range N).map f).getD θ d = f θ := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Two-level lookup in `facTab`-shaped lists. -/
private theorem PcCTab_fac2 (B K : ℕ) (F : ℕ → ℕ → ℕ → ℤ) (a b ℓ : ℕ) (ha : a < B) (hb : b < B)
    (hℓ : ℓ < K) (d : ℤ) :
    ((List.range B).flatMap fun a' => (List.range B).flatMap fun b' =>
      (List.range K).map fun ℓ' => F a' b' ℓ').getD ((a * B + b) * K + ℓ) d = F a b ℓ := by
  have hg1 : ∀ i < B, ((List.range B).flatMap fun b' =>
      (List.range K).map fun ℓ' => F i b' ℓ').length = B * K :=
    fun i _ => PcCTab_len B K _ (fun _ _ => by simp)
  have hlt : b * K + ℓ < B * K := by nlinarith
  rw [show (a * B + b) * K + ℓ = a * (B * K) + (b * K + ℓ) by ring]
  rw [PcCTab_getD B (B * K) (fun a' => (List.range B).flatMap fun b' =>
      (List.range K).map fun ℓ' => F a' b' ℓ') hg1 a (b * K + ℓ) ha hlt]
  rw [PcCTab_getD B K (fun b' => (List.range K).map fun ℓ' => F a b' ℓ')
      (fun _ _ => by simp) b ℓ hb hℓ]
  rw [PcCTab_getD_map K ℓ (fun ℓ' => F a b ℓ') d hℓ]

/-- Lookup in `facTab` (one piece `θ`). -/
private theorem PcCTab_fac (N B : ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) (θ a b ℓ K : ℕ)
    (hθ : θ < N) (ha : a < B) (hb : b < B) (hK : K = 2 ^ c θ) (hℓ : ℓ < K) :
    ((facTab N B c F).getD θ []).getD ((a * B + b) * K + ℓ) 0 = F θ a b ℓ := by
  unfold facTab
  rw [PcCTab_getD_map N θ _ _ hθ]
  subst hK
  exact PcCTab_fac2 B (2 ^ c θ) (F θ) a b ℓ ha hb hℓ 0

/-- Lookup in the four-fold table of `A`. -/
private theorem PcCTab_A (N B : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (θ x y u v : ℕ) (hθ : θ < N)
    (hx : x < B) (hy : y < B) (hu : u < B) (hv : v < B) :
    (((List.range N).map fun θ' => (List.range B).flatMap fun x' =>
      (List.range B).flatMap fun y' => (List.range B).flatMap fun u' =>
      (List.range B).map fun v' => F θ' x' y' u' v').getD θ []).getD
      (((x * B + y) * B + u) * B + v) 0 = F θ x y u v := by
  rw [PcCTab_getD_map N θ _ _ hθ]
  have hg1 : ∀ i < B, ((List.range B).flatMap fun y' => (List.range B).flatMap fun u' =>
      (List.range B).map fun v' => F θ i y' u' v').length = B * (B * B) :=
    fun i _ => PcCTab_len B (B * B) _ (fun y' _ => PcCTab_len B B _ (fun _ _ => by simp))
  have hg2 : ∀ i < B, ((List.range B).flatMap fun u' =>
      (List.range B).map fun v' => F θ x i u' v').length = B * B :=
    fun i _ => PcCTab_len B B _ (fun _ _ => by simp)
  have hg3 : ∀ i < B, ((List.range B).map fun v' => F θ x y i v').length = B :=
    fun i _ => by simp
  have h1 : u * B + v < B * B := by nlinarith
  have h2 : y * (B * B) + (u * B + v) < B * (B * B) := by
    have := Nat.mul_le_mul_right (B * B) (Nat.succ_le_of_lt hy)
    nlinarith
  rw [show ((x * B + y) * B + u) * B + v = x * (B * (B * B)) + (y * (B * B) + (u * B + v)) by ring]
  rw [PcCTab_getD B (B * (B * B)) (fun x' => (List.range B).flatMap fun y' =>
      (List.range B).flatMap fun u' => (List.range B).map fun v' => F θ x' y' u' v') hg1 x _ hx h2]
  rw [PcCTab_getD B (B * B) (fun y' => (List.range B).flatMap fun u' =>
      (List.range B).map fun v' => F θ x y' u' v') hg2 y _ hy h1]
  rw [PcCTab_getD B B (fun u' => (List.range B).map fun v' => F θ x y u' v') hg3 u v hu hv]
  rw [PcCTab_getD_map B v (fun v' => F θ x y u v') 0 hv]

/-- The `θ`-th table entry of `crf` (row bits). -/
private theorem PcCTab_crf' (c1 lam θ : ℕ) (hθ : θ < 4 * hchC lam + 1) :
    (piecesTab c1 lam).crf θ = Nat.clog 2 (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length := by
  simp only [PTab.crf, piecesTab, tabOfOps]
  rw [PcCTab_getD_map _ θ _ 0 hθ]

private theorem PcCTab_ccf' (c1 lam θ : ℕ) (hθ : θ < 4 * hchC lam + 1) :
    (piecesTab c1 lam).ccf θ = Nat.clog 2 (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length := by
  simp only [PTab.ccf, piecesTab, tabOfOps]
  rw [PcCTab_getD_map _ θ _ 0 hθ]

private theorem PcCTab_N (c1 lam : ℕ) : (piecesTab c1 lam).N = 4 * hch lam + 1 := by
  simp only [piecesTab, tabOfOps, hchC_eq]

private theorem PcCTab_lam (c1 lam : ℕ) : (piecesTab c1 lam).lam = lam := rfl

private theorem PcCTab_crU (c1 lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) :
    (piecesTab c1 lam).crf θ = crU lam θ := by
  have hθC : θ < 4 * hchC lam + 1 := by rw [hchC_eq]; exact hθ
  simp only [PcCTab_crf' c1 lam θ hθC, hchC_eq, crU, sθ]

private theorem PcCTab_ccU (c1 lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) :
    (piecesTab c1 lam).ccf θ = ccU lam θ := by
  have hθC : θ < 4 * hchC lam + 1 := by rw [hchC_eq]; exact hθ
  simp only [PcCTab_ccf' c1 lam θ hθC, hchC_eq, ccU, sθ]

private theorem PcCTab_Af (c1 lam θ : ℕ) (hθ : θ < 4 * hch lam + 1)
    (hA : ∀ x y u v, |ApcU lam θ x y u v| ≤ 2 ^ (2 ^ (c1 * lam))) (x y u v : ℕ) :
    (piecesTab c1 lam).Af θ x y u v = ApcU lam θ x y u v := by
  have hθC : θ < 4 * hchC lam + 1 := by rw [hchC_eq]; exact hθ
  unfold PTab.Af
  split_ifs with hbox
  · rw [PcCTab_lam]
    refine (PcCTab_A (4 * hchC lam + 1) (2 ^ lam)
      (fun θ x y u v => signedOf (MC c1 lam) (AC (MOps c1 lam) (hchC lam)
        (hTab (MOps c1 lam) (4 * hchC lam)) (eTab (MOps c1 lam) (4 * hchC lam)) θ x y u v))
      θ x y u v hθC hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2).trans ?_
    exact signedOf_AC c1 lam θ x y u v hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2 (hA x y u v)
  · rw [PcCTab_lam] at hbox
    unfold ApcU
    rw [if_neg hbox]

private theorem PcCTab_frf (c1 lam θ : ℕ) (hθ : θ < 4 * hch lam + 1)
    (hb : ∀ a b ℓ, |frU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) (a b ℓ : ℕ) :
    (piecesTab c1 lam).frf θ a b ℓ = frU lam θ a b ℓ := by
  have hθC : θ < 4 * hchC lam + 1 := by rw [hchC_eq]; exact hθ
  have hL : (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length
      = (rowL (hch lam) (sθ lam θ)).length := by
    rw [hchC_eq]; rfl
  have hK : 2 ^ crU lam θ
      = 2 ^ (Nat.clog 2 (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length) := by
    simp only [crU, hL]
  have hcr : (piecesTab c1 lam).crf θ = crU lam θ := PcCTab_crU c1 lam θ hθ
  unfold PTab.frf PTab.facf
  split_ifs with hbox
  · rw [PcCTab_lam, hcr] at hbox
    rw [PcCTab_lam, hcr]
    refine (PcCTab_fac (4 * hchC lam + 1) (2 ^ lam)
      (fun θ => Nat.clog 2 (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length)
      (fun θ a b ℓ => if ℓ < (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length then
          signedOf (MC c1 lam) (frC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
            (eTab (MOps c1 lam) (4 * hchC lam)) θ a b ℓ) else 0)
      θ a b ℓ (2 ^ crU lam θ) hθC hbox.1 hbox.2.1 hK hbox.2.2).trans ?_
    simp only [hL]
    by_cases hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length
    · rw [if_pos hℓ]
      exact signedOf_frC c1 lam θ a b ℓ hℓ hbox.1 hbox.2.1 (hb a b ℓ) (Nat.lt_succ_iff.mp hθ)
    · rw [if_neg hℓ]
      unfold frU
      rw [if_neg (fun h => hℓ h.1)]
  · rw [PcCTab_lam, hcr] at hbox
    unfold frU
    rw [if_neg (fun h => hbox ⟨h.2.1, h.2.2,
      lt_of_lt_of_le h.1 (Nat.le_pow_clog one_lt_two _)⟩)]

private theorem PcCTab_hrf (c1 lam θ : ℕ) (hθ : θ < 4 * hch lam + 1)
    (hb : ∀ a b ℓ, |hrU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) (a b ℓ : ℕ) :
    (piecesTab c1 lam).hrf θ a b ℓ = hrU lam θ a b ℓ := by
  have hθC : θ < 4 * hchC lam + 1 := by rw [hchC_eq]; exact hθ
  have hL : (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length
      = (rowL (hch lam) (sθ lam θ)).length := by
    rw [hchC_eq]; rfl
  have hK : 2 ^ crU lam θ
      = 2 ^ (Nat.clog 2 (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length) := by
    simp only [crU, hL]
  have hcr : (piecesTab c1 lam).crf θ = crU lam θ := PcCTab_crU c1 lam θ hθ
  unfold PTab.hrf PTab.facf
  split_ifs with hbox
  · rw [PcCTab_lam, hcr] at hbox
    rw [PcCTab_lam, hcr]
    refine (PcCTab_fac (4 * hchC lam + 1) (2 ^ lam)
      (fun θ => Nat.clog 2 (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length)
      (fun θ a b ℓ => if ℓ < (rowL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length then
          signedOf (MC c1 lam) (hrC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
            (eTab (MOps c1 lam) (4 * hchC lam)) θ a b ℓ) else 0)
      θ a b ℓ (2 ^ crU lam θ) hθC hbox.1 hbox.2.1 hK hbox.2.2).trans ?_
    simp only [hL]
    by_cases hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length
    · rw [if_pos hℓ]
      exact signedOf_hrC c1 lam θ a b ℓ hℓ hbox.1 hbox.2.1 (hb a b ℓ) (Nat.lt_succ_iff.mp hθ)
    · rw [if_neg hℓ]
      unfold hrU
      rw [if_neg (fun h => hℓ h.1)]
  · rw [PcCTab_lam, hcr] at hbox
    unfold hrU
    rw [if_neg (fun h => hbox ⟨h.2.1, h.2.2,
      lt_of_lt_of_le h.1 (Nat.le_pow_clog one_lt_two _)⟩)]

private theorem PcCTab_fcf (c1 lam θ : ℕ) (hθ : θ < 4 * hch lam + 1)
    (hb : ∀ a b ℓ, |fcU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) (a b ℓ : ℕ) :
    (piecesTab c1 lam).fcf θ a b ℓ = fcU lam θ a b ℓ := by
  have hθC : θ < 4 * hchC lam + 1 := by rw [hchC_eq]; exact hθ
  have hL : (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length
      = (colL (hch lam) (sθ lam θ)).length := by
    rw [hchC_eq]; rfl
  have hK : 2 ^ ccU lam θ
      = 2 ^ (Nat.clog 2 (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length) := by
    simp only [ccU, hL]
  have hcr : (piecesTab c1 lam).ccf θ = ccU lam θ := PcCTab_ccU c1 lam θ hθ
  unfold PTab.fcf PTab.facf
  split_ifs with hbox
  · rw [PcCTab_lam, hcr] at hbox
    rw [PcCTab_lam, hcr]
    refine (PcCTab_fac (4 * hchC lam + 1) (2 ^ lam)
      (fun θ => Nat.clog 2 (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length)
      (fun θ a b ℓ => if ℓ < (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length then
          signedOf (MC c1 lam) (fcC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
            (eTab (MOps c1 lam) (4 * hchC lam)) θ a b ℓ) else 0)
      θ a b ℓ (2 ^ ccU lam θ) hθC hbox.1 hbox.2.1 hK hbox.2.2).trans ?_
    simp only [hL]
    by_cases hℓ : ℓ < (colL (hch lam) (sθ lam θ)).length
    · rw [if_pos hℓ]
      exact signedOf_fcC c1 lam θ a b ℓ hℓ hbox.1 hbox.2.1 (hb a b ℓ)
    · rw [if_neg hℓ]
      unfold fcU
      rw [if_neg (fun h => hℓ h.1)]
  · rw [PcCTab_lam, hcr] at hbox
    unfold fcU
    rw [if_neg (fun h => hbox ⟨h.2.1, h.2.2,
      lt_of_lt_of_le h.1 (Nat.le_pow_clog one_lt_two _)⟩)]

private theorem PcCTab_hcf (c1 lam θ : ℕ) (hθ : θ < 4 * hch lam + 1)
    (hb : ∀ a b ℓ, |hcU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) (a b ℓ : ℕ) :
    (piecesTab c1 lam).hcf θ a b ℓ = hcU lam θ a b ℓ := by
  have hθC : θ < 4 * hchC lam + 1 := by rw [hchC_eq]; exact hθ
  have hL : (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length
      = (colL (hch lam) (sθ lam θ)).length := by
    rw [hchC_eq]; rfl
  have hK : 2 ^ ccU lam θ
      = 2 ^ (Nat.clog 2 (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length) := by
    simp only [ccU, hL]
  have hcr : (piecesTab c1 lam).ccf θ = ccU lam θ := PcCTab_ccU c1 lam θ hθ
  unfold PTab.hcf PTab.facf
  split_ifs with hbox
  · rw [PcCTab_lam, hcr] at hbox
    rw [PcCTab_lam, hcr]
    refine (PcCTab_fac (4 * hchC lam + 1) (2 ^ lam)
      (fun θ => Nat.clog 2 (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length)
      (fun θ a b ℓ => if ℓ < (colL (hchC lam) ((θ : ℤ) - 2 * (hchC lam : ℤ))).length then
          signedOf (MC c1 lam) (hcC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
            (eTab (MOps c1 lam) (4 * hchC lam)) θ a b ℓ) else 0)
      θ a b ℓ (2 ^ ccU lam θ) hθC hbox.1 hbox.2.1 hK hbox.2.2).trans ?_
    simp only [hL]
    by_cases hℓ : ℓ < (colL (hch lam) (sθ lam θ)).length
    · rw [if_pos hℓ]
      exact signedOf_hcC c1 lam θ a b ℓ hℓ hbox.1 hbox.2.1 (hb a b ℓ)
    · rw [if_neg hℓ]
      unfold hcU
      rw [if_neg (fun h => hℓ h.1)]
  · rw [PcCTab_lam, hcr] at hbox
    unfold hcU
    rw [if_neg (fun h => hbox ⟨h.2.1, h.2.2,
      lt_of_lt_of_le h.1 (Nat.le_pow_clog one_lt_two _)⟩)]

/-- **PC17.** With `c1` large enough for the bits (PU05), the table is `EqU`. -/
theorem piecesTab_eqU (c1 lam : ℕ)
    (hbits : ∀ θ < 4 * hch lam + 1, ∀ a b ℓ x y u v : ℕ,
      |ApcU lam θ x y u v| ≤ 2 ^ (2 ^ (c1 * lam)) ∧ |frU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam)) ∧
      |hrU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam)) ∧ |fcU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam)) ∧
      |hcU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) :
    (piecesTab c1 lam).EqU := by
  refine ⟨PcCTab_N c1 lam, fun θ hθ0 => ?_⟩
  have hθ : θ < 4 * hch lam + 1 := by rw [PcCTab_N] at hθ0; exact hθ0
  have hA : ∀ x y u v, |ApcU lam θ x y u v| ≤ 2 ^ (2 ^ (c1 * lam)) :=
    fun x y u v => (hbits θ hθ 0 0 0 x y u v).1
  have hfr : ∀ a b ℓ, |frU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam)) :=
    fun a b ℓ => (hbits θ hθ a b ℓ 0 0 0 0).2.1
  have hhr : ∀ a b ℓ, |hrU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam)) :=
    fun a b ℓ => (hbits θ hθ a b ℓ 0 0 0 0).2.2.1
  have hfc : ∀ a b ℓ, |fcU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam)) :=
    fun a b ℓ => (hbits θ hθ a b ℓ 0 0 0 0).2.2.2.1
  have hhc : ∀ a b ℓ, |hcU lam θ a b ℓ| ≤ 2 ^ (2 ^ (c1 * lam)) :=
    fun a b ℓ => (hbits θ hθ a b ℓ 0 0 0 0).2.2.2.2
  exact ⟨PcCTab_crU c1 lam θ hθ, PcCTab_ccU c1 lam θ hθ,
    fun x y u v => PcCTab_Af c1 lam θ hθ hA x y u v,
    fun a b ℓ => PcCTab_frf c1 lam θ hθ hfr a b ℓ,
    fun a b ℓ => PcCTab_hrf c1 lam θ hθ hhr a b ℓ,
    fun a b ℓ => PcCTab_fcf c1 lam θ hθ hfc a b ℓ,
    fun a b ℓ => PcCTab_hcf c1 lam θ hθ hhc a b ℓ⟩

end RingCSP.Unif
