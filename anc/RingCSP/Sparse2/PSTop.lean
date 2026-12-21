module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.PSFold
public import RingCSP.Sparse2.PSOracle
public import RingCSP.Sparse2.PSCover
public import RingCSP.Sparse2.PSArith
public import RingCSP.Sparse2.PPT
public import RingCSP.Sparse2.LLen
public import RingCSP.Sparse2.LField
public import RingCSP.Sparse2.S2Basic
public import RingCSP.WFree.Prime
public import RingCSP.Sparse2.LTopRuns
public import RingCSP.Cont.KMConts
public import RingCSP.Cont.KMContRuns

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

/-- The instance tuple is reachable for `d' = min(d, n)`. -/
theorem PSTop_piok (I : SPInst) (d : ℕ) (hI : I.WellFormed d) :
    PIOK (I.n, I.W, I.sets, I.wt) (min d I.n) := by
  refine ⟨hI.1, ?_⟩
  intro A hA
  obtain ⟨h0, hc, hv⟩ := hI.2.2 A hA
  refine ⟨h0, le_min hc ?_, fun v hv' => hv v hv'⟩
  have hsub : A.toFinset ⊆ Finset.Icc 1 I.n := by
    intro v hv'
    exact Finset.mem_Icc.2 (hv v (List.mem_toFinset.1 hv'))
  simpa using Finset.card_le_card hsub

/-- `n ≥ 1` when `2 ≤ m`: a nonempty set lies in `[n]`. -/
theorem PSTop_n_pos (I : SPInst) (d j ρ : ℕ) (hI : I.WellFormed d) (hj : 2 * ρ ≤ j)
    (hjm : j ≤ I.m) (hρ : 1 ≤ ρ) : 1 ≤ I.n := by
  have hm : 1 ≤ I.sets.length := by
    unfold SPInst.m at hjm
    omega
  have hex : ∃ A, A ∈ I.sets := by
    cases h : I.sets with
    | nil => simp [h] at hm
    | cons A t => exact ⟨A, by simp⟩
  obtain ⟨A, hA⟩ := hex
  obtain ⟨hne, -, hv⟩ := hI.2.2 A hA
  obtain ⟨v, hv'⟩ := List.exists_mem_of_ne_nil A hne
  have := (hv v hv').1
  have := (hv v hv').2
  omega

/-- Reachability of the data built by `psCoreM`. -/
theorem PSTop_ok (d j ρ : ℕ) (I : SPInst) (hd : 1 ≤ d) (hρ : 1 ≤ ρ) (hI : I.WellFormed d)
    (hj : 2 * ρ ≤ j) (hjm : j ≤ I.m) :
    PSDOK (psDv d j ρ (I.n, I.W, I.sets, I.wt)) := by
  have hn : 1 ≤ I.n := PSTop_n_pos I d j ρ hI hj hjm hρ
  have hD1 : 1 ≤ min d I.n := le_min hd hn
  refine ⟨PSTop_piok I d hI, hD1, hρ, hj, ?_, ?_, rfl, rfl, rfl⟩
  · exact hjm
  · exact (List.length_replicate).ge

/-! ### Polynomial bounds `f x ≤ A · Q x ^ a`, uniform in `x` -/

/-- `f` is bounded by a constant times a power of `Q`, with constants independent of `x`. -/
def PSTop_PB {α : Type} (P : α → Prop) (Q f : α → ℝ) : Prop :=
  ∃ A a : ℕ, ∀ x, P x → f x ≤ A * Q x ^ a

theorem PSTop_PB.mono {α : Type} {P : α → Prop} {Q f g : α → ℝ} (hf : PSTop_PB P Q f)
    (h : ∀ x, P x → g x ≤ f x) : PSTop_PB P Q g := by
  obtain ⟨A, a, hA⟩ := hf
  exact ⟨A, a, fun x hx => le_trans (h x hx) (hA x hx)⟩

theorem PSTop_PB.const {α : Type} (P : α → Prop) (Q : α → ℝ) (c : ℕ) :
    PSTop_PB P Q (fun _ => (c : ℝ)) :=
  ⟨c, 0, fun x _ => by simp⟩

theorem PSTop_PB.base {α : Type} (P : α → Prop) (Q : α → ℝ) : PSTop_PB P Q Q :=
  ⟨1, 1, fun x _ => by simp⟩

theorem PSTop_PB.add {α : Type} {P : α → Prop} {Q f g : α → ℝ} (hQ : ∀ x, P x → 1 ≤ Q x)
    (hf : PSTop_PB P Q f) (hg : PSTop_PB P Q g) : PSTop_PB P Q (fun x => f x + g x) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A + B, a + b, fun x hx => ?_⟩
  have h1 : Q x ^ a ≤ Q x ^ (a + b) := pow_le_pow_right₀ (hQ x hx) (by omega)
  have h2 : Q x ^ b ≤ Q x ^ (a + b) := pow_le_pow_right₀ (hQ x hx) (by omega)
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) A)
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) B)
  have := hA x hx
  have := hB x hx
  push_cast
  linarith

theorem PSTop_PB.mul {α : Type} {P : α → Prop} {Q f g : α → ℝ}
    (hf0 : ∀ x, P x → 0 ≤ f x) (hg0 : ∀ x, P x → 0 ≤ g x)
    (hf : PSTop_PB P Q f) (hg : PSTop_PB P Q g) : PSTop_PB P Q (fun x => f x * g x) := by
  obtain ⟨A, a, hA⟩ := hf
  obtain ⟨B, b, hB⟩ := hg
  refine ⟨A * B, a + b, fun x hx => ?_⟩
  have hb : 0 ≤ (A : ℝ) * Q x ^ a := le_trans (hf0 x hx) (hA x hx)
  calc f x * g x ≤ (A * Q x ^ a) * (B * Q x ^ b) :=
        mul_le_mul (hA x hx) (hB x hx) (hg0 x hx) hb
    _ = ((A * B : ℕ) : ℝ) * Q x ^ (a + b) := by push_cast; ring

theorem PSTop_PB.pow {α : Type} {P : α → Prop} {Q f : α → ℝ}
    (hf0 : ∀ x, P x → 0 ≤ f x) (hf : PSTop_PB P Q f) (k : ℕ) :
    PSTop_PB P Q (fun x => f x ^ k) := by
  obtain ⟨A, a, hA⟩ := hf
  refine ⟨A ^ k, a * k, fun x hx => ?_⟩
  calc f x ^ k ≤ (A * Q x ^ a) ^ k := pow_le_pow_left₀ (hf0 x hx) (hA x hx) k
    _ = ((A ^ k : ℕ) : ℝ) * Q x ^ (a * k) := by push_cast; rw [mul_pow, pow_mul]

theorem PSTop_PB.final {α : Type} {P : α → Prop} {Q f : α → ℝ} (hQ : ∀ x, P x → 1 ≤ Q x)
    (hf : PSTop_PB P Q f) : ∃ C : ℕ, ∀ x, P x → f x ≤ C * Q x ^ C := by
  obtain ⟨A, a, hA⟩ := hf
  refine ⟨A + a, fun x hx => le_trans (hA x hx) ?_⟩
  have h1 : Q x ^ a ≤ Q x ^ (A + a) := pow_le_pow_right₀ (hQ x hx) (by omega)
  have h2 : (A : ℝ) ≤ ((A + a : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right A a
  have h0 : 0 ≤ Q x ^ a := pow_nonneg (le_trans zero_le_one (hQ x hx)) a
  exact mul_le_mul h2 h1 h0 (Nat.cast_nonneg _)

/-! ### The fold over the listed sets -/

theorem PSTop_isort (L : List ℕ) (hL : L.Nodup) :
    L.insertionSort (· ≤ ·) = sortL L.toFinset := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort _ L
  · exact Finset.pairwise_sort _ _
  · exact (List.perm_insertionSort _ L).trans
      (List.perm_of_nodup_nodup_toFinset_eq hL (Finset.sort_nodup _ _) (sortL_toFinset _).symm)

theorem PSTop_size_nodup (L : List ℕ) (u : ℕ) (hn : L.Nodup) (hu : ∀ y ∈ L, y < u) :
    size L ≤ u * (u + 1) + 1 := by
  have hlen : L.length ≤ u := by
    rw [← List.toFinset_card_of_nodup hn]
    have : L.toFinset ⊆ Finset.range u := fun y hy =>
      Finset.mem_range.2 (hu y (List.mem_toFinset.1 hy))
    simpa using Finset.card_le_card this
  exact size_list_le' L u u hlen (fun y hy => by
    have := LTopRuns_size_le y
    have := hu y hy
    omega)

theorem PSTop_size_sortL (K : Finset ℕ) (u : ℕ) (hK : K ⊆ Finset.range u) :
    size (sortL K) ≤ u * (u + 1) + 1 :=
  PSTop_size_nodup _ u (Finset.sort_nodup _ _) (fun y hy => by
    have : y ∈ K := by rw [← sortL_toFinset K]; exact List.mem_toFinset.2 hy
    exact Finset.mem_range.1 (hK this))

/-- The bound of `ppT` on the image contexts (`PPT_le`). -/
def PSTop_PP (CPT : ℕ) (D : PSD) : ℕ :=
  CPT * (psN (psDd D) (psJ D) + 2) ^ (CPT * (1 + Nat.log 2 (psRho D))) *
    2 ^ (CPT * psDd D * psRho D)

/-- The oracle time. -/
def PSTop_tO (CO CPT : ℕ) (D : PSD) : ℕ :=
  (lopIdxList (psLc D)).length * (CO * PSTop_PP CPT D + CO) + CO

/-- The accumulator size. -/
def PSTop_Sc (D : PSD) (i : ℕ) : ℕ :=
  size i + size (psHL D * psDN (psDd D) (psJ D) (psRho D) ^ psRho D) +
    ((piSets (psI D)).length * ((piSets (psI D)).length + 1) + 1 + 1)

/-- The oracle space. -/
def PSTop_SO (CO : ℕ) (D : PSD) (i : ℕ) : ℕ :=
  CO * (size D + size (psHL D) + PSTop_Sc D i +
    (psRho D * ((piSets (psI D)).length + 1) + 1) + 2) ^ CO

/-- The body space. -/
def PSTop_SB (D : PSD) (i : ℕ) : ℕ :=
  size D + size (psHL D) + PSTop_Sc D i +
    (piSets (psI D)).length * ((piSets (psI D)).length + 1) + 2

theorem PSTop_list_eq (D : PSD) (acc : ℕ × ℕ × Option (List ℕ)) :
    ((List.range (psHL D)).flatMap (psConts D)).foldl (fun a K => pickUpd a (sortL K)) acc =
      (psList D).foldl pickUpd acc := by
  unfold psList
  rw [← List.foldl_map (f := sortL) (g := pickUpd), List.map_flatMap]

set_option maxHeartbeats 4000000 in
theorem PSTop_foldRaw : ∃ C5 CO CPT : ℕ, ∀ (D : PSD) (i : ℕ), PSDOK D →
    Real.logb 2 ((psDd D : ℝ) * psJ D) ≤ psRho D →
    ∃ T S : ℕ, (psFoldM sortB pickUpd).Runs (D, ((i, 0, none) : ℕ × ℕ × Option (List ℕ))) T S
        ((psList D).foldl pickUpd (i, 0, none)) ∧
      T ≤ C5 * psHL D * ((psDN (psDd D) (psJ D) (psRho D) ^ psRho D + 1) ^ 2 *
          ((piSets (psI D)).length + psRho D + psDN (psDd D) (psJ D) (psRho D) + 2) ^ C5 *
            (PSTop_tO CO CPT D + 1) +
          psDN (psDd D) (psJ D) (psRho D) ^ psRho D * (1 + 1)) + C5 * (psHL D + 1) ∧
      S ≤ C5 * (size D + PSTop_SO CO D i + PSTop_SB D i + PSTop_Sc D i + size (psHL D) +
        ((piSets (psI D)).length + psRho D + size (psDN (psDd D) (psJ D) (psRho D)) + 2) ^ C5) := by
  obtain ⟨C5, hF⟩ := PSFold_runs
  obtain ⟨CO, hO⟩ := PSOracle_runs
  obtain ⟨CPT, hPT⟩ := PPT_le
  refine ⟨C5, CO, CPT, fun D i hD hρ => ?_⟩
  have hcov := PSCover_spec D hD hρ
  -- the oracle
  have hOra : ∀ (z : PSC (ℕ × ℕ × Option (List ℕ))) (q : List ℕ), z.1 = D → z.2.1 < psHL D →
      size z.2.2 ≤ PSTop_Sc D i → q.length ≤ psRho D → (∀ y ∈ q, y < (piSets (psI D)).length) →
      (psOM (γ := ℕ × ℕ × Option (List ℕ))).Runs (z, q) (PSTop_tO CO CPT D) (PSTop_SO CO D i)
        (psMem D z.2.1 q.toFinset) := by
    rintro ⟨D', hi, acc⟩ q hz hhi hacc hq hqy
    dsimp only at hz hhi hacc
    subst hz
    obtain ⟨T, S, hr, hT, hS⟩ := hO ((D', hi, acc) : PSC (ℕ × ℕ × Option (List ℕ))) q hD hq hqy
    have hpp : ppT (psPpCtx D' hi) (psRho D') (psRho D') ≤ PSTop_PP CPT D' := by
      have h := hPT (psPpCtx D' hi) (psRho D') (PSExchange_ok D' hD hi).2
      have h' : (ppT (psPpCtx D' hi) (psRho D') (psRho D') : ℝ) ≤ (PSTop_PP CPT D' : ℝ) := by
        unfold PSTop_PP
        push_cast
        exact h
      exact_mod_cast h'
    dsimp only at hT hS
    refine hr.mono ?_ ?_
    · unfold PSTop_tO
      have := Nat.mul_le_mul_left CO hpp
      have := Nat.mul_le_mul_left (lopIdxList (psLc D')).length (Nat.add_le_add_right this CO)
      omega
    · have hsz : size ((D', hi, acc) : PSC (ℕ × ℕ × Option (List ℕ))) ≤
          size D' + size (psHL D') + PSTop_Sc D' i := by
        have e1 : size ((D', hi, acc) : PSC (ℕ × ℕ × Option (List ℕ))) =
            size D' + (size hi + size acc) := rfl
        have : size hi ≤ size (psHL D') := by
          have := Nat.size_le_size hhi.le
          simp only [size_nat]; omega
        omega
      have hsq : size q ≤ psRho D' * ((piSets (psI D')).length + 1) + 1 :=
        size_list_le' q (psRho D') (piSets (psI D')).length hq (fun y hy => by
          have := LTopRuns_size_le y; have := hqy y hy; omega)
      unfold PSTop_SO
      exact le_trans hS (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  -- the body
  have hBod : ∀ (z : PSC (ℕ × ℕ × Option (List ℕ))) (L : List ℕ), z.1 = D → z.2.1 < psHL D →
      size z.2.2 ≤ PSTop_Sc D i → L.Nodup →
      L.length < 2 * psRho D * psDN (psDd D) (psJ D) (psRho D) → (∀ y ∈ L, y < (piSets (psI D)).length) →
      sortB.Runs (z, L) 1 (PSTop_SB D i) (sortL L.toFinset) := by
    rintro ⟨D', hi, acc⟩ L hz hhi hacc hL _ hLy
    dsimp only at hz hhi hacc
    subst hz
    have h := Stepped.ofFun_runs (fun p : PSC (ℕ × ℕ × Option (List ℕ)) × List ℕ =>
      p.2.insertionSort (· ≤ ·)) (((D', hi, acc) : PSC (ℕ × ℕ × Option (List ℕ))), L)
    dsimp only at h
    rw [PSTop_isort L hL] at h
    refine h.mono le_rfl ?_
    have e1 : size (((D', hi, acc) : PSC (ℕ × ℕ × Option (List ℕ))), L) =
        size D' + (size hi + size acc) + size L := rfl
    have : size hi ≤ size (psHL D') := by
      have := Nat.size_le_size hhi.le
      simp only [size_nat]; omega
    have hsL := PSTop_size_nodup L _ hL hLy
    have hsK := PSTop_size_sortL L.toFinset _ (fun y hy =>
      Finset.mem_range.2 (hLy y (List.mem_toFinset.1 hy)))
    unfold PSTop_SB
    omega
  have hvB : ∀ K : Finset ℕ, K ⊆ Finset.range (piSets (psI D)).length → size (sortL K) ≤ PSTop_SB D i := by
    intro K hK
    have := PSTop_size_sortL K _ hK
    unfold PSTop_SB
    omega
  have hSc : ∀ l, l <+: (List.range (psHL D)).flatMap (psConts D) →
      size (l.foldl (fun a K => pickUpd a (sortL K)) ((i, 0, none) : ℕ × ℕ × Option (List ℕ))) ≤
        PSTop_Sc D i := by
    intro l hl
    rw [← List.foldl_map (f := sortL) (g := pickUpd)]
    have hpre : l.map sortL <+: psList D := by
      unfold psList
      rw [← List.map_flatMap]
      exact hl.map sortL
    have hL : ∀ e ∈ psList D, size e ≤ (piSets (psI D)).length * ((piSets (psI D)).length + 1) + 1 := fun e he =>
      PSTop_size_nodup e _ (hcov.1 e he).1 (hcov.1 e he).2.1
    have hK : (psList D).length ≤ psHL D * psDN (psDd D) (psJ D) (psRho D) ^ psRho D :=
      hcov.2.2.le
    have := LTopRuns_fold_sc i (psList D) ((piSets (psI D)).length * ((piSets (psI D)).length + 1) + 1) _ hL hK (l.map sortL) hpre
    unfold PSTop_Sc
    omega
  obtain ⟨T, S, hr, hT, hS⟩ := hF sortB pickUpd D ((i, 0, none) : ℕ × ℕ × Option (List ℕ))
    (PSTop_tO CO CPT D) (PSTop_SO CO D i) 1 (PSTop_SB D i) (PSTop_Sc D i) sortL hD hρ
    hOra hBod hvB hSc
  refine ⟨T, S, ?_, hT, hS⟩
  rw [← PSTop_list_eq]
  exact hr

/-- Elementary facts on reachable data. -/
theorem PSTop_facts (D : PSD) (hD : PSDOK D) :
    1 ≤ piN (psI D) ∧ (piSets (psI D)).length ≤ size D ∧ psN (psDd D) (psJ D) ≤ size D ∧
      psDd D ≤ size D ∧ psJ D ≤ size D ∧ psHL D ≤ 4 * piN (psI D) ^ 2 := by
  obtain ⟨hI, hd, hr1, hj2, hjm, hpad, hPn, -, -⟩ := hD
  have hn : 1 ≤ piN (psI D) := by
    have hm : 1 ≤ (piSets (psI D)).length := by omega
    obtain ⟨A, hA⟩ : ∃ A, A ∈ piSets (psI D) := by
      cases h : piSets (psI D) with
      | nil => simp [h] at hm
      | cons A t => exact ⟨A, by simp⟩
    obtain ⟨hne, -, hv⟩ := hI.2 A hA
    obtain ⟨v, hv'⟩ := List.exists_mem_of_ne_nil A hne
    have := hv v hv'
    omega
  have hm : (piSets (psI D)).length ≤ size D := by
    have h1 := PPFrame_length_le_size (piSets (psI D))
    have h2 := PSOracle_sz_sets (psI D)
    have h3 := PSOracle_sz_I D
    omega
  have hK := PSOracle_sz_pad D
  have hdj : 1 ≤ psDd D * psJ D := Nat.mul_pos (by omega) (by omega)
  have hN : psN (psDd D) (psJ D) ≤ size D := by
    unfold psPadLen at hpad
    omega
  have hdjN : psDd D * psJ D ≤ psN (psDd D) (psJ D) := by
    unfold psN; rw [pow_two]; exact Nat.le_mul_of_pos_left _ hdj
  have h1 : psDd D ≤ psDd D * psJ D := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : psJ D ≤ psDd D * psJ D := Nat.le_mul_of_pos_left _ hd
  have hH : psHL D ≤ 4 * piN (psI D) ^ 2 := by
    have hP := S2Basic_leastPrime_le (piN (psI D)) hn
    rw [← hPn] at hP
    unfold psHL
    have : (psPn D - 1) * psPn D ≤ (2 * piN (psI D)) * (2 * piN (psI D)) :=
      Nat.mul_le_mul (by omega) hP
    nlinarith
  exact ⟨hn, hm, hN, by omega, by omega, hH⟩

/-- `size (a b^k) ≤ size a + k size b`. -/
theorem PSTop_size_mulpow (a b k : ℕ) : size (a * b ^ k) ≤ size a + k * size b := by
  have h : a * b ^ k < 2 ^ (Nat.size a + k * Nat.size b) := by
    rw [pow_add, mul_comm k, pow_mul]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a)
      (Nat.pow_le_pow_left (Nat.lt_size_self b).le k) (by positivity)
  have := Nat.size_le.2 h
  simp only [size_nat]
  nlinarith

/-- `size 𝖽 ≤ 16 + 50 d j`. -/
theorem PSTop_size_dN (d j ρ : ℕ) (hρ : 1 ≤ ρ) (hj : ρ ≤ j) :
    size (psDN d j ρ) ≤ 16 + 50 * d * j := by
  have hq : (48 * j + ρ - 1) / ρ ≤ 49 * j :=
    le_trans (Nat.div_le_self _ _) (by omega)
  have h := PSTop_size_mulpow (2 ^ 14) ((48 * j + ρ - 1) / ρ) d
  have h14 : size (2 ^ 14 : ℕ) = 16 := by decide
  have hs : size ((48 * j + ρ - 1) / ρ) ≤ 49 * j + 1 := le_trans (LTopRuns_size_le _) (by omega)
  unfold psDN
  have := Nat.mul_le_mul_left d hs
  have hdj : d ≤ d * j := Nat.le_mul_of_pos_right _ (by omega)
  rw [h14] at h
  have e : d * (49 * j + 1) = 49 * d * j + d := by ring
  have e2 : 50 * d * j = 49 * d * j + d * j := by ring
  omega

/-- The predicate, bases and `(j/ρ)^{dρ}` of the fold bound. -/
def PSTop_FP (x : PSD × ℕ) : Prop :=
  PSDOK x.1 ∧ Real.logb 2 ((psDd x.1 : ℝ) * psJ x.1) ≤ psRho x.1
noncomputable def PSTop_FV (x : PSD × ℕ) : ℝ := (piN (psI x.1) : ℝ) + size x.1 + size x.2 + 2
noncomputable def PSTop_FR (x : PSD × ℕ) : ℝ := ((psJ x.1 : ℝ) / psRho x.1) ^ (psDd x.1 * psRho x.1)
noncomputable def PSTop_FQ (x : PSD × ℕ) : ℝ := PSTop_FR x * PSTop_FV x

theorem PSTop_r1 (D : PSD) (hD : PSDOK D) : (1 : ℝ) ≤ (psJ D : ℝ) / psRho D := by
  have := PSArith_r2 (psJ D) (psRho D) hD.2.2.1 hD.2.2.2.1
  linarith

/-- `2^{C dρ log₂(j/ρ)} = ((j/ρ)^{dρ})^C`. -/
theorem PSTop_rpow (C d j ρ : ℕ) (hρ : 1 ≤ ρ) (hj : 1 ≤ j) :
    (2 : ℝ) ^ ((C : ℝ) * d * ρ * Real.logb 2 ((j : ℝ) / ρ)) = (((j : ℝ) / ρ) ^ (d * ρ)) ^ C := by
  have hpos : (0 : ℝ) < (j : ℝ) / ρ := div_pos (by exact_mod_cast hj) (by exact_mod_cast hρ)
  rw [PSArith_rpow C d ρ _ hpos, ← pow_mul]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
theorem PSTop_fold : ∃ C : ℕ, ∀ (D : PSD) (i : ℕ), PSDOK D →
    Real.logb 2 ((psDd D : ℝ) * psJ D) ≤ psRho D →
    ∃ T S : ℕ, (psFoldM sortB pickUpd).Runs (D, ((i, 0, none) : ℕ × ℕ × Option (List ℕ))) T S
        ((psList D).foldl pickUpd (i, 0, none)) ∧
      (T : ℝ) ≤ C * PSTop_FQ (D, i) ^ C ∧
      S ≤ C * (piN (psI D) + size D + size i + 2) ^ C := by
  obtain ⟨C5, CO, CPT, hraw⟩ := PSTop_foldRaw
  obtain ⟨CL, hL⟩ := PSArith_L
  obtain ⟨Cp, hp⟩ := PSArith_pp CPT
  obtain ⟨Cd, hdN⟩ := PSArith_dN C5
  -- generic facts
  have hR1 : ∀ x, PSTop_FP x → 1 ≤ PSTop_FR x := fun x hx =>
    one_le_pow₀ (PSTop_r1 x.1 hx.1)
  have hV2 : ∀ x, PSTop_FP x → 2 ≤ PSTop_FV x := fun x _ => by
    unfold PSTop_FV
    have := (Nat.cast_nonneg (α := ℝ) (piN (psI x.1)))
    have := (Nat.cast_nonneg (α := ℝ) (size x.1))
    have := (Nat.cast_nonneg (α := ℝ) (size x.2))
    linarith
  have hQ : ∀ x, PSTop_FP x → 1 ≤ PSTop_FQ x := fun x hx => by
    unfold PSTop_FQ; nlinarith [hR1 x hx, hV2 x hx]
  have hVQ : PSTop_PB PSTop_FP PSTop_FQ PSTop_FV :=
    (PSTop_PB.base PSTop_FP PSTop_FQ).mono fun x hx => by
      unfold PSTop_FQ; nlinarith [hR1 x hx, hV2 x hx]
  have hRQ : PSTop_PB PSTop_FP PSTop_FQ PSTop_FR :=
    (PSTop_PB.base PSTop_FP PSTop_FQ).mono fun x hx => by
      unfold PSTop_FQ; nlinarith [hR1 x hx, hV2 x hx]
  have hV0 : ∀ x, PSTop_FP x → 0 ≤ PSTop_FV x := fun x hx => by linarith [hV2 x hx]
  have hR0 : ∀ x, PSTop_FP x → 0 ≤ PSTop_FR x := fun x hx => by linarith [hR1 x hx]
  -- facts on `x`
  have hfx : ∀ x, PSTop_FP x →
      (piN (psI x.1) : ℝ) ≤ PSTop_FV x ∧ (size x.1 : ℝ) + 2 ≤ PSTop_FV x ∧
        (size x.2 : ℝ) ≤ PSTop_FV x ∧
        ((piSets (psI x.1)).length : ℝ) ≤ size x.1 ∧ (psDd x.1 : ℝ) ≤ size x.1 ∧
        (psJ x.1 : ℝ) ≤ size x.1 ∧ (psRho x.1 : ℝ) ≤ psJ x.1 ∧
        (psHL x.1 : ℝ) ≤ 4 * (piN (psI x.1) : ℝ) ^ 2 := by
    intro x hx
    obtain ⟨_, hm, _, hd, hj, hH⟩ := PSTop_facts x.1 hx.1
    have hρj : psRho x.1 ≤ psJ x.1 := by have := hx.1.2.2.2.1; omega
    have h0 : (0 : ℝ) ≤ size x.2 := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ piN (psI x.1) := Nat.cast_nonneg _
    have h0'' : (0 : ℝ) ≤ size x.1 := Nat.cast_nonneg _
    refine ⟨by unfold PSTop_FV; linarith, by unfold PSTop_FV; linarith,
      by unfold PSTop_FV; linarith, by exact_mod_cast hm, by exact_mod_cast hd,
      by exact_mod_cast hj, by exact_mod_cast hρj, by exact_mod_cast hH⟩
  -- atoms of the time bound
  have tH : PSTop_PB PSTop_FP PSTop_FQ fun x => (psHL x.1 : ℝ) :=
    (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (hV0 x hx) _)
      (PSTop_PB.const PSTop_FP PSTop_FQ 4) (PSTop_PB.pow hV0 hVQ 2)).mono fun x hx => by
      obtain ⟨h1, -, -, -, -, -, -, h8⟩ := hfx x hx
      have : (piN (psI x.1) : ℝ) ^ 2 ≤ PSTop_FV x ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      push_cast; linarith
  have tX : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      (((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1 + 1) ^ 2 *
        ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5) :=
    (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (hR0 x hx) _)
      (PSTop_PB.const PSTop_FP PSTop_FQ Cd) (PSTop_PB.pow hR0 hRQ Cd)).mono fun x hx => by
      obtain ⟨hok, -⟩ := hx
      have h := hdN (psDd x.1) (psJ x.1) (psRho x.1) hok.2.1 hok.2.2.1 hok.2.2.2.1
      rw [PSTop_rpow Cd _ _ _ hok.2.2.1 (by have := hok.2.2.2.1; have := hok.2.2.1; omega)] at h
      exact h
  have tM : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      (((piSets (psI x.1)).length : ℝ) + psRho x.1 + 2) ^ C5 :=
    (PSTop_PB.pow (fun x hx => mul_nonneg (by norm_num) (hV0 x hx))
      (PSTop_PB.mul (fun _ _ => by positivity) hV0 (PSTop_PB.const PSTop_FP PSTop_FQ 3) hVQ)
      C5).mono fun x hx => by
      obtain ⟨-, h2, -, h4, -, h6, h7, -⟩ := hfx x hx
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) C5
  have hdjV : ∀ x, PSTop_FP x → (psDd x.1 : ℝ) * psJ x.1 + 2 ≤ PSTop_FV x ^ 2 := by
    intro x hx
    obtain ⟨-, h2, -, -, h5, h6, -, -⟩ := hfx x hx
    have h0 : (0 : ℝ) ≤ psDd x.1 := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ psJ x.1 := Nat.cast_nonneg _
    have h0'' : (0 : ℝ) ≤ size x.1 := Nat.cast_nonneg _
    have : (psDd x.1 : ℝ) * psJ x.1 ≤ (size x.1 : ℝ) * size x.1 := mul_le_mul h5 h6 h0' h0''
    nlinarith
  have tLI : PSTop_PB PSTop_FP PSTop_FQ fun x => ((lopIdxList (psLc x.1)).length : ℝ) :=
    (PSTop_PB.mul (fun x hx => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hR0 x hx) _))
      (fun x hx => pow_nonneg (pow_nonneg (hV0 x hx) _) _)
      (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (hR0 x hx) _)
        (PSTop_PB.const PSTop_FP PSTop_FQ CL) (PSTop_PB.pow hR0 hRQ CL))
      (PSTop_PB.pow (fun x hx => pow_nonneg (hV0 x hx) _) (PSTop_PB.pow hV0 hVQ 2) CL)).mono
      fun x hx => by
      obtain ⟨hok, hlog⟩ := hx
      have h1 := LLen_le (psLc x.1) (PSExchange_ok x.1 hok 0).1
      have e1 : lcN (psLc x.1) = psN (psDd x.1) (psJ x.1) := rfl
      have e2 : lcC (psLc x.1) = psDd x.1 * (psJ x.1 - psRho x.1) := rfl
      have e3 : lcA (psLc x.1) = psDd x.1 * psRho x.1 := rfl
      rw [e1, e2, e3] at h1
      have h2 := hL (psDd x.1) (psJ x.1) (psRho x.1) hok.2.1 hok.2.2.1 hok.2.2.2.1
      rw [PSTop_rpow CL _ _ _ hok.2.2.1 (by have := hok.2.2.2.1; have := hok.2.2.1; omega)] at h2
      have e4 : (lopIdxList (psLc x.1)).length = (lopListC (psLc x.1)).length := by
        unfold lopListC; rw [List.length_map]
      rw [e4]
      have h3 : ((psDd x.1 : ℝ) * psJ x.1 + 2) ^ CL ≤ (PSTop_FV x ^ 2) ^ CL :=
        pow_le_pow_left₀ (by positivity) (hdjV x ⟨hok, hlog⟩) CL
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity :
        (0 : ℝ) ≤ CL * (((psJ x.1 : ℝ) / psRho x.1) ^ (psDd x.1 * psRho x.1)) ^ CL)
      unfold PSTop_FR
      exact le_trans h1 (le_trans h2 h4)
  have tPP : PSTop_PB PSTop_FP PSTop_FQ fun x => (PSTop_PP CPT x.1 : ℝ) :=
    (PSTop_PB.mul (fun _ _ => by positivity)
      (fun x hx => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hR0 x hx) _))
        (pow_nonneg (pow_nonneg (hV0 x hx) _) _))
      (PSTop_PB.const PSTop_FP PSTop_FQ CPT)
      (PSTop_PB.mul (fun x hx => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hR0 x hx) _))
        (fun x hx => pow_nonneg (pow_nonneg (hV0 x hx) _) _)
        (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (hR0 x hx) _)
          (PSTop_PB.const PSTop_FP PSTop_FQ Cp) (PSTop_PB.pow hR0 hRQ Cp))
        (PSTop_PB.pow (fun x hx => pow_nonneg (hV0 x hx) _) (PSTop_PB.pow hV0 hVQ 2) Cp))).mono
      fun x hx => by
      obtain ⟨hok, hlog⟩ := hx
      have h2 := hp (psDd x.1) (psJ x.1) (psRho x.1) hok.2.1 hok.2.2.1 hok.2.2.2.1 hlog
      rw [PSTop_rpow Cp _ _ _ hok.2.2.1 (by have := hok.2.2.2.1; have := hok.2.2.1; omega)] at h2
      have h3 : ((psDd x.1 : ℝ) * psJ x.1 + 2) ^ Cp ≤ (PSTop_FV x ^ 2) ^ Cp :=
        pow_le_pow_left₀ (by positivity) (hdjV x ⟨hok, hlog⟩) Cp
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity :
        (0 : ℝ) ≤ Cp * (((psJ x.1 : ℝ) / psRho x.1) ^ (psDd x.1 * psRho x.1)) ^ Cp)
      have h5 := le_trans h2 h4
      unfold PSTop_PP PSTop_FR
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
  have tDN : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1) :=
    tX.mono fun x hx => by
      set a := ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1)
      have ha0 : 0 ≤ a := by positivity
      have ha : a ≤ (a + 1) ^ 2 := by nlinarith
      have hb : 1 ≤ ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5 :=
        one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (psDN (psDd x.1) (psJ x.1) (psRho x.1)); linarith)
      nlinarith
  have tO1 : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      ((lopIdxList (psLc x.1)).length : ℝ) * (CO * (PSTop_PP CPT x.1 : ℝ) + CO) + (CO + 1) :=
    PSTop_PB.add hQ (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity) tLI
      (PSTop_PB.add hQ (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
        (PSTop_PB.const PSTop_FP PSTop_FQ CO) tPP) (PSTop_PB.const PSTop_FP PSTop_FQ CO)))
      ((PSTop_PB.const PSTop_FP PSTop_FQ (CO + 1)).mono fun _ _ => by push_cast; rfl)
  have hX0 : ∀ x, PSTop_FP x → (0 : ℝ) ≤
      ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1 + 1) ^ 2 *
        ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5 := fun _ _ => by positivity
  have tT : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      (C5 : ℝ) * (psHL x.1 : ℝ) *
        ((((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1 + 1) ^ 2 *
          ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5) *
          ((((piSets (psI x.1)).length : ℝ) + psRho x.1 + 2) ^ C5) *
          (((lopIdxList (psLc x.1)).length : ℝ) * (CO * (PSTop_PP CPT x.1 : ℝ) + CO) + (CO + 1)) +
          ((((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1 + 1) ^ 2 *
            ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5) * 2)) +
        C5 * ((psHL x.1 : ℝ) + 1) := by
    refine PSTop_PB.add hQ (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => ?_)
      (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
        (PSTop_PB.const PSTop_FP PSTop_FQ C5) tH)
      (PSTop_PB.add hQ (PSTop_PB.mul (fun x hx => ?_) (fun _ _ => by positivity)
        (PSTop_PB.mul (hX0) (fun _ _ => by positivity) tX tM) tO1)
        (PSTop_PB.mul hX0 (fun _ _ => by positivity) tX (PSTop_PB.const PSTop_FP PSTop_FQ 2))))
      (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
        (PSTop_PB.const PSTop_FP PSTop_FQ C5)
        (PSTop_PB.add hQ tH ((PSTop_PB.const PSTop_FP PSTop_FQ 1).mono fun _ _ => by simp)))
    · have := hX0 x hx; positivity
    · have := hX0 x hx; positivity
  -- atoms of the space bound (base `FV`)
  have hV1 : ∀ x, PSTop_FP x → 1 ≤ PSTop_FV x := fun x hx => by linarith [hV2 x hx]
  have one : PSTop_PB PSTop_FP PSTop_FV fun _ => (1 : ℝ) :=
    (PSTop_PB.const _ _ 1).mono fun _ _ => by simp
  have sD : PSTop_PB PSTop_FP PSTop_FV fun x => (size x.1 : ℝ) :=
    (PSTop_PB.base PSTop_FP PSTop_FV).mono fun x hx => by linarith [(hfx x hx).2.1]
  have si : PSTop_PB PSTop_FP PSTop_FV fun x => (size x.2 : ℝ) :=
    (PSTop_PB.base _ _).mono fun x hx => (hfx x hx).2.2.1
  have sm : PSTop_PB PSTop_FP PSTop_FV fun x => ((piSets (psI x.1)).length : ℝ) :=
    (PSTop_PB.base _ _).mono fun x hx => by linarith [(hfx x hx).2.1, (hfx x hx).2.2.2.1]
  have sr : PSTop_PB PSTop_FP PSTop_FV fun x => (psRho x.1 : ℝ) :=
    (PSTop_PB.base _ _).mono fun x hx => by
      obtain ⟨-, h2, -, -, -, h6, h7, -⟩ := hfx x hx; linarith
  have sH : PSTop_PB PSTop_FP PSTop_FV fun x => (size (psHL x.1) : ℝ) :=
    (PSTop_PB.add hV1 (PSTop_PB.mul (fun _ _ => by positivity)
      (fun x hx => pow_nonneg (hV0 x hx) _)
      (PSTop_PB.const _ _ 4) (PSTop_PB.pow hV0 (PSTop_PB.base _ _) 2)) one).mono fun x hx => by
      obtain ⟨h1, -, -, -, -, -, -, h8⟩ := hfx x hx
      have : (piN (psI x.1) : ℝ) ^ 2 ≤ PSTop_FV x ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      have h9 : (size (psHL x.1) : ℝ) ≤ psHL x.1 + 1 := by exact_mod_cast LTopRuns_size_le _
      push_cast; linarith
  have sDN : PSTop_PB PSTop_FP PSTop_FV fun x =>
      (size (psDN (psDd x.1) (psJ x.1) (psRho x.1)) : ℝ) :=
    (PSTop_PB.add hV1 (PSTop_PB.const _ _ 16) (PSTop_PB.mul (fun _ _ => by positivity)
      (fun x hx => pow_nonneg (hV0 x hx) _) (PSTop_PB.const _ _ 50)
      (PSTop_PB.pow hV0 (PSTop_PB.base _ _) 2))).mono fun x hx => by
      obtain ⟨hok, hlog⟩ := hx
      have h1 := PSTop_size_dN (psDd x.1) (psJ x.1) (psRho x.1) hok.2.2.1
        (by have := hok.2.2.2.1; omega)
      have h1' : (size (psDN (psDd x.1) (psJ x.1) (psRho x.1)) : ℝ) ≤
          16 + 50 * ((psDd x.1 : ℝ) * psJ x.1) := by
        have : ((16 + 50 * psDd x.1 * psJ x.1 : ℕ) : ℝ) = 16 + 50 * ((psDd x.1 : ℝ) * psJ x.1) := by
          push_cast; ring
        rw [← this]; exact_mod_cast h1
      have h2 := hdjV x ⟨hok, hlog⟩
      push_cast; nlinarith
  have sK : PSTop_PB PSTop_FP PSTop_FV fun x =>
      (size (psHL x.1 * psDN (psDd x.1) (psJ x.1) (psRho x.1) ^ psRho x.1) : ℝ) :=
    (PSTop_PB.add hV1 sH (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
      sr sDN)).mono fun x hx => by
      exact_mod_cast PSTop_size_mulpow _ _ _
  have pSc : PSTop_PB PSTop_FP PSTop_FV fun x => (PSTop_Sc x.1 x.2 : ℝ) :=
    (PSTop_PB.add hV1 (PSTop_PB.add hV1 si sK)
      (PSTop_PB.add hV1 (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
        sm (PSTop_PB.add hV1 sm one)) (PSTop_PB.const _ _ 2))).mono fun x hx =>
      le_of_eq (by unfold PSTop_Sc; push_cast; ring)
  have pSO : PSTop_PB PSTop_FP PSTop_FV fun x => (PSTop_SO CO x.1 x.2 : ℝ) :=
    (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (by positivity) _)
      (PSTop_PB.const _ _ CO)
      (PSTop_PB.pow (fun x hx => by positivity)
        (PSTop_PB.add hV1 (PSTop_PB.add hV1 (PSTop_PB.add hV1 sD sH) pSc)
          (PSTop_PB.add hV1 (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
            sr (PSTop_PB.add hV1 sm one)) (PSTop_PB.const _ _ 3))) CO)).mono fun x hx =>
      le_of_eq (by unfold PSTop_SO; push_cast; ring_nf)
  have pSB : PSTop_PB PSTop_FP PSTop_FV fun x => (PSTop_SB x.1 x.2 : ℝ) :=
    (PSTop_PB.add hV1 (PSTop_PB.add hV1 (PSTop_PB.add hV1 sD sH) pSc)
      (PSTop_PB.add hV1 (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
        sm (PSTop_PB.add hV1 sm one)) (PSTop_PB.const _ _ 2))).mono fun x hx =>
      le_of_eq (by unfold PSTop_SB; push_cast; ring)
  have pS : PSTop_PB PSTop_FP PSTop_FV fun x =>
      (C5 : ℝ) * ((size x.1 : ℝ) + PSTop_SO CO x.1 x.2 + PSTop_SB x.1 x.2 + PSTop_Sc x.1 x.2 +
        size (psHL x.1) + (((piSets (psI x.1)).length : ℝ) + psRho x.1 +
          size (psDN (psDd x.1) (psJ x.1) (psRho x.1)) + 2) ^ C5) :=
    PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity) (PSTop_PB.const _ _ C5)
      (PSTop_PB.add hV1 (PSTop_PB.add hV1 (PSTop_PB.add hV1 (PSTop_PB.add hV1
        (PSTop_PB.add hV1 sD pSO) pSB) pSc) sH)
        (PSTop_PB.pow (fun _ _ => by positivity) (PSTop_PB.add hV1 (PSTop_PB.add hV1
          (PSTop_PB.add hV1 sm sr) sDN) (PSTop_PB.const _ _ 2)) C5))
  obtain ⟨CT, hCT⟩ := PSTop_PB.final hQ tT
  obtain ⟨CS, hCS⟩ := PSTop_PB.final hV1 pS
  refine ⟨CT + CS, fun D i hD hρ => ?_⟩
  have hx : PSTop_FP (D, i) := ⟨hD, hρ⟩
  obtain ⟨T, S, hr, hT, hS⟩ := hraw D i hD hρ
  refine ⟨T, S, hr, ?_, ?_⟩
  · have hT' : (T : ℝ) ≤ (C5 : ℝ) * (psHL D : ℝ) *
        (((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D + 1) ^ 2 *
          (((piSets (psI D)).length : ℝ) + psRho D + psDN (psDd D) (psJ D) (psRho D) + 2) ^ C5 *
            ((PSTop_tO CO CPT D : ℝ) + 1) +
          (psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D * (1 + 1)) +
        C5 * ((psHL D : ℝ) + 1) := by exact_mod_cast hT
    have hmix : (((piSets (psI D)).length : ℝ) + psRho D + psDN (psDd D) (psJ D) (psRho D) + 2) ^ C5
        ≤ ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5 *
          (((piSets (psI D)).length : ℝ) + psRho D + 2) ^ C5 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have h1 := Nat.cast_nonneg (α := ℝ) (psDN (psDd D) (psJ D) (psRho D))
      have h2 := Nat.cast_nonneg (α := ℝ) (piSets (psI D)).length
      have h3 := Nat.cast_nonneg (α := ℝ) (psRho D)
      nlinarith
    have hdn := (by
      set a := ((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D)
      have ha0 : 0 ≤ a := by positivity
      have ha : a ≤ (a + 1) ^ 2 := by nlinarith
      have hb : 1 ≤ ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5 :=
        one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (psDN (psDd D) (psJ D) (psRho D)); linarith)
      show a ≤ (a + 1) ^ 2 * ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5
      nlinarith : ((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D) ≤
        (((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D + 1) ^ 2 *
          ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5))
    have htO : (PSTop_tO CO CPT D : ℝ) + 1 =
        ((lopIdxList (psLc D)).length : ℝ) * (CO * (PSTop_PP CPT D : ℝ) + CO) + (CO + 1) := by
      unfold PSTop_tO; push_cast; ring
    have hg := hCT (D, i) hx
    dsimp only at hg
    rw [htO] at hT'
    have hstep : (T : ℝ) ≤ (C5 : ℝ) * (psHL D : ℝ) *
        ((((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D + 1) ^ 2 *
          ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5) *
          ((((piSets (psI D)).length : ℝ) + psRho D + 2) ^ C5) *
          (((lopIdxList (psLc D)).length : ℝ) * (CO * (PSTop_PP CPT D : ℝ) + CO) + (CO + 1)) +
          ((((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D + 1) ^ 2 *
            ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5) * 2)) +
        C5 * ((psHL D : ℝ) + 1) := by
      refine le_trans hT' ?_
      have e : (((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D + 1) ^ 2 *
          ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5) *
          ((((piSets (psI D)).length : ℝ) + psRho D + 2) ^ C5) =
          ((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D + 1) ^ 2 *
          (((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5 *
          (((piSets (psI D)).length : ℝ) + psRho D + 2) ^ C5) := by ring
      rw [e]
      gcongr
      norm_num
    have hQ1 := hQ (D, i) hx
    have hpw : PSTop_FQ (D, i) ^ CT ≤ PSTop_FQ (D, i) ^ (CT + CS) :=
      pow_le_pow_right₀ hQ1 (by omega)
    have hc : (CT : ℝ) ≤ ((CT + CS : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right CT CS
    calc (T : ℝ) ≤ _ := hstep
      _ ≤ CT * PSTop_FQ (D, i) ^ CT := hg
      _ ≤ ((CT + CS : ℕ) : ℝ) * PSTop_FQ (D, i) ^ (CT + CS) :=
        mul_le_mul hc hpw (by positivity) (Nat.cast_nonneg _)
  · have hg := hCS (D, i) hx
    dsimp only at hg
    have hS' : (S : ℝ) ≤ (C5 : ℝ) * ((size D : ℝ) + PSTop_SO CO D i + PSTop_SB D i + PSTop_Sc D i +
        size (psHL D) + (((piSets (psI D)).length : ℝ) + psRho D +
          size (psDN (psDd D) (psJ D) (psRho D)) + 2) ^ C5) := by exact_mod_cast hS
    have hV := hV1 (D, i) hx
    have hpw : PSTop_FV (D, i) ^ CS ≤ PSTop_FV (D, i) ^ (CT + CS) :=
      pow_le_pow_right₀ hV (by omega)
    have hc : (CS : ℝ) ≤ ((CT + CS : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left CS CT
    have hfin : (S : ℝ) ≤ ((CT + CS : ℕ) : ℝ) * PSTop_FV (D, i) ^ (CT + CS) :=
      le_trans hS' (le_trans hg (mul_le_mul hc hpw (by positivity) (Nat.cast_nonneg _)))
    have eV : PSTop_FV (D, i) = ((piN (psI D) + size D + size i + 2 : ℕ) : ℝ) := by
      unfold PSTop_FV; push_cast; ring
    rw [eV] at hfin
    exact_mod_cast hfin

/-! ### The core machine -/

theorem PSTop_clog (N : ℕ) (hN : 1 ≤ N) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  rcases Nat.lt_or_ge N 2 with h | h
  · have hN1 : N = 1 := by omega
    subst hN1
    simp
  · have h1 := Nat.pow_pred_clog_lt_self 2 (x := N) (by omega)
    have hpos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
    have e : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N).pred := by
      rw [← pow_succ']
      congr 1
      simp only [Nat.pred_eq_sub_one]
      omega
    rw [e]
    omega

theorem PSTop_sizeDv (d j ρ : ℕ) (I : PI) :
    size (psDv d j ρ I) = 2 * psPadLen (psN (min d (piN I)) j) (min d (piN I)) ρ + 1 + size I +
      size (min d (piN I)) + size j + size ρ + size (leastPrimeAbove (piN I)) +
      size (leastPrimeAbove (psN (min d (piN I)) j)) +
      (2 * lMu (psN (min d (piN I)) j) (min d (piN I) * ρ) + 1) := by
  unfold psDv
  simp only [size_prod, S2Basic_size_replicate, LField_size_fl, LField_fieldOf_len]
  ring

/-- The input tuple of the instance. -/
abbrev PSTop_tI (I : SPInst) : PI := (I.n, I.W, I.sets, I.wt)

set_option maxHeartbeats 4000000 in
theorem PSTop_mainRaw : ∃ CF Cf : ℕ, ∀ (d j ρ i : ℕ) (I : SPInst), 1 ≤ d → 1 ≤ ρ →
    I.WellFormed d → Real.logb 2 ((d : ℝ) * j) ≤ ρ → 2 * ρ ≤ j → j ≤ I.m →
    ∃ T S : ℕ, psCoreM.Runs (d, j, ρ, i, PSTop_tI I) T S
        ((psList (psDv d j ρ (PSTop_tI I)))[i]?) ∧
      (T : ℝ) ≤ (2 * psPadLen (psN (min d I.n) j) (min d I.n) ρ + 1 +
          (8 * (I.n + 1 + 2) ^ 2 + 1 + (8 * (psN (min d I.n) j + 1 + 2) ^ 2 + 1 +
            (CF * fieldT (lMu (psN (min d I.n) j) (min d I.n * ρ)) + 1))) : ℕ) +
          (Cf : ℝ) * PSTop_FQ (psDv d j ρ (PSTop_tI I), i) ^ Cf ∧
      S ≤ (size (d, j, ρ, i, PSTop_tI I) +
          (2 * size (d, j, ρ, i, PSTop_tI I) + 4 * psPadLen (psN (min d I.n) j) (min d I.n) ρ + 6)) +
        (size (d, j, ρ, i, PSTop_tI I) + (2 * psPadLen (psN (min d I.n) j) (min d I.n) ρ + 1) +
          (8 * size (I.n + 1) + 40)) +
        (size (d, j, ρ, i, PSTop_tI I) + (2 * psPadLen (psN (min d I.n) j) (min d I.n) ρ + 1) +
          size (leastPrimeAbove I.n) + (8 * size (psN (min d I.n) j + 1) + 40)) +
        (size (d, j, ρ, i, PSTop_tI I) + (2 * psPadLen (psN (min d I.n) j) (min d I.n) ρ + 1) +
          size (leastPrimeAbove I.n) + size (leastPrimeAbove (psN (min d I.n) j)) +
          CF * (psPadLen (psN (min d I.n) j) (min d I.n) ρ + 2) ^ CF) +
        Cf * (I.n + size (psDv d j ρ (PSTop_tI I)) + size i + 2) ^ Cf + 10 := by
  obtain ⟨CF, hF⟩ := LField_runs
  obtain ⟨Cf, hf⟩ := PSTop_fold
  refine ⟨CF, Cf, fun d j ρ i I hd hρ hI hlog hj hjm => ?_⟩
  have hn : 1 ≤ I.n := PSTop_n_pos I d j ρ hI hj hjm hρ
  set z : ℕ × ℕ × ℕ × ℕ × PI := (d, j, ρ, i, PSTop_tI I) with hz
  set d' := min d I.n with hd'
  set N := psN d' j with hN
  set pl := psPadLen N d' ρ with hpl
  set μ := lMu N (d' * ρ) with hμ
  have hd'1 : 1 ≤ d' := le_min hd hn
  have hN1 : 1 ≤ N := by
    have : 1 ≤ d' * j := Nat.mul_pos hd'1 (by omega)
    show 1 ≤ (d' * j) ^ 2
    exact Nat.one_le_pow _ _ this
  -- the data and its reachability
  have hok := PSTop_ok d j ρ I hd hρ hI hj hjm
  have hlog' : Real.logb 2 ((psDd (psDv d j ρ (PSTop_tI I)) : ℝ) * psJ (psDv d j ρ (PSTop_tI I))) ≤
      psRho (psDv d j ρ (PSTop_tI I)) := by
    show Real.logb 2 ((d' : ℝ) * j) ≤ ρ
    refine le_trans (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hlog
    · have : (1 : ℝ) ≤ (d' : ℝ) * j := by
        have : 1 ≤ d' * j := Nat.mul_pos hd'1 (by omega)
        exact_mod_cast this
      linarith
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left d I.n) (Nat.cast_nonneg _)
  -- the pad
  have hU := S2Basic_unaryM_runs (fun z : ℕ × ℕ × ℕ × ℕ × PI =>
    psPadLen (psN (psD z) z.2.1) (psD z) z.2.2.1) z
  have hU' : (RingCSP.Cont.Pack.unaryM fun z : ℕ × ℕ × ℕ × ℕ × PI =>
      psPadLen (psN (psD z) z.2.1) (psD z) z.2.2.1).Runs z (2 * pl) (2 * size z + 4 * pl + 6)
        (List.replicate pl ()) := hU
  -- the prime `Pn`
  obtain ⟨T2, S2, hP0, hT2, hS2⟩ := primeFromM_runs (I.n + 1)
  rw [S2Basic_primeFrom] at hP0
  have hP := Stepped.mapIn_runs (f := fun q : (ℕ × ℕ × ℕ × ℕ × PI) × List Unit =>
      piN q.1.2.2.2.2 + 1) (M := primeFromM) (a := (z, List.replicate pl ())) hP0
  -- the prime `PN`
  obtain ⟨T3, S3, hQ0, hT3, hS3⟩ := primeFromM_runs (N + 1)
  rw [S2Basic_primeFrom] at hQ0
  have hQ := Stepped.mapIn_runs (f := fun q : ((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ =>
      psNin q.1.1) (M := primeFromM) (a := ((z, List.replicate pl ()), leastPrimeAbove I.n)) hQ0
  -- the field
  have hpad2 : 2 * μ + 2 ≤ (List.replicate pl ()).length := by
    rw [List.length_replicate, hpl, hμ]
    unfold psPadLen lMu
    omega
  obtain ⟨T4, S4, hF0, hT4, hS4⟩ := hF (List.replicate pl ()) μ hpad2
  have hF' := Stepped.mapIn_runs
    (f := fun q : (((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ =>
      (q.1.1.2, lMu (psN (psD q.1.1.1) q.1.1.1.2.1) (psD q.1.1.1 * q.1.1.1.2.2.1)))
    (M := fieldM) (a := (((z, List.replicate pl ()), leastPrimeAbove I.n), leastPrimeAbove N)) hF0
  -- the fold
  obtain ⟨T5, S5, hR5, hT5, hS5⟩ := hf (psDv d j ρ (PSTop_tI I)) i hok hlog'
  have hR5' := Stepped.mapIn_runs
    (f := fun q : ((((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ) × List Bool =>
      (((q.1.1.1.2, q.1.1.1.1.2.2.2.2, psD q.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2.1,
          q.1.1.2, q.1.2, q.2) : PSD), ((q.1.1.1.1.2.2.2.1, 0, none) : ℕ × ℕ × Option (List ℕ))))
    (M := psFoldM sortB pickUpd)
    (a := ((((z, List.replicate pl ()), leastPrimeAbove I.n), leastPrimeAbove N), fieldOf μ)) hR5
  have hR6 := Stepped.mapOut_runs (f := fun r : ℕ × ℕ × Option (List ℕ) => r.2.2) hR5'
  have hB4 := Stepped.bind_runs hF' hR6
  have hB3 := Stepped.bind_runs hQ hB4
  have hB2 := Stepped.bind_runs hP hB3
  have hB1 := Stepped.bind_runs hU' hB2
  have hsel : psTriv z = Sum.inr z := by
    unfold psTriv
    have : ¬ (piSets (PSTop_tI I)).length < j := by
      show ¬ I.sets.length < j
      unfold SPInst.m at hjm
      omega
    simp only [hz, this, ↓reduceIte]
  have hRun := Stepped.branch_runs_inr (M₁ := Stepped.ofFun fun _ : Unit => (none : Option (List ℕ)))
    hsel hB1
  rw [LTopRuns_pick_zero] at hRun
  refine ⟨_, _, hRun, ?_, ?_⟩
  · have hT5' : (T5 : ℝ) ≤ Cf * PSTop_FQ (psDv d j ρ (PSTop_tI I), i) ^ Cf := hT5
    have hT : 2 * pl + 1 + (T2 + 1 + (T3 + 1 + (T4 + 1 + T5))) ≤
        (2 * pl + 1 + (8 * (I.n + 1 + 2) ^ 2 + 1 + (8 * (N + 1 + 2) ^ 2 + 1 +
          (CF * fieldT μ + 1)))) + T5 := by omega
    have hT' : ((2 * pl + 1 + (T2 + 1 + (T3 + 1 + (T4 + 1 + T5))) : ℕ) : ℝ) ≤
        ((2 * pl + 1 + (8 * (I.n + 1 + 2) ^ 2 + 1 + (8 * (N + 1 + 2) ^ 2 + 1 +
          (CF * fieldT μ + 1))) : ℕ) : ℝ) + (T5 : ℝ) := by exact_mod_cast hT
    linarith
  · have e1 : size (z, List.replicate pl ()) = size z + (2 * pl + 1) := by
      rw [size_prod, S2Basic_size_replicate]
    have e2 : size ((z, List.replicate pl ()), leastPrimeAbove I.n) =
        size (z, List.replicate pl ()) + size (leastPrimeAbove I.n) := size_prod _
    have e3 : size (((z, List.replicate pl ()), leastPrimeAbove I.n), leastPrimeAbove N) =
        size ((z, List.replicate pl ()), leastPrimeAbove I.n) + size (leastPrimeAbove N) :=
      size_prod _
    have hS5' : S5 ≤ Cf * (I.n + size (psDv d j ρ (PSTop_tI I)) + size i + 2) ^ Cf := hS5
    rw [List.length_replicate] at hS4
    omega

theorem PSTop_nf (d j ρ : ℕ) (I : SPInst) (hd : 1 ≤ d) (hρ : 1 ≤ ρ) (hI : I.WellFormed d)
    (hj : 2 * ρ ≤ j) (hjm : j ≤ I.m) :
    1 ≤ I.n ∧ min d I.n ≤ I.n ∧ I.m ≤ size (PSTop_tI I) ∧
      psN (min d I.n) j ≤ (I.n * I.m) ^ 2 ∧ 1 ≤ psN (min d I.n) j ∧
      psPadLen (psN (min d I.n) j) (min d I.n) ρ ≤ 9 * psN (min d I.n) j + 1 ∧
      lMu (psN (min d I.n) j) (min d I.n * ρ) ≤ 3 * psN (min d I.n) j ∧
      4 ^ lMu (psN (min d I.n) j) (min d I.n * ρ) ≤
        4 * psN (min d I.n) j ^ 2 * 2 ^ (4 * (min d I.n * ρ)) ∧
      size (psDv d j ρ (PSTop_tI I)) ≤ 26 * psN (min d I.n) j + size (PSTop_tI I) + 5 * I.n +
        2 * j + 10 := by
  have hn : 1 ≤ I.n := PSTop_n_pos I d j ρ hI hj hjm hρ
  have hd' : 1 ≤ min d I.n := le_min hd hn
  have hd'n : min d I.n ≤ I.n := min_le_right _ _
  have hm : I.m ≤ size (PSTop_tI I) := by
    have h1 := PPFrame_length_le_size I.sets
    have h2 := PSOracle_sz_sets (PSTop_tI I)
    exact le_trans h1 h2
  have hsz := PSTop_sizeDv d j ρ (PSTop_tI I)
  have e : piN (PSTop_tI I) = I.n := rfl
  rw [e] at hsz
  set d' := min d I.n with hd'def
  set N := psN d' j with hNdef
  have hdj : 1 ≤ d' * j := Nat.mul_pos hd' (by omega)
  have hdjN : d' * j ≤ N := by
    show d' * j ≤ (d' * j) ^ 2
    rw [pow_two]; exact Nat.le_mul_of_pos_left _ hdj
  have hN1 : 1 ≤ N := le_trans hdj hdjN
  have hNnm : N ≤ (I.n * I.m) ^ 2 := by
    show (d' * j) ^ 2 ≤ _
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hd'n hjm) 2
  have hcl : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
  have hdρ : d' * ρ ≤ d' * j := Nat.mul_le_mul_left _ (by omega)
  have hpl : psPadLen N d' ρ ≤ 9 * N + 1 := by unfold psPadLen; omega
  have hμ : lMu N (d' * ρ) ≤ 3 * N := by unfold lMu; omega
  have h4 : 4 ^ lMu N (d' * ρ) ≤ 4 * N ^ 2 * 2 ^ (4 * (d' * ρ)) := by
    unfold lMu
    have hc := PSTop_clog N hN1
    have e : (4 : ℕ) ^ (Nat.clog 2 N + 2 * (d' * ρ)) =
        (2 ^ Nat.clog 2 N) ^ 2 * 2 ^ (4 * (d' * ρ)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [e]
    have : (2 ^ Nat.clog 2 N) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hc 2
    have e2 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    exact Nat.mul_le_mul_right _ (by omega)
  have hP1 := S2Basic_leastPrime_le I.n hn
  have hP2 := S2Basic_leastPrime_le N hN1
  have s1 := LTopRuns_size_le d'
  have s2 := LTopRuns_size_le j
  have s3 := LTopRuns_size_le ρ
  have s4 := LTopRuns_size_le (leastPrimeAbove I.n)
  have s5 := LTopRuns_size_le (leastPrimeAbove N)
  have hρj : ρ ≤ j := by omega
  refine ⟨hn, hd'n, hm, hNnm, hN1, hpl, hμ, h4, ?_⟩
  omega

theorem PSTop_PB.cmul {α : Type} {P : α → Prop} {Q f : α → ℝ} (c : ℕ) (hf : PSTop_PB P Q f) :
    PSTop_PB P Q (fun x => (c : ℝ) * f x) := by
  obtain ⟨A, a, hA⟩ := hf
  refine ⟨c * A, a, fun x hx => ?_⟩
  have := mul_le_mul_of_nonneg_left (hA x hx) (Nat.cast_nonneg (α := ℝ) c)
  push_cast
  linarith

theorem PSTop_PB.addc {α : Type} {P : α → Prop} {Q f : α → ℝ} (hQ : ∀ x, P x → 1 ≤ Q x) (c : ℕ)
    (hf : PSTop_PB P Q f) : PSTop_PB P Q (fun x => f x + (c : ℝ)) :=
  PSTop_PB.add hQ hf (PSTop_PB.const P Q c)

/-- The predicate and bases of the main case. -/
def PSTop_P (x : ℕ × ℕ × ℕ × ℕ × SPInst) : Prop :=
  1 ≤ x.1 ∧ 1 ≤ x.2.2.1 ∧ x.2.2.2.2.WellFormed x.1 ∧ Real.logb 2 ((x.1 : ℝ) * x.2.1) ≤ x.2.2.1 ∧
    2 * x.2.2.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.2.2.m
noncomputable def PSTop_W (x : ℕ × ℕ × ℕ × ℕ × SPInst) : ℝ :=
  (x.2.2.2.2.n : ℝ) + size (PSTop_tI x.2.2.2.2) + size x.2.2.2.1 + 2
noncomputable def PSTop_R (x : ℕ × ℕ × ℕ × ℕ × SPInst) : ℝ :=
  ((x.2.1 : ℝ) / x.2.2.1) ^ (x.1 * x.2.2.1)
noncomputable def PSTop_Q (x : ℕ × ℕ × ℕ × ℕ × SPInst) : ℝ := PSTop_R x * PSTop_W x
noncomputable def PSTop_Ws (x : ℕ × ℕ × ℕ × ℕ × SPInst) : ℝ :=
  (x.2.2.2.2.n : ℝ) + size (PSTop_tI x.2.2.2.2) + size x.1 + size x.2.1 + size x.2.2.1 +
    size x.2.2.2.1 + 2

set_option maxHeartbeats 1000000 in
/-- Real facts of the main case. -/
theorem PSTop_rf (x : ℕ × ℕ × ℕ × ℕ × SPInst) (hx : PSTop_P x) :
    2 ≤ PSTop_W x ∧ 1 ≤ PSTop_R x ∧ PSTop_W x ≤ PSTop_Ws x ∧
      (x.2.2.2.2.n : ℝ) ≤ PSTop_W x ∧
      (psN (min x.1 x.2.2.2.2.n) x.2.1 : ℝ) ≤ PSTop_W x ^ 4 ∧
      (psPadLen (psN (min x.1 x.2.2.2.2.n) x.2.1) (min x.1 x.2.2.2.2.n) x.2.2.1 : ℝ) ≤
        9 * PSTop_W x ^ 4 + 1 ∧
      ((4 ^ lMu (psN (min x.1 x.2.2.2.2.n) x.2.1) (min x.1 x.2.2.2.2.n * x.2.2.1) : ℕ) : ℝ) ≤
        4 * PSTop_W x ^ 8 * PSTop_R x ^ 4 ∧
      PSTop_FQ (psDv x.1 x.2.1 x.2.2.1 (PSTop_tI x.2.2.2.2), x.2.2.2.1) ≤
        PSTop_R x * (46 * PSTop_W x ^ 4) ∧
      ((x.2.2.2.2.n + size (psDv x.1 x.2.1 x.2.2.1 (PSTop_tI x.2.2.2.2)) + size x.2.2.2.1 + 2 : ℕ)
        : ℝ) ≤ 46 * PSTop_W x ^ 4 := by
  obtain ⟨d, j, ρ, i, I⟩ := x
  obtain ⟨hd, hρ, hI, hlog, hj, hjm⟩ := hx
  dsimp only at *
  obtain ⟨hn, hd'n, hm, hNnm, hN1, hpl, hμ, h4, hsz⟩ := PSTop_nf d j ρ I hd hρ hI hj hjm
  have hW2 : (2 : ℝ) ≤ PSTop_W (d, j, ρ, i, I) := by
    unfold PSTop_W; dsimp only
    have := Nat.cast_nonneg (α := ℝ) I.n
    have := Nat.cast_nonneg (α := ℝ) (size (PSTop_tI I))
    have := Nat.cast_nonneg (α := ℝ) (size i)
    linarith
  set W := PSTop_W (d, j, ρ, i, I) with hWdef
  have hr1 : (1 : ℝ) ≤ (j : ℝ) / ρ := by
    have := PSArith_r2 j ρ hρ hj; linarith
  have hr2 : (2 : ℝ) ≤ (j : ℝ) / ρ := PSArith_r2 j ρ hρ hj
  have hR1 : (1 : ℝ) ≤ PSTop_R (d, j, ρ, i, I) := one_le_pow₀ hr1
  have hnW : (I.n : ℝ) ≤ W := by
    rw [hWdef]; unfold PSTop_W; dsimp only
    have := Nat.cast_nonneg (α := ℝ) (size (PSTop_tI I))
    have := Nat.cast_nonneg (α := ℝ) (size i)
    linarith
  have hmW : (I.m : ℝ) ≤ W := by
    have : (I.m : ℝ) ≤ size (PSTop_tI I) := by exact_mod_cast hm
    rw [hWdef]; unfold PSTop_W; dsimp only
    have := Nat.cast_nonneg (α := ℝ) I.n
    have := Nat.cast_nonneg (α := ℝ) (size i)
    linarith
  have hW0 : (0 : ℝ) ≤ W := by linarith
  have hW1 : (1 : ℝ) ≤ W := by linarith
  have hWW4 : W ≤ W ^ 4 := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
  have hW41 : (1 : ℝ) ≤ W ^ 4 := one_le_pow₀ hW1
  have hNW : (psN (min d I.n) j : ℝ) ≤ W ^ 4 := by
    have h1 : (psN (min d I.n) j : ℝ) ≤ ((I.n : ℝ) * I.m) ^ 2 := by exact_mod_cast hNnm
    have h2 : (I.n : ℝ) * I.m ≤ W * W := mul_le_mul hnW hmW (Nat.cast_nonneg _) hW0
    have h3 : ((I.n : ℝ) * I.m) ^ 2 ≤ (W * W) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have e : (W * W) ^ 2 = W ^ 4 := by ring
    linarith
  have hplW : (psPadLen (psN (min d I.n) j) (min d I.n) ρ : ℝ) ≤ 9 * W ^ 4 + 1 := by
    have : (psPadLen (psN (min d I.n) j) (min d I.n) ρ : ℝ) ≤ 9 * (psN (min d I.n) j : ℝ) + 1 := by
      exact_mod_cast hpl
    linarith
  have hRpow : ((2 : ℕ) : ℝ) ^ (4 * (min d I.n * ρ)) ≤ PSTop_R (d, j, ρ, i, I) ^ 4 := by
    unfold PSTop_R; dsimp only
    rw [← pow_mul]
    calc ((2 : ℕ) : ℝ) ^ (4 * (min d I.n * ρ)) ≤ ((j : ℝ) / ρ) ^ (4 * (min d I.n * ρ)) :=
          pow_le_pow_left₀ (by norm_num) (by push_cast; exact hr2) _
      _ ≤ ((j : ℝ) / ρ) ^ (d * ρ * 4) := pow_le_pow_right₀ hr1 (by
          have := Nat.mul_le_mul_right ρ (min_le_left d I.n)
          have e : d * ρ * 4 = 4 * (d * ρ) := by ring
          rw [e]; exact Nat.mul_le_mul_left 4 this)
  have h4W : ((4 ^ lMu (psN (min d I.n) j) (min d I.n * ρ) : ℕ) : ℝ) ≤
      4 * W ^ 8 * PSTop_R (d, j, ρ, i, I) ^ 4 := by
    have h1 : ((4 ^ lMu (psN (min d I.n) j) (min d I.n * ρ) : ℕ) : ℝ) ≤
        4 * (psN (min d I.n) j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ (4 * (min d I.n * ρ)) := by
      exact_mod_cast h4
    have h2 : (psN (min d I.n) j : ℝ) ^ 2 ≤ (W ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hNW 2
    have e : (W ^ 4) ^ 2 = W ^ 8 := by ring
    have h3 : 4 * (psN (min d I.n) j : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ (4 * (min d I.n * ρ)) ≤
        4 * W ^ 8 * PSTop_R (d, j, ρ, i, I) ^ 4 := by
      rw [← e]
      apply mul_le_mul (by linarith) hRpow (by positivity) (by positivity)
    linarith
  have hV : ((I.n + size (psDv d j ρ (PSTop_tI I)) + size i + 2 : ℕ) : ℝ) ≤ 46 * W ^ 4 := by
    have h1 : ((I.n + size (psDv d j ρ (PSTop_tI I)) + size i + 2 : ℕ) : ℝ) ≤
        26 * (psN (min d I.n) j : ℝ) + size (PSTop_tI I) + 6 * I.n + 2 * j + size i + 12 := by
      have := hsz
      have : I.n + size (psDv d j ρ (PSTop_tI I)) + size i + 2 ≤
          26 * psN (min d I.n) j + size (PSTop_tI I) + 6 * I.n + 2 * j + size i + 12 := by omega
      exact_mod_cast this
    have hjW : (j : ℝ) ≤ W := le_trans (by exact_mod_cast hjm) hmW
    have hsW : (size (PSTop_tI I) : ℝ) + size i ≤ W := by
      rw [hWdef]; unfold PSTop_W; dsimp only
      have := Nat.cast_nonneg (α := ℝ) I.n
      linarith
    linarith
  refine ⟨hW2, hR1, ?_, hnW, hNW, hplW, h4W, ?_, hV⟩
  · rw [hWdef]; unfold PSTop_W PSTop_Ws; dsimp only
    have := Nat.cast_nonneg (α := ℝ) (size d)
    have := Nat.cast_nonneg (α := ℝ) (size j)
    have := Nat.cast_nonneg (α := ℝ) (size ρ)
    linarith
  · unfold PSTop_FQ PSTop_FR PSTop_FV
    have hpw : ((j : ℝ) / ρ) ^ (min d I.n * ρ) ≤ PSTop_R (d, j, ρ, i, I) := by
      unfold PSTop_R; dsimp only
      exact pow_le_pow_right₀ hr1 (Nat.mul_le_mul_right ρ (min_le_left d I.n))
    have hV' : (piN (psI (psDv d j ρ (PSTop_tI I))) : ℝ) + size (psDv d j ρ (PSTop_tI I)) +
        size i + 2 ≤ 46 * W ^ 4 := by
      have e : ((I.n + size (psDv d j ρ (PSTop_tI I)) + size i + 2 : ℕ) : ℝ) =
          (piN (psI (psDv d j ρ (PSTop_tI I))) : ℝ) + size (psDv d j ρ (PSTop_tI I)) +
            size i + 2 := by push_cast; rfl
      rw [← e]; exact hV
    exact mul_le_mul hpw hV' (by positivity) (by linarith)

/-- **`psCoreM` on `(d, j, ρ, i, I)`**: the `i`-th listed set, within `C 2^{C dρ log₂(j/ρ)}` times
a polynomial steps and polynomial space. -/
theorem PSTop_runs : ∃ C : ℕ, ∀ (d j ρ i : ℕ) (I : SPInst), 1 ≤ d → 1 ≤ ρ → I.WellFormed d →
    Real.logb 2 ((d : ℝ) * j) ≤ ρ → 2 * ρ ≤ j →
    ∃ T S : ℕ, psCoreM.Runs (d, j, ρ, i, (I.n, I.W, I.sets, I.wt)) T S
        ((if I.sets.length < j then [] else psList (psDv d j ρ (I.n, I.W, I.sets, I.wt)))[i]?) ∧
      (T : ℝ) ≤ C * (2 : ℝ) ^ (C * d * ρ * Real.logb 2 ((j : ℝ) / ρ)) *
        ((I.n : ℝ) + size ((I.n, I.W, I.sets, I.wt) : PI) + size i + 2) ^ C ∧
      S ≤ C * (I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size d + size j + size ρ + size i + 2) ^ C := by
  obtain ⟨CF, Cf, hraw⟩ := PSTop_mainRaw
  have hQ : ∀ x, PSTop_P x → 1 ≤ PSTop_Q x := fun x hx => by
    obtain ⟨h1, h2, -⟩ := PSTop_rf x hx
    unfold PSTop_Q; nlinarith
  have hW0 : ∀ x, PSTop_P x → 0 ≤ PSTop_W x := fun x hx => by
    linarith [(PSTop_rf x hx).1]
  have hR0 : ∀ x, PSTop_P x → 0 ≤ PSTop_R x := fun x hx => by
    linarith [(PSTop_rf x hx).2.1]
  have aW : PSTop_PB PSTop_P PSTop_Q PSTop_W :=
    (PSTop_PB.base _ _).mono fun x hx => by
      obtain ⟨h1, h2, -⟩ := PSTop_rf x hx
      unfold PSTop_Q; nlinarith
  have aR : PSTop_PB PSTop_P PSTop_Q PSTop_R :=
    (PSTop_PB.base _ _).mono fun x hx => by
      obtain ⟨h1, h2, -⟩ := PSTop_rf x hx
      unfold PSTop_Q; nlinarith
  have aW4 := PSTop_PB.pow hW0 aW 4
  have aW4' : ∀ x, PSTop_P x → 0 ≤ PSTop_W x ^ 4 := fun x hx => pow_nonneg (hW0 x hx) _
  -- the time
  have tpl : PSTop_PB PSTop_P PSTop_Q fun x =>
      (psPadLen (psN (min x.1 x.2.2.2.2.n) x.2.1) (min x.1 x.2.2.2.2.n) x.2.2.1 : ℝ) :=
    ((PSTop_PB.addc hQ 1 (PSTop_PB.cmul 9 aW4))).mono fun x hx => by
      have := (PSTop_rf x hx).2.2.2.2.2.1; push_cast; linarith
  have tn : PSTop_PB PSTop_P PSTop_Q fun x => ((x.2.2.2.2.n : ℝ) + 1 + 2) ^ 2 :=
    (PSTop_PB.pow (fun x hx => by have := hW0 x hx; positivity)
      (PSTop_PB.addc hQ 3 aW) 2).mono fun x hx => by
      have := (PSTop_rf x hx).2.2.2.1
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
  have tN : PSTop_PB PSTop_P PSTop_Q fun x =>
      ((psN (min x.1 x.2.2.2.2.n) x.2.1 : ℝ) + 1 + 2) ^ 2 :=
    (PSTop_PB.pow (fun x hx => by have := aW4' x hx; positivity)
      (PSTop_PB.addc hQ 3 aW4) 2).mono fun x hx => by
      have := (PSTop_rf x hx).2.2.2.2.1
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
  have t4 : PSTop_PB PSTop_P PSTop_Q fun x =>
      ((4 ^ lMu (psN (min x.1 x.2.2.2.2.n) x.2.1) (min x.1 x.2.2.2.2.n * x.2.2.1) : ℕ) : ℝ) :=
    (PSTop_PB.mul (fun x hx => mul_nonneg (by norm_num) (pow_nonneg (hW0 x hx) _))
      (fun x hx => pow_nonneg (hR0 x hx) _) (PSTop_PB.cmul 4 (PSTop_PB.pow hW0 aW 8))
      (PSTop_PB.pow hR0 aR 4)).mono fun x hx => (PSTop_rf x hx).2.2.2.2.2.2.1
  have tFQ : PSTop_PB PSTop_P PSTop_Q fun x =>
      (Cf : ℝ) * PSTop_FQ (psDv x.1 x.2.1 x.2.2.1 (PSTop_tI x.2.2.2.2), x.2.2.2.1) ^ Cf :=
    PSTop_PB.cmul Cf ((PSTop_PB.pow (fun x hx => mul_nonneg (hR0 x hx)
      (mul_nonneg (by norm_num) (aW4' x hx)))
      (PSTop_PB.mul hR0 (fun x hx => mul_nonneg (by norm_num) (aW4' x hx)) aR
        (PSTop_PB.cmul 46 aW4)) Cf).mono fun x hx => by
      have h := (PSTop_rf x hx).2.2.2.2.2.2.2.1
      have h0 : 0 ≤ PSTop_FQ (psDv x.1 x.2.1 x.2.2.1 (PSTop_tI x.2.2.2.2), x.2.2.2.1) := by
        unfold PSTop_FQ PSTop_FR PSTop_FV; positivity
      exact pow_le_pow_left₀ h0 h Cf)
  have tT :=
    PSTop_PB.add hQ (PSTop_PB.add hQ (PSTop_PB.addc hQ 1 (PSTop_PB.cmul 2 tpl))
      (PSTop_PB.add hQ (PSTop_PB.addc hQ 1 (PSTop_PB.cmul 8 tn))
        (PSTop_PB.add hQ (PSTop_PB.addc hQ 1 (PSTop_PB.cmul 8 tN))
          (PSTop_PB.addc hQ 1 (PSTop_PB.cmul CF (PSTop_PB.addc hQ 16 (PSTop_PB.cmul 16 t4)))))))
      tFQ
  obtain ⟨CT, hCT⟩ := PSTop_PB.final hQ tT
  -- the space
  have hWs1 : ∀ x, PSTop_P x → 1 ≤ PSTop_Ws x := fun x hx => by
    obtain ⟨h1, -, h3, -⟩ := PSTop_rf x hx; linarith
  have hWs0 : ∀ x, PSTop_P x → 0 ≤ PSTop_Ws x := fun x hx => by linarith [hWs1 x hx]
  have bW : PSTop_PB PSTop_P PSTop_Ws PSTop_W :=
    (PSTop_PB.base _ _).mono fun x hx => (PSTop_rf x hx).2.2.1
  have bW4 := PSTop_PB.pow hW0 bW 4
  have sz : PSTop_PB PSTop_P PSTop_Ws fun x => (size (x.1, x.2.1, x.2.2.1, x.2.2.2.1,
      PSTop_tI x.2.2.2.2) : ℝ) :=
    (PSTop_PB.base _ _).mono fun x hx => by
      unfold PSTop_Ws
      simp only [size_prod]
      push_cast
      have := Nat.cast_nonneg (α := ℝ) x.2.2.2.2.n
      linarith
  have spl : PSTop_PB PSTop_P PSTop_Ws fun x =>
      (psPadLen (psN (min x.1 x.2.2.2.2.n) x.2.1) (min x.1 x.2.2.2.2.n) x.2.2.1 : ℝ) :=
    ((PSTop_PB.addc hWs1 1 (PSTop_PB.cmul 9 bW4))).mono fun x hx => by
      have := (PSTop_rf x hx).2.2.2.2.2.1; push_cast; linarith
  have sN : PSTop_PB PSTop_P PSTop_Ws fun x => (psN (min x.1 x.2.2.2.2.n) x.2.1 : ℝ) :=
    bW4.mono fun x hx => (PSTop_rf x hx).2.2.2.2.1
  have sn : PSTop_PB PSTop_P PSTop_Ws fun x => (x.2.2.2.2.n : ℝ) :=
    bW.mono fun x hx => (PSTop_rf x hx).2.2.2.1
  have sV : PSTop_PB PSTop_P PSTop_Ws fun x =>
      ((x.2.2.2.2.n + size (psDv x.1 x.2.1 x.2.2.1 (PSTop_tI x.2.2.2.2)) + size x.2.2.2.1 + 2 : ℕ)
        : ℝ) :=
    (PSTop_PB.cmul 46 bW4).mono fun x hx => (PSTop_rf x hx).2.2.2.2.2.2.2.2
  have sS : PSTop_PB PSTop_P PSTop_Ws fun x =>
      7 * (size (x.1, x.2.1, x.2.2.1, x.2.2.2.1, PSTop_tI x.2.2.2.2) : ℝ) +
        10 * (psPadLen (psN (min x.1 x.2.2.2.2.n) x.2.1) (min x.1 x.2.2.2.2.n) x.2.2.1 : ℝ) +
        16 * (x.2.2.2.2.n : ℝ) + 16 * (psN (min x.1 x.2.2.2.2.n) x.2.1 : ℝ) +
        CF * ((psPadLen (psN (min x.1 x.2.2.2.2.n) x.2.1) (min x.1 x.2.2.2.2.n) x.2.2.1 : ℝ) + 2) ^ CF +
        Cf * ((x.2.2.2.2.n + size (psDv x.1 x.2.1 x.2.2.1 (PSTop_tI x.2.2.2.2)) +
          size x.2.2.2.1 + 2 : ℕ) : ℝ) ^ Cf + 300 :=
    PSTop_PB.addc hWs1 300 (PSTop_PB.add hWs1 (PSTop_PB.add hWs1 (PSTop_PB.add hWs1
      (PSTop_PB.add hWs1 (PSTop_PB.add hWs1 (PSTop_PB.cmul 7 sz) (PSTop_PB.cmul 10 spl))
        (PSTop_PB.cmul 16 sn)) (PSTop_PB.cmul 16 sN))
      (PSTop_PB.cmul CF (PSTop_PB.pow (fun _ _ => by positivity) (PSTop_PB.addc hWs1 2 spl) CF)))
      (PSTop_PB.cmul Cf (PSTop_PB.pow (fun _ _ => by positivity) sV Cf)))
  obtain ⟨CS, hCS⟩ := PSTop_PB.final hWs1 sS
  refine ⟨CT + CS + 10, fun d j ρ i I hd hρ hI hlog hj => ?_⟩
  have hr2 : (2 : ℝ) ≤ (j : ℝ) / ρ := PSArith_r2 j ρ hρ hj
  have hL0 : 0 ≤ Real.logb 2 ((j : ℝ) / ρ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((CT + CS + 10 : ℕ) : ℝ) * d * ρ * Real.logb 2 ((j : ℝ) / ρ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hBW : (1 : ℝ) ≤ (I.n : ℝ) + size ((I.n, I.W, I.sets, I.wt) : PI) + size i + 2 := by
    have := Nat.cast_nonneg (α := ℝ) I.n
    have := Nat.cast_nonneg (α := ℝ) (size ((I.n, I.W, I.sets, I.wt) : PI))
    have := Nat.cast_nonneg (α := ℝ) (size i)
    linarith
  by_cases hjm : j ≤ I.m
  · have hx : PSTop_P (d, j, ρ, i, I) := ⟨hd, hρ, hI, hlog, hj, hjm⟩
    obtain ⟨T, S, hr, hT, hS⟩ := hraw d j ρ i I hd hρ hI hlog hj hjm
    have hnot : ¬ I.sets.length < j := by unfold SPInst.m at hjm; omega
    refine ⟨T, S, ?_, ?_, ?_⟩
    · simp only [hnot, ↓reduceIte]; exact hr
    · have hg := hCT (d, j, ρ, i, I) hx
      have h1 : (T : ℝ) ≤ CT * PSTop_Q (d, j, ρ, i, I) ^ CT :=
        le_trans hT (le_trans (le_of_eq (by unfold fieldT; push_cast; ring)) hg)
      have hQ1 := hQ (d, j, ρ, i, I) hx
      have hpw : PSTop_Q (d, j, ρ, i, I) ^ CT ≤ PSTop_Q (d, j, ρ, i, I) ^ (CT + CS + 10) :=
        pow_le_pow_right₀ hQ1 (by omega)
      have hc : (CT : ℝ) ≤ ((CT + CS + 10 : ℕ) : ℝ) := by exact_mod_cast (by omega : CT ≤ CT + CS + 10)
      have h2 := le_trans h1 (mul_le_mul hc hpw (by positivity) (Nat.cast_nonneg _))
      have eQ : PSTop_Q (d, j, ρ, i, I) ^ (CT + CS + 10) =
          (2 : ℝ) ^ (((CT + CS + 10 : ℕ) : ℝ) * d * ρ * Real.logb 2 ((j : ℝ) / ρ)) *
            ((I.n : ℝ) + size ((I.n, I.W, I.sets, I.wt) : PI) + size i + 2) ^ (CT + CS + 10) := by
        rw [PSTop_rpow _ d j ρ hρ (by omega)]
        unfold PSTop_Q PSTop_R PSTop_W
        rw [mul_pow]
      rw [eQ] at h2
      calc (T : ℝ) ≤ _ := h2
        _ = _ := by ring
    · have hg := hCS (d, j, ρ, i, I) hx
      dsimp only at hg
      obtain ⟨hn, -⟩ := PSTop_nf d j ρ I hd hρ hI hj hjm
      have hP1 := S2Basic_leastPrime_le I.n hn
      have hN1 : 1 ≤ psN (min d I.n) j := (PSTop_nf d j ρ I hd hρ hI hj hjm).2.2.2.2.1
      have hP2 := S2Basic_leastPrime_le _ hN1
      have s1 := LTopRuns_size_le (I.n + 1)
      have s2 := LTopRuns_size_le (psN (min d I.n) j + 1)
      have s3 := LTopRuns_size_le (leastPrimeAbove I.n)
      have s4 := LTopRuns_size_le (leastPrimeAbove (psN (min d I.n) j))
      have hSn : S ≤ 7 * size (d, j, ρ, i, PSTop_tI I) +
          10 * psPadLen (psN (min d I.n) j) (min d I.n) ρ + 16 * I.n + 16 * psN (min d I.n) j +
          CF * (psPadLen (psN (min d I.n) j) (min d I.n) ρ + 2) ^ CF +
          Cf * (I.n + size (psDv d j ρ (PSTop_tI I)) + size i + 2) ^ Cf + 300 := by
        omega
      have hSr : (S : ℝ) ≤ 7 * (size (d, j, ρ, i, PSTop_tI I) : ℝ) +
          10 * (psPadLen (psN (min d I.n) j) (min d I.n) ρ : ℝ) + 16 * (I.n : ℝ) +
          16 * (psN (min d I.n) j : ℝ) +
          CF * ((psPadLen (psN (min d I.n) j) (min d I.n) ρ : ℝ) + 2) ^ CF +
          Cf * ((I.n + size (psDv d j ρ (PSTop_tI I)) + size i + 2 : ℕ) : ℝ) ^ Cf + 300 := by
        exact_mod_cast hSn
      have h1 := le_trans hSr hg
      have hWs := hWs1 (d, j, ρ, i, I) hx
      have hpw : PSTop_Ws (d, j, ρ, i, I) ^ CS ≤ PSTop_Ws (d, j, ρ, i, I) ^ (CT + CS + 10) :=
        pow_le_pow_right₀ hWs (by omega)
      have hc : (CS : ℝ) ≤ ((CT + CS + 10 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : CS ≤ CT + CS + 10)
      have h2 := le_trans h1 (mul_le_mul hc hpw (by positivity) (Nat.cast_nonneg _))
      have eW : PSTop_Ws (d, j, ρ, i, I) =
          ((I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size d + size j + size ρ + size i + 2 : ℕ)
            : ℝ) := by
        unfold PSTop_Ws; push_cast; rfl
      rw [eW] at h2
      exact_mod_cast h2
  · have hlt : I.sets.length < j := by unfold SPInst.m at hjm; omega
    have hsel : psTriv (d, j, ρ, i, (I.n, I.W, I.sets, I.wt)) = Sum.inl () := by
      unfold psTriv
      simp only [show (piSets ((I.n, I.W, I.sets, I.wt) : PI)).length < j from hlt, ↓reduceIte]
    have hr : psCoreM.Runs (d, j, ρ, i, (I.n, I.W, I.sets, I.wt)) 1
        (max (size ()) (size (none : Option (List ℕ))) + 1 + 1) none := by
      unfold psCoreM
      exact Stepped.branch_runs_inl hsel (Stepped.ofFun_runs _ ())
    refine ⟨1, max (size ()) (size (none : Option (List ℕ))) + 1 + 1, ?_, ?_, ?_⟩
    · simp only [hlt, ↓reduceIte, List.getElem?_nil]
      exact hr
    · have hp1 : (1 : ℝ) ≤ ((I.n : ℝ) + size ((I.n, I.W, I.sets, I.wt) : PI) + size i + 2) ^
          (CT + CS + 10) := one_le_pow₀ hBW
      have hc : (1 : ℝ) ≤ ((CT + CS + 10 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ CT + CS + 10)
      have := mul_le_mul hc hE1 zero_le_one (by positivity)
      have := mul_le_mul this hp1 zero_le_one (by positivity)
      push_cast at this ⊢
      linarith
    · simp only [size_unit, size_none, max_self]
      have : 1 ≤ (I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size d + size j + size ρ + size i + 2) ^
          (CT + CS + 10) := Nat.one_le_pow _ _ (by omega)
      exact le_trans (by omega : 1 + 1 + 1 ≤ (CT + CS + 10) * 1) (Nat.mul_le_mul_left _ this)

end RingCSP.Sparse2
