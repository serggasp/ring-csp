module

public import RingCSP.Sparse3.CQClose
public import RingCSP.Sparse3.CHeavy
public import RingCSP.Sparse3.HBSet
public import RingCSP.ContSp.KSCnt

@[expose] public section

namespace RingCSP.Sparse3

open Finset Groundwork QueryMachines RingCSPSpecSparsify RingCSP.Cont RingCSP.ContSp RingCSP.Sparse

/-- The closed oracle machine. -/
def CHeavyRuns_OS (O : List ℕ → Option Bool) : Stepped (CP × List ℕ) Bool :=
  Stepped.ofOption fun p : CP × List ℕ => O p.2

def CHeavyRuns_aS (O : List ℕ → Option Bool) : Stepped (CP × List ℕ) ℕ :=
  Stepped.branch aSel
    (Stepped.bind (Stepped.mapIn aIn1 (cntM (CHeavyRuns_OS O)))
      (Stepped.bind (Stepped.mapIn aIn2 (cntM (CHeavyRuns_OS O)))
        (Stepped.ofFun fun q : ((CP × List ℕ) × ℕ) × ℕ => q.1.2 - q.2)))
    (Stepped.ofFun fun _ : CP × List ℕ => (0 : ℕ))

def CHeavyRuns_hS (O : List ℕ → Option Bool) : Stepped ((CP × List ℕ) × ℕ) (List ℕ) :=
  Stepped.mapOut
    (Stepped.foldRange (fun q : (CP × List ℕ) × ℕ => q.1.1.1)
      (Stepped.mapIn hvIn (CHeavyRuns_aS O)) hvG fun q => ((q.1.1, q.2), []))
    Prod.snd

theorem CHeavyRuns_closeA (O : List ℕ → Option Bool) : aCntQ.close O = CHeavyRuns_aS O := by
  simp only [aCntQ, CHeavyRuns_aS, CHeavyRuns_OS, QueryMachine.close_branch, QueryMachine.close_bind,
    QueryMachine.close_mapIn, QueryMachine.close_lift, CQClose_cnt]

theorem CHeavyRuns_close (O : List ℕ → Option Bool) : hcontQ.close O =
    Stepped.bind (CHeavyRuns_aS O) (Stepped.branch hcSel (Stepped.ofFun id) (CHeavyRuns_hS O)) := by
  simp only [hcontQ, heavyQ, CHeavyRuns_hS, CHeavyRuns_closeA, QueryMachine.close_branch, QueryMachine.close_bind,
    QueryMachine.close_mapIn, QueryMachine.close_lift, QueryMachine.close_mapOut, QueryMachine.close_foldRange]

theorem CHeavyRuns_famLe (u m : ℕ) (𝒮 : Finset (Finset ℕ)) (hsub : ∀ S ∈ 𝒮, S ⊆ range u) :
    famLe u m (memOf 𝒮) = 𝒮.filter fun S => S.card ≤ m := by
  ext T
  simp only [famLe, memOf, Finset.mem_filter, Finset.mem_powerset, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨hsub T h1, h2, h1⟩

theorem CHeavyRuns_count (u ℓ : ℕ) (𝒮 : Finset (Finset ℕ)) (hℓ : 1 ≤ ℓ)
    (hsub : ∀ S ∈ 𝒮, S ⊆ range u) (F : List ℕ) :
    ((famLe u ℓ (memOf 𝒮)).filter fun T => F.toFinset ⊆ T ∧ Disjoint T ([] : List ℕ).toFinset).card -
      ((famLe u (ℓ - 1) (memOf 𝒮)).filter fun T =>
        F.toFinset ⊆ T ∧ Disjoint T ([] : List ℕ).toFinset).card =
      (aY (𝒮.filter fun S => S.card = ℓ) F.toFinset).card := by
  rw [CHeavyRuns_famLe u ℓ 𝒮 hsub, CHeavyRuns_famLe u (ℓ - 1) 𝒮 hsub]
  set A := (𝒮.filter fun S => S.card ≤ ℓ).filter fun T =>
    F.toFinset ⊆ T ∧ Disjoint T ([] : List ℕ).toFinset with hA
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun T => T.card ≤ ℓ - 1)
  have e1 : A.filter (fun T => T.card ≤ ℓ - 1) = (𝒮.filter fun S => S.card ≤ ℓ - 1).filter fun T =>
      F.toFinset ⊆ T ∧ Disjoint T ([] : List ℕ).toFinset := by
    ext T; simp only [hA, Finset.mem_filter]; constructor
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h4⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  have e2 : A.filter (fun T => ¬ T.card ≤ ℓ - 1) = aY (𝒮.filter fun S => S.card = ℓ) F.toFinset := by
    ext T; simp only [hA, aY, Finset.mem_filter, List.toFinset_nil, Finset.disjoint_empty_right,
      and_true]; constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, by omega⟩
  rw [e1, e2] at h
  omega

/-- No member of size `ℓ > u`. -/
theorem CHeavyRuns_big (u ℓ : ℕ) (𝒮 : Finset (Finset ℕ)) (hℓ : u < ℓ)
    (hsub : ∀ S ∈ 𝒮, S ⊆ range u) (F : Finset ℕ) :
    (aY (𝒮.filter fun S => S.card = ℓ) F).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro T hT
  simp only [aY, Finset.mem_filter] at hT
  have := Finset.card_le_card (hsub T hT.1.1)
  rw [Finset.card_range] at this
  omega

/-- Sizes: a list of length `≤ m` of numbers `< u`. -/
theorem CHeavyRuns_sizeL (u m : ℕ) (q : List ℕ) (hl : q.length ≤ m) (hq : ∀ y ∈ q, y < u) :
    size q ≤ m * (u + 1) + 1 := by
  rw [size_list]
  have hle : ∀ t ∈ q.map (fun y => size y + 1), t ≤ u + 1 := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
    have h1 := hq y hy
    have : Nat.size y ≤ y := (Nat.size_le).2 Nat.lt_two_pow_self
    simp only [size_nat]; omega
  have hsum : (q.map fun y => size y + 1).sum ≤ q.length * (u + 1) := by
    rw [← smul_eq_mul]
    exact (List.sum_le_length_nsmul _ _ hle).trans (le_of_eq (by rw [List.length_map]))
  have := Nat.mul_le_mul_right (u + 1) hl
  omega

theorem CHeavyRuns_sizeN (n e : ℕ) (h : n < 2 ^ e) : size n ≤ e + 1 := by
  simp only [size_nat]; have := (Nat.size_le).2 h; omega

theorem CHeavyRuns_cardS (u m : ℕ) (𝒮 : Finset (Finset ℕ)) (hsub : ∀ S ∈ 𝒮, S ⊆ range u) :
    (𝒮.filter fun S => S.card ≤ m).card < 2 ^ (u + 1) := by
  have h1 : (𝒮.filter fun S => S.card ≤ m) ⊆ (range u).powerset := by
    intro S hS; rw [Finset.mem_powerset]; exact hsub S (Finset.mem_filter.1 hS).1
  have := Finset.card_le_card h1
  rw [Finset.card_powerset, Finset.card_range] at this
  have := Nat.one_le_two_pow (n := u); rw [pow_succ]; omega

theorem CHeavyRuns_lenDfs (u m : ℕ) (𝒮 : Finset (Finset ℕ)) (hsub : ∀ S ∈ 𝒮, S ⊆ range u)
    (hdown : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) :
    (dfsList u m (memOf 𝒮)).length = (𝒮.filter fun S => S.card ≤ m).card := by
  rw [← List.toFinset_card_of_nodup (dfsList_nodup u m _),
    dfsList_toFinset u m _ (CHeavy_down u 𝒮 hdown), CHeavyRuns_famLe u m 𝒮 hsub]

theorem CHeavyRuns_cardMono (m m' : ℕ) (h : m ≤ m') (𝒮 : Finset (Finset ℕ)) :
    (𝒮.filter fun S => S.card ≤ m).card ≤ (𝒮.filter fun S => S.card ≤ m').card :=
  Finset.card_le_card fun S hS => by
    simp only [Finset.mem_filter] at hS ⊢; exact ⟨hS.1, le_trans hS.2 h⟩

theorem CHeavyRuns_arT (c1 n m u T1 T2 : ℕ) (h1 : T1 ≤ c1 * (n + 1) * (u + 2) * (1 + 2))
    (h2 : T2 ≤ c1 * (m + 1) * (u + 2) * (1 + 2)) (hm : m ≤ n) :
    T1 + 1 + (T2 + 1 + 1) ≤ (12 * c1 + 20) * (n + 1) * (u + 2) := by
  have h3 : c1 * (m + 1) * (u + 2) * (1 + 2) ≤ c1 * (n + 1) * (u + 2) * (1 + 2) := by gcongr
  have e : (12 * c1 + 20) * (n + 1) * (u + 2) = 12 * (c1 * (n + 1) * (u + 2)) +
      20 * ((n + 1) * (u + 2)) := by ring
  have e2 : c1 * (n + 1) * (u + 2) * (1 + 2) = 3 * (c1 * (n + 1) * (u + 2)) := by ring
  have h4 : 2 ≤ (n + 1) * (u + 2) := by nlinarith
  omega

theorem CHeavyRuns_arB (W sc sF sn l s : ℕ) (hW : 2 ≤ W) (hc : sc ≤ W) (hF : sF ≤ W * W)
    (hn : sn ≤ W) (hl : l + 2 ≤ W) (hs : s ≤ 2 * W) :
    sc + (W + W * W + 2) + sF + size ([] : List ℕ) + sn + (l + 2) * (l + 2) * s ≤
      6 * (W * W * W) := by
  have h0 : (l + 2) * (l + 2) * s ≤ W * W * (2 * W) := by gcongr
  have h1 : (l + 2) * (l + 2) * s ≤ 2 * (W * W * W) := h0.trans (le_of_eq (by ring))
  have hnil : size ([] : List ℕ) = 1 := rfl
  have hX1 : W ≤ W * W := by nlinarith
  have hX2 : W * W ≤ W * W * W := by nlinarith
  have hX0 : 8 ≤ W * W * W := by nlinarith
  have hX3 : 2 * (W * W) ≤ W * W * W := by nlinarith
  have hX4 : 2 * W ≤ W * W := by nlinarith
  omega

theorem CHeavyRuns_arS (W c1 A B C D S1 S2 : ℕ) (hW : 2 ≤ W) (hA : A ≤ W + W * W)
    (hB : B ≤ W + W * W + W) (hC : C ≤ W + W * W + W + W) (hD : D ≤ W)
    (h1 : S1 ≤ c1 * (6 * (W * W * W))) (h2 : S2 ≤ c1 * (6 * (W * W * W))) :
    max (A + S1) (max (B + S2) (max C D + 1) + 1) + 1 + 1 ≤ (12 * c1 + 20) * W ^ 3 := by
  have hX1 : W ≤ W * W := by nlinarith
  have hX2 : W * W ≤ W * W * W := by nlinarith
  have hX0 : 8 ≤ W * W * W := by nlinarith
  have e : (12 * c1 + 20) * W ^ 3 = 2 * (c1 * (6 * (W * W * W))) + 20 * (W * W * W) := by ring
  rw [e]
  have m1 : max C D ≤ W + W * W + W + W := max_le hC (by omega)
  have m2 : max (B + S2) (max C D + 1) ≤ W + W * W + W + W + 1 + c1 * (6 * (W * W * W)) :=
    max_le (by omega) (by omega)
  have m3 : max (A + S1) (max (B + S2) (max C D + 1) + 1) ≤
      W + W * W + W + W + 2 + 2 * (c1 * (6 * (W * W * W))) := max_le (by omega) (by omega)
  omega

theorem CHeavyRuns_aRuns : ∃ K : ℕ, ∀ (u ℓ dn dd : ℕ) (𝒮 : Finset (Finset ℕ)) (F : List ℕ),
    1 ≤ ℓ → (∀ S ∈ 𝒮, S ⊆ range u) → (∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) →
    (∀ y ∈ F, y < u) → F.length ≤ u + 1 →
    ∃ T S : ℕ, (CHeavyRuns_aS (contOracle u ℓ 𝒮)).Runs ((u, ℓ, dn, dd), F) T S
        (aY (𝒮.filter fun S => S.card = ℓ) F.toFinset).card ∧
      T ≤ K * ((𝒮.filter fun S => S.card ≤ ℓ).card + 1) * (u + 2) ∧
      S ≤ K * (u + size ℓ + size dn + size dd + 2) ^ 3 := by
  obtain ⟨c1, hc1⟩ := cntM_runs
  refine ⟨12 * c1 + 20, ?_⟩
  intro u ℓ dn dd 𝒮 F hℓ hsub hdown hFu hFl
  set W := u + size ℓ + size dn + size dd + 2 with hW
  set n := (𝒮.filter fun S => S.card ≤ ℓ).card with hn
  set ctx : CP := (u, ℓ, dn, dd) with hctx
  have hsdn : 1 ≤ size dn := by simp only [size_nat]; omega
  have hsdd : 1 ≤ size dd := by simp only [size_nat]; omega
  have hsl : 1 ≤ size ℓ := by simp only [size_nat]; omega
  have hsu : size u ≤ u + 1 := by
    simp only [size_nat]; have : Nat.size u ≤ u := (Nat.size_le).2 Nat.lt_two_pow_self; omega
  have hW2 : 2 ≤ W := by omega
  have hsctx : size ctx ≤ W := by simp only [hctx, size_prod]; omega
  have hX1 : W ≤ W * W := by nlinarith
  have hX2 : W * W ≤ W * W * W := by nlinarith
  have hX0 : 8 ≤ W * W * W := by nlinarith
  have hsF : size F ≤ W * W := by
    have := CHeavyRuns_sizeL u (u + 1) F hFl hFu
    nlinarith
  have hsa : size (ctx, F) ≤ W + W * W := by show size ctx + size F ≤ _; omega
  have hnb : n < 2 ^ (u + 1) := CHeavyRuns_cardS u ℓ 𝒮 hsub
  have hszn : ∀ m ≤ n, size m ≤ W := fun m hm => by
    have := CHeavyRuns_sizeN m (u + 1) (lt_of_le_of_lt hm hnb); omega
  set O := contOracle u ℓ 𝒮 with hO
  have hdc := CHeavy_down u 𝒮 hdown
  by_cases hlu : ℓ ≤ u
  · have hOr : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) →
        (CHeavyRuns_OS O).Runs (ctx, q) 1 (W + W * W + 2) (memOf 𝒮 q.toFinset) := by
      intro q hl hq
      have hg : (fun p : CP × List ℕ => O p.2) (ctx, q) = some (memOf 𝒮 q.toFinset) := by
        show contOracle u ℓ 𝒮 q = _
        rw [contOracle]
        split_ifs with h
        · rfl
        · exact absurd ⟨hl, hq⟩ h
      refine (Stepped.ofOption_runs (g := fun p : CP × List ℕ => O p.2) (a := (ctx, q)) hg).mono le_rfl ?_
      have h1 := CHeavyRuns_sizeL u ℓ q hl hq
      have h2 : ℓ * (u + 1) + 1 ≤ W * W := by nlinarith
      have : max (size (ctx, q)) (size (memOf 𝒮 q.toFinset)) ≤ W + W * W + 1 :=
        max_le (by show size ctx + size q ≤ _; omega) (by rw [size_bool]; omega)
      omega
    have hOr2 : ∀ q : List ℕ, q.length ≤ ℓ - 1 → (∀ y ∈ q, y < u) →
        (CHeavyRuns_OS O).Runs (ctx, q) 1 (W + W * W + 2) (memOf 𝒮 q.toFinset) :=
      fun q hl hq => hOr q (by omega) hq
    obtain ⟨T1, S1, h1, hT1, hS1⟩ := hc1 (CHeavyRuns_OS O) ctx u ℓ (memOf 𝒮) F [] 1
      (W + W * W + 2) hdc hOr
    obtain ⟨T2, S2, h2, hT2, hS2⟩ := hc1 (CHeavyRuns_OS O) ctx u (ℓ - 1) (memOf 𝒮) F [] 1
      (W + W * W + 2) hdc hOr2
    set r1 := ((famLe u ℓ (memOf 𝒮)).filter fun T =>
      F.toFinset ⊆ T ∧ Disjoint T ([] : List ℕ).toFinset).card with hr1
    set r2 := ((famLe u (ℓ - 1) (memOf 𝒮)).filter fun T =>
      F.toFinset ⊆ T ∧ Disjoint T ([] : List ℕ).toFinset).card with hr2
    have hl1 := CHeavyRuns_lenDfs u ℓ 𝒮 hsub hdown
    have hl2 := CHeavyRuns_lenDfs u (ℓ - 1) 𝒮 hsub hdown
    have hm2 := CHeavyRuns_cardMono (ℓ - 1) ℓ (by omega) 𝒮
    rw [hl1] at hT1 hS1
    rw [hl2] at hT2 hS2
    have hr1n : r1 ≤ n := by
      rw [hr1]; refine (Finset.card_filter_le _ _).trans ?_
      rw [CHeavyRuns_famLe u ℓ 𝒮 hsub]
    have hr2n : r2 ≤ n := by
      rw [hr2]; refine (Finset.card_filter_le _ _).trans ?_
      rw [CHeavyRuns_famLe u (ℓ - 1) 𝒮 hsub]; exact hm2
    have hres : r1 - r2 = (aY (𝒮.filter fun S => S.card = ℓ) F.toFinset).card :=
      CHeavyRuns_count u ℓ 𝒮 hℓ hsub F
    have hrun := Stepped.branch_runs_inl (M₂ := Stepped.ofFun fun _ : CP × List ℕ => (0 : ℕ))
      (a := (ctx, F)) (x := (ctx, F)) (sel := aSel) (by simp [aSel, hctx, hlu])
      (Stepped.bind_runs (Stepped.mapIn_runs (f := aIn1) (a := (ctx, F)) h1)
        (Stepped.bind_runs (Stepped.mapIn_runs (f := aIn2) (a := ((ctx, F), r1)) h2)
          (Stepped.ofFun_runs (fun q : ((CP × List ℕ) × ℕ) × ℕ => q.1.2 - q.2)
            (((ctx, F), r1), r2))))
    rw [← hres]
    refine ⟨_, _, hrun, ?_, ?_⟩
    · exact CHeavyRuns_arT c1 n _ u T1 T2 hT1 hT2 hm2
    · have hl2W : ℓ + 2 ≤ W := by omega
      have hl2W' : ℓ - 1 + 2 ≤ W := by omega
      have hsl1 : size (ℓ - 1) ≤ size ℓ := by
        simp only [size_nat]; have := Nat.size_le_size (show ℓ - 1 ≤ ℓ by omega); omega
      have hsn := hszn n le_rfl
      have hsn2 := hszn _ hm2
      have hS1' : S1 ≤ c1 * (6 * (W * W * W)) := hS1.trans (Nat.mul_le_mul_left _
        (CHeavyRuns_arB W _ _ _ _ _ hW2 hsctx hsF hsn hl2W (by omega)))
      have hS2' : S2 ≤ c1 * (6 * (W * W * W)) := hS2.trans (Nat.mul_le_mul_left _
        (CHeavyRuns_arB W _ _ _ _ _ hW2 hsctx hsF hsn2 hl2W' (by omega)))
      have hr1W := hszn r1 hr1n
      have hr2W := hszn r2 hr2n
      have hrW := hszn (r1 - r2) (by omega)
      exact CHeavyRuns_arS W c1 _ _ _ _ S1 S2 hW2 hsa
        (by show size (ctx, F) + size r1 ≤ _; omega)
        (by show size (ctx, F) + size r1 + size r2 ≤ _; omega) hrW hS1' hS2'
  · have hrun := Stepped.branch_runs_inr (sel := aSel) (a := (ctx, F)) (y := (ctx, F))
      (M₁ := Stepped.bind (Stepped.mapIn aIn1 (cntM (CHeavyRuns_OS O)))
        (Stepped.bind (Stepped.mapIn aIn2 (cntM (CHeavyRuns_OS O)))
          (Stepped.ofFun fun q : ((CP × List ℕ) × ℕ) × ℕ => q.1.2 - q.2)))
      (by simp [aSel, hctx, hlu]) (Stepped.ofFun_runs (fun _ : CP × List ℕ => (0 : ℕ)) (ctx, F))
    rw [CHeavyRuns_big u ℓ 𝒮 (by omega) hsub]
    refine ⟨_, _, hrun, ?_, ?_⟩
    · have : 1 ≤ (n + 1) * (u + 2) := by nlinarith
      nlinarith
    · have hm : max (size (ctx, F)) (size (0 : ℕ)) ≤ W + W * W := max_le hsa (by simp; omega)
      have hpow : W ^ 3 = W * W * W := by ring
      rw [hpow]
      nlinarith

theorem CHeavyRuns_fold (v : ℕ → ℕ) (l : List ℕ) (acc : (CP × ℕ) × List ℕ) :
    l.foldl (fun c y => hvG c y (v y)) acc =
      (acc.1, acc.2 ++ l.filter fun y => decide (acc.1.2 * acc.1.1.2.2.2 ≤ acc.1.1.2.2.1 * v y)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    by_cases h : acc.1.2 * acc.1.1.2.2.2 ≤ acc.1.1.2.2.1 * v x
    · simp [hvG, h]
    · simp [hvG, h]

theorem CHeavyRuns_lins (u x : ℕ) (Y : List ℕ) (hY : Y.Pairwise (· < ·)) (hYu : ∀ y ∈ Y, y < u)
    (hx : x < u) :
    (∀ y ∈ lins x Y, y < u) ∧ (lins x Y).length ≤ u + 1 ∧
      (lins x Y).toFinset = insert x Y.toFinset := by
  obtain ⟨h1, h2⟩ := HBSet_lins x Y hY
  have hmem : ∀ y ∈ lins x Y, y < u := by
    intro y hy
    have : y ∈ insert x Y.toFinset := by rw [← h2]; exact List.mem_toFinset.2 hy
    rcases Finset.mem_insert.1 this with rfl | h
    · exact hx
    · exact hYu y (List.mem_toFinset.1 h)
  refine ⟨hmem, ?_, h2⟩
  have hnd : (lins x Y).Nodup := h1.imp (fun h => ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd]
  have : (lins x Y).toFinset ⊆ range u := fun y hy =>
    Finset.mem_range.2 (hmem y (List.mem_toFinset.1 hy))
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  omega

theorem CHeavyRuns_lenLt (u : ℕ) (Y : List ℕ) (hY : Y.Pairwise (· < ·)) (hYu : ∀ y ∈ Y, y < u) :
    Y.length ≤ u := by
  have hnd : Y.Nodup := hY.imp (fun h => ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd]
  have : Y.toFinset ⊆ range u := fun y hy => Finset.mem_range.2 (hYu y (List.mem_toFinset.1 hy))
  have := Finset.card_le_card this
  rwa [Finset.card_range] at this

theorem CHeavyRuns_arH (K n u : ℕ) :
    u * (K * (n + 1) * (u + 2) + 1) ≤ (K + 10) * (n + 1) * (u + 2) ^ 2 := by
  have h1 : u * (K * (n + 1) * (u + 2)) ≤ K * (n + 1) * (u + 2) ^ 2 := by
    have : u * (K * (n + 1) * (u + 2)) = K * (n + 1) * (u + 2) * u := by ring
    rw [this, pow_two, ← mul_assoc]; gcongr; omega
  have h2 : u ≤ 10 * (n + 1) * (u + 2) ^ 2 := by nlinarith
  have e : (K + 10) * (n + 1) * (u + 2) ^ 2 = K * (n + 1) * (u + 2) ^ 2 +
      10 * (n + 1) * (u + 2) ^ 2 := by ring
  rw [e, mul_add, mul_one]; omega

theorem CHeavyRuns_arHS (W K a b : ℕ) (hW : 2 ≤ W) (ha : a ≤ W + W * W + W) (hb : b ≤ W) :
    a + b + (W + W + W * W + K * W ^ 3) + 1 ≤ (K + 10) * W ^ 3 := by
  have hX1 : W ≤ W * W := by nlinarith
  have hX2 : W * W ≤ W * W * W := by nlinarith
  have hX3 : 2 * (W * W) ≤ W * W * W := by nlinarith
  have hX0 : 8 ≤ W * W * W := by nlinarith
  have e : (K + 10) * W ^ 3 = K * W ^ 3 + 10 * (W * W * W) := by ring
  rw [e]; omega

theorem CHeavyRuns_hRuns : ∃ K : ℕ, ∀ (u ℓ dn dd : ℕ) (𝒮 : Finset (Finset ℕ)) (Y : List ℕ) (A : ℕ),
    1 ≤ ℓ → (∀ S ∈ 𝒮, S ⊆ range u) → (∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) →
    Y.Pairwise (· < ·) → (∀ y ∈ Y, y < u) → A ≤ (𝒮.filter fun S => S.card ≤ ℓ).card →
    ∃ T S : ℕ, (CHeavyRuns_hS (contOracle u ℓ 𝒮)).Runs (((u, ℓ, dn, dd), Y), A) T S
        ((List.range u).filter fun x =>
          decide (A * dd ≤ dn * (aY (𝒮.filter fun S => S.card = ℓ) (insert x Y.toFinset)).card)) ∧
      T ≤ K * ((𝒮.filter fun S => S.card ≤ ℓ).card + 1) * (u + 2) ^ 2 ∧
      S ≤ K * (u + size ℓ + size dn + size dd + 2) ^ 3 := by
  obtain ⟨K, hK⟩ := CHeavyRuns_aRuns
  refine ⟨K + 10, ?_⟩
  intro u ℓ dn dd 𝒮 Y A hℓ hsub hdown hY hYu hA
  set W := u + size ℓ + size dn + size dd + 2 with hW
  set n := (𝒮.filter fun S => S.card ≤ ℓ).card with hn
  set ctx : CP := (u, ℓ, dn, dd) with hctx
  set 𝒜 := 𝒮.filter fun S => S.card = ℓ with h𝒜
  set v : ℕ → ℕ := fun x => (aY 𝒜 (insert x Y.toFinset)).card with hv
  have hex : ∀ y, ∃ T, y < u → (Stepped.mapIn hvIn (CHeavyRuns_aS (contOracle u ℓ 𝒮))).Runs
      ((((u, ℓ, dn, dd), Y), A), y) T (K * W ^ 3) (v y) ∧ T ≤ K * (n + 1) * (u + 2) := by
    intro y
    by_cases hy : y < u
    · obtain ⟨hl1, hl2, hl3⟩ := CHeavyRuns_lins u y Y hY hYu hy
      obtain ⟨T, S, hr, hT, hS⟩ := hK u ℓ dn dd 𝒮 (lins y Y) hℓ hsub hdown hl1 hl2
      refine ⟨T, fun _ => ⟨?_, hT⟩⟩
      rw [hl3] at hr
      exact Stepped.mapIn_runs (hr.mono le_rfl hS)
    · exact ⟨0, fun h => absurd h hy⟩
  choose t ht using hex
  have hsdn : 1 ≤ size dn := by simp only [size_nat]; omega
  have hsdd : 1 ≤ size dd := by simp only [size_nat]; omega
  have hsu : size u ≤ u + 1 := by
    simp only [size_nat]; have : Nat.size u ≤ u := (Nat.size_le).2 Nat.lt_two_pow_self; omega
  have hW2 : 2 ≤ W := by omega
  have hsctx : size ctx ≤ W := by simp only [hctx, size_prod]; omega
  have hnb : n < 2 ^ (u + 1) := CHeavyRuns_cardS u ℓ 𝒮 hsub
  have hsA : size A ≤ W := by
    have := CHeavyRuns_sizeN A (u + 1) (lt_of_le_of_lt hA hnb); omega
  have hsY : size Y ≤ W * W := by
    have := CHeavyRuns_sizeL u u Y (CHeavyRuns_lenLt u Y hY hYu) hYu
    nlinarith
  have hc : ∀ k ≤ (fun q : (CP × List ℕ) × ℕ => q.1.1.1) ((ctx, Y), A),
      size ((List.range k).foldl (fun c y => hvG c y (v y))
        ((fun q : (CP × List ℕ) × ℕ => (((q.1.1, q.2), []) : (CP × ℕ) × List ℕ)) ((ctx, Y), A))) ≤
        W + W + W * W := by
    intro k hk
    have hk' : k ≤ u := hk
    rw [CHeavyRuns_fold]
    have hl : ((List.range k).filter fun y => decide (A * dd ≤ dn * v y)).length ≤ u :=
      (List.length_filter_le _ _).trans (by rw [List.length_range]; exact hk')
    have hm : ∀ y ∈ (List.range k).filter (fun y => decide (A * dd ≤ dn * v y)), y < u :=
      fun y hy => lt_of_lt_of_le (List.mem_range.1 (List.mem_filter.1 hy).1) hk'
    have h1 := CHeavyRuns_sizeL u u _ hl hm
    have h2 : u * (u + 1) + 1 ≤ W * W := by nlinarith
    show size ctx + size A + size ([] ++ (List.range k).filter fun y => decide (A * dd ≤ dn * v y)) ≤ _
    rw [List.nil_append]
    omega
  have hrun := Stepped.foldRange_runs (N := fun q : (CP × List ℕ) × ℕ => q.1.1.1)
    (M := Stepped.mapIn hvIn (CHeavyRuns_aS (contOracle u ℓ 𝒮))) (g := hvG)
    (c₀ := fun q => ((q.1.1, q.2), [])) (a := ((ctx, Y), A)) t v (W + W + W * W) (K * W ^ 3)
    (fun y hy => (ht y hy).1) hc
  have hrun2 := Stepped.mapOut_runs (f := Prod.snd) hrun
  have e : ((List.range u).foldl (fun c y => hvG c y (v y)) (((ctx, A), []) : (CP × ℕ) × List ℕ)).2 =
      (List.range u).filter fun x => decide (A * dd ≤ dn * v x) := by
    rw [CHeavyRuns_fold]; rfl
  rw [e] at hrun2
  refine ⟨_, _, hrun2, ?_, ?_⟩
  · calc ∑ y ∈ range u, (t y + 1) ≤ ∑ y ∈ range u, (K * (n + 1) * (u + 2) + 1) :=
          Finset.sum_le_sum fun y hy => by have := (ht y (Finset.mem_range.1 hy)).2; omega
      _ = u * (K * (n + 1) * (u + 2) + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := CHeavyRuns_arH K n u
  · exact CHeavyRuns_arHS W K _ _ hW2 (by show size ctx + size Y + size A ≤ _; omega)
      (hsu.trans (by omega))

theorem CHeavyRuns_arFT (Ka Kh n u Ta Tb : ℕ) (ha : Ta ≤ Ka * (n + 1) * (u + 2))
    (hb : Tb ≤ Kh * (n + 1) * (u + 2) ^ 2 + 1) :
    Ta + 1 + Tb ≤ (Ka + Kh + 10) * (n + 1) * (u + 2) ^ 3 := by
  have h1 : Ka * (n + 1) * (u + 2) ≤ Ka * (n + 1) * (u + 2) ^ 3 := by
    gcongr; calc u + 2 = (u + 2) ^ 1 := (pow_one _).symm
      _ ≤ (u + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : Kh * (n + 1) * (u + 2) ^ 2 ≤ Kh * (n + 1) * (u + 2) ^ 3 := by
    gcongr; omega
  have h3 : 2 ≤ 10 * (n + 1) * (u + 2) ^ 3 := by
    have : 1 ≤ (u + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have e : (Ka + Kh + 10) * (n + 1) * (u + 2) ^ 3 = Ka * (n + 1) * (u + 2) ^ 3 +
      Kh * (n + 1) * (u + 2) ^ 3 + 10 * (n + 1) * (u + 2) ^ 3 := by ring
  omega

theorem CHeavyRuns_arFS (W Ka Kh a Sa Sb : ℕ) (hW : 2 ≤ W) (ha : a ≤ W + W * W)
    (hSa : Sa ≤ Ka * W ^ 3) (hSb : Sb ≤ Kh * W ^ 3 + W * W + 2) :
    max (a + Sa) (Sb + 1) + 1 ≤ (Ka + Kh + 10) * W ^ 4 := by
  have h3 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : Ka * W ^ 3 ≤ Ka * W ^ 4 := Nat.mul_le_mul_left _ h3
  have h2 : Kh * W ^ 3 ≤ Kh * W ^ 4 := Nat.mul_le_mul_left _ h3
  have hX1 : W ≤ W * W := by nlinarith
  have hX2 : W * W * 4 ≤ W ^ 4 := by
    have : W ^ 4 = (W * W) * (W * W) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (by nlinarith)
  have e : (Ka + Kh + 10) * W ^ 4 = Ka * W ^ 4 + Kh * W ^ 4 + 10 * W ^ 4 := by ring
  have m : max (a + Sa) (Sb + 1) ≤ W + W * W + W * W + 3 + Ka * W ^ 4 + Kh * W ^ 4 :=
    max_le (by omega) (by omega)
  omega

theorem CHeavyRuns_heavyIff (A b dn dd : ℕ) (hdd : 1 ≤ dd) (hdn : dd ≤ dn) :
    ((A : ℝ) / ((dn : ℝ) / dd) ≤ b) ↔ A * dd ≤ dn * b := by
  have hdn0 : (0 : ℝ) < dn := by exact_mod_cast (show 0 < dn by omega)
  have hdd0 : (0 : ℝ) < dd := by exact_mod_cast (show 0 < dd by omega)
  rw [div_div_eq_mul_div, div_le_iff₀ hdn0]
  constructor
  · intro h; have : ((A * dd : ℕ) : ℝ) ≤ ((dn * b : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h; have : ((A * dd : ℕ) : ℝ) ≤ ((dn * b : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

theorem CHeavyRuns_main : ∃ c : ℕ, ∀ (u ℓ dn dd : ℕ) (𝒮 : Finset (Finset ℕ)) (Y : List ℕ),
    1 ≤ ℓ → 1 ≤ dd → dd ≤ dn → (∀ S ∈ 𝒮, S ⊆ range u) → (∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) →
    Y.Pairwise (· < ·) → (∀ y ∈ Y, y < u) →
    ∃ T S : ℕ, (hcontQ.close (contOracle u ℓ 𝒮)).Runs ((u, ℓ, dn, dd), Y) T S
        ((Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y.toFinset).sort
          (· ≤ ·)) ∧
      T ≤ c * ((𝒮.filter fun S => S.card ≤ ℓ).card + 1) * (u + 2) ^ 3 ∧
      S ≤ c * (u + size ℓ + size dn + size dd + 2) ^ 4 := by
  obtain ⟨Ka, hKa⟩ := CHeavyRuns_aRuns
  obtain ⟨Kh, hKh⟩ := CHeavyRuns_hRuns
  refine ⟨Ka + Kh + 10, ?_⟩
  intro u ℓ dn dd 𝒮 Y hℓ hdd hdn hsub hdown hY hYu
  rw [CHeavyRuns_close]
  have hYl := CHeavyRuns_lenLt u Y hY hYu
  obtain ⟨Ta, Sa, hra, hTa, hSa⟩ := hKa u ℓ dn dd 𝒮 Y hℓ hsub hdown hYu (by omega)
  have hsdn : 1 ≤ size dn := by simp only [size_nat]; omega
  have hsdd : 1 ≤ size dd := by simp only [size_nat]; omega
  have hsu : size u ≤ u + 1 := by
    simp only [size_nat]; have : Nat.size u ≤ u := (Nat.size_le).2 Nat.lt_two_pow_self; omega
  have hW2 : 2 ≤ u + size ℓ + size dn + size dd + 2 := by omega
  have hsY : size Y ≤ (u + size ℓ + size dn + size dd + 2) * (u + size ℓ + size dn + size dd + 2) := by
    have := CHeavyRuns_sizeL u u Y hYl hYu
    nlinarith
  have hsa : size (((u, ℓ, dn, dd) : CP), Y) ≤ (u + size ℓ + size dn + size dd + 2) +
      (u + size ℓ + size dn + size dd + 2) * (u + size ℓ + size dn + size dd + 2) := by
    show size u + (size ℓ + (size dn + size dd)) + size Y ≤ _
    omega
  by_cases hA0 : (aY (𝒮.filter fun S => S.card = ℓ) Y.toFinset).card = 0
  · have hb := Stepped.branch_runs_inl (sel := hcSel) (M₂ := CHeavyRuns_hS (contOracle u ℓ 𝒮))
      (a := ((((u, ℓ, dn, dd) : CP), Y), (aY (𝒮.filter fun S => S.card = ℓ) Y.toFinset).card))
      (x := Y) (by simp [hcSel, hA0]) (Stepped.ofFun_runs id Y)
    have hr := Stepped.bind_runs hra hb
    have hC : Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y.toFinset =
        Y.toFinset := by
      rw [Containers_C]
      split_ifs with h
      · rw [← Finset.card_pos] at h; omega
      · rfl
    have hYs : Y = Y.toFinset.sort (· ≤ ·) :=
      (HBSet_ext _ _ hY (Finset.sortedLT_sort _).pairwise).2 (Finset.sort_toFinset _ _).symm
    rw [hC, ← hYs]
    refine ⟨_, _, hr, CHeavyRuns_arFT Ka Kh _ u Ta 1 hTa (by omega), ?_⟩
    refine CHeavyRuns_arFS _ Ka Kh _ Sa _ hW2 hsa hSa ?_
    have : max (size Y) (size (id Y)) ≤ size Y := max_le le_rfl le_rfl
    omega
  · set A := (aY (𝒮.filter fun S => S.card = ℓ) Y.toFinset).card with hAdef
    have hAn : A ≤ (𝒮.filter fun S => S.card ≤ ℓ).card := by
      refine Finset.card_le_card fun T hT => ?_
      simp only [aY, Finset.mem_filter] at hT ⊢
      exact ⟨hT.1.1, le_of_eq hT.1.2⟩
    obtain ⟨Tb, Sb, hrb, hTb, hSb⟩ := hKh u ℓ dn dd 𝒮 Y A hℓ hsub hdown hY hYu hAn
    have hb := Stepped.branch_runs_inr (sel := hcSel) (M₁ := Stepped.ofFun (id : List ℕ → List ℕ))
      (a := ((((u, ℓ, dn, dd) : CP), Y), A)) (y := ((((u, ℓ, dn, dd) : CP), Y), A))
      (by simp [hcSel, hA0]) hrb
    have hr := Stepped.bind_runs hra hb
    have hC : Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y.toFinset =
        heavy (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y.toFinset := by
      rw [Containers_C]
      split_ifs with h
      · rfl
      · rw [← Finset.card_pos] at h; omega
    have hL : ((List.range u).filter fun x =>
          decide (A * dd ≤ dn * (aY (𝒮.filter fun S => S.card = ℓ) (insert x Y.toFinset)).card)) =
        (heavy (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd) Y.toFinset).sort (· ≤ ·) := by
      refine (HBSet_ext _ _ (List.pairwise_lt_range.filter _) (Finset.sortedLT_sort _).pairwise).2 ?_
      rw [Finset.sort_toFinset]
      ext x
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, heavy,
        Finset.mem_filter, Finset.mem_range]
      rw [CHeavyRuns_heavyIff _ _ _ _ hdd hdn]
    rw [hC, ← hL]
    refine ⟨_, _, hr, CHeavyRuns_arFT Ka Kh _ u Ta Tb hTa (by omega), ?_⟩
    refine CHeavyRuns_arFS _ Ka Kh _ Sa _ hW2 hsa hSa ?_
    omega

end RingCSP.Sparse3
