module

public import RingCSP.Cont.PMRuns
public import RingCSP.Cont.PMRate
public import RingCSP.Cont.PMGlue
public import RingCSP.Cont.PMPrep
public import RingCSP.Cont.PSolve
public import RingCSP.Cont.PCover
public import RingCSP.Cont.PMPolyT
public import RingCSP.Cont.IODecode
public import RingCSP.Cont.IOBridge
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork

/-! ## Arithmetic -/

private theorem PK_rate_nonneg (d k : ℕ) : 0 ≤ pkRate d k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 ≤ Real.logb 2 ((k : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have h4 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith
  have h2 : 0 ≤ Real.logb 2 (Real.logb 2 ((k : ℝ) + 4)) := Real.logb_nonneg (by norm_num) h4
  unfold pkRate
  dsimp only
  exact div_nonneg (mul_nonneg hk (Real.rpow_nonneg h2 _)) (Real.rpow_nonneg h1 _)

private theorem PK_ceil_pow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ⌈(2 : ℝ) ^ x⌉₊ ^ m ≤ 2 ^ m * ⌈(2 : ℝ) ^ ((m : ℝ) * x)⌉₊ := by
  have hN : ((⌈(2 : ℝ) ^ x⌉₊ : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ x := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 : ℝ) ^ x by positivity)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow (by norm_num) hx
    linarith
  have hpow : ((2 : ℝ) ^ x) ^ m = (2 : ℝ) ^ ((m : ℝ) * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hle : ((⌈(2 : ℝ) ^ x⌉₊ : ℕ) : ℝ) ^ m ≤ (2 * (2 : ℝ) ^ x) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN m
  have h2 : (2 * (2 : ℝ) ^ x) ^ m = 2 ^ m * (2 : ℝ) ^ ((m : ℝ) * x) := by
    rw [mul_pow, hpow]
  have h3 : (2 : ℝ) ^ ((m : ℝ) * x) ≤ ⌈(2 : ℝ) ^ ((m : ℝ) * x)⌉₊ := Nat.le_ceil _
  have key : ((⌈(2 : ℝ) ^ x⌉₊ : ℕ) : ℝ) ^ m ≤ ((2 ^ m * ⌈(2 : ℝ) ^ ((m : ℝ) * x)⌉₊ : ℕ) : ℝ) := by
    push_cast
    calc ((⌈(2 : ℝ) ^ x⌉₊ : ℕ) : ℝ) ^ m ≤ (2 * (2 : ℝ) ^ x) ^ m := hle
      _ = 2 ^ m * (2 : ℝ) ^ ((m : ℝ) * x) := h2
      _ ≤ 2 ^ m * ⌈(2 : ℝ) ^ ((m : ℝ) * x)⌉₊ := mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast key

/-- The time bound of one run, with the ceiling of the rate at the exponent `e0`. -/
private theorem PK_time (C eL e0 Qn : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀)
    (Λ sz X T : ℕ) (hΛ : Λ ≤ C * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * X ^ eL)
    (hX : X ≤ Qn) (hsz : sz + 1 ≤ Qn) (hT : T ≤ (Λ * (sz + 1)) ^ e0) :
    T ≤ C ^ e0 * 2 ^ e0 * Qn ^ ((eL + 1) * e0) * ⌈(2 : ℝ) ^ (((e0 : ℝ) + 1) * c₀ * r)⌉₊ := by
  have hΛ' : Λ * (sz + 1) ≤ C * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * Qn ^ (eL + 1) := by
    calc Λ * (sz + 1) ≤ (C * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * X ^ eL) * Qn := Nat.mul_le_mul hΛ hsz
      _ ≤ (C * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * Qn ^ eL) * Qn := by gcongr
      _ = C * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * Qn ^ (eL + 1) := by ring
  have hN : ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ ^ e0 ≤ 2 ^ e0 * ⌈(2 : ℝ) ^ (((e0 : ℝ) + 1) * c₀ * r)⌉₊ := by
    have h1 := PK_ceil_pow (c₀ * r) (mul_nonneg hc₀.le hr) e0
    have hle : (e0 : ℝ) * (c₀ * r) ≤ ((e0 : ℝ) + 1) * c₀ * r := by
      have : 0 ≤ c₀ * r := mul_nonneg hc₀.le hr
      nlinarith
    have h2 : ⌈(2 : ℝ) ^ ((e0 : ℝ) * (c₀ * r))⌉₊ ≤ ⌈(2 : ℝ) ^ (((e0 : ℝ) + 1) * c₀ * r)⌉₊ :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  calc T ≤ (Λ * (sz + 1)) ^ e0 := hT
    _ ≤ (C * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * Qn ^ (eL + 1)) ^ e0 := Nat.pow_le_pow_left hΛ' e0
    _ = C ^ e0 * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ ^ e0 * Qn ^ ((eL + 1) * e0) := by
        rw [mul_pow, mul_pow, ← pow_mul]
    _ ≤ C ^ e0 * (2 ^ e0 * ⌈(2 : ℝ) ^ (((e0 : ℝ) + 1) * c₀ * r)⌉₊) * Qn ^ ((eL + 1) * e0) := by
        gcongr
    _ = C ^ e0 * 2 ^ e0 * Qn ^ ((eL + 1) * e0) * ⌈(2 : ℝ) ^ (((e0 : ℝ) + 1) * c₀ * r)⌉₊ := by
        ring

/-- The time bound of a run of the machine, in the form of `io_bridge`'s hypothesis. -/
private theorem PK_io (e0 C eL K P d k : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) (c : ℝ) (t : SCT)
    (hk : t.1 = k) (T : ℕ) (hT : T ≤ (pkLam c d t * (size t + 1)) ^ e0)
    (hlam : pkLam c d t ≤ C * ⌈(2 : ℝ) ^ (c₀ * pkRate d t.1)⌉₊ * (size t + wmax t + 1) ^ eL)
    (hQ1 : size t + 1 ≤ (K ^ 2 + 2) * (P + 1) ^ 6)
    (hQ2 : size t + wmax t + 1 ≤ (K ^ 2 + 2) * (P + 1) ^ 6) :
    T ≤ (C ^ e0 * 2 ^ e0 * (K ^ 2 + 2) ^ ((eL + 1) * e0)) *
        ⌈(2 : ℝ) ^ (((e0 : ℝ) + 1) * c₀ * pkRate d k)⌉₊ * (P + 1) ^ (6 * ((eL + 1) * e0)) := by
  have h := PK_time C eL e0 ((K ^ 2 + 2) * (P + 1) ^ 6) c₀ (pkRate d t.1) (PK_rate_nonneg d t.1)
    hc₀ (pkLam c d t) (size t) (size t + wmax t + 1) T hlam hQ2 hQ1 hT
  rw [hk] at h
  have hQ : ((K ^ 2 + 2) * (P + 1) ^ 6) ^ ((eL + 1) * e0) =
      (K ^ 2 + 2) ^ ((eL + 1) * e0) * (P + 1) ^ (6 * ((eL + 1) * e0)) := by
    rw [mul_pow, ← pow_mul]
  rw [hQ] at h
  calc T ≤ _ := h
    _ = (C ^ e0 * 2 ^ e0 * (K ^ 2 + 2) ^ ((eL + 1) * e0)) *
        ⌈(2 : ℝ) ^ (((e0 : ℝ) + 1) * c₀ * pkRate d k)⌉₊ * (P + 1) ^ (6 * ((eL + 1) * e0)) := by
        ring

/-- The square-root-free bounds on the size of a prepared tuple. -/
private theorem PK_Q (K s0 w0 P : ℕ) (hs : s0 + 1 ≤ K * (P + 1) ^ 3) (hw : w0 ≤ (P + 1) ^ 3) :
    (s0 + 1) ^ 2 + 1 ≤ (K ^ 2 + 2) * (P + 1) ^ 6 ∧
      (s0 + 1) ^ 2 + w0 + 1 ≤ (K ^ 2 + 2) * (P + 1) ^ 6 := by
  have hp : 0 < P + 1 := Nat.succ_pos P
  have h1 : (s0 + 1) ^ 2 ≤ K ^ 2 * (P + 1) ^ 6 := by
    calc (s0 + 1) ^ 2 ≤ (K * (P + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hs 2
      _ = K ^ 2 * (P + 1) ^ 6 := by ring
  have h3 : (P + 1) ^ 3 + 1 ≤ 2 * (P + 1) ^ 6 := by
    have a1 : 1 ≤ (P + 1) ^ 3 := Nat.one_le_pow _ _ hp
    have a2 : (P + 1) ^ 3 ≤ (P + 1) ^ 6 := Nat.pow_le_pow_right hp (by norm_num)
    have a3 : 1 ≤ (P + 1) ^ 6 := Nat.one_le_pow _ _ hp
    omega
  have e : (K ^ 2 + 2) * (P + 1) ^ 6 = K ^ 2 * (P + 1) ^ 6 + 2 * (P + 1) ^ 6 := by ring
  rw [e]
  have a4 : 1 ≤ (P + 1) ^ 6 := Nat.one_le_pow _ _ hp
  constructor
  · linarith
  · linarith

/-! ## The prepared tuple -/

private theorem PK_packT_toPack (t : SCT) : packT (toPack t) = t := rfl

private theorem PK_flat_le_size (S : List (List ℕ)) : S.flatten.length ≤ size S := by
  rw [List.length_flatten, size_list]
  have : (S.map List.length).sum ≤ (S.map fun A => size A + 1).sum :=
    List.sum_le_sum fun A _ => by have := R_length_le_size A; omega
  omega

private theorem PK_mem_elemsAll {S : List (List ℕ)} {v : ℕ} (h : v ∈ S.flatten) :
    v ∈ elemsAll S := by
  unfold elemsAll sortN
  simpa using h

private theorem PK_compress_lt (S : List (List ℕ)) :
    ∀ A ∈ compressSets S, ∀ v ∈ A, v < (elemsAll S).length := by
  intro A hA v hv
  unfold compressSets at hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
  unfold sortN at hv
  simp only [List.mem_mergeSort, List.mem_map] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hu' : u ∈ B := List.mem_dedup.1 hu
  have hmem : u ∈ elemsAll S := PK_mem_elemsAll (List.mem_flatten.2 ⟨B, hB, hu'⟩)
  exact List.idxOf_lt_length_iff.2 hmem

private theorem PK_elems_le (S : List (List ℕ)) :
    (elemsAll S).length ≤ size (compressSets S) := by
  have h1 : (elemsAll S).length ≤ (S.map List.dedup).flatten.length := by
    unfold elemsAll sortN
    rw [List.length_mergeSort]
    have hnd : S.flatten.dedup.Nodup := List.nodup_dedup _
    have hsub : S.flatten.dedup ⊆ (S.map List.dedup).flatten := by
      intro x hx
      have hx' : x ∈ S.flatten := List.mem_dedup.1 hx
      obtain ⟨B, hB, hxB⟩ := List.mem_flatten.1 hx'
      exact List.mem_flatten.2 ⟨B.dedup, List.mem_map.2 ⟨B, hB, rfl⟩, List.mem_dedup.2 hxB⟩
    exact (List.subperm_of_subset hnd hsub).length_le
  have h2 : (compressSets S).flatten.length = (S.map List.dedup).flatten.length := by
    unfold compressSets
    simp only [List.length_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro B _
    simp [sortN, List.length_mergeSort]
  have h3 := PK_flat_le_size (compressSets S)
  omega

private theorem PK_size_lt (t0 : SCT) :
    ∀ A ∈ (pkPrep t0).2.2.1, ∀ v ∈ A, v < size (pkPrep t0) := by
  intro A hA v hv
  have h1 : v < (elemsAll t0.2.2.1).length := PK_compress_lt t0.2.2.1 A hA v hv
  have h2 := PK_elems_le t0.2.2.1
  have h3 : size (pkPrep t0) =
      size t0.1 + size t0.2.1 + size (compressSets t0.2.2.1) + size t0.2.2.2 := by
    simp only [pkPrep, size_prod]
    omega
  omega

private theorem PK_len_le (t0 : SCT) (d : ℕ)
    (h : ∀ i < (toPack t0).m, ((toPack t0).setOf i).card ≤ d) :
    ∀ A ∈ (pkPrep t0).2.2.1, A.length ≤ d := by
  intro A hA
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
  have hlen : (pkPrep t0).2.2.1.length = t0.2.2.1.length := by
    simp [pkPrep, compressSets]
  have hi' : i < (toPack t0).m := by
    show i < t0.2.2.1.length
    omega
  have hc := pkPrep_length t0 i
  rw [List.getD_eq_getElem _ _ hi] at hc
  rw [hc]
  exact h i hi'

/-! ## `thm:packing`, packing part -/

private theorem PK_pack : RingCSPSpecCont.ThmPackingPack := by
  intro d hd
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, c, hc, e0, hrun⟩ := pkMainM_runs d c1 hc1 cp
  obtain ⟨c₀, hc₀, C, eL, hlam⟩ := pkLam_le d hd c hc
  obtain ⟨hP⟩ := pkTopM_isPolyT d c1 cp x0 htab
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 4 * 4 ^ (d + 1) + 5 := ⟨_, rfl⟩
  obtain ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, hTM⟩ :=
    io_bridge (pkTopM d c1 cp x0) (((e0 : ℝ) + 1) * c₀) (by positivity)
      (C ^ e0 * 2 ^ e0 * (K ^ 2 + 2) ^ ((eL + 1) * e0)) (6 * ((eL + 1) * e0))
  refine ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, ?_⟩
  intro I hwf hA
  have hdec : toPack (decSC (encNats I.nats)) = I := decPack_enc I
  have hA0 : ∀ i < (toPack (decSC (encNats I.nats))).m,
      ((toPack (decSC (encNats I.nats))).setOf i).card ≤ d := by
    rw [hdec]; exact hA
  have hkI : (pkPrep (decSC (encNats I.nats))).1 = I.k := congrArg PackInst.k hdec
  have ht0 : decSC (encNats I.nats) = packT I := by
    have h := PK_packT_toPack (decSC (encNats I.nats))
    rw [hdec] at h
    exact h.symm
  have hsz0 : size (decSC (encNats I.nats)) ≤ 4 * (encNats I.nats).length + 4 := by
    rw [ht0]; exact packT_size I
  have hwm0 : wmax (pkPrep (decSC (encNats I.nats))) ≤ I.W := by
    rw [pkPrep_wmax, ht0]; exact wmax_le I hwf
  have hsorted := pkPrep_sorted (decSC (encNats I.nats))
  have hlenA := PK_len_le (decSC (encNats I.nats)) d hA0
  have hvalA := PK_size_lt (decSC (encNats I.nats))
  -- the bounds
  obtain ⟨T, S, hT, hS, hrunM⟩ := hrun (pkPrep (decSC (encNats I.nats)))
  have hrunTop : (pkTopM d c1 cp x0).Runs (encNats I.nats) T S
      (natWord (pkSolveL d (pkPrep (decSC (encNats I.nats))))) :=
    Stepped.mapOut_runs (Stepped.mapIn_runs hrunM)
  set L := (encNats I.nats).length with hL
  set P := L + I.W with hP'
  have hs1 : size (pkPrep (decSC (encNats I.nats))) ≤ (size (decSC (encNats I.nats)) + 1) ^ 2 :=
    pkPrep_size _
  have hs0 : size (decSC (encNats I.nats)) + 1 ≤ K * (P + 1) ^ 3 := by
    have h1 : P + 1 ≤ (P + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hK5 : 5 ≤ K := by omega
    have hLP : L ≤ P := by omega
    calc size (decSC (encNats I.nats)) + 1 ≤ 5 * (P + 1) ^ 3 := by
          have : 5 * (P + 1) ≤ 5 * (P + 1) ^ 3 := Nat.mul_le_mul_left 5 h1
          omega
      _ ≤ K * (P + 1) ^ 3 := Nat.mul_le_mul_right _ hK5
  have hQ := PK_Q K (size (decSC (encNats I.nats))) (wmax (pkPrep (decSC (encNats I.nats))))
    P hs0 (le_trans hwm0 (le_trans (by omega) (Nat.le_self_pow (by norm_num) _)))
  have hQ1 : size (pkPrep (decSC (encNats I.nats))) + 1 ≤ (K ^ 2 + 2) * (P + 1) ^ 6 := by
    have := hQ.1; omega
  have hQ2 : size (pkPrep (decSC (encNats I.nats))) + wmax (pkPrep (decSC (encNats I.nats))) + 1
      ≤ (K ^ 2 + 2) * (P + 1) ^ 6 := by
    have := hQ.2; omega
  have hTb := PK_io e0 C eL K P d I.k c₀ hc₀ c (pkPrep (decSC (encNats I.nats))) hkI T hT
    (hlam _ hsorted hlenA hvalA) hQ1 hQ2
  have hSb := PK_io e0 C eL K P d I.k c₀ hc₀ c (pkPrep (decSC (encNats I.nats))) hkI S hS
    (hlam _ hsorted hlenA hvalA) hQ1 hQ2
  have hio := hTM (encNats I.nats) (natWord (pkSolveL d (pkPrep (decSC (encNats I.nats)))))
    (pkRate d I.k) P T S (PK_rate_nonneg d I.k) (by omega) hrunTop hTb hSb
  rw [pkSolveL_eq d (by omega) _ hsorted hlenA] at hio
  have hA1 : ∀ i < (toPack (pkPrep (decSC (encNats I.nats)))).m,
      ((toPack (pkPrep (decSC (encNats I.nats)))).setOf i).card ≤ d := by
    intro i hi
    rw [pkPrep_card]
    apply hA0
    have := pkPrep_m (decSC (encNats I.nats))
    omega
  have hmax1 := pkSolve_isMax d (by omega) (toPack (pkPrep (decSC (encNats I.nats)))) hA1
  have hmax2 := (pkPrep_isMax (decSC (encNats I.nats))
    (pkSolve d (toPack (pkPrep (decSC (encNats I.nats)))))).1 hmax1
  rw [hdec] at hmax2
  refine ⟨pkSolve d (toPack (pkPrep (decSC (encNats I.nats)))), hmax2, ?_⟩
  unfold pkBound
  exact hio

/-! ## `thm:packing`, coverage part -/

private theorem PK_cover : RingCSPSpecCont.ThmPackingCover := by
  intro d hd
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, c, hc, e0, hrun⟩ := pkMainM_runs d c1 hc1 cp
  obtain ⟨c₀, hc₀, C, eL, hlam⟩ := pkLam_le d hd c hc
  obtain ⟨hP⟩ := covTopM_isPolyT d c1 cp x0 htab
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 4 * 4 ^ (d + 1) + 5 := ⟨_, rfl⟩
  obtain ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, hTM⟩ :=
    io_bridge (covTopM d c1 cp x0) (((e0 : ℝ) + 1) * c₀) (by positivity)
      (C ^ e0 * 2 ^ e0 * (K ^ 2 + 2) ^ ((eL + 1) * e0)) (6 * ((eL + 1) * e0))
  refine ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, ?_⟩
  intro I hwf hA
  have hcp : covPrep d (encNats I.nats) = pkPrep (packT (covToPack I)) := by
    unfold covPrep
    rw [decCov_enc, covTrunc_eq d I hA]
  obtain ⟨T, S, hT, hS, hrunM⟩ := hrun (covPrep d (encNats I.nats))
  have hrunTop : (covTopM d c1 cp x0).Runs (encNats I.nats) T S
      (natWord (pkSolveL d (covPrep d (encNats I.nats)))) :=
    Stepped.mapOut_runs (Stepped.mapIn_runs hrunM)
  rw [hcp] at hrunTop hT hS
  have hA0c : ∀ i < (toPack (packT (covToPack I))).m,
      ((toPack (packT (covToPack I))).setOf i).card ≤ d := by
    rw [toPack_packT]
    exact covToPack_card d I hA
  have hsorted := pkPrep_sorted (packT (covToPack I))
  have hlenC := PK_len_le (packT (covToPack I)) d hA0c
  have hvalC := PK_size_lt (packT (covToPack I))
  set L := (encNats I.nats).length with hL
  set P := L + I.W with hP'
  have hJk : (pkPrep (packT (covToPack I))).1 = I.k := rfl
  have hsJ := packT_size (covToPack I)
  have hLJ : (encNats (covToPack I).nats).length ≤ 4 ^ (d + 1) * (L + 1) ^ 3 :=
    covToPack_len d I hA
  have hwJ : wmax (packT (covToPack I)) ≤ (covToPack I).W := wmax_le _ (covToPack_wf I hwf)
  have hWJ : (covToPack I).W ≤ I.W * (L + 1) := covToPack_W I
  have hs0 : size (packT (covToPack I)) + 1 ≤ K * (P + 1) ^ 3 := by
    have hB : (L + 1) ^ 3 ≤ (P + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hA4 : 4 ^ (d + 1) * (L + 1) ^ 3 ≤ 4 ^ (d + 1) * (P + 1) ^ 3 := Nat.mul_le_mul_left _ hB
    have hC1 : 1 ≤ (P + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos P)
    have hKe : K * (P + 1) ^ 3 = 4 * (4 ^ (d + 1) * (P + 1) ^ 3) + 5 * (P + 1) ^ 3 := by
      rw [hK]; ring
    have h1 : size (packT (covToPack I)) + 1 ≤ 4 * (4 ^ (d + 1) * (L + 1) ^ 3) + 5 := by
      omega
    rw [hKe]
    linarith
  have hw0 : wmax (packT (covToPack I)) ≤ (P + 1) ^ 3 := by
    have h1 : I.W * (L + 1) ≤ (P + 1) * (P + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (P + 1) * (P + 1) ≤ (P + 1) ^ 3 := by
      rw [show (P + 1) ^ 3 = (P + 1) * (P + 1) * (P + 1) by ring]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos P)
    omega
  have hQ := PK_Q K (size (packT (covToPack I))) (wmax (packT (covToPack I))) P hs0 hw0
  have hsz1 := pkPrep_size (packT (covToPack I))
  have hw1 := pkPrep_wmax (packT (covToPack I))
  have hQ1 : size (pkPrep (packT (covToPack I))) + 1 ≤ (K ^ 2 + 2) * (P + 1) ^ 6 := by
    have := hQ.1; omega
  have hQ2 : size (pkPrep (packT (covToPack I))) + wmax (pkPrep (packT (covToPack I))) + 1
      ≤ (K ^ 2 + 2) * (P + 1) ^ 6 := by
    have := hQ.2; omega
  have hTb := PK_io e0 C eL K P d I.k c₀ hc₀ c (pkPrep (packT (covToPack I))) hJk T hT
    (hlam _ hsorted hlenC hvalC) hQ1 hQ2
  have hSb := PK_io e0 C eL K P d I.k c₀ hc₀ c (pkPrep (packT (covToPack I))) hJk S hS
    (hlam _ hsorted hlenC hvalC) hQ1 hQ2
  have hio := hTM (encNats I.nats) (natWord (pkSolveL d (pkPrep (packT (covToPack I)))))
    (pkRate d I.k) P T S (PK_rate_nonneg d I.k) (by omega) hrunTop hTb hSb
  rw [pkSolveL_eq d (by omega) _ hsorted hlenC] at hio
  have hA1 : ∀ i < (toPack (pkPrep (packT (covToPack I)))).m,
      ((toPack (pkPrep (packT (covToPack I)))).setOf i).card ≤ d := by
    intro i hi
    rw [pkPrep_m, toPack_packT] at hi
    rw [pkPrep_card, toPack_packT]
    exact covToPack_card d I hA i hi
  have hmax1 := pkSolve_isMax d (by omega) (toPack (pkPrep (packT (covToPack I)))) hA1
  have hmax2 := (pkPrep_isMax (packT (covToPack I))
    (pkSolve d (toPack (pkPrep (packT (covToPack I)))))).1 hmax1
  rw [toPack_packT] at hmax2
  have hmax3 := (covToPack_isMax I hwf _).1 hmax2
  refine ⟨pkSolve d (toPack (pkPrep (packT (covToPack I)))), hmax3, ?_⟩
  unfold pkBound
  exact hio

/-- **`thm:packing`**: both parts. -/
theorem thm_packing : RingCSPSpecCont.ThmPacking := ⟨PK_pack, PK_cover⟩

end RingCSP.Cont.Pack
