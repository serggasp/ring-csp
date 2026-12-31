module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.LFold
public import RingCSP.Sparse2.PPLoop
public import RingCSP.Sparse2.PPRec
public import RingCSP.Sparse2.PSExchange
public import RingCSP.Sparse2.PSImage
public import RingCSP.Sparse2.LSub
public import RingCSP.Sparse2.LLen
public import RingCSP.Sparse2.PPFrame

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

/-! ### Helpers -/

theorem PSOracle_foldl_or {α : Type} (f : α → Bool) (L : List α) (a0 : Bool) :
    L.foldl (fun a e => a || f e) a0 = (a0 || L.any f) := by
  induction L generalizing a0 with
  | nil => simp
  | cons x L ih => simp [ih, Bool.or_assoc]

theorem PSOracle_natsize (n : ℕ) : size n ≤ n + 1 := by
  rw [size_nat]
  have := PPFrame_natsize_le n
  omega

theorem PSOracle_entry_len (lc : LCtx) (x : LIdx) : (lopEntry lc x).length ≤ lcN lc := by
  obtain ⟨hp, hv⟩ := LSub_entry lc x
  have hnd : (lopEntry lc x).Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hp
  have hsub : (lopEntry lc x).toFinset ⊆ Finset.Icc 1 (lcN lc) := by
    intro v hmem
    rw [List.mem_toFinset] at hmem
    rw [Finset.mem_Icc]
    exact hv v hmem
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, List.toFinset_card_of_nodup hnd] at h1
  omega

theorem PSOracle_entry_size (lc : LCtx) (x : LIdx) :
    size (lopEntry lc x) ≤ lcN lc * (lcN lc + 2) + 1 :=
  PPFrame_size_natList (lopEntry lc x) (lcN lc) (lcN lc) (PSOracle_entry_len lc x)
    (fun v hv => ((LSub_entry lc x).2 v hv).2)

theorem PSOracle_Q (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (g Q : List ℕ)
    (h : ppVal ctx ρ g = some Q) :
    Q.length ≤ ρ ∧ ∀ v ∈ Q, v < (piSets ctx.2.1).length := by
  obtain ⟨-, h2⟩ := PPRec_spec ctx ρ hok g
  obtain ⟨hpw, hpref⟩ := h2 Q h
  obtain ⟨⟨hA, -⟩, hc, -⟩ := hpref
  have hnd : Q.Nodup := List.Pairwise.imp (fun h => ne_of_lt h) hpw
  have hcard := List.toFinset_card_of_nodup hnd
  refine ⟨?_, ?_⟩
  · omega
  · intro v hv
    exact (hA v (List.mem_toFinset.2 hv)).1

theorem PSOracle_PI_size (I : PI) : size I = size I.1 + size I.2.1 + size I.2.2.1 + size I.2.2.2 := by
  rw [size_prod I, size_prod I.2, size_prod I.2.2]
  omega

theorem PSOracle_sz_pad (D : PSD) : (psPad D).length ≤ size D := by
  have h1 : (psPad D).length ≤ size (psPad D) := PPFrame_length_le_size (psPad D)
  have h2 : size D = size (psPad D) + size D.2 := size_prod D
  omega

theorem PSOracle_sz_I (D : PSD) : size (psI D) ≤ size D := by
  have h2 : size D.2 = size (psI D) + size D.2.2 := size_prod D.2
  have h3 : size D = size (psPad D) + size D.2 := size_prod D
  omega

theorem PSOracle_sz_sets (I : PI) : size (piSets I) ≤ size I := by
  have h := PSOracle_PI_size I
  show size I.2.2.1 ≤ size I
  omega

theorem PSOracle_sz_W (I : PI) : size (piW I) ≤ size I := by
  have h := PSOracle_PI_size I
  show size I.2.1 ≤ size I
  omega

theorem PSOracle_sz_wt (I : PI) : size (piWt I) ≤ size I := by
  have h := PSOracle_PI_size I
  show size I.2.2.2 ≤ size I
  omega

theorem PSOracle_img_size (I : PI) (d N P hi : ℕ) (hI : PIOK I d) (hN : 1 ≤ N) :
    size (imgInst I N P hi) ≤ N + 2 + 2 * size I + size I * (d * (N + 2) + 1 + 1) := by
  have hok := PSImage_ok I d N P hi hI hN
  have hsets : ∀ A ∈ (piSets I).map (fun A => (A.map (hashP P N hi)).dedup),
      size A ≤ d * (N + 2) + 1 := by
    intro A hA
    obtain ⟨A0, -, hAeq⟩ := List.mem_map.1 hA
    have hmem : A ∈ piSets (imgInst I N P hi) := hA
    have hnd : A.Nodup := by rw [← hAeq]; exact List.nodup_dedup _
    have hcard := (hok.2 A hmem).2.1
    rw [List.toFinset_card_of_nodup hnd] at hcard
    exact PPFrame_size_natList A d N hcard (fun v hv => ((hok.2 A hmem).2.2 v hv).2)
  have hs := PPFrame_size_le _ _ hsets
  rw [List.length_map] at hs
  have hlen : (piSets I).length ≤ size I :=
    le_trans (PPFrame_length_le_size (piSets I)) (PSOracle_sz_sets I)
  have hmul := Nat.mul_le_mul_right (d * (N + 2) + 1 + 1) hlen
  have hdec : size (imgInst I N P hi) =
      size N + size (piW I) + size ((piSets I).map (fun A => (A.map (hashP P N hi)).dedup))
        + size (piWt I) := by
    show size (N, piW I, (piSets I).map (fun A => (A.map (hashP P N hi)).dedup), piWt I) = _
    simp only [size_prod]
    omega
  have hN' := PSOracle_natsize N
  have hW := PSOracle_sz_W I
  have hwt := PSOracle_sz_wt I
  have hsz := PSOracle_sz_sets I
  omega

/-! ### Arithmetic of the bounds -/

theorem PSOracle_fin (CL CP w A SB LH LQ Y N : ℕ) (hw : 2 ≤ w) (hA : A ≤ w) (hN : N ≤ w)
    (hLH : LH ≤ 4 * N ^ 2 + 1) (hLQ : LQ ≤ 6 * w + 2) (hY : Y ≤ (w + 1) * (w + 3) + 1)
    (hSB : SB ≤ (CP * 17 ^ CP + 10) * w ^ (3 * CP + 3)) :
    CL * (A + 1 + SB + LH + LQ + Y + 1) ≤
      (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) *
        w ^ (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) := by
  have hP2 : w ^ 2 ≤ w ^ (3 * CP + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hN2 : N ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hN 2
  have hw2 : w ^ 2 = w * w := by ring
  have hsum : A + 1 + LH + LQ + Y + 1 ≤ 25 * w ^ 2 := by
    have h1 : (w + 1) * (w + 3) + 1 = w ^ 2 + 4 * w + 4 := by ring
    nlinarith
  have hbr : A + 1 + SB + LH + LQ + Y + 1 ≤ (CP * 17 ^ CP + 35) * w ^ (3 * CP + 3) := by
    have h2 : 25 * w ^ 2 ≤ 25 * w ^ (3 * CP + 3) := Nat.mul_le_mul_left 25 hP2
    have h3 : (CP * 17 ^ CP + 35) * w ^ (3 * CP + 3) =
        (CP * 17 ^ CP + 10) * w ^ (3 * CP + 3) + 25 * w ^ (3 * CP + 3) := by ring
    rw [h3]
    omega
  have hcoef : CL * (CP * 17 ^ CP + 35) ≤ CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3 := by
    have : CL * (CP * 17 ^ CP + 35) ≤ CL * (CP * 17 ^ CP + 50) := Nat.mul_le_mul_left CL (by omega)
    omega
  have hexp : w ^ (3 * CP + 3) ≤ w ^ (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc CL * (A + 1 + SB + LH + LQ + Y + 1)
      ≤ CL * ((CP * 17 ^ CP + 35) * w ^ (3 * CP + 3)) := Nat.mul_le_mul_left CL hbr
    _ = (CL * (CP * 17 ^ CP + 35)) * w ^ (3 * CP + 3) := by ring
    _ ≤ (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) * w ^ (3 * CP + 3) :=
        Nat.mul_le_mul_right _ hcoef
    _ ≤ (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) *
        w ^ (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) :=
        Nat.mul_le_mul_left _ hexp

/-! ### The oracle -/

/-- The body of `psOM` on one entry: the image context `psPpCtx`, then the test `q ⊆ Q_g`. -/
def PSOracle_B {γ : Type} [HasSize γ] : Stepped ((PSC γ × List ℕ) × List ℕ) Bool :=
  Stepped.bind
    (Stepped.mapIn (fun p : (PSC γ × List ℕ) × List ℕ => (psPpCtx p.1.1.1 p.1.1.2.1,
      psRho p.1.1.1, p.2)) ppM)
    (Stepped.ofFun fun r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ) =>
      match r.2 with
      | some Q => r.1.1.2.all Q.contains
      | none => false)

theorem PSOracle_val (D : PSD) (hi : ℕ) (q : List ℕ) (hq : q.length ≤ psRho D)
    (vB : List ℕ → Bool)
    (hvB : ∀ e, vB e = match ppVal (psPpCtx D hi) (psRho D) e with
      | some Q => q.all Q.contains
      | none => false) :
    (lopListC (psLc D)).foldl (fun a e => a || vB e) false = psMem D hi q.toFinset := by
  rw [PSOracle_foldl_or, Bool.false_or, Bool.eq_iff_iff, List.any_eq_true]
  unfold psMem
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨e, he, hv⟩ T hT _
    rw [hvB] at hv
    cases hpp : ppVal (psPpCtx D hi) (psRho D) e with
    | none => rw [hpp] at hv; simp at hv
    | some Q =>
      rw [hpp] at hv
      refine ⟨Q, ?_, ?_⟩
      · unfold psQs
        exact List.mem_filterMap.2 ⟨e, he, hpp⟩
      · intro v hvT
        have hvS := (Finset.mem_powerset.1 hT) hvT
        rw [List.mem_toFinset] at hvS
        rw [List.all_eq_true] at hv
        have := hv v hvS
        simpa using this
  · intro h
    have hcard : q.toFinset.card ≤ psRho D :=
      le_trans (List.toFinset_card_le q) hq
    obtain ⟨Q, hQ, hsub⟩ := h q.toFinset (Finset.mem_powerset_self _) hcard
    unfold psQs at hQ
    obtain ⟨e, he, hpp⟩ := List.mem_filterMap.1 hQ
    refine ⟨e, he, ?_⟩
    rw [hvB, hpp]
    rw [List.all_eq_true]
    intro v hv
    have := hsub (List.mem_toFinset.2 hv)
    simpa using this

theorem PSOracle_max_bound (A C D SB : ℕ) (hA : A + 1 ≤ SB) (hCD : C + 3 ≤ SB) (hD : D ≤ 1) :
    max A (max C D + 1) + 1 ≤ SB := by
  have h1 : max C D + 1 ≤ C + 2 := by omega
  have h2 : max A (max C D + 1) ≤ SB - 1 := max_le (by omega) (by omega)
  omega

theorem PSOracle_ppsize (D : PSD) (hi : ℕ) (e : List ℕ) (w : ℕ) (hw2 : 2 ≤ w)
    (hok : PCtxOK (psPpCtx D hi) (psRho D)) (hm : (piSets (psI D)).length ≤ w)
    (hr : psRho D ≤ w) : size (ppVal (psPpCtx D hi) (psRho D) e) ≤ 3 * w ^ 2 := by
  have hw1 : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hwq : w ≤ w ^ 2 := by nlinarith
  rcases hpp : ppVal (psPpCtx D hi) (psRho D) e with _ | Q
  · have hn : size (none : Option (List ℕ)) = 1 := rfl
    rw [hn]
    omega
  · have hQ := PSOracle_Q (psPpCtx D hi) (psRho D) hok e Q hpp
    have hlen : (piSets (psPpCtx D hi).2.1).length = (piSets (psI D)).length := by
      simp [psPpCtx, imgInst, piSets]
    have hQ2 : ∀ v ∈ Q, v ≤ (piSets (psI D)).length := fun v hv => by
      have := hQ.2 v hv
      rw [hlen] at this
      omega
    have hsQ := PPFrame_size_natList Q (psRho D) (piSets (psI D)).length hQ.1 hQ2
    have h5 : psRho D * ((piSets (psI D)).length + 2) ≤ w * (w + 2) :=
      Nat.mul_le_mul hr (by omega)
    have h6 : w * (w + 2) = w ^ 2 + 2 * w := by ring
    have h7 : 2 * w ≤ w ^ 2 := by nlinarith
    have hsn : size (some Q) = size Q + 1 := rfl
    rw [hsn]
    omega

theorem PSOracle_entry {γ : Type} [HasSize γ] (CP : ℕ)
    (hP : ∀ (ctx : PCtx) (ρ : ℕ) (g : List ℕ), PCtxOK ctx ρ →
      ∃ T S : ℕ, ppM.Runs (ctx, ρ, g) T S (ppVal ctx ρ g) ∧ T ≤ CP * ppT ctx ρ ρ + CP ∧
        S ≤ CP * (ctx.1.length + size ctx.2.1 + size g + 2) ^ CP)
    (z : PSC γ) (q e : List ℕ) (w : ℕ) (hw2 : 2 ≤ w) (hzq : size z + size q + 2 ≤ w)
    (hok : PCtxOK (psPpCtx z.1 z.2.1) (psRho z.1))
    (hsE : size e ≤ 3 * w ^ 2)
    (hsb : size (ppVal (psPpCtx z.1 z.2.1) (psRho z.1) e) ≤ 3 * w ^ 2)
    (hX : (psPad z.1).length + size (psPpCtx z.1 z.2.1).2.1 + size e + 2 ≤ 17 * w ^ 3) :
    (PSOracle_B (γ := γ)).Runs ((z, q), e)
      (CP * ppT (psPpCtx z.1 z.2.1) (psRho z.1) (psRho z.1) + CP + 2)
      ((CP * 17 ^ CP + 10) * w ^ (3 * CP + 3))
      (match ppVal (psPpCtx z.1 z.2.1) (psRho z.1) e with
        | some Q => q.all Q.contains
        | none => false) := by
  obtain ⟨T1, S1, hr1, hT1, hS1⟩ := hP (psPpCtx z.1 z.2.1) (psRho z.1) e hok
  have hM := Stepped.mapIn_runs (f := fun p : (PSC γ × List ℕ) × List ℕ =>
      (psPpCtx p.1.1.1 p.1.1.2.1, psRho p.1.1.1, p.2)) (a := ((z, q), e)) hr1
  have hN' := Stepped.ofFun_runs (fun r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ) =>
      match r.2 with
      | some Q => r.1.1.2.all Q.contains
      | none => false)
      (((z, q), e), ppVal (psPpCtx z.1 z.2.1) (psRho z.1) e)
  have hBr := Stepped.bind_runs hM hN'
  refine hBr.mono ?_ ?_
  · omega
  · have hsa : size ((z, q), e) = size z + size q + size e := by
      rw [size_prod ((z, q), e), size_prod (z, q)]
    have hCe : size (((z, q), e), ppVal (psPpCtx z.1 z.2.1) (psRho z.1) e) =
        size z + size q + size e + size (ppVal (psPpCtx z.1 z.2.1) (psRho z.1) e) := by
      rw [size_prod (((z, q), e), ppVal (psPpCtx z.1 z.2.1) (psRho z.1) e), hsa]
    have hS1' : S1 ≤ CP * (17 ^ CP * w ^ (3 * CP)) := by
      have hpow : (17 * w ^ 3) ^ CP = 17 ^ CP * w ^ (3 * CP) := by
        rw [mul_pow, ← pow_mul]
      rw [← hpow]
      exact le_trans hS1 (Nat.mul_le_mul_left CP (Nat.pow_le_pow_left hX CP))
    have hQ0 : w ^ (3 * CP) ≤ w ^ (3 * CP + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hQ2 : w ^ 2 ≤ w ^ (3 * CP + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have hTerm : CP * (17 ^ CP * w ^ (3 * CP)) ≤ CP * 17 ^ CP * w ^ (3 * CP + 3) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ hQ0
    have hSB : (CP * 17 ^ CP + 10) * w ^ (3 * CP + 3) =
        CP * 17 ^ CP * w ^ (3 * CP + 3) + 10 * w ^ (3 * CP + 3) := by ring
    have hwq : w ≤ w ^ 2 := by nlinarith
    have hzw : size z + size q ≤ w := by omega
    have hQ1 : 1 ≤ w ^ (3 * CP + 3) := Nat.one_le_pow _ _ (by omega)
    refine PSOracle_max_bound _ _ _ _ ?_ ?_ (le_of_eq rfl)
    · rw [hsa]
      omega
    · rw [hCe]
      omega

theorem PSOracle_X (D : PSD) (hi : ℕ) (e : List ℕ) (w : ℕ) (hw2 : 2 ≤ w)
    (hok : PSDOK D) (hI : size (psI D) ≤ w) (hK : (psPad D).length ≤ w)
    (hN : psN (psDd D) (psJ D) ≤ w) (hd : psDd D ≤ w) (hsE : size e ≤ 3 * w ^ 2) :
    (psPad D).length + size (psPpCtx D hi).2.1 + size e + 2 ≤ 17 * w ^ 3 := by
  have hN1 : 1 ≤ psN (psDd D) (psJ D) := by
    have hdj : 0 < psDd D * psJ D := Nat.mul_pos hok.2.1 (by
      have := hok.2.2.1; have := hok.2.2.2.1; omega)
    exact Nat.one_le_pow _ _ hdj
  have himg := PSOracle_img_size (psI D) (psDd D) (psN (psDd D) (psJ D)) (psPn D) hi hok.1 hN1
  have hpc : (psPpCtx D hi).2.1 = imgInst (psI D) (psN (psDd D) (psJ D)) (psPn D) hi := rfl
  rw [← hpc] at himg
  have h1 : psDd D * (psN (psDd D) (psJ D) + 2) + 1 + 1 ≤ w * (w + 2) + 2 := by
    have := Nat.mul_le_mul hd (show psN (psDd D) (psJ D) + 2 ≤ w + 2 by omega)
    omega
  have h2 : size (psI D) * (psDd D * (psN (psDd D) (psJ D) + 2) + 1 + 1) ≤
      w * (w * (w + 2) + 2) := Nat.mul_le_mul hI h1
  have h3 : w * (w * (w + 2) + 2) = w ^ 3 + 2 * w ^ 2 + 2 * w := by ring
  have h4 : w ≤ w ^ 3 := by nlinarith
  have h5 : w ^ 2 ≤ w ^ 3 := by nlinarith
  have h6 : 8 ≤ w ^ 3 := by nlinarith
  omega

theorem PSOracle_runs : ∃ C : ℕ, ∀ {γ : Type} [HasSize γ] (z : PSC γ) (q : List ℕ),
    PSDOK z.1 → q.length ≤ psRho z.1 → (∀ y ∈ q, y < (piSets (psI z.1)).length) →
    ∃ T S : ℕ, (psOM (γ := γ)).Runs (z, q) T S (psMem z.1 z.2.1 q.toFinset) ∧
      T ≤ (lopIdxList (psLc z.1)).length *
          (C * ppT (psPpCtx z.1 z.2.1) (psRho z.1) (psRho z.1) + C) + C ∧
      S ≤ C * (size z + size q + 2) ^ C := by
  obtain ⟨CL, hL⟩ := LFold_runs
  obtain ⟨CP, hP⟩ := PPLoop_runs
  refine ⟨CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3, ?_⟩
  intro γ _ z q hok hqlen hqy
  have hPC : ∀ hi, PCtxOK (psPpCtx z.1 hi) (psRho z.1) := fun hi => (PSExchange_ok z.1 hok hi).2
  have hLC : LCtxOK (psLc z.1) := (PSExchange_ok z.1 hok 0).1
  have hIOK : PIOK (psI z.1) (psDd z.1) := hok.1
  have hd1 : 1 ≤ psDd z.1 := hok.2.1
  have hρ1 : 1 ≤ psRho z.1 := hok.2.2.1
  have hj2 : 2 * psRho z.1 ≤ psJ z.1 := hok.2.2.2.1
  have hpad : psPadLen (psN (psDd z.1) (psJ z.1)) (psDd z.1) (psRho z.1) ≤ (psPad z.1).length :=
    hok.2.2.2.2.2.1
  have hsz : size z = size z.1 + size z.2 := size_prod z
  have hsz2 : size z.2 = size z.2.1 + size z.2.2 := size_prod z.2
  have hK : (psPad z.1).length ≤ size z := by
    have := PSOracle_sz_pad z.1
    omega
  have hI : size (psI z.1) ≤ size z := by
    have := PSOracle_sz_I z.1
    omega
  have hm : (piSets (psI z.1)).length ≤ size z := by
    have h1 := PPFrame_length_le_size (piSets (psI z.1))
    have h2 := PSOracle_sz_sets (psI z.1)
    omega
  have hsq : size (z, q) = size z + size q := size_prod (z, q)
  have hLH0 := (LLen_HL (psLc z.1) hLC).2
  have hLQ0 := (LLen_Q (psLc z.1) hLC).1
  have hHLs := PSOracle_natsize (lHL (psLc z.1))
  set d := psDd z.1 with hd_def
  set j := psJ z.1 with hj_def
  set rr := psRho z.1 with hr_def
  set NN := psN d j with hNN_def
  set KK := (psPad z.1).length with hKK_def
  set ss := size z with hss_def
  set qq := size q with hqq_def
  set mm := (piSets (psI z.1)).length with hmm_def
  set ww := ss + qq + 2 with hww_def
  have hdj : 0 < d * j := Nat.mul_pos hd1 (by omega)
  have hNdef : NN = (d * j) ^ 2 := rfl
  have hdjN : d * j ≤ NN := by rw [hNdef, pow_two]; exact Nat.le_mul_of_pos_left _ hdj
  have hdN : d ≤ NN := le_trans (Nat.le_mul_of_pos_right d (by omega)) hdjN
  have hjN : j ≤ NN := le_trans (Nat.le_mul_of_pos_left j hd1) hdjN
  have hrN : rr ≤ NN := by omega
  have hN1 : 1 ≤ NN := by omega
  have hNK : NN ≤ KK := by
    have h1 : NN ≤ psPadLen NN d rr := by unfold psPadLen; omega
    omega
  have hdρ : d * rr ≤ NN := le_trans (Nat.mul_le_mul_left d (by omega : rr ≤ j)) hdjN
  have hdc : d * (j - rr) ≤ NN := le_trans (Nat.mul_le_mul_left d (by omega : j - rr ≤ j)) hdjN
  have hNw : NN ≤ ww := by omega
  have hAw : ss + qq ≤ ww := by omega
  have hw2 : 2 ≤ ww := by omega
  have hzq : size z + size q + 2 ≤ ww := by omega
  have hdw : d ≤ ww := by omega
  have hrw : rr ≤ ww := by omega
  have hmw : mm ≤ ww := by omega
  have hsIw : size (psI z.1) ≤ ww := by omega
  have hKw : KK ≤ ww := by omega
  have hLH : size (lHL (psLc z.1)) ≤ 4 * NN ^ 2 + 1 := by
    have h3 : lcN (psLc z.1) = NN := rfl
    rw [h3] at hLH0
    omega
  have hLQ : size (lQ (psLc z.1)) ≤ 6 * ww + 2 := by
    have hcl : Nat.clog 2 NN ≤ NN := Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
    have hμ : lMu (lcN (psLc z.1)) (lcA (psLc z.1)) ≤ 3 * ww := by
      show Nat.clog 2 NN + 2 * (d * rr) ≤ 3 * ww
      omega
    have hlt : lQ (psLc z.1) < 2 ^ (2 * lMu (lcN (psLc z.1)) (lcA (psLc z.1)) + 1) := by
      rw [hLQ0]
      calc (4 : ℕ) ^ lMu (lcN (psLc z.1)) (lcA (psLc z.1))
          = 2 ^ (2 * lMu (lcN (psLc z.1)) (lcA (psLc z.1))) := by rw [pow_mul]; norm_num
        _ < 2 ^ (2 * lMu (lcN (psLc z.1)) (lcA (psLc z.1)) + 1) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hs := Nat.size_le.2 hlt
    have hQe := size_nat (lQ (psLc z.1))
    omega
  have hY : (lcA (psLc z.1) + 1) * (size (lcC (psLc z.1)) + 2) ≤ (ww + 1) * (ww + 3) + 1 := by
    have hc1 : size (lcC (psLc z.1)) ≤ ww + 1 := by
      have h3 : lcC (psLc z.1) ≤ ww := by
        show d * (j - rr) ≤ ww
        omega
      have := PSOracle_natsize (lcC (psLc z.1))
      omega
    have ha1 : lcA (psLc z.1) + 1 ≤ ww + 1 := by
      show d * rr + 1 ≤ ww + 1
      omega
    have h4 := Nat.mul_le_mul ha1 (Nat.add_le_add_right hc1 2)
    have e3 : ww + 1 + 2 = ww + 3 := by ring
    rw [e3] at h4
    exact le_trans h4 (Nat.le_succ _)
  have hsE : ∀ i, size (lopEntry (psLc z.1) i) ≤ 3 * ww ^ 2 := by
    intro i
    have h1 := PSOracle_entry_size (psLc z.1) i
    have h2 : lcN (psLc z.1) = NN := rfl
    rw [h2] at h1
    have h3 : NN * (NN + 2) ≤ ww * (ww + 2) := Nat.mul_le_mul hNw (by omega)
    have h4 : ww * (ww + 2) = ww ^ 2 + 2 * ww := by ring
    have h5 : 2 * ww ≤ ww ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right ww hw2
    omega
  have hsb : ∀ i, size (ppVal (psPpCtx z.1 z.2.1) rr (lopEntry (psLc z.1) i)) ≤ 3 * ww ^ 2 :=
    fun i => PSOracle_ppsize z.1 z.2.1 (lopEntry (psLc z.1) i) ww hw2 (hPC z.2.1) hmw hrw
  have hX : ∀ i, (psPad z.1).length + size (psPpCtx z.1 z.2.1).2.1 +
      size (lopEntry (psLc z.1) i) + 2 ≤ 17 * ww ^ 3 :=
    fun i => PSOracle_X z.1 z.2.1 (lopEntry (psLc z.1) i) ww hw2 hok hsIw hKw hNw hdw (hsE i)
  have hBent : ∀ i ∈ lopIdxList (psLc z.1),
      (PSOracle_B (γ := γ)).Runs ((z, q), lopEntry (psLc z.1) i)
        (CP * ppT (psPpCtx z.1 z.2.1) rr rr + CP + 2) ((CP * 17 ^ CP + 10) * ww ^ (3 * CP + 3))
        (match ppVal (psPpCtx z.1 z.2.1) rr (lopEntry (psLc z.1) i) with
          | some Q => q.all Q.contains
          | none => false) :=
    fun i _ => PSOracle_entry CP hP z q (lopEntry (psLc z.1) i) ww hw2 hzq (hPC z.2.1)
      (hsE i) (hsb i) (hX i)
  obtain ⟨T, S, hr, hT, hS⟩ := hL (fun x : PSC γ × List ℕ => psLc x.1.1) (PSOracle_B (γ := γ))
    (fun acc b => acc || b) (fun _ => false) (z, q)
    (CP * ppT (psPpCtx z.1 z.2.1) rr rr + CP + 2) ((CP * 17 ^ CP + 10) * ww ^ (3 * CP + 3)) 1
    (fun e => match ppVal (psPpCtx z.1 z.2.1) rr e with
      | some Q => q.all Q.contains
      | none => false)
    (Nat.mul_pos hd1 hρ1) (Nat.mul_le_mul_left d (show rr ≤ j - rr by omega)) hBent
    (fun _ _ => le_of_eq rfl)
  have hT' : T ≤ (lopIdxList (psLc z.1)).length *
      (CP * ppT (psPpCtx z.1 z.2.1) rr rr + CP + 2 + CL) + CL := hT
  refine ⟨T, S, ?_, ?_, ?_⟩
  · have hv := PSOracle_val z.1 z.2.1 q hqlen
      (fun e => match ppVal (psPpCtx z.1 z.2.1) rr e with
        | some Q => q.all Q.contains
        | none => false) (fun e => rfl)
    rw [← hv]
    exact hr
  · have hC1 : CP * ppT (psPpCtx z.1 z.2.1) rr rr ≤
        (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) * ppT (psPpCtx z.1 z.2.1) rr rr :=
      Nat.mul_le_mul_right _ (by omega)
    have hC2 : CP * ppT (psPpCtx z.1 z.2.1) rr rr + CP + 2 + CL ≤
        (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) * ppT (psPpCtx z.1 z.2.1) rr rr +
          (CL * (CP * 17 ^ CP + 50) + 3 * CP + CL + CP + 3) := by
      omega
    have hC3 := Nat.mul_le_mul_left (lopIdxList (psLc z.1)).length hC2
    omega
  · rw [hsq] at hS
    have hfin := PSOracle_fin CL CP ww (ss + qq) ((CP * 17 ^ CP + 10) * ww ^ (3 * CP + 3))
      (size (lHL (psLc z.1))) (size (lQ (psLc z.1)))
      ((lcA (psLc z.1) + 1) * (size (lcC (psLc z.1)) + 2)) NN hw2 hAw hNw hLH hLQ hY le_rfl
    exact le_trans hS hfin

end RingCSP.Sparse2
