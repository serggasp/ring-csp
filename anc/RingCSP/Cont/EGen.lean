module

public import RingCSP.Cont.EDefs
public import RingCSP.Value.EnvAgree
public import RingCSP.Value.GenFun
public import RingCSP.Value.SdV

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Rcsp RingCSP.Value

/-- The product of optional powers is the power of the optional sum. -/
theorem egen_prod_optPow {R : Type} [CommRing R] (K : ℕ) : ∀ L : List (Option ℕ),
    (L.map (optPow (R := R) K)).prod = optPow K (optSum L)
  | [] => by simp [optSum, optPow]
  | o :: l => by
    have ih := egen_prod_optPow (R := R) K l
    simp only [List.map_cons, List.prod_cons, ih]
    cases o with
    | none => simp [optSum, optPow]
    | some a =>
      cases hs : optSum l with
      | none => simp [optSum, hs, optPow]
      | some s => simp [optSum, hs, optPow, pow_add, mul_add]

/-- **E02.** The partition function of `optPow K ∘ redF` is the Kronecker sum of the reduced
coefficients. -/
theorem redCoef_sum (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) :
    ∃ E : ℕ, (∀ e, E ≤ e → redCoef ev p e = 0) ∧
      ∀ (R : Type) [CommRing R] (K : ℕ),
        partitionFn (redShape p) R (fun c y => optPow K (redF ev p c y)) =
          ((∑ e ∈ Finset.range E, redCoef ev p e * 2 ^ (K * e) : ℕ) : R) := by
  classical
  set S := redShape p with hS
  -- the value of a full assignment
  let val : S.FullAssign → Option ℕ := fun φ =>
    optSum ((List.finRange S.m).map fun c => redF ev p c (fun x => φ x))
  let G : S.FullAssign → ℕ := fun φ => match val φ with
    | some a => a
    | none => 0
  let E : ℕ := 1 + ∑ φ : S.FullAssign, G φ
  -- every exponent occurring is below `E`
  have hGE : ∀ φ : S.FullAssign, ∀ a, val φ = some a → a < E := by
    intro φ a ha
    have h1 : G φ = a := by simp [G, ha]
    have h2 : G φ ≤ ∑ ψ : S.FullAssign, G ψ :=
      Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.mem_univ φ)
    omega
  have hzero : ∀ e, E ≤ e → redCoef ev p e = 0 := by
    intro e he
    unfold redCoef
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro φ _ hφ
    have := hGE φ e hφ
    omega
  refine ⟨E, hzero, ?_⟩
  intro R _ K
  -- sentinel exponent for `none` (its term is `0`)
  let T : S.FullAssign → ℕ := fun φ => match val φ with
    | some a => a
    | none => E
  let H : ℕ → R := fun j => if j < E then (2 : R) ^ (K * j) else 0
  have hprod : ∀ φ : S.FullAssign,
      (∏ c : Fin S.m, optPow (R := R) K (redF ev p c (fun x => φ x))) = optPow K (val φ) := by
    intro φ
    have := egen_prod_optPow (R := R) K ((List.finRange S.m).map fun c => redF ev p c (fun x => φ x))
    rw [List.map_map] at this
    rw [Fin.prod_univ_def]
    exact this
  have hTle : ∀ φ : S.FullAssign, T φ ≤ E := by
    intro φ
    rcases hφ : val φ with _ | a
    · simp [T, hφ]
    · simp only [T, hφ]
      exact (hGE φ a hφ).le
  have hsum1 : ∑ φ : S.FullAssign, optPow (R := R) K (val φ) = ∑ φ : S.FullAssign, H (T φ) := by
    refine Finset.sum_congr rfl fun φ _ => ?_
    rcases hφ : val φ with _ | a
    · simp [T, H, optPow, hφ]
    · have := hGE φ a hφ
      simp [T, H, optPow, hφ, this]
  have hmaps : ∀ φ ∈ (Finset.univ : Finset S.FullAssign), T φ ∈ Finset.range (E + 1) :=
    fun φ _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hTle φ))
  have hinner : ∀ j, ∑ φ ∈ (Finset.univ.filter fun φ : S.FullAssign => T φ = j), H (T φ)
      = (Finset.univ.filter fun φ : S.FullAssign => T φ = j).card • H j := by
    intro j
    rw [Finset.sum_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.sum_const]
  unfold partitionFn
  rw [Finset.sum_congr rfl fun φ _ => hprod φ, hsum1, ← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_range_succ]
  simp only [H, lt_irrefl, ite_false, nsmul_zero, add_zero]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E := Finset.mem_range.mp hj
  have hfil : (Finset.univ.filter fun φ : S.FullAssign => T φ = j)
      = Finset.univ.filter fun φ : S.FullAssign => val φ = some j := by
    refine Finset.filter_congr fun φ _ => ?_
    rcases hφ : val φ with _ | a
    · simp only [T, hφ]
      exact ⟨fun h => absurd h (by omega), fun h => by cases h⟩
    · simp only [T, hφ, Option.some.injEq]
  rw [nsmul_eq_mul, hfil]
  simp only [H, if_pos hj']
  unfold redCoef
  push_cast
  rfl

/-- **E02.** The reduced coefficients are base-`2^K` digits. -/
theorem redCoef_lt (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (hv : p.sd.Valid)
    (hK : p.K = KV p.sd) (e : ℕ) : redCoef ev p e < 2 ^ p.K := by
  unfold redCoef
  have hcard : Fintype.card (redShape p).FullAssign < 2 ^ KV (sdata (redShape p)) :=
    card_full_lt _
  have hsd : sdata (redShape p) = p.sd := sdata_shapeOfSD _ hv
  rw [hsd] at hcard
  calc (Finset.univ.filter fun φ : (redShape p).FullAssign =>
        optSum ((List.finRange (redShape p).m).map fun c => redF ev p c (fun x => φ x))
          = some e).card
      ≤ (Finset.univ : Finset (redShape p).FullAssign).card := Finset.card_filter_le _ _
    _ = Fintype.card (redShape p).FullAssign := Finset.card_univ
    _ < 2 ^ KV p.sd := hcard
    _ = 2 ^ p.K := by rw [hK]

/-- **E02.** On valid queries the oracle is `optPow K ∘ redF` in `ZMod (2^N)`. -/
theorem eEnv_envS (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (q : UO)
    (hq : QueryOK (redShape p) q) :
    eEnv ev p q = envS (redShape p) (fun c y => optPow p.K (redF ev p c y)) q := by
  obtain ⟨h, hF⟩ := hq
  have hy := ysOf_assignOf (redShape p) q ⟨h, hF⟩
  unfold eEnv envS
  rw [dif_pos h]
  dsimp only
  have hc : redF ev p ⟨q.1, h⟩ (assignOf (redShape p) ⟨q.1, h⟩ q.2) = redEv ev p q := by
    simp only [redF]
    rw [hy]
  rw [hc]
  unfold eOr
  rcases hr : redEv ev p q with _ | a
  · simp [optPow]
  · simp only [optPow]
    split_ifs with hlt
    · push_cast; rfl
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (not_lt.mp hlt)
      have hN : ((2 ^ p.N : ℕ) : ZMod (2 ^ p.N)) = 0 := ZMod.natCast_self _
      push_cast at hN
      rw [ht, pow_add]
      simp [hN]

end RingCSP.Cont
