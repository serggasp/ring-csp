module

public import RingCSP.Steps.F1Blocks
public import RingCSP.Steps.F2SatIff
public import RingCSP.Steps.F3TourTri
public import RingCSP.Steps.F4Arith
public import RingCSP.Steps.F8GuessSize
public import RingCSP.Steps.F9HamFns
public import RingCSP.Steps.F10HamPolyTA
public import RingCSP.Steps.F11HamPolyTB
public import RingCSP.Cont.TSound
public import RingCSP.Cont.TComplete
public import RingCSP.Cont.TVars
public import RingCSP.Cont.TArity
public import RingCSP.Cont.TMEvPolyT

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

open Groundwork Groundwork.PolyT

theorem F7_evF_polyT : PolyT evF := by
  have hs : PolyT fun o : Option ℕ => o.isSome := by fun_prop
  exact hs.comp tEvG_polyT

private theorem F7_ham_le (G : Digraph) (s : Fin G.n → Fin G.n) (hs : G.IsHam s) :
    G.n ≤ G.arcs.length := by
  classical
  have hA : ∀ v : Fin G.n, ∃ w, ((v : ℕ), (s v : ℕ), w) ∈ G.arcs := hs.1
  choose f hf using hA
  have h1 : (univ : Finset (Fin G.n)).card ≤ G.arcs.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun v : Fin G.n => ((v : ℕ), (s v : ℕ), f v))
    · intro v _; exact List.mem_toFinset.2 (hf v)
    · intro v _ w _ h; exact Fin.ext (congrArg Prod.fst h)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact h1.trans (List.toFinset_card_le _)

private theorem F7_tourZ_ext (G : Digraph) (s s' : Fin G.n → Fin G.n) (ℓ p q : ℕ)
    (h : (tourZ G s ℓ p q).toFinset = (tourZ G s' ℓ p q).toFinset) :
    tourZ G s ℓ p q = tourZ G s' ℓ p q := by
  have key : ∀ (σ : Fin G.n → Fin G.n) i, i < (tDom G ℓ p q).length →
      ((tDom G ℓ p q).getD i (0, 0, 0) ∈ tourTri G σ ℓ ↔
        (tDom G ℓ p q).getD i (0, 0, 0) ∈ (tourZ G σ ℓ p q).toFinset) := by
    intro σ i hi
    rw [List.mem_toFinset]
    unfold tourZ
    simp only [List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
    constructor
    · intro hm; exact ⟨i, ⟨hi, hm⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hm⟩, he⟩
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi] at he
      have := (List.Nodup.getElem_inj_iff (tDom_nodup G ℓ p q)).1 he
      subst this
      exact hm
  unfold tourZ
  congr 1
  apply List.filter_congr
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  rw [decide_eq_decide, key s i hi, key s' i hi, h]

private theorem F7_mem_scopeF (G : Digraph) (r : List ℕ) (h : ℕ) (x : Fin (tNv G r)) :
    x ∈ scopeF G r h ↔ x.val ∈ tScope G r h := by
  unfold scopeF
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    split_ifs at he with hlt
    cases he
    exact ha
  · intro hx
    exact ⟨x.val, hx, by rw [dite_eq_left_of_eq_true (eq_true x.isLt)]⟩

private theorem F7_bits (N : ℕ) (φ : Fin N → Bool) (x : ℕ) : bitsFn N φ x ≤ 1 := by
  unfold bitsFn
  split_ifs
  · exact Bool.toNat_le _
  · exact Nat.zero_le _

private theorem F7_scale (a A c₀ C X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : |a| ≤ A)
    (hXY : X ≤ c₀ * Y) (hC : A * c₀ ≤ C) (hA0 : 0 ≤ A) : a * X ≤ C * Y :=
  calc a * X ≤ |a| * X := mul_le_mul_of_nonneg_right (le_abs_self a) hX
    _ ≤ A * X := mul_le_mul_of_nonneg_right ha hX
    _ ≤ A * (c₀ * Y) := mul_le_mul_of_nonneg_left hXY hA0
    _ = (A * c₀) * Y := by ring
    _ ≤ C * Y := mul_le_mul_of_nonneg_right hC hY

theorem propHamCsp : PropHamCsp := by
  obtain ⟨c₀, hc₀, hAr⟩ := arith_bounds
  obtain ⟨c₈, hc₈, hGS⟩ := guess_size
  obtain ⟨a₁, ha₁⟩ := tNv_le
  obtain ⟨a₂, ha₂⟩ := tScope_le
  obtain ⟨a₃, ha₃⟩ := tGuesses_le
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 1 + |a₁| + |a₂| + |a₃| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hA1 : |a₁| ≤ A := by rw [hAdef]; linarith [abs_nonneg a₂, abs_nonneg a₃]
  have hA2 : |a₂| ≤ A := by rw [hAdef]; linarith [abs_nonneg a₁, abs_nonneg a₃]
  have hA3 : |a₃| ≤ A := by rw [hAdef]; linarith [abs_nonneg a₂, abs_nonneg a₁]
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = A * c₀ + c₈ + 1 := ⟨_, rfl⟩
  have hAc : 0 ≤ A * c₀ := mul_nonneg hA0 hc₀.le
  have hCA : A * c₀ ≤ C := by rw [hCdef]; linarith
  have hC8 : c₈ ≤ C := by rw [hCdef]; linarith
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  refine ⟨C, by linarith, evF, F7_evF_polyT, inKF, zF, grpN, nvF, nconF, scopeL, decL,
    inKF_polyT, zF_polyT, grpN_polyT, nvF_polyT, nconF_polyT, scopeL_polyT, decL_polyT, ?_⟩
  intro G η hwf hn hη hdeg
  have hδ := tDelta_pow η hη
  have hp : padN G.n = G.n := by rw [hn]; exact hδ.2
  have hd : tDelta G.n = η := by rw [hn]; exact hδ.1
  have hn3 : 3 ≤ G.n := tS_two_le hp
  have hnR : (3 : ℝ) ≤ G.n := by exact_mod_cast hn3
  have hlog : 0 ≤ Real.logb 2 G.n := Real.logb_nonneg (by norm_num) (by linarith)
  have hY : 0 ≤ (G.n : ℝ) / Real.logb 2 G.n := div_nonneg (by linarith) hlog
  by_cases harcs : G.n ≤ G.arcs.length
  swap
  · rw [not_le] at harcs
    obtain ⟨hz1, hg0, hk0⟩ := ham_fns_bad G hwf harcs
    refine ⟨1, fun _ => 0, ∅, fun _ => 0, fun _ _ => ∅, fun _ _ _ => some ∅, fun _ => 0,
      fun _ _ => [], fun _ _ => Nat.one_pos, by simp, by simp, by simp, by simp, ?_,
      fun r => by rw [hk0 r]; simp, hz1, fun v _ => hg0 v, by simp, ?_, by simp, by simp, by simp,
      by simp, by simp, by simp⟩
    · refine ⟨fun s hs => absurd (F7_ham_le G s hs) (by omega), fun r φ h => ?_⟩
      exact absurd h.1 (Finset.notMem_empty r)
    · rw [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨hz, hg, hK, hF⟩ := ham_fns G hwf harcs
  have hzpos : 0 < tZ G.n := tS_tZ_pos G.n (by omega)
  have hmemB : ∀ ℓ p q, ℓ < η → p < tZ G.n → q < tZ G.n →
      (ℓ, p, q) ∈ bList (tDelta G.n) (tZ G.n) :=
    fun ℓ p q hℓ hpz hqz => (tS_mem_bList _ _ _ _ _).2 ⟨by omega, hpz, hqz⟩
  have hdecB : ∀ r b (φ : Fin (tNv G r) → Bool), b ∈ bList (tDelta G.n) (tZ G.n) →
      decF G r b φ = (bSet G r (bitsFn (tNv G r) φ) b).map List.toFinset := by
    intro r b φ hb; unfold decF; simp only [hb, ↓reduceIte]
  have hcyc : ∀ s, G.IsHam s → ∀ ℓ < η, ∀ p q,
      (cycTri G η s ℓ).filter (fun t => grpF G t.2.1 = p ∧ grpF G t.2.2 = q) =
        (tourZ G s ℓ p q).toFinset :=
    fun s hs ℓ hℓ p q => (tourZ_eq G hwf η hn hη s hs ℓ p q hℓ).symm
  refine ⟨tZ G.n, grpF G, (tGuesses G).toFinset, tNv G, blkF G, decF G, fun _ => tZ G.n,
    scopeF G, fun v _ => Nat.mod_lt _ hzpos,
    fun r hr => (blk_props G r (List.mem_toFinset.1 hr)).1,
    fun r hr x => ?_,
    fun r hr => (blk_props G r (List.mem_toFinset.1 hr)).2.2.1,
    fun r hr => (blk_props G r (List.mem_toFinset.1 hr)).2.2.2, ?_,
    fun r => by rw [hK r, List.mem_toFinset], hz, fun v _ => hg v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ℓ, hℓ, p, hpz, q, hqz, hx⟩ := (blk_props G r (List.mem_toFinset.1 hr)).2.1 x
    exact ⟨ℓ, by omega, p, hpz, q, hqz, hx⟩
  · -- the encoding
    intro Sat Encd
    have hSat : ∀ r (φ : Fin (tNv G r) → Bool), Sat r φ ↔
        r ∈ tGuesses G ∧ ∀ h < tZ G.n, (cval G r (bitsFn (tNv G r) φ) h).isSome := by
      intro r φ
      show (r ∈ (tGuesses G).toFinset ∧ _) ↔ _
      rw [List.mem_toFinset]
      constructor
      · rintro ⟨hr, h⟩; exact ⟨hr, (sat_iff G hwf harcs r hr φ).1 h⟩
      · rintro ⟨hr, h⟩; exact ⟨hr, (sat_iff G hwf harcs r hr φ).2 h⟩
    have hEnc : ∀ s, G.IsHam s → ∀ r (φ : Fin (tNv G r) → Bool), Encd s r φ ↔
        ∀ b ∈ bList (tDelta G.n) (tZ G.n), (bSet G r (bitsFn (tNv G r) φ) b).map List.toFinset =
          some (tourZ G s b.1 b.2.1 b.2.2).toFinset := by
      intro s hs r φ
      show (∀ ℓ < η, ∀ p < tZ G.n, ∀ q < tZ G.n, decF G r (ℓ, p, q) φ = some _) ↔ _
      constructor
      · rintro H ⟨ℓ, p, q⟩ hb
        obtain ⟨hℓ, hpz, hqz⟩ := (tS_mem_bList _ _ _ _ _).1 hb
        rw [← hdecB r _ φ hb, H ℓ (by omega) p hpz q hqz, hcyc s hs ℓ (by omega)]
      · intro H ℓ hℓ p hpz q hqz
        rw [hdecB r _ φ (hmemB ℓ p q hℓ hpz hqz), H _ (hmemB ℓ p q hℓ hpz hqz),
          hcyc s hs ℓ hℓ]
    refine ⟨fun s hs => ?_, fun r φ hsat => ?_⟩
    · obtain ⟨hr, φ0, h01, h0, htS, hB⟩ := tour_sound G hwf hp s hs
      obtain ⟨φ, hφdef⟩ : ∃ φ : Fin (tNv G (tourGuess G s)) → Bool,
          φ = fun x => decide (φ0 x.val = 1) := ⟨_, rfl⟩
      have hφ : bitsFn (tNv G (tourGuess G s)) φ = φ0 := by
        funext x; unfold bitsFn
        split_ifs with hx
        · rw [hφdef]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h01 x) with h | h <;> simp [h]
        · exact (h0 x (by omega)).symm
      have hEφ : Encd s (tourGuess G s) φ :=
        (hEnc s hs _ φ).2 (fun b hb => by rw [hφ, hB b hb]; rfl)
      refine ⟨tourGuess G s, φ, (hSat _ φ).2 ⟨hr, by rw [hφ]; exact htS.1⟩, hEφ, ?_⟩
      intro r' φ' hS' hE'
      obtain ⟨hr', hc'⟩ := (hSat r' φ').1 hS'
      obtain ⟨s', hs', -, hg', hB'⟩ := tour_complete G hwf hp r' hr' (bitsFn _ φ') (F7_bits _ φ')
        (∑ h ∈ range (tZ G.n), (cval G r' (bitsFn _ φ') h).getD 0) ⟨hc', rfl⟩
      have hss : s' = s := by
        apply tourZ_inj G hwf hp s' s hs' hs
        intro b hb
        apply F7_tourZ_ext
        have := (hEnc s hs r' φ').1 hE' b hb
        rw [hB' b hb] at this
        exact Option.some.inj this
      have hrr : r' = tourGuess G s := by rw [← hg', hss]
      subst hrr
      refine ⟨rfl, heq_of_eq ?_⟩
      funext x
      obtain ⟨-, hcov, -, hinj⟩ := blk_props G _ hr'
      obtain ⟨ℓ, hℓ, p, hpz, q, hqz, hx⟩ := hcov x
      have hb := (tS_mem_bList _ _ _ _ _).2 ⟨hℓ, hpz, hqz⟩
      have e1 := (hEnc s hs _ φ').1 hE' _ hb
      have e2 := (hEnc s hs _ φ).1 hEφ _ hb
      exact hinj _ φ' φ _ (by rw [hdecB _ _ _ hb]; exact e1) (by rw [hdecB _ _ _ hb]; exact e2) x hx
    · obtain ⟨hr, hc⟩ := (hSat r φ).1 hsat
      obtain ⟨s, hs, -, -, hB⟩ := tour_complete G hwf hp r hr (bitsFn _ φ) (F7_bits _ φ)
        (∑ h ∈ range (tZ G.n), (cval G r (bitsFn _ φ) h).getD 0) ⟨hc, rfl⟩
      refine ⟨s, hs, (hEnc s hs r φ).2 (fun b hb => by rw [hB b hb]; rfl), fun s' hs' hE' => ?_⟩
      apply tourZ_inj G hwf hp s' s hs' hs
      intro b hb
      apply F7_tourZ_ext
      have := (hEnc s' hs' r φ).1 hE' b hb
      rw [hB b hb] at this
      exact (Option.some.inj this).symm
  · intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hF r (List.mem_toFinset.1 hr)
    exact ⟨h1, h2, fun c' _ => h3 c', fun ℓ _ p _ q _ φ => h4 _ φ⟩
  · -- number of instances
    have h1 : ((tGuesses G).toFinset.card : ℝ) ≤ (tGuesses G).length := by
      exact_mod_cast List.toFinset_card_le _
    refine h1.trans ((ha₃ G (by omega)).trans ?_)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_assoc, mul_div_assoc]
    apply F7_scale a₃ A c₀ C _ _ (by positivity) hY hA3 _ hCA hA0
    rw [← mul_div_assoc]; exact (hAr G.n hn3).1
  · intro r hr
    obtain ⟨h1, h2⟩ := hGS G hn3 r (List.mem_toFinset.1 hr)
    refine ⟨h1.trans ?_, h2⟩
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hC8 hY
  · intro r _
    have := TMEv_tZ_le G.n
    have h' : (tZ G.n : ℝ) ≤ G.n := by exact_mod_cast this
    show (tZ G.n : ℝ) ≤ C * G.n
    nlinarith
  · intro r hr
    refine (ha₁ G hwf hp (outIdx_le G hwf (by omega) hdeg) r (List.mem_toFinset.1 hr)).trans ?_
    have e := F7_scale a₁ A c₀ C ((G.n : ℝ) * Real.logb 2 (Real.logb 2 (G.n + 4)) ^ 2)
      ((G.n : ℝ) * Real.logb 2 (Real.logb 2 G.n) ^ 2) (by positivity) (by positivity) hA1
      (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hAr G.n hn3).2.1 (by linarith))
      hCA hA0
    calc a₁ * G.n * Real.logb 2 (Real.logb 2 (G.n + 4)) ^ 2
        = a₁ * (G.n * Real.logb 2 (Real.logb 2 (G.n + 4)) ^ 2) := by ring
      _ ≤ C * (G.n * Real.logb 2 (Real.logb 2 G.n) ^ 2) := e
      _ = C * G.n * Real.logb 2 (Real.logb 2 G.n) ^ 2 := by ring
  · intro r hr c' hc'
    have h0 : ((scopeF G r c').length : ℝ) ≤ (tScope G r c').length := by
      exact_mod_cast List.length_filterMap_le _ _
    refine h0.trans ((ha₂ G hwf hp r (List.mem_toFinset.1 hr) c' hc').trans ?_)
    have hW : (0 : ℝ) ≤ (G.n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have e := F7_scale a₂ A c₀ C ((G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (G.n + 4) ^ 2)
      ((G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 G.n ^ 2) (by positivity) (by positivity) hA2
      (by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hAr G.n hn3).2.2 hW)
      hCA hA0
    calc a₂ * (G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (G.n + 4) ^ 2
        = a₂ * ((G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (G.n + 4) ^ 2) := by ring
      _ ≤ C * ((G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 G.n ^ 2) := e
      _ = C * (G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 G.n ^ 2 := by ring
  · intro r _ x
    have e : ((List.range (tZ G.n)).filter fun c' => decide (x ∈ scopeF G r c')) =
        (List.range (tZ G.n)).filter fun h => decide (x.val ∈ tScope G r h) :=
      List.filter_congr fun h _ => by rw [decide_eq_decide, F7_mem_scopeF]
    rw [e]
    exact (tScope_two G r x.val).trans (by norm_num)
  · intro r _ h hh ℓ _
    refine ⟨h, hh, fun p _ x hx => ?_⟩
    rw [F7_mem_scopeF]
    unfold blkF at hx
    split_ifs at hx with hb
    · rw [Finset.mem_filter] at hx
      unfold tScope
      rw [List.mem_flatMap]
      refine ⟨(ℓ, p, h), List.mem_filter.2 ⟨hb, by simp⟩, List.mem_map.2 ⟨x.val - bOff G r (ℓ, p, h),
        List.mem_range.2 (by omega), by omega⟩⟩
    · exact absurd hx (Finset.notMem_empty x)

end RingCSP.Steps
