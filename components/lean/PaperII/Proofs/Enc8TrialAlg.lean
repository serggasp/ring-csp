/-
Paper II, Appendix A, Part G, `enc:trial-sum` (support): steps (1), (3) and (4) of the proof.
The trial count `C(𝒮)` is, modulo `2^{H_𝔟+1}`, the sum over the indices `(𝔯, 𝓜, (Y_k), (t_𝔭))`
(mark sets of size `k_*`, the trial cap (K2), locally consistent transcripts) of the parity
coefficient times the product of the prefix-test indicators.
-/
import PaperII.Proofs.Enc8TrialCase
import PaperII.Proofs.Enc8Parity
import PaperII.Proofs.Enc8PotEmbed

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Trial

open PaperII.Batch8.G Finset PaperII.Batch6

open Classical

variable {K : KeyData} {P : GParams} {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)}

/-- The `{0,1}`-valued error bit as an integer. -/
noncomputable def zz (b : ExtBranch K) (r : ORec K P) (p : Ps K) : ℤ := if ZFail b r p then 1 else 0

/-- `T_1`: the sum over the indices of the parity coefficient times the prefix indicators. -/
noncomputable def T1 (ctr : ℕ) (b : ExtBranch K) (S : List (Row K)) : ℤ :=
  ∑ i ∈ idxs P ctr b S, cY i.1.2.2 *
    ∏ p ∈ i.req, (if PrefixOK b i.1.1 p (obsOf P K (i.2 p)) then (1 : ℤ) else 0)

lemma list_prod_boole {α : Type} (S : List α) (Q : α → Prop) :
    (S.map fun x => if Q x then (1 : ℤ) else 0).prod = if ∀ x ∈ S, Q x then 1 else 0 := by
  induction S with
  | nil => simp
  | cons a S ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases ha : Q a <;> simp [ha]

lemma passes_iff (r : ORec K P) (ς : Row K) :
    Passes b r ς ↔ Even ((ς.filter fun p => decide (ZFail b r p) = true).card) := by
  unfold Passes zbit
  rw [Finset.sum_boole]
  simp

lemma prod_zz (r : ORec K P) (A : Finset (Ps K)) :
    ∏ p ∈ A, zz b r p = if ∀ p ∈ A, ZFail b r p then 1 else 0 := by
  by_cases h : ∀ p ∈ A, ZFail b r p
  · rw [if_pos h]; exact prod_eq_one fun p hp => by simp [zz, h p hp]
  · rw [if_neg h]; push Not at h
    obtain ⟨p, hp, hn⟩ := h
    exact prod_eq_zero hp (by simp [zz, hn])

/-- Step (1): `binom(|z(𝔯)|, k_*) = Σ_{|𝓜| = k_*} Π_{𝔭∈𝓜} z_𝔭(𝔯)`. -/
lemma choose_eq_sum (r : ORec K P) :
    ((zcount b r).choose P.kstar : ℤ) =
      ∑ M ∈ (G0 P b).powersetCard P.kstar, ∏ p ∈ M, zz b r p := by
  simp only [prod_zz]
  rw [← Finset.natCast_card_filter]
  congr 1
  unfold zcount
  rw [← card_powersetCard]
  congr 1
  ext M
  simp only [mem_filter, mem_powersetCard, subset_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun p hp => (h1 hp).1, h2⟩, fun p hp => (h1 hp).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun p hp => ⟨h1 hp, h3 p hp⟩, h2⟩

lemma prod_zz_union {n : ℕ} (r : ORec K P) (M : Finset (Ps K)) (Y : Fin n → Finset (Ps K)) :
    (∏ k, ∏ p ∈ Y k, zz b r p) * ∏ p ∈ M, zz b r p = ∏ p ∈ reqOf M Y, zz b r p := by
  have hY : (∏ k, ∏ p ∈ Y k, zz b r p) = if ∀ k, ∀ p ∈ Y k, ZFail b r p then 1 else 0 := by
    by_cases h : ∀ k, ∀ p ∈ Y k, ZFail b r p
    · rw [if_pos h]; exact prod_eq_one fun k _ => by rw [prod_zz, if_pos (h k)]
    · rw [if_neg h]; push Not at h
      obtain ⟨k, p, hp, hn⟩ := h
      exact prod_eq_zero (mem_univ k) (by rw [prod_zz, if_neg]; push Not; exact ⟨p, hp, hn⟩)
  rw [hY, prod_zz, prod_zz]
  unfold reqOf
  have hiff : ((∀ k, ∀ p ∈ Y k, ZFail b r p) ∧ ∀ p ∈ M, ZFail b r p) ↔
      ∀ p ∈ M ∪ univ.biUnion Y, ZFail b r p := by
    constructor
    · rintro ⟨h1, h2⟩ p hp
      rcases mem_union.1 hp with hp | hp
      · exact h2 p hp
      · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hp; exact h1 k p hk
    · intro h
      exact ⟨fun k p hp => h p (mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ _, hp⟩)),
        fun p hp => h p (mem_union_left _ hp)⟩
  by_cases h : ∀ p ∈ M ∪ univ.biUnion Y, ZFail b r p
  · rw [if_pos h, if_pos (hiff.2 h).1, if_pos (hiff.2 h).2, one_mul]
  · rw [if_neg h]
    rcases not_and_or.1 (mt hiff.1 h) with h' | h'
    · rw [if_neg h', zero_mul]
    · rw [if_neg h', mul_zero]

/-- The row indicator of a record, expanded (`enc:parity`). -/
lemma rows_expand (r : ORec K P) :
    (if ∀ ς ∈ S, Passes b r ς then (1 : ℤ) else 0) =
      ∑ Y ∈ Fintype.piFinset (fun k : Fin S.length => (S.get k).powerset),
        cY Y * ∏ k, ∏ p ∈ Y k, zz b r p := by
  have h1 : (if ∀ ς ∈ S, Passes b r ς then (1 : ℤ) else 0) =
      ∏ k : Fin S.length, (if Passes b r (S.get k) then (1 : ℤ) else 0) := by
    by_cases h : ∀ ς ∈ S, Passes b r ς
    · rw [if_pos h]; exact (prod_eq_one fun k _ => by rw [if_pos (h _ (List.get_mem S k))]).symm
    · rw [if_neg h]; push Not at h
      obtain ⟨ς, hς, hn⟩ := h
      obtain ⟨k, rfl⟩ := List.get_of_mem hς
      exact (prod_eq_zero (mem_univ k) (by rw [if_neg hn])).symm
  rw [h1]
  have h2 : ∀ k : Fin S.length, (if Passes b r (S.get k) then (1 : ℤ) else 0) =
      ∑ Y ∈ (S.get k).powerset, parC Y.card * ∏ p ∈ Y, zz b r p := by
    intro k
    have := Enc8Parity.parity_row_parC (fun p => decide (ZFail b r p)) (S.get k)
    have e : (if Passes b r (S.get k) then (1 : ℤ) else 0) =
        (if Even (((S.get k).filter fun p => decide (ZFail b r p) = true).card) then 1 else 0) := by
      by_cases h : Passes b r (S.get k)
      · rw [if_pos h, if_pos ((passes_iff r _).1 h)]
      · rw [if_neg h, if_neg (mt (passes_iff r _).2 h)]
    rw [e, this]
    refine Finset.sum_congr rfl fun Y _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [zz]
  rw [Finset.prod_congr rfl fun k _ => h2 k, prod_univ_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.prod_mul_distrib, cY]

/-- Product of sums over transcripts, as a sum over tuples of transcripts. -/
lemma prod_sum_tuples (A : Finset (Ps K)) (V : Ps K → Finset (List TItem))
    (g : Ps K → List TItem → ℤ) :
    ∏ p ∈ A, ∑ t ∈ V p, g p t = ∑ T ∈ Fintype.piFinset (fun p => if p ∈ A then V p else {[]}),
      ∏ p ∈ A, g p (T p) := by
  have h1 : ∏ p ∈ A, ∑ t ∈ V p, g p t = ∏ p, ∑ t ∈ (if p ∈ A then V p else {[]}),
      (if p ∈ A then g p t else 1) := by
    rw [← Finset.prod_subset (subset_univ A)]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [if_pos hp]; exact Finset.sum_congr rfl fun t _ => by rw [if_pos hp]
    · intro p _ hp
      rw [if_neg hp, sum_singleton, if_neg hp]
  rw [h1, prod_univ_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.prod_ite_mem, univ_inter]

/-- `z_𝔭(𝔯)` is the number of locally consistent transcripts whose prefix tests hold. -/
lemma zz_eq (hK : K.Good) (hP : P.Pos) (hTr : TrBound K P ctr) (hb : b ∈ extBranches K P)
    {r : ORec K P} (hr : r ∈ recs (P := P) b) {p : Ps K} (hp : p ∈ G0 P b) :
    zz b r p = ∑ t ∈ Vr ctr b r p, (if PrefixOK b r p (obsOf P K t) then (1 : ℤ) else 0) := by
  have h := Enc8Transcript.count_eq hK hP hb hp hr
  have hset : {t : List TItem | ∃ obs bits, replay P K (checkProg P) t = some (obs, bits) ∧
      LocCons b r p obs ∧ PrefixOK b r p obs} =
      ↑((Vr ctr b r p).filter fun t => PrefixOK b r p (obsOf P K t)) := by
    ext t
    simp only [Set.mem_setOf_eq, coe_filter, mem_Vr hTr]
    constructor
    · rintro ⟨obs, bits, h1, h2, h3⟩
      exact ⟨⟨obs, bits, h1, h2⟩, by rwa [obsOf_eq h1]⟩
    · rintro ⟨⟨obs, bits, h1, h2⟩, h3⟩
      exact ⟨obs, bits, h1, h2, by rwa [obsOf_eq h1] at h3⟩
  rw [hset, Set.encard_coe_eq_coe_finsetCard] at h
  have h' : ((Vr ctr b r p).filter fun t => PrefixOK b r p (obsOf P K t)).card = zbit b r p := by
    exact_mod_cast h
  rw [← Finset.natCast_card_filter, h']
  unfold zz zbit
  split_ifs <;> simp

/-- **Steps (1), (3), (4)**: `C(𝒮) ≡ T_1 (mod 2^{H_𝔟+1})`. -/
theorem trial_expand (hK : K.Good) (hP : P.Pos) (hTr : TrBound K P ctr) (hb : b ∈ extBranches K P)
    (hS : RowHyp (P := P) b S) :
    ∃ m : ℤ, (trialCount (P := P) b S : ℤ) = T1 (P := P) ctr b S + 2 ^ (Hb (P := P) b + 1) * m := by
  -- the expansion over records, mark sets and all choices `(Y_k)`
  have e1 : (trialCount (P := P) b S : ℤ) = ∑ r ∈ recs (P := P) b,
      ∑ M ∈ (G0 P b).powersetCard P.kstar,
        ∑ Y ∈ Fintype.piFinset (fun k : Fin S.length => (S.get k).powerset),
          cY Y * ∏ p ∈ reqOf M Y, zz b r p := by
    unfold trialCount
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := rows_expand (S := S) (b := b) r
    rw [← mul_one (if ∀ ς ∈ S, Passes b r ς then _ else _)] at this
    calc (if ∀ ς ∈ S, Passes b r ς then (((zcount b r).choose P.kstar : ℕ) : ℤ) else 0)
        = (if ∀ ς ∈ S, Passes b r ς then (1 : ℤ) else 0) * ((zcount b r).choose P.kstar : ℤ) := by
          split_ifs <;> simp
      _ = _ := by
          rw [rows_expand, choose_eq_sum, Finset.sum_mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun Y _ => ?_
          rw [mul_assoc, prod_zz_union]
  -- the discarded choices give a multiple of `2^{H_𝔟+1}`
  set D := ∑ r ∈ recs (P := P) b, ∑ M ∈ (G0 P b).powersetCard P.kstar,
    ∑ Y ∈ (Fintype.piFinset (fun k : Fin S.length => (S.get k).powerset)).filter
      (fun Y => ¬ ∑ k, (Y k).card ≤ Hb (P := P) b + S.length), cY Y * ∏ p ∈ reqOf M Y, zz b r p
  have hD : (2 : ℤ) ^ (Hb (P := P) b + 1) ∣ D := by
    refine dvd_sum fun r _ => dvd_sum fun M _ => dvd_sum fun Y hY => ?_
    rw [mem_filter] at hY
    have h1 := ((PaperII.Batch8.G.parityM (Ps K) (fun _ => false)).2 S).2 Y
    have hle : S.length ≤ ∑ k, (Y k).card := by omega
    exact dvd_mul_of_dvd_left ((pow_dvd_pow 2 (by omega)).trans (h1.2 hle)) _
  obtain ⟨m, hm⟩ := hD
  refine ⟨m, ?_⟩
  rw [← hm, e1]
  have e2 : ∀ r ∈ recs (P := P) b, ∀ M ∈ (G0 P b).powersetCard P.kstar,
      ∑ Y ∈ Fintype.piFinset (fun k : Fin S.length => (S.get k).powerset),
        cY Y * ∏ p ∈ reqOf M Y, zz b r p =
      (∑ Y ∈ Ysel P b S, ∑ T ∈ TR ctr b S r M Y, cY Y *
        ∏ p ∈ reqOf M Y, (if PrefixOK b r p (obsOf P K (T p)) then (1 : ℤ) else 0)) +
      ∑ Y ∈ (Fintype.piFinset (fun k : Fin S.length => (S.get k).powerset)).filter
        (fun Y => ¬ ∑ k, (Y k).card ≤ Hb (P := P) b + S.length), cY Y * ∏ p ∈ reqOf M Y, zz b r p := by
    intro r hr M hM
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun Y => ∑ k, (Y k).card ≤ Hb (P := P) b + S.length)]
    congr 1
    refine Finset.sum_congr rfl fun Y hY => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hsub : reqOf M Y ⊆ G0 P b := by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      · exact (mem_powersetCard.1 hM).1 hp
      · obtain ⟨k, -, hk⟩ := mem_biUnion.1 hp
        simp only [Ysel, mem_filter, Fintype.mem_piFinset, mem_powerset] at hY
        exact (hS.2.1 _ (List.get_mem S k)).1 (hY.1 k hk)
    rw [Finset.prod_congr rfl fun p hp => zz_eq hK hP hTr hb hr (hsub hp), prod_sum_tuples]
    rfl
  rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun M hM => e2 r hr M hM]
  simp only [Finset.sum_add_distrib]
  congr 1
  unfold T1 idxs
  rw [Finset.sum_sigma, Finset.sum_product, Finset.sum_congr rfl fun r _ => Finset.sum_product _ _ _]
  rfl

end PaperII.Batch8.G.Enc8Trial

#print axioms PaperII.Batch8.G.Enc8Trial.trial_expand
