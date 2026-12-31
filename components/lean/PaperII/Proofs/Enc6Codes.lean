/-
Proof of `enc:codes` (Paper II, Appendix A): `EncCodesM`. Does not depend on `TandonHyp`.

The field `𝔽_{ρ'}` of the codes is `𝔽_2[X]/(irr d)`, `d = ρ' + λ_w`; it is isomorphic to
`GaloisField 2 d`, the field of `Truncation.eta`, and the codes of a branch enumerate the pairs
`(ξ, ζ)` of field elements through the coefficient bits of their reduced representatives.
-/
import PaperII.Spec.Batch6
import PaperII.Proofs.Truncation

namespace PaperII.Batch6.CodesProof

open PaperII.Batch1 PaperII.Batch6 Polynomial Truncation

open Classical

/-! ### Polynomials from bits -/

lemma coeff_polyOfNat (k i : ℕ) :
    (Codes.polyOfNat k).coeff i = if k.testBit i then 1 else 0 := by
  unfold Codes.polyOfNat
  rw [finsetSum_coeff]
  by_cases hi : i < Nat.size k
  · rw [Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro j _ hji
      split_ifs <;> simp [coeff_X_pow, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero]
    · have : k.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega : k.size ≤ i))
      simp [this]
    · intro j hj
      have : j ≠ i := by rw [Finset.mem_range] at hj; omega
      split_ifs <;> simp [coeff_X_pow, Ne.symm this]

lemma coeff_polyOfBits (l : List Bool) (i : ℕ) :
    (Codes.polyOfBits l).coeff i = if h : i < l.length then (if l.get ⟨i, h⟩ then 1 else 0) else 0 := by
  unfold Codes.polyOfBits
  rw [finsetSum_coeff]
  by_cases hi : i < l.length
  · rw [dif_pos hi, Finset.sum_eq_single ⟨i, hi⟩]
    · split_ifs <;> simp
    · intro j _ hji
      have : (j : ℕ) ≠ i := fun h => hji (Fin.ext h)
      split_ifs <;> simp [coeff_X_pow, Ne.symm this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hi, Finset.sum_eq_zero]
    intro j _
    have : (j : ℕ) ≠ i := by have := j.2; omega
    split_ifs <;> simp [coeff_X_pow, Ne.symm this]

lemma degree_polyOfBits_lt (l : List Bool) : (Codes.polyOfBits l).degree < l.length := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_polyOfBits, dif_neg (by omega)]

lemma polyOfBits_inj {l l' : List Bool} (hl : l.length = l'.length)
    (h : Codes.polyOfBits l = Codes.polyOfBits l') : l = l' := by
  apply List.ext_get hl
  intro i h1 h2
  have := congrArg (fun P => P.coeff i) h
  simp only [coeff_polyOfBits, dif_pos h1, dif_pos h2] at this
  revert this
  cases l.get ⟨i, h1⟩ <;> cases l'.get ⟨i, h2⟩ <;> simp

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma polyOfBits_surj (d : ℕ) (P : (ZMod 2)[X]) (hP : P.degree < d) :
    ∃ l ∈ Codes.words d, Codes.polyOfBits l = P := by
  refine ⟨List.ofFn fun i : Fin d => decide (P.coeff i = 1), ?_, ?_⟩
  · unfold Codes.words; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · ext i
    rw [coeff_polyOfBits]
    by_cases h : i < d
    · rw [dif_pos (by simpa using h)]
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rcases zmod2_cases (P.coeff i) with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    · rw [dif_neg (by simpa using h)]
      exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hP (by exact_mod_cast (by omega : d ≤ i)))).symm

/-! ### The defining polynomials -/

lemma polyOfNat_deg (k d : ℕ) (h1 : 2 ^ d ≤ k) (h2 : k < 2 ^ (d + 1)) :
    (Codes.polyOfNat k).natDegree = d ∧ (Codes.polyOfNat k).Monic := by
  have htop : k.testBit d = true := by
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 ^ d + r := ⟨k - 2 ^ d, by omega⟩
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt (by rw [pow_succ] at h2; omega)]
    rfl
  have hhi : ∀ i, d < i → k.testBit i = false := fun i hi =>
    Nat.testBit_eq_false_of_lt (h2.trans_le (Nat.pow_le_pow_right (by norm_num) hi))
  have hdeg : (Codes.polyOfNat k).natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_polyOfNat, hhi i (by exact_mod_cast hi)]
      rfl
    · rw [coeff_polyOfNat, htop]; simp
  refine ⟨hdeg, ?_⟩
  unfold Polynomial.Monic Polynomial.leadingCoeff
  rw [hdeg, coeff_polyOfNat, htop]; rfl

lemma exists_irr (d : ℕ) (hd : 1 ≤ d) :
    ∃ k, 2 ^ d ≤ k ∧ k < 2 ^ (d + 1) ∧ Irreducible (Codes.polyOfNat k) := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 d)
  have hint : IsIntegral (ZMod 2) α := IsIntegral.of_finite (ZMod 2) α
  set P := minpoly (ZMod 2) α
  have hirr : Irreducible P := minpoly.irreducible hint
  have hmon : P.Monic := minpoly.monic hint
  have hdeg : P.natDegree = d := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
      GaloisField.finrank 2 hd0]
  let k := Nat.ofBits fun i : Fin (d + 1) => decide (P.coeff i = 1)
  have hk : Codes.polyOfNat k = P := by
    ext i
    rw [coeff_polyOfNat]
    by_cases hi : i < d + 1
    · rw [Nat.testBit_ofBits_lt _ _ hi]
      rcases zmod2_cases (P.coeff i) with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    · rw [Nat.testBit_ofBits_ge _ _ (by omega)]
      simp only [Bool.false_eq_true, ite_false]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have htop : k.testBit d = true := by
    rw [Nat.testBit_ofBits_lt _ _ (by omega)]
    have : P.coeff d = 1 := by rw [← hdeg]; exact hmon
    simp [this]
  exact ⟨k, Nat.ge_two_pow_of_testBit htop, Nat.ofBits_lt_two_pow _, hk ▸ hirr⟩

lemma irr_spec (d : ℕ) (hd : 1 ≤ d) :
    Irreducible (Codes.irr d) ∧ (Codes.irr d).natDegree = d ∧ (Codes.irr d).Monic := by
  obtain ⟨k, hk⟩ := exists_irr d hd
  have hmem : Codes.irrIdx d ∈ {k | 2 ^ d ≤ k ∧ k < 2 ^ (d + 1) ∧ Irreducible (Codes.polyOfNat k)} :=
    Nat.sInf_mem ⟨k, hk⟩
  obtain ⟨h1, h2, h3⟩ := hmem
  exact ⟨h3, (polyOfNat_deg _ d h1 h2).1, (polyOfNat_deg _ d h1 h2).2⟩

lemma mem_words_iff (k : ℕ) (l : List Bool) : l ∈ Codes.words k ↔ l.length = k := by
  unfold Codes.words
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl; exact ⟨fun i => l.get i, List.ofFn_get l⟩

lemma ringHom_wordPoly {K L : Type} [Field K] [Field L] (e : K →+* L) {w : ℕ} (x : Fin w → Bool)
    (ξ : K) : e (Truncation.wordPoly x ξ) = Truncation.wordPoly x (e ξ) := by
  unfold Truncation.wordPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow]
  split_ifs <;> simp

lemma card_words (k : ℕ) : (Codes.words k).card = 2 ^ k := by
  unfold Codes.words
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

/-! ### Counting the checks in the field `𝔽_2[X]/(irr d)` -/

section Count

variable (d : ℕ) (hd : 1 ≤ d)

/-- The check of a summand of `2d` bits against an operand. -/
def chk {w : ℕ} (x : Fin w → Bool) (s : List Bool) : Prop :=
  Codes.wordPolyP x (Codes.polyOfBits (s.take d)) %ₘ Codes.irr d = Codes.polyOfBits (s.drop d)

include hd

lemma mod_eq_iff (A Q : (ZMod 2)[X]) (hQ : Q.degree < d) :
    A %ₘ Codes.irr d = Q ↔ AdjoinRoot.mk (Codes.irr d) A = AdjoinRoot.mk (Codes.irr d) Q := by
  obtain ⟨_, hdeg, hmon⟩ := irr_spec d hd
  have hQ' : Q.degree < (Codes.irr d).degree := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; exact hQ
  constructor
  · intro h
    rw [← h, AdjoinRoot.mk_eq_mk]
    have := Polynomial.modByMonic_add_div A (Codes.irr d)
    exact ⟨A /ₘ Codes.irr d, by linear_combination -this⟩
  · intro h
    have := congrArg (AdjoinRoot.modByMonicHom hmon) h
    rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk,
      (Polynomial.modByMonic_eq_self_iff hmon).mpr hQ'] at this
    exact this

omit hd in
lemma mk_wordPolyP [Fact (Irreducible (Codes.irr d))] {w : ℕ} (x : Fin w → Bool) (P : (ZMod 2)[X]) :
    AdjoinRoot.mk (Codes.irr d) (Codes.wordPolyP x P) =
      Truncation.wordPoly (F := AdjoinRoot (Codes.irr d)) x (AdjoinRoot.mk (Codes.irr d) P) := by
  unfold Codes.wordPolyP Truncation.wordPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow]
  split_ifs <;> simp

lemma card_K [Fact (Irreducible (Codes.irr d))] : Nat.card (AdjoinRoot (Codes.irr d)) = 2 ^ d := by
  obtain ⟨_, hdeg, hmon⟩ := irr_spec d hd
  have : Module.Finite (ZMod 2) (AdjoinRoot (Codes.irr d)) :=
    (AdjoinRoot.powerBasis hmon.ne_zero).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), PowerBasis.finrank (AdjoinRoot.powerBasis hmon.ne_zero),
    AdjoinRoot.powerBasis_dim, hdeg, Nat.card_zmod]

lemma take_drop_bits (s : List Bool) (hs : s ∈ Codes.words (2 * d)) :
    (s.take d).length = d ∧ (s.drop d).length = d := by
  rw [mem_words_iff] at hs
  simp [hs]; omega

/-- The pair of field elements coded by a summand of `2d` bits. -/
noncomputable def phi (s : List Bool) : AdjoinRoot (Codes.irr d) × AdjoinRoot (Codes.irr d) :=
  (AdjoinRoot.mk _ (Codes.polyOfBits (s.take d)), AdjoinRoot.mk _ (Codes.polyOfBits (s.drop d)))

lemma chk_iff [Fact (Irreducible (Codes.irr d))] {w : ℕ} (x : Fin w → Bool) (s : List Bool)
    (hs : s ∈ Codes.words (2 * d)) :
    chk d x s ↔ Truncation.wordPoly x (phi d s).1 = (phi d s).2 := by
  unfold chk phi
  rw [mod_eq_iff d hd _ _ (by
    have := degree_polyOfBits_lt (s.drop d); rwa [(take_drop_bits d hd s hs).2] at this),
    mk_wordPolyP d]

lemma mk_inj_of_deg [Fact (Irreducible (Codes.irr d))] {P Q : (ZMod 2)[X]} (hP : P.degree < d)
    (hQ : Q.degree < d) (h : AdjoinRoot.mk (Codes.irr d) P = AdjoinRoot.mk (Codes.irr d) Q) : P = Q := by
  obtain ⟨_, hdeg, hmon⟩ := irr_spec d hd
  have hlt : ∀ R : (ZMod 2)[X], R.degree < d → R.degree < (Codes.irr d).degree := by
    intro R hR; rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; exact hR
  have := congrArg (AdjoinRoot.modByMonicHom hmon) h
  rwa [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff hmon).mpr (hlt P hP),
    (Polynomial.modByMonic_eq_self_iff hmon).mpr (hlt Q hQ)] at this

lemma count_K [Fact (Irreducible (Codes.irr d))] {w : ℕ} (x x' : Fin w → Bool) :
    ((Codes.words (2 * d)).filter fun s => chk d x s ∧ chk d x' s).card =
      Nat.card {p : AdjoinRoot (Codes.irr d) × AdjoinRoot (Codes.irr d) //
        Truncation.wordPoly x p.1 = p.2 ∧ Truncation.wordPoly x' p.1 = p.2} := by
  obtain ⟨_, hdeg, hmon⟩ := irr_spec d hd
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_eq_of_bijective (fun s => ⟨phi d s.1, by
    obtain ⟨s, hs⟩ := s
    rw [Finset.mem_filter] at hs
    exact ⟨(chk_iff d hd x s hs.1).mp hs.2.1, (chk_iff d hd x' s hs.1).mp hs.2.2⟩⟩)
  constructor
  · rintro ⟨s, hs⟩ ⟨s', hs'⟩ h
    simp only [Subtype.mk.injEq] at h
    rw [Finset.mem_filter] at hs hs'
    have l1 := take_drop_bits d hd s hs.1
    have l2 := take_drop_bits d hd s' hs'.1
    unfold phi at h
    simp only [Prod.mk.injEq] at h
    have e1 := polyOfBits_inj (l1.1.trans l2.1.symm) (mk_inj_of_deg d hd
      (by have := degree_polyOfBits_lt (s.take d); rwa [l1.1] at this)
      (by have := degree_polyOfBits_lt (s'.take d); rwa [l2.1] at this) h.1)
    have e2 := polyOfBits_inj (l1.2.trans l2.2.symm) (mk_inj_of_deg d hd
      (by have := degree_polyOfBits_lt (s.drop d); rwa [l1.2] at this)
      (by have := degree_polyOfBits_lt (s'.drop d); rwa [l2.2] at this) h.2)
    apply Subtype.ext
    show s = s'
    rw [← List.take_append_drop d s, ← List.take_append_drop d s', e1, e2]
  · rintro ⟨⟨ξ, ζ⟩, hp⟩
    have hlt : ∀ R : AdjoinRoot (Codes.irr d), (AdjoinRoot.modByMonicHom hmon R).degree < d := by
      intro R
      obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective R
      rw [AdjoinRoot.modByMonicHom_mk]
      have := Polynomial.degree_modByMonic_lt P hmon
      rwa [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this
    obtain ⟨l1, hl1, e1⟩ := polyOfBits_surj d _ (hlt ξ)
    obtain ⟨l2, hl2, e2⟩ := polyOfBits_surj d _ (hlt ζ)
    rw [mem_words_iff] at hl1 hl2
    have hs : l1 ++ l2 ∈ Codes.words (2 * d) := by
      rw [mem_words_iff, List.length_append, hl1, hl2]; ring
    have ht : (l1 ++ l2).take d = l1 := by rw [List.take_append_of_le_length (by omega)]; simp [hl1]
    have hdr : (l1 ++ l2).drop d = l2 := by
      rw [List.drop_append_of_le_length (by omega)]; simp [hl1]
    have hphi : phi d (l1 ++ l2) = (ξ, ζ) := by
      unfold phi
      rw [ht, hdr, e1, e2, AdjoinRoot.mk_leftInverse hmon, AdjoinRoot.mk_leftInverse hmon]
    refine ⟨⟨l1 ++ l2, Finset.mem_filter.mpr ⟨hs, ?_, ?_⟩⟩, ?_⟩
    · rw [chk_iff d hd x _ hs, hphi]; exact hp.1
    · rw [chk_iff d hd x' _ hs, hphi]; exact hp.2
    · exact Subtype.ext hphi

lemma count_G {w : ℕ} (x x' : Fin w → Bool) :
    ((Codes.words (2 * d)).filter fun s => chk d x s ∧ chk d x' s).card =
      Nat.card {p : GaloisField 2 d × GaloisField 2 d //
        Truncation.wordPoly x p.1 = p.2 ∧ Truncation.wordPoly x' p.1 = p.2} := by
  have : Fact (Irreducible (Codes.irr d)) := ⟨(irr_spec d hd).1⟩
  rw [count_K d hd]
  let e := GaloisField.algEquivGaloisField 2 d (card_K d hd)
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) fun p => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, AlgEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  have h1 := ringHom_wordPoly (e : AdjoinRoot (Codes.irr d) →+* GaloisField 2 d) x p.1
  have h2 := ringHom_wordPoly (e : AdjoinRoot (Codes.irr d) →+* GaloisField 2 d) x' p.1
  simp only [RingHom.coe_coe] at h1 h2
  rw [← h1, ← h2, e.injective.eq_iff, e.injective.eq_iff]

end Count

/-! ### The codes of a branch -/

lemma eta_count (w r : ℕ) (hw : 1 ≤ w) (hr : 1 ≤ r) (hrw : r < w) (x x' : Fin w → Bool) :
    Truncation.eta w x x' r =
      (((Codes.words (2 * (r + Codes.lamW w))).filter fun s =>
        chk (r + Codes.lamW w) x s ∧ chk (r + Codes.lamW w) x' s).card : ℚ) /
        2 ^ (r + Codes.lamW w) := by
  have hlam : 1 ≤ Codes.lamW w := by
    unfold Codes.lamW
    exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  unfold Truncation.eta
  rw [if_neg (by omega), if_neg (by omega), count_G _ (by omega)]
  have : fieldDeg w r = r + Codes.lamW w := rfl
  rw [TruncationProof.card_galois w r hr, Nat.cast_pow, Nat.cast_ofNat, this]

/-- The sum over the summands of one branch with `ρ' = r`. -/
lemma branch_sum (w ρ : ℕ) (b : Bool) (hw : 1 ≤ w) (x x' : Fin w → Bool)
    (hr1 : 1 ≤ (⟨ρ, b, []⟩ : Codes.Code).rho') (hr2 : (⟨ρ, b, []⟩ : Codes.Code).rho' ≤ w) :
    ∑ s ∈ Codes.words (Codes.Code.sumLen w ⟨ρ, b, []⟩), (⟨ρ, b, s⟩ : Codes.Code).term w x x' =
      (if b then 1 else -1) * Truncation.eta w x x' (⟨ρ, b, []⟩ : Codes.Code).rho' := by
  set r := (⟨ρ, b, []⟩ : Codes.Code).rho' with hr
  have hrs : ∀ s, (⟨ρ, b, s⟩ : Codes.Code).rho' = r := fun s => rfl
  unfold Codes.Code.term Codes.Code.coef Codes.Code.check
  simp only [hrs]
  by_cases hrw : r < w
  · have hlen : Codes.Code.sumLen w ⟨ρ, b, []⟩ = 2 * (r + Codes.lamW w) := by
      unfold Codes.Code.sumLen; rw [← hr, if_pos hrw]
    rw [hlen, eta_count w r hw hr1 hrw]
    simp only [if_pos hrw]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => chk (r + Codes.lamW w) x s ∧
      chk (r + Codes.lamW w) x' s)]
    rw [Finset.sum_eq_zero (s := Finset.filter (fun s => ¬ _) _) (by
      intro s hs
      rw [Finset.mem_filter, not_and_or] at hs
      unfold chk at hs
      rcases hs.2 with h | h <;> simp [h])]
    rw [add_zero, Finset.sum_congr rfl (g := fun _ => (if b then (1 : ℚ) else -1) *
      (1 / 2 ^ (r + Codes.lamW w))) (by
      intro s hs
      rw [Finset.mem_filter] at hs
      unfold chk at hs
      simp [hs.2.1, hs.2.2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  · have hrw' : r = w := by omega
    have hlen : Codes.Code.sumLen w ⟨ρ, b, []⟩ = w := by
      unfold Codes.Code.sumLen; rw [← hr, if_neg hrw]
    rw [hlen]
    simp only [if_neg hrw, mul_one]
    unfold Truncation.eta
    rw [if_neg (show r ≠ 0 by omega), if_pos (show w ≤ r by omega)]
    by_cases hxx : x = x'
    · subst hxx
      rw [Finset.sum_eq_single (List.ofFn x)]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ x)) h
    · rw [Finset.sum_eq_zero]
      · simp [hxx]
      · intro s _
        by_cases h1 : s = List.ofFn x
        · have : ¬ s = List.ofFn x' := by
            rw [h1]; intro h; exact hxx (List.ofFn_injective h)
          simp [this]
        · simp [h1]

/-! ### The statement -/

lemma mem_codesOf (w ρ : ℕ) (κ : Codes.Code) :
    κ ∈ Codes.codesOf w ρ ↔ ∃ b : Bool, (b = true ∨ 2 ≤ ρ) ∧
      ∃ s ∈ Codes.words (Codes.Code.sumLen w ⟨ρ, b, []⟩), κ = ⟨ρ, b, s⟩ := by
  unfold Codes.codesOf
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨_, hb⟩, s, hs, rfl⟩; exact ⟨b, hb, s, hs, rfl⟩
  · rintro ⟨b, hb, s, hs, rfl⟩
    exact ⟨b, ⟨by cases b <;> simp, hb⟩, s, hs, rfl⟩

lemma lam_pos (w : ℕ) (hw : 1 ≤ w) : 1 ≤ Codes.lamW w := by
  unfold Codes.lamW
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))

lemma clog_le_lam (w : ℕ) (hw : 1 ≤ w) : Nat.clog 2 (w + 1) ≤ Codes.lamW w :=
  Nat.clog_mono_right 2 (by omega)

lemma two_mul_le_pow (w : ℕ) (hw : 1 ≤ w) : 2 * w ≤ 2 ^ w := by
  induction w with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have := ih hk
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [pow_succ]; omega

lemma lam_le (w : ℕ) (hw : 1 ≤ w) : Codes.lamW w ≤ w :=
  Nat.clog_le_of_le_pow (two_mul_le_pow w hw)

lemma code_facts (w ρ : ℕ) (hw : 1 ≤ w) (h1 : 1 ≤ ρ) (h2 : ρ ≤ w) (κ : Codes.Code)
    (hκ : κ ∈ Codes.codesOf w ρ) :
    κ.Valid w ∧ κ.ρ = ρ ∧ κ.bits w ≤ 2 * ρ + 3 * Codes.lamW w + 1 ∧
      (κ.coef w).den ∣ 2 ^ (ρ + Codes.lamW w) := by
  obtain ⟨b, hb, s, hs, rfl⟩ := (mem_codesOf w ρ κ).mp hκ
  rw [mem_words_iff] at hs
  have hsl : Codes.Code.sumLen w ⟨ρ, b, s⟩ = Codes.Code.sumLen w ⟨ρ, b, []⟩ := rfl
  have hr : (⟨ρ, b, s⟩ : Codes.Code).rho' ≤ ρ := by
    unfold Codes.Code.rho'; dsimp only; split_ifs <;> omega
  have hcl := clog_le_lam w hw
  refine ⟨⟨h1, h2, fun h => by simp at h; subst h; simpa using hb, by rw [hsl, hs]⟩, rfl, ?_, ?_⟩
  · unfold Codes.Code.bits
    simp only
    rw [hs]
    unfold Codes.Code.sumLen
    split_ifs with h
    · have : (⟨ρ, b, []⟩ : Codes.Code).rho' ≤ ρ := hr
      omega
    · have : (⟨ρ, b, []⟩ : Codes.Code).rho' ≤ ρ := hr
      omega
  · unfold Codes.Code.coef
    split_ifs with hb' hr'
    · rw [one_mul, one_div, show (2 : ℚ) ^ ((⟨ρ, b, s⟩ : Codes.Code).rho' + Codes.lamW w) =
        ((2 ^ ((⟨ρ, b, s⟩ : Codes.Code).rho' + Codes.lamW w) : ℕ) : ℚ) by push_cast; rfl,
        Rat.inv_natCast_den_of_pos (by positivity)]
      exact Nat.pow_dvd_pow 2 (by omega)
    · simp
    · rw [neg_one_mul, Rat.den_neg_eq_den, one_div,
        show (2 : ℚ) ^ ((⟨ρ, b, s⟩ : Codes.Code).rho' + Codes.lamW w) =
        ((2 ^ ((⟨ρ, b, s⟩ : Codes.Code).rho' + Codes.lamW w) : ℕ) : ℚ) by push_cast; rfl,
        Rat.inv_natCast_den_of_pos (by positivity)]
      exact Nat.pow_dvd_pow 2 (by omega)
    · simp

theorem encCodesM : EncCodesM := by
  refine ⟨fun d hd => ⟨(irr_spec d hd).1, (irr_spec d hd).2.1⟩, ?_, ?_⟩
  · intro w ρ hw h1 h2
    refine ⟨?_, code_facts w ρ hw h1 h2, ?_, ?_⟩
    · intro x x'
      unfold Codes.codesOf
      rw [Finset.sum_biUnion]
      · simp only [Finset.sum_image (fun s _ s' _ (h : (⟨ρ, _, s⟩ : Codes.Code) = ⟨ρ, _, s'⟩) =>
          (Codes.Code.mk.inj h).2.2)]
        have hT := branch_sum w ρ true hw x x' (by simp [Codes.Code.rho']; omega)
          (by simp [Codes.Code.rho']; omega)
        unfold Truncation.delta
        simp only
        rcases Nat.lt_or_ge ρ 2 with hρ | hρ
        · have : ({true, false} : Finset Bool).filter (fun b => b = true ∨ 2 ≤ ρ) = {true} := by
            ext b; cases b <;> simp; omega
          rw [this, Finset.sum_singleton, hT]
          rw [show ρ - 1 = 0 by omega, TruncationProof.eta_zero]
          simp [Codes.Code.rho']
        · have : ({true, false} : Finset Bool).filter (fun b => b = true ∨ 2 ≤ ρ) = {true, false} := by
            ext b; cases b <;> simp; omega
          have hF := branch_sum w ρ false hw x x' (by simp [Codes.Code.rho']; omega)
            (by simp [Codes.Code.rho']; omega)
          rw [this, Finset.sum_pair (by decide), hT, hF]
          simp [Codes.Code.rho']
          ring
      · intro b _ b' _ hbb'
        rw [Function.onFun, Finset.disjoint_left]
        intro κ h h'
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨s', _, h''⟩ := Finset.mem_image.mp h'
        exact hbb' (Codes.Code.mk.inj h'').2.1.symm
    · have := lam_le w hw; omega
    · unfold Codes.codesOf
      refine (Finset.card_biUnion_le).trans ?_
      have : ∀ b ∈ ({true, false} : Finset Bool).filter (fun b => b = true ∨ 2 ≤ ρ),
          ((Codes.words (Codes.Code.sumLen w ⟨ρ, b, []⟩)).image fun s => (⟨ρ, b, s⟩ : Codes.Code)).card
            ≤ 2 ^ (2 * ρ + 2 * Codes.lamW w) := by
        intro b _
        refine Finset.card_image_le.trans ?_
        rw [card_words]
        apply Nat.pow_le_pow_right (by norm_num)
        unfold Codes.Code.sumLen Codes.Code.rho'
        dsimp only
        split_ifs <;> omega
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, smul_eq_mul, pow_succ, mul_comm]
      apply Nat.mul_le_mul_left
      exact (Finset.card_filter_le _ _).trans (by decide)
  · intro k ws ρs κs h
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨h1, h2, h3⟩ := h i
    have hw : 1 ≤ ws i := le_trans h1 h2
    have := (code_facts (ws i) (ρs i) hw h1 h2 (κs i) h3).2.2.1
    have := lam_le (ws i) hw
    omega

end PaperII.Batch6.CodesProof

#print axioms PaperII.Batch6.CodesProof.encCodesM
