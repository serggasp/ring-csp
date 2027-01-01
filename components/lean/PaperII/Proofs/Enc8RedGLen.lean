/-
Paper II, Appendix A, proof of `enc:reduction` (Part G): the description words of the reduction
of Part G have length polynomial in `Q = N_fix + μ' + 2` (hence in `n_0 + μ' + 1`): `codeDG_inst_len`.
-/
import PaperII.Proofs.Enc8RedGDec
import PaperII.Proofs.Enc7RedBounds
import PaperII.Proofs.Enc8ParamsG24

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8.G.Enc8RedG

open Finset PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.RedF
  PaperII.Batch8.G.RedG
open PaperII.Batch7.Proofs (Qp)
open PaperII.Batch7.Proofs.RedBounds (listCode_le gl_le cmb_add cmb_mul cmb_up cmb_const
  flatMap_len_const stNum_le)

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput}

/-! ### Powers of `ℓ` and `λ` against `Q` -/

lemma Ngen_le_Nfix : x.Ngen ≤ x.Nfix := by unfold RedInput.Ngen RedInput.Nfix; omega

lemma Qp_ge : x.Ngen + x.μ' + 2 ≤ Qp x := by
  have := Ngen_le_Nfix (x := x); unfold Qp; omega

lemma Qp_one : 1 ≤ Qp x := by unfold Qp; omega

lemma two_pow_ell : 2 ^ ell x.Ngen ≤ 2 * Qp x := by
  have h1 : 1 ≤ ell x.Ngen := Enc8Final.ell_pos' _
  have h2 : 2 ^ (ell x.Ngen).pred < x.Ngen + 2 := by
    show 2 ^ (Nat.clog 2 (x.Ngen + 2)).pred < x.Ngen + 2
    exact Nat.pow_pred_clog_lt_self 2 (by omega)
  have h3 : 2 ^ ell x.Ngen = 2 * 2 ^ (ell x.Ngen).pred := by
    have e : ell x.Ngen = (ell x.Ngen).pred + 1 := (Nat.succ_pred_eq_of_pos h1).symm
    conv_lhs => rw [e]
    rw [pow_succ]; ring
  have := Qp_ge (x := x); omega

lemma pow_ell (a : ℕ) : 2 ^ (a * ell x.Ngen) ≤ 2 ^ a * Qp x ^ a := by
  rw [mul_comm, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left two_pow_ell a

lemma pow_le_of_ell {e a : ℕ} (h : e ≤ a * ell x.Ngen) : 2 ^ e ≤ 2 ^ a * Qp x ^ a :=
  (Nat.pow_le_pow_right (by norm_num) h).trans (pow_ell a)

lemma Q_poly : Enc8PayloadG.Q B C x ≤ 2 ^ (16 * Enc8PayloadG.KB B C) *
    Qp x ^ (16 * Enc8PayloadG.KB B C) := by
  unfold Enc8PayloadG.Q
  apply pow_le_of_ell
  rw [Enc8PayloadG.params_lam]
  have := Enc8ParamsG.lam_cube_all x.Ngen
  calc Enc8PayloadG.KB B C * lam x.Ngen ^ 3 ≤ Enc8PayloadG.KB B C * (16 * ell x.Ngen) :=
        Nat.mul_le_mul_left _ this
    _ = _ := by ring

lemma Zs_poly {μ : ℕ} (hμ : μ ≤ x.μ') : Enc8ParamsG.Zs B C x μ ≤
    2 ^ (16 * Enc8PayloadG.KB B C) * Qp x ^ (16 * Enc8PayloadG.KB B C + 1) := by
  unfold Enc8ParamsG.Zs
  have h1 : x.Ngen + μ + 2 ≤ Qp x := by have := Qp_ge (x := x); omega
  calc (x.Ngen + μ + 2) * Enc8PayloadG.Q B C x ≤ Qp x * (2 ^ (16 * Enc8PayloadG.KB B C) *
        Qp x ^ (16 * Enc8PayloadG.KB B C)) := Nat.mul_le_mul h1 Q_poly
    _ = _ := by ring

lemma lam_le_Qp : lam x.Ngen ≤ Qp x := by
  have h1 := Enc8ParamsG.lam_le_ell x.Ngen
  have h2 : ell x.Ngen < 2 ^ ell x.Ngen := Nat.lt_two_pow_self
  have h3 := two_pow_ell (x := x)
  have h4 := Qp_one (x := x)
  -- `ℓ ≤ 2^ℓ / 2 ≤ Q` once `ℓ ≥ 1`
  have h5 : 2 * ell x.Ngen ≤ 2 ^ ell x.Ngen := by
    have := Enc8Final.ell_pos' x.Ngen
    exact Enc8Numbers.two_mul_le_two_pow _
  omega

lemma ell_le_Qp : ell x.Ngen ≤ Qp x := by
  have h5 : 2 * ell x.Ngen ≤ 2 ^ ell x.Ngen := Enc8Numbers.two_mul_le_two_pow _
  have := two_pow_ell (x := x); omega

lemma DG_eq : DG x C = (keyData x C).D := by unfold DG; rfl

lemma DG_le_ell (hC : 1 ≤ C) : DG x C ≤ (C + 2) * ell x.Ngen := by
  rw [DG_eq]; exact Batch7.Proofs.D_le (x := x) hC

lemma n_le_Qp : (keyData x C).n ≤ 2 * Qp x := by
  have hn : (keyData x C).n = 2 * x.I0.n0 + 1 := rfl
  have := Qp_ge (x := x); unfold RedInput.Ngen at this; omega

/-! ### The serialisation of an exterior branch -/

lemma mem_listsUpTo_length {α : Type} [Fintype α] [DecidableEq α] {L : ℕ} {l : List α}
    (h : l ∈ listsUpTo α L) : l.length ≤ L := by
  unfold listsUpTo at h
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and] at h
  obtain ⟨m, hm, f, rfl⟩ := h
  rw [List.length_ofFn]; omega

lemma branch_len {K : KeyData} {P : GParams} {b : ExtBranch K} (hb : b ∈ extBranches K P) :
    b.1.length ≤ 2 * K.n := by
  unfold extBranches at hb
  exact mem_listsUpTo_length (Finset.mem_product.1 (Finset.mem_filter.1 hb).1).1

lemma serBranch_entries {K : KeyData} {P : GParams} {b : ExtBranch K} (hb : b ∈ extBranches K P) :
    ∀ q ∈ serBranch b, q ≤ 2 * K.n + 2 ^ K.D := by
  have hl := branch_len hb
  have h2 : 0 < 2 ^ K.D := by positivity
  intro q hq
  simp only [serBranch, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_cons,
    List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | ⟨c, -, rfl | rfl⟩) | ⟨v, rfl⟩
  · omega
  · have := c.1.2; omega
  · have := c.2.2; omega
  · rcases b.2 v with _ | κ
    · simp
    · have := κ.2; simp only [Option.elim]; omega

lemma serBranch_length {K : KeyData} {P : GParams} {b : ExtBranch K} (hb : b ∈ extBranches K P) :
    (serBranch b).length ≤ 5 * K.n + 1 := by
  have hl := branch_len hb
  simp only [serBranch, List.length_append, List.length_singleton, List.length_map,
    List.length_finRange]
  rw [flatMap_len_const _ _ 2 (fun _ => rfl)]
  omega

lemma serBranch_code {K : KeyData} {P : GParams} {b : ExtBranch K} (hb : b ∈ extBranches K P) :
    (listCode (serBranch b)).length ≤ (5 * K.n + 2) * (2 * (2 * K.n + 2 ^ K.D) + 4) :=
  (listCode_le _ _ (serBranch_entries hb)).trans
    (Nat.mul_le_mul_right _ (by have := serBranch_length hb; omega))

/-! ### The serialisation of a candidate -/

section Cand

variable {b : ExtBranch (keyData x C)}

lemma cand_fieldsG {X : Expo.Cand (nPV x C b)} (hX : X ∈ candSetG x C b) :
    (∀ h, X.hmass h ≤ massB x) ∧
    (∀ e ∈ X.cuts, (ofLex e.prio).1 < DG x C + 2 ∧ (ofLex e.prio).2 < nPV x C b) ∧
    (∀ e ∈ X.comps, (ofLex e.label).1 < DG x C + 2 ∧ (ofLex e.label).2 < nPV x C b) := by
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hX).1
  refine ⟨fun h => ?_, fun e he => ?_, fun e he => ?_⟩
  · simp only [toCandG]
    split_ifs
    · exact Nat.lt_succ_iff.1 (r.2.1 h).2
    · exact Nat.zero_le _
  · simp only [toCandG, Finset.mem_image] at he
    obtain ⟨c, -, rfl⟩ := he
    exact ⟨c.1.2, c.2.1.2⟩
  · simp only [toCandG, Finset.mem_image] at he
    obtain ⟨c, -, rfl⟩ := he
    exact ⟨c.2.2.2.1.2, c.2.2.2.2.2⟩

lemma serCand_entriesG {X : Expo.Cand (nPV x C b)} (hX : X ∈ candSetG x C b) :
    ∀ q ∈ serCand (DG x C) X, q ≤ 4 * nPV x C b + DG x C + massB x + 3 := by
  obtain ⟨h1, h2, h3⟩ := cand_fieldsG hX
  have hB := (Finset.mem_filter.1 hX).2
  have hh : X.hosts.card ≤ nPV x C b := (Finset.card_le_univ _).trans (by simp)
  have hc : X.cuts.card ≤ nPV x C b := by have := hB.2.1; omega
  have hcc : X.comps.card ≤ 4 * nPV x C b :=
    (Enc8ParamsG.comps_card X hB).trans (by omega)
  intro q hq
  simp only [serCand, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
    Finset.mem_sort, Finset.mem_toList, List.not_mem_nil, or_false] at hq
  rcases hq with (((((hq | ⟨a, -, hq | hq | hq⟩) | hq) | ⟨a, ha, hq | hq | hq | hq | hq | hq⟩) | hq) |
      ⟨a, ha, hq | hq | hq | hq | hq⟩) | ⟨a, -, b, -, hq⟩ <;> subst hq
  all_goals first
    | omega
    | (have := a.2; omega)
    | (have := h1 a; omega)
    | (split <;> omega)
    | (have := h2 a ha; omega)
    | (have := a.u.2; omega)
    | (have := a.v.2; omega)
    | (have := a.hu.2; omega)
    | (have := a.hv.2; omega)
    | (have := a.host.2; omega)
    | (have := h3 a ha; omega)
    | (have := stNum_le (X.status a b); omega)

lemma serCand_lengthG {X : Expo.Cand (nPV x C b)} (hX : X ∈ candSetG x C b) :
    (serCand (DG x C) X).length ≤ nPV x C b * (DG x C + 30) + 3 := by
  have hB := (Finset.mem_filter.1 hX).2
  have hh : X.hosts.card ≤ nPV x C b := (Finset.card_le_univ _).trans (by simp)
  have hc : X.cuts.card ≤ nPV x C b := by have := hB.2.1; omega
  have hcc : X.comps.card ≤ 4 * nPV x C b :=
    (Enc8ParamsG.comps_card X hB).trans (by omega)
  have ht : X.terms.card ≤ nPV x C b := (Finset.card_le_univ _).trans (by simp)
  simp only [serCand, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_sort, Finset.length_toList,
    List.length_map, List.length_range']
  have := Nat.mul_le_mul_right (DG x C) ht
  nlinarith

lemma serCand_codeG {X : Expo.Cand (nPV x C b)} (hX : X ∈ candSetG x C b) :
    (listCode (serCand (DG x C) X)).length ≤
      (nPV x C b * (DG x C + 30) + 4) * (2 * (4 * nPV x C b + DG x C + massB x + 3) + 4) :=
  (listCode_le _ _ (serCand_entriesG hX)).trans
    (Nat.mul_le_mul_right _ (by have := serCand_lengthG hX; omega))

/-! ### The serialisation of outer data -/

lemma serOuterG_entries {X : Expo.Cand (nPV x C b)}
    {o : (Lsys b (rowsOf (P := params x) b) X).OuterData} (ho : o ∈ admSetM x C b X) :
    ∀ q ∈ serOuterG (b := b) ⟨X, o⟩, q ≤ 2 * subBOf (Lsys b (rowsOf (P := params x) b) X) +
      (∑ κ, cTm x C (numsG x C b x.μ') κ + ∑ κ, lTm x C b (numsG x C b x.μ') κ) := by
  have hsub := (Finset.mem_filter.1 ho).2.1
  have hcl : ∀ γ, o.cnt γ ≤ ∑ κ, cTm x C (numsG x C b x.μ') κ ∧
      o.len γ ≤ ∑ κ, lTm x C b (numsG x C b x.μ') κ := by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ho).1
    exact fun γ => ⟨Nat.lt_succ_iff.1 (t.2.1 γ).2, Nat.lt_succ_iff.1 (t.2.2 γ).2⟩
  intro q hq
  unfold serOuterG at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨g, -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    obtain ⟨h0, h1⟩ := hsub g i
    simp only [zig]
    rw [if_pos h0]
    omega
  · obtain ⟨γ, -, hq⟩ := List.mem_flatMap.1 hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have := hcl γ
    rcases hq with rfl | rfl <;> omega

lemma serOuterG_length (X : Expo.Cand (nPV x C b))
    (o : (Lsys b (rowsOf (P := params x) b) X).OuterData) :
    (serOuterG (b := b) ⟨X, o⟩).length ≤ 11 * JG x + 2 * Enc8ParamsG.CHn x := by
  have := Enc8ParamsG.chan_le (x := x) (Lsys b (rowsOf (P := params x) b) X) rfl
    Enc8ParamsG.card_TyG
  unfold serOuterG
  rw [List.length_append]
  refine le_trans (Nat.add_le_add (le_of_eq (flatMap_len_const _ _ 11 fun _ => by simp))
    (le_of_eq (flatMap_len_const _ _ 2 fun _ => by simp))) ?_
  simp only [Finset.length_toList, Finset.card_univ]
  erw [List.length_finRange]
  omega

end Cand

/-! ### Polynomial bounds -/

lemma lift {Q v K a K' a' : ℕ} (hQ : 1 ≤ Q) (h : v ≤ K * Q ^ a) (hK : K ≤ K') (ha : a ≤ a') :
    v ≤ K' * Q ^ a' :=
  h.trans (Nat.mul_le_mul hK (Nat.pow_le_pow_right hQ ha))

lemma CHn_le : Enc8ParamsG.CHn x ≤ 768 * Qp x ^ 3 := by
  have hJ := Enc8ParamsG.JG_le_N (x := x)
  have hT := Enc8ParamsG.tyB_lam (x := x)
  have hl := lam_le_Qp (x := x)
  have hq := Qp_ge (x := x)
  have hJQ : JG x ≤ Qp x := by omega
  have hTQ : tyB x ≤ 12 * Qp x := by omega
  unfold Enc8ParamsG.CHn
  split_ifs
  · exact Nat.zero_le _
  · calc JG x * JG x * (16 * tyB x) ≤ Qp x * Qp x * (16 * (12 * Qp x)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hJQ hJQ) (Nat.mul_le_mul_left _ hTQ)
      _ = 192 * Qp x ^ 3 := by ring
      _ ≤ _ := by omega

lemma ar_cand {p d m Y : ℕ} (h1 : p ≤ Y) (h2 : d ≤ Y) (h3 : m ≤ Y) (h4 : 1 ≤ Y) :
    (p * (d + 30) + 4) * (2 * (4 * p + d + m + 3) + 4) ≤ (35 * (Y * Y)) * (25 * Y) := by
  refine Nat.mul_le_mul ?_ (by omega)
  have h5 : p * (d + 30) ≤ Y * (31 * Y) := Nat.mul_le_mul h1 (by omega)
  have h6 : Y * (31 * Y) = 31 * (Y * Y) := by ring
  have h7 : 1 ≤ Y * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

lemma ar_outer {l J H S T Y : ℕ} (hl : l ≤ 11 * J + 2 * H) (hJ : J ≤ Y) (hH : H ≤ 768 * Y)
    (hS : S ≤ Y) (hT : T ≤ Y) (h1 : 1 ≤ Y) :
    (l + 1) * (2 * (2 * S + T) + 4) ≤ (1548 * Y) * (10 * Y) :=
  Nat.mul_le_mul (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- **The description word of `𝒬_o` has polynomial length.** -/
theorem codeDG_inst_len (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ∃ K a : ℕ, ∀ x : RedInput,
    x.Hyp B C → ∀ b ∈ extBranches (keyData x C) (params x), ∀ o ∈ outerSetG x C b,
      (codeDG (DescG.inst x b o)).length ≤ K * Qp x ^ a := by
  obtain ⟨A, hA⟩ := Enc8Final.basic_A B C hC
  obtain ⟨K0, hK0⟩ := Enc8ParamsG.subB_pow B C hB hC
  obtain ⟨KT, hKT⟩ := Enc8ParamsG.totals_crude B C hB hC
  set KB := Enc8PayloadG.KB B C
  -- the exponents and constants
  obtain ⟨aE, haE⟩ : ∃ a, a = A + 7 + 112 * KB := ⟨_, rfl⟩
  obtain ⟨kE, hkE⟩ : ∃ k, k = 2 ^ (K0 + aE) := ⟨_, rfl⟩
  obtain ⟨aZ, haZ⟩ : ∃ a, a = 16 * KB + 1 := ⟨_, rfl⟩
  obtain ⟨kZ, hkZ⟩ : ∃ k, k = 2 ^ (16 * KB) := ⟨_, rfl⟩
  obtain ⟨aD, haD⟩ : ∃ a, a = C + 2 := ⟨_, rfl⟩
  obtain ⟨aT, haT⟩ : ∃ a, a = aZ * 30 := ⟨_, rfl⟩
  obtain ⟨kT, hkT⟩ : ∃ k, k = KT * kZ ^ 30 := ⟨_, rfl⟩
  obtain ⟨kN, hkN⟩ : ∃ k, k = 2 ^ A := ⟨_, rfl⟩
  obtain ⟨kD, hkD⟩ : ∃ k, k = 2 ^ aD := ⟨_, rfl⟩
  -- the common exponent and constant
  obtain ⟨e, he⟩ : ∃ e, e = 2 * C + 3 * (aD + A + 2 + aE + aT + 3) + 10 := ⟨_, rfl⟩
  obtain ⟨Kc, hKcd⟩ : ∃ K, K = 1 + kN + kD + 128 + kE + kT + 3 := ⟨_, rfl⟩
  have hKc : 129 ≤ Kc := by omega
  have hKc1 : kN ≤ Kc := by omega
  have hKc2 : kD ≤ Kc := by omega
  have hKc3 : kE ≤ Kc := by omega
  have hKc4 : kT ≤ Kc := by omega
  refine ⟨17000 * (Kc * Kc * Kc), e, ?_⟩
  intro x hx b hb o ho
  obtain ⟨X, od⟩ := o
  have hQ : 1 ≤ Qp x := Qp_one
  obtain ⟨hX, ho'⟩ := Finset.mem_sigma.1 ho
  simp only at hX ho' 
  obtain ⟨-, -, hW⟩ := hA x hx
  -- basic bounds
  have hn : (keyData x C).n ≤ 2 * Qp x ^ 1 := by rw [pow_one]; exact n_le_Qp
  have hD : 2 ^ (keyData x C).D ≤ kD * Qp x ^ aD := by
    rw [← DG_eq, hkD]; exact pow_le_of_ell (haD ▸ DG_le_ell hC)
  have hD' : DG x C ≤ kD * Qp x ^ aD := by
    have := Nat.lt_two_pow_self (n := DG x C)
    rw [DG_eq] at this ⊢; omega
  have hPV : nPV x C b ≤ kN * Qp x ^ A := by
    have h1 := Enc8ParamsG.nPV_lt hb
    have h2 := pow_le_of_ell (x := x) hW
    rw [hkN]; omega
  have hM : massB x ≤ 128 * Qp x ^ 2 := by
    have h1 := Enc8ParamsG.massB_lt (x := x)
    have h2 : 2 ^ (2 * ell x.Ngen + 5) ≤ 32 * (4 * Qp x ^ 2) := by
      rw [pow_add, mul_comm]
      have := pow_ell (x := x) 2
      norm_num at this ⊢; omega
    omega
  have hS : subBOf (Lsys b (rowsOf (P := params x) b) X) ≤ kE * Qp x ^ aE := by
    have h1 := (hK0 x hx b hb _ (Enc8ParamsG.rowsOf_length_le (x := x) (C := C) (b := b))).1 X
    have h2 : Enc8ParamsG.ES B C x K0 ≤ K0 + aE * ell x.Ngen := by
      unfold Enc8ParamsG.ES
      have := Enc8ParamsG.lam_cube_all x.Ngen
      rw [haE]
      nlinarith [Enc8ParamsG.lam_cube_all x.Ngen]
    have h3 : 2 ^ Enc8ParamsG.ES B C x K0 ≤ 2 ^ K0 * (2 ^ aE * Qp x ^ aE) := by
      refine (Nat.pow_le_pow_right (by norm_num) h2).trans ?_
      rw [pow_add]; exact Nat.mul_le_mul_left _ (pow_ell aE)
    rw [hkE, pow_add]
    calc subBOf _ ≤ 2 ^ K0 * (2 ^ aE * Qp x ^ aE) := by omega
      _ = _ := by ring
  have hT : ∑ κ, cTm x C (numsG x C b x.μ') κ + ∑ κ, lTm x C b (numsG x C b x.μ') κ ≤
      kT * Qp x ^ aT := by
    have h1 := hKT x hx b hb x.μ'
    have h2 := Zs_poly (B := B) (C := C) (x := x) (le_refl x.μ')
    rw [← hkZ, ← haZ] at h2
    have h3 : Enc8ParamsG.Zs B C x x.μ' ^ 30 ≤ kZ ^ 30 * Qp x ^ (aZ * 30) :=
      calc Enc8ParamsG.Zs B C x x.μ' ^ 30 ≤ (kZ * Qp x ^ aZ) ^ 30 := Nat.pow_le_pow_left h2 30
        _ = _ := by rw [mul_pow, ← pow_mul]
    have : KT * Enc8ParamsG.Zs B C x x.μ' ^ 30 ≤ KT * (kZ ^ 30 * Qp x ^ (aZ * 30)) :=
      Nat.mul_le_mul_left _ h3
    rw [hkT, haT, mul_assoc]; omega
  have hJ : JG x ≤ 1 * Qp x ^ 1 := by
    have := Enc8ParamsG.JG_le_N (x := x); have := Qp_ge (x := x); rw [pow_one]; omega
  have hCH := CHn_le (x := x)
  -- the four pieces at the common exponent `e`
  have p1 := Batch7.Proofs.RedBounds.serX_code_Q x hC hx
  -- the exterior branch
  have p2 : (listCode (serBranch b)).length ≤ 70 * (Kc * Kc) * Qp x ^ (2 * (aD + 1)) := by
    refine (serBranch_code hb).trans ?_
    have y1 : (keyData x C).n ≤ Kc * Qp x ^ (aD + 1) := lift hQ hn (by omega) (by omega)
    have y2 : 2 ^ (keyData x C).D ≤ Kc * Qp x ^ (aD + 1) := lift hQ hD hKc2 (by omega)
    have y3 : 1 ≤ Kc * Qp x ^ (aD + 1) := lift hQ (cmb_const (a := 0) hQ 1) (by omega) (by omega)
    have key : ∀ Y : ℕ, (keyData x C).n ≤ Y → 2 ^ (keyData x C).D ≤ Y → 1 ≤ Y →
        (5 * (keyData x C).n + 2) * (2 * (2 * (keyData x C).n + 2 ^ (keyData x C).D) + 4) ≤
          (7 * Y) * (10 * Y) := fun Y h1 h2 h3 => Nat.mul_le_mul (by omega) (by omega)
    refine (key _ y1 y2 y3).trans (le_of_eq ?_)
    rw [show 2 * (aD + 1) = (aD + 1) + (aD + 1) by ring, pow_add]; ring
  -- the candidate
  have p3 : (listCode (serCand (DG x C) X)).length ≤
      875 * (Kc * Kc * Kc) * Qp x ^ (3 * (A + aD + 3)) := by
    refine (serCand_codeG hX).trans ?_
    have y1 : nPV x C b ≤ Kc * Qp x ^ (A + aD + 3) := lift hQ hPV hKc1 (by omega)
    have y2 : DG x C ≤ Kc * Qp x ^ (A + aD + 3) := lift hQ hD' hKc2 (by omega)
    have y3 : massB x ≤ Kc * Qp x ^ (A + aD + 3) := lift hQ hM (by omega) (by omega)
    have y4 : 1 ≤ Kc * Qp x ^ (A + aD + 3) := lift hQ (cmb_const (a := 0) hQ 1) (by omega) (by omega)
    refine (ar_cand y1 y2 y3 y4).trans (le_of_eq ?_)
    rw [show 3 * (A + aD + 3) = (A + aD + 3) + (A + aD + 3) + (A + aD + 3) by ring, pow_add,
      pow_add]; ring
  -- the outer data
  have p4 : (listCode (serOuterG (b := b) ⟨X, od⟩)).length ≤
      15480 * (Kc * Kc) * Qp x ^ (2 * (aE + aT + 3)) := by
    refine (listCode_le _ _ (serOuterG_entries ho')).trans ?_
    have hl := serOuterG_length (b := b) X od
    have y1 : JG x ≤ Kc * Qp x ^ (aE + aT + 3) := lift hQ hJ (by omega) (by omega)
    have y2 : Enc8ParamsG.CHn x ≤ 768 * (Kc * Qp x ^ (aE + aT + 3)) := by
      rw [← mul_assoc]; exact lift hQ hCH (Nat.le_mul_of_pos_right _ (by omega)) (by omega)
    have y3 : subBOf (Lsys b (rowsOf (P := params x) b) X) ≤ Kc * Qp x ^ (aE + aT + 3) :=
      lift hQ hS hKc3 (by omega)
    have y4 : ∑ κ, cTm x C (numsG x C b x.μ') κ + ∑ κ, lTm x C b (numsG x C b x.μ') κ ≤
        Kc * Qp x ^ (aE + aT + 3) := lift hQ hT hKc4 (by omega)
    have y5 : 1 ≤ Kc * Qp x ^ (aE + aT + 3) :=
      lift hQ (cmb_const (a := 0) hQ 1) (by omega) (by omega)
    refine (ar_outer hl y1 y2 y3 y4 y5).trans (le_of_eq ?_)
    rw [show 2 * (aE + aT + 3) = (aE + aT + 3) + (aE + aT + 3) by ring, pow_add]; ring
  have p0 : (Batch7.RedF.gamma 2).length ≤ 6 := gl_le 2
  -- assemble
  unfold codeDG
  simp only [List.length_append]
  have q1 : _ ≤ 448 * (Kc * Kc * Kc) * Qp x ^ e := lift hQ p1 (Nat.le_mul_of_pos_right _ (by positivity)) (show 2 * C ≤ e by omega)
  have q2 : _ ≤ 70 * (Kc * Kc * Kc) * Qp x ^ e := lift hQ p2 (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega)))
    (show 2 * (aD + 1) ≤ e by omega)
  have q3 : _ ≤ 875 * (Kc * Kc * Kc) * Qp x ^ e := lift hQ p3 (le_refl _) (show 3 * (A + aD + 3) ≤ e by omega)
  have q4 : _ ≤ 15480 * (Kc * Kc * Kc) * Qp x ^ e := lift hQ p4 (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega)))
    (show 2 * (aE + aT + 3) ≤ e by omega)
  have q0 : 6 ≤ 6 * (Kc * Kc * Kc) * Qp x ^ e :=
    lift hQ (cmb_const (a := 0) hQ 6) (Nat.le_mul_of_pos_right _ (by positivity)) (by omega)
  rw [mul_assoc] at q0 q1 q2 q3 q4 ⊢
  generalize Kc * Kc * Kc * Qp x ^ e = W at q0 q1 q2 q3 q4 ⊢
  omega

end

end PaperII.Batch8.G.Enc8RedG

#print axioms PaperII.Batch8.G.Enc8RedG.codeDG_inst_len
