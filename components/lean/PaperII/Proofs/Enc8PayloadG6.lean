/-
Paper II, Appendix A, Part G, `enc:payload`: the potential vertices. Every potential vertex has a
code in `V^pot(𝔟)`; a task cell holds at most `Q⁴` potential vertices, a port cell at most one;
`|V^pot(𝔟)| + 1 ≤ 2^{2Q}`; names, records, edge payloads and codes have at most `70Q` bits.
-/
import PaperII.Proofs.Enc8PayloadG5
import PaperII.Proofs.Enc8PotEmbed
import PaperII.Proofs.Enc8Naming

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-! ### Keys and codes of potential vertices -/

lemma pkey_eq (z : PV x C b) : pkey z = (potList x C b)[(z : ℕ)]'(by
    rw [← Enc8PotEmbed.nPV_eq]; exact z.2) := by
  have hz : (z : ℕ) < (potList x C b).length := by rw [← Enc8PotEmbed.nPV_eq]; exact z.2
  simp only [pkey, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some]

lemma pkey_mem (z : PV x C b) : pkey z ∈ potList x C b := by
  rw [pkey_eq]; exact List.getElem_mem _

lemma pkey_inj : Function.Injective (pkey (b := b)) := by
  intro z z' h
  rw [pkey_eq, pkey_eq] at h
  have hn : (potList x C b).Nodup := by unfold potList; exact sort_nodup _ _
  exact Fin.ext ((hn.getElem_inj_iff).1 h)

/-- The codes of `V^pot(𝔟)`. -/
lemma mem_Vpot_cases {c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hc : c ∈ Vpot x C b) :
    (∃ v < (keyData x C).n, c = (0, v, 0, 0, 0, 0)) ∨
    (∃ p < 2 * (keyData x C).r', c = (1, p, 0, 0, 0, 0)) ∨
    (∃ i < (params x).h, ∃ ρ < 4, ∃ y z : Fin (keyData x C).n, ∃ k,
      1 ≤ k ∧ k ≤ (if ρ = 0 ∨ ρ = 3 then 1 else (params x).t i) ∧
      (undir (G0 (params x) b)).edist y z ≤ 2 * 4 ^ i ∧ c = (2, i, ρ, (y : ℕ), k, (z : ℕ))) := by
  unfold Vpot at hc
  simp only [mem_union, mem_image, mem_range, mem_biUnion, mem_univ, true_and, mem_product,
    mem_Icc, mem_filter] at hc
  rcases hc with (⟨v, hv, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨i, hi, ρ, hρ, y, ⟨k, z⟩, ⟨⟨hk1, hk2⟩, hz⟩, rfl⟩
  · exact Or.inl ⟨v, hv, rfl⟩
  · exact Or.inr (Or.inl ⟨p, hp, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, hi, ρ, hρ, y, z, k, hk1, hk2, hz, rfl⟩)

lemma keyCode_potKey {c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hc : c ∈ Vpot x C b) : keyCode (potKey c) = c := by
  rcases mem_Vpot_cases hc with ⟨v, -, rfl⟩ | ⟨p, -, rfl⟩ | ⟨i, -, ρ, -, y, z, k, -, -, -, rfl⟩ <;>
    simp [keyCode, potKey]

/-- The code of a potential vertex lies in `V^pot(𝔟)` and has the key. -/
lemma pcode_spec (z : PV x C b) : pcode z ∈ Vpot x C b ∧ potKey (pcode z) = pkey z := by
  obtain ⟨c, hc, hck⟩ := Enc8PotEmbed.mem_potList.1 (pkey_mem z)
  have : pcode z = c := by unfold pcode; rw [← hck, keyCode_potKey hc]
  rw [this]; exact ⟨hc, hck⟩

lemma pcode_inj : Function.Injective (pcode (b := b)) := by
  intro z z' h
  apply pkey_inj
  rw [← (pcode_spec z).2, ← (pcode_spec z').2, h]

lemma pKind_eq (z : PV x C b) : pKind z = (pcode z).1 := by
  unfold pKind
  rw [← (pcode_spec z).2]
  rcases mem_Vpot_cases (pcode_spec z).1 with ⟨v, -, h⟩ | ⟨p, -, h⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, h⟩ <;>
    rw [h] <;> simp [potKey]

lemma pA_eq (z : PV x C b) : pA z = (pcode z).2.1 := by
  unfold pA
  rw [← (pcode_spec z).2]
  rcases mem_Vpot_cases (pcode_spec z).1 with ⟨v, -, h⟩ | ⟨p, -, h⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, h⟩ <;>
    rw [h] <;> simp [potKey]

/-- The level of a potential hosted port is below `h`; the mass class is at most `h`. -/
lemma pCls_le (z : PV x C b) : pCls z ≤ (params x).h := by
  unfold pCls
  split_ifs with hk
  · rw [pA_eq]
    rw [pKind_eq] at hk
    rcases mem_Vpot_cases (pcode_spec z).1 with ⟨v, -, h⟩ | ⟨p, -, h⟩ | ⟨i, hi, ρ, -, y, w, k, -, -, -, h⟩ <;>
      rw [h] at hk ⊢ <;> simp at hk ⊢
    omega
  · exact Nat.zero_le _

/-! ### The potential vertices at a cell -/

lemma pTask_eq {z : PV x C b} (hk : pKind z ≠ 1) : (pTask z : ℕ) = potTask x C (pcode z) := by
  have h' : potTask x C (pcode z) < (keyData x C).n := by
    rw [pKind_eq] at hk
    rcases mem_Vpot_cases (pcode_spec z).1 with ⟨v, hv, e⟩ | ⟨p, -, e⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, e⟩ <;>
      rw [e] at hk ⊢ <;> simp [potTask] at hk ⊢
    · exact hv
  unfold pTask
  rw [dif_pos h']

/-- The codes of the potential vertices of `δ_v`. -/
noncomputable def atCodes (b : ExtBranch (keyData x C)) (v : Fin (keyData x C).n) :
    Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {(0, (v : ℕ), 0, 0, 0, 0)} ∪ (range (params x).h).biUnion fun i => (range 4).biUnion fun ρ =>
    ((ball (params x) b (2 * 4 ^ i) v) ×ˢ Icc 1 ((params x).t i)).image fun yk =>
      (2, i, ρ, (yk.1 : ℕ), yk.2, (v : ℕ))

lemma card_atCodes (hb : b ∈ extBranches (keyData x C) (params x)) (v : Fin (keyData x C).n) :
    (atCodes b v).card ≤ 1 + (params x).h * (4 * (Q B C x * Q B C x)) := by
  unfold atCodes
  refine (card_union_le _ _).trans (Nat.add_le_add (by simp) ?_)
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _i ∈ range (params x).h, 4 * (Q B C x * Q B C x) := by
        refine sum_le_sum fun i hi => card_biUnion_le.trans ?_
        have hi' : i ≤ (params x).h := by simp at hi; omega
        calc _ ≤ ∑ _ρ ∈ range 4, Q B C x * Q B C x := by
              refine sum_le_sum fun ρ _ => card_image_le.trans ?_
              rw [card_product, Nat.card_Icc]
              refine Nat.mul_le_mul (ball_le_Q B C x hb ?_ v) ?_
              · have : 4 ^ i ≤ 4 ^ (params x).h := Nat.pow_le_pow_right (by norm_num) hi'
                omega
              · have := t_le_Q B C x hi'; omega
          _ = _ := by simp
    _ = _ := by simp

lemma pcode_mem_atCodes {v : Fin (keyData x C).n} (z : AtTask b v) : pcode z.1 ∈ atCodes b v := by
  obtain ⟨hv, hk⟩ := z.2
  have ht := pTask_eq hk
  rw [hv] at ht
  rw [pKind_eq] at hk
  unfold atCodes
  rcases mem_Vpot_cases (pcode_spec z.1).1 with ⟨w, -, e⟩ | ⟨p, -, e⟩ | ⟨i, hi, ρ, hρ, y, w, k, hk1, hk2, hd, e⟩
  · rw [e] at ht ⊢; simp only [potTask, ↓reduceIte] at ht
    simp [ht]
  · rw [e] at hk; simp at hk
  · rw [e] at ht ⊢
    simp only [potTask, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte] at ht
    have hw : w = v := Fin.ext ht.symm
    subst hw
    simp only [mem_union, mem_singleton, mem_biUnion, mem_range, mem_image, mem_product, mem_Icc]
    right
    refine ⟨i, hi, ρ, hρ, (y, k), ⟨?_, hk1, ?_⟩, rfl⟩
    · unfold ball; simp only [mem_filter, mem_univ, true_and]
      rw [SimpleGraph.edist_comm]; exact hd
    · split_ifs at hk2 with h
      · have := Enc8Retained.tStd_pos i; exact hk2.trans this
      · exact hk2

/-- **A task cell holds at most `Q⁴` potential vertices.** -/
lemma card_atTask (hb : b ∈ extBranches (keyData x C) (params x)) (v : Fin (keyData x C).n) :
    Fintype.card (AtTask b v) ≤ Q B C x ^ 4 := by
  have h1 : Fintype.card (AtTask b v) ≤ (atCodes b v).card := by
    rw [Fintype.card_subtype]
    refine card_le_card_of_injOn pcode (fun z hz => ?_) (fun z _ z' _ h => pcode_inj h)
    simp only [mem_filter, mem_univ, true_and, coe_filter] at hz
    exact pcode_mem_atCodes ⟨z, hz⟩
  have h2 := card_atCodes (B := B) hb v
  have hh := h_le_Q B C x
  have h4 : 8 ≤ Q B C x := Q_ge B C x 8 (by norm_num)
  have e : Q B C x ^ 4 = Q B C x * (Q B C x * (Q B C x * Q B C x)) := by ring
  have : (params x).h * (4 * (Q B C x * Q B C x)) ≤ Q B C x * (4 * (Q B C x * Q B C x)) :=
    Nat.mul_le_mul_right _ hh
  have : Q B C x * (4 * (Q B C x * Q B C x)) + 1 ≤ Q B C x * (Q B C x * (Q B C x * Q B C x)) := by
    have : 4 * (Q B C x * Q B C x) + 1 ≤ Q B C x * (Q B C x * Q B C x) := by
      have := Nat.mul_le_mul_right (Q B C x * Q B C x) h4
      have : 1 ≤ Q B C x * Q B C x := Nat.one_le_iff_ne_zero.2 (by have := Q_pos B C x; positivity)
      omega
    have := Nat.mul_le_mul_left (Q B C x) this
    have : 1 ≤ Q B C x := Q_pos B C x
    nlinarith
  omega

/-- **A port cell holds at most one potential vertex.** -/
lemma card_atPort (p : ℕ) : Fintype.card (AtPort b p) ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  intro z z'
  apply Subtype.ext
  apply pcode_inj
  have h1 := z.2; have h2 := z'.2
  rw [pKind_eq, pA_eq] at h1 h2
  rcases mem_Vpot_cases (pcode_spec z.1).1 with ⟨w, -, e⟩ | ⟨q, -, e⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, e⟩ <;>
    rw [e] at h1 ⊢ <;> simp at h1
  rcases mem_Vpot_cases (pcode_spec z'.1).1 with ⟨w, -, e'⟩ | ⟨q', -, e'⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, e'⟩ <;>
    rw [e'] at h2 ⊢ <;> simp at h2
  rw [h1, h2]

/-! ### `|V^pot(𝔟)|` and the widths -/

lemma β_le_Q (B C : ℕ) (x : RedInput) : (max B 2) ^ 2 ≤ Q B C x := by
  refine le_Q (a := (max B 2) ^ 2) ((Nat.lt_two_pow_self).le.trans ?_) (by unfold KB; omega)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ one_le_cube)

/-- `(2Δ_s+1)^{2·4^i} ≤ Q` for `i < h`. -/
lemma vpot_factor_le_Q {i : ℕ} (hi : i ≤ (params x).h) :
    (2 * (params x).Δs + 1) ^ (2 * 4 ^ i) ≤ Q B C x := by
  have h1 : 2 * (params x).Δs + 1 ≤ 2 ^ (2 * lam x.Ngen + 1) := delta_le
  have h4 : 4 ^ i ≤ 16 * lam x.Ngen ^ 2 := four_pow_le_h hi
  refine le_Q (a := 96) ((Nat.pow_le_pow_left h1 _).trans ?_) (by have := KB_ge B C; omega)
  rw [← pow_mul, params_lam]
  apply Nat.pow_le_pow_right (by norm_num)
  have hc := lam_sq_le_cube (N := x.Ngen)
  calc (2 * lam x.Ngen + 1) * (2 * 4 ^ i) ≤ (2 * lam x.Ngen + 1) * (2 * (16 * lam x.Ngen ^ 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    _ = 64 * lam x.Ngen ^ 3 + 32 * lam x.Ngen ^ 2 := by ring
    _ ≤ 96 * lam x.Ngen ^ 3 := by omega

lemma Q_pow_le_two_pow_Q (B C : ℕ) (x : RedInput) (k : ℕ) (hk : k ≤ 16) : Q B C x ^ k ≤ 2 ^ Q B C x := by
  rw [Q_pow_eq]
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : k * KB B C * (params x).lam ^ 3 ≤ 16 * (KB B C * (params x).lam ^ 3) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_right _ hk
  have h2 : 16 * (KB B C * (params x).lam ^ 3) ≤ 2 ^ (KB B C * (params x).lam ^ 3) := by
    have hKB := KB_ge B C
    have hc : 1 ≤ (params x).lam ^ 3 := by rw [params_lam]; exact one_le_cube
    have hm : 4096 ≤ KB B C * (params x).lam ^ 3 := by
      have := Nat.mul_le_mul hKB hc; omega
    set m := KB B C * (params x).lam ^ 3
    have h3 := Enc8Numbers.cube_le m
    have hmm : 64 ≤ m * m := by nlinarith
    have : 64 * m ≤ m * m * m := Nat.mul_le_mul_right m hmm
    have e : m ^ 3 = m * m * m := by ring
    omega
  unfold Q; omega

/-- `V^pot_max + 1 ≤ 2^{2Q}`. -/
lemma VpotMax_le_Q (hx : x.Hyp B C) :
    VpotMax (keyData x C) (params x) + 1 ≤ 2 ^ (2 * Q B C x) := by
  have hn := n_le_N (x := x) (C := C)
  have hr := r'_le_N hx
  have hβ := β_le_Q B C x
  have hh := h_le_Q B C x
  have hs : ∑ i ∈ range (params x).h, (params x).t i * (2 * (params x).Δs + 1) ^ (2 * 4 ^ i) ≤
      (params x).h * (Q B C x * Q B C x) := by
    calc _ ≤ ∑ _i ∈ range (params x).h, Q B C x * Q B C x := by
          refine sum_le_sum fun i hi => ?_
          have hi' : i ≤ (params x).h := by simp at hi; omega
          exact Nat.mul_le_mul (t_le_Q B C x hi') (vpot_factor_le_Q hi')
      _ = _ := by simp
  have hN : x.Ngen + 2 ≤ 2 ^ Q B C x := by
    have := N_le (N := x.Ngen)
    exact this.trans (Nat.pow_le_pow_right (by norm_num) (by
      have := two_pow_lam_le_Q B C x; rw [params_lam] at this; exact this))
  have hQ4 := Q_pow_le_two_pow_Q B C x 4 (by norm_num)
  set q := Q B C x
  set N := x.Ngen
  have hV : VpotMax (keyData x C) (params x) + 1 ≤ (N + 2) * q ^ 4 := by
    unfold VpotMax
    have a1 : 4 * (keyData x C).n * ∑ i ∈ range (params x).h, (params x).t i *
        (2 * (params x).Δs + 1) ^ (2 * 4 ^ i) ≤ 4 * (2 * N + 1) * ((params x).h * (q * q)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hs
    have a2 : (params x).h * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right _ hh
    have a3 : 3 * (max B 2) ^ 2 * N ≤ 3 * q * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hβ)
    have h16 : 16 ≤ q := Q_ge B C x 16 (by norm_num)
    have e4 : q ^ 4 = q * (q * (q * q)) := by ring
    rw [e4]
    have b1 : 4 * (2 * N + 1) * (q * (q * q)) ≤ 12 * (N + 1) * (q * (q * q)) := by
      apply Nat.mul_le_mul_right; omega
    have b2 : 12 * (N + 1) * (q * (q * q)) + (2 * N + 1) + 2 * (3 * q * N) + 1 ≤
        (N + 2) * (q * (q * (q * q))) := by
      have c1 : 16 * (q * (q * q)) ≤ q * (q * (q * q)) := Nat.mul_le_mul_right _ h16
      have c2 : 16 * q ≤ q * (q * q) := by
        have : 16 * q ≤ q * q := Nat.mul_le_mul_right _ h16
        have : q * q ≤ q * (q * q) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      nlinarith
    clear_value q
    nlinarith
  have hw : (N + 2) * q ^ 4 ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hN hQ4
  rw [← pow_add, ← two_mul] at hw
  omega

/-- **`|V^pot(𝔟)| + 1 ≤ 2^{2Q}`**. -/
lemma nPV_le_Q (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) :
    nPV x C b + 1 ≤ 2 ^ (2 * Q B C x) := by
  have h1 := Enc8Naming.nPV_le hb
  have := VpotMax_le_Q hx (C := C) (B := B) (x := x)
  omega

lemma wN_le_Q (hx : x.Hyp B C) : wN x C ≤ 2 * Q B C x := by
  unfold wN wNu
  exact Nat.clog_le_of_le_pow (VpotMax_le_Q hx)

/-! ### Names, records, edge payloads -/

lemma clog_nPV_le (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) {m : ℕ}
    (hm : m ≤ nPV x C b) : Nat.clog 2 m ≤ 2 * Q B C x :=
  Nat.clog_le_of_le_pow (by have := nPV_le_Q hx hb; omega)

lemma relName_le (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) (z w : PV x C b) :
    (relName z w).length ≤ 5 * Q B C x := by
  unfold relName
  rw [List.length_append, Enc8CheckProg.natBits_length]
  have h1 := Batch7.Proofs.RedBounds.gl_le (pCls w)
  have h2 := pCls_le w
  have h3 := h_le_Q B C x
  have h4 : (nbrCls z (pCls w)).length ≤ nPV x C b := by
    unfold nbrCls; rw [length_sort]
    exact (card_le_univ _).trans (by simp)
  have h5 := clog_nPV_le hx hb h4
  have h6 : 2 ≤ Q B C x := Q_ge B C x 2 (by norm_num)
  simp only [Batch7.Proofs.RedBounds.gl] at h1
  omega

lemma nameMaxAll_le (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) :
    nameMaxAll b ≤ 5 * Q B C x := by
  unfold nameMaxAll
  exact Finset.sup_le fun zw _ => relName_le hx hb zw.1 zw.2

lemma lamW_le (w : ℕ) : Codes.lamW w ≤ 2 * w := by
  unfold Codes.lamW
  exact Nat.clog_le_of_le_pow (by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp
    · have := Nat.lt_two_pow_self (n := 2 * w); omega)

lemma codeMaxG_le (hx : x.Hyp B C) : codeMaxG x C ≤ 15 * Q B C x := by
  unfold codeMaxG
  have h1 := wN_le_Q (C := C) hx
  have h2 := clog_le_self' (wN x C)
  have h3 := lamW_le (wN x C)
  have h6 : 3 ≤ Q B C x := Q_ge B C x 3 (by norm_num)
  omega

lemma dBG_le (hC : 1 ≤ C) : dBG x C ≤ Q B C x + 1 := by
  unfold dBG DG
  have := clog_le_self' (keyData x C).D
  have := D_le_Q (B := B) (x := x) hC
  omega

lemma rmaxG_le (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x)) :
    rmaxG x C b ≤ 70 * Q B C x := by
  unfold rmaxG
  have h1 := nameMaxAll_le hx hb
  have h2 := dBG_le (B := B) (x := x) hC
  have h3 := codeMaxG_le (C := C) hx
  have h6 : 20 ≤ Q B C x := Q_ge B C x 20 (by norm_num)
  omega

lemma WcG_le (hx : x.Hyp B C) (hC : 1 ≤ C) : WcG x C ≤ 20 * Q B C x := by
  unfold WcG
  have h2 := dBG_le (B := B) (x := x) hC
  have h3 := codeMaxG_le (C := C) hx
  have h6 : 20 ≤ Q B C x := Q_ge B C x 20 (by norm_num)
  omega

end Enc8PayloadG

end G

end PaperII.Batch8
