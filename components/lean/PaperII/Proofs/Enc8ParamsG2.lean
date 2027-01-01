/-
Paper II, Appendix A, Part G, `enc:parameters`: the number of raw links of `ℒ_{𝔟,F,𝔛}` (an
injective code into seven numbers below `M`).
-/
import PaperII.Proofs.Enc8ParamsG1
import PaperII.Proofs.Enc8PayloadG20
import PaperII.Proofs.Enc8Blocks
import PaperII.Proofs.Enc8FinalSumOrd

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {m : ℕ}

/-- A potential link option as a number. -/
def kdN : Option (Option (Fin (keyData x C).n)) → ℕ
  | none => 0
  | some none => 1
  | some (some v) => (v : ℕ) + 2

lemma kdN_inj : Function.Injective (kdN (x := x) (C := C)) := by
  intro a a' h
  rcases a with _ | _ | v <;> rcases a' with _ | _ | v' <;> simp [kdN] at h ⊢
  · exact Fin.ext h

lemma sideN_inj : Function.Injective sideN := by
  intro a a' h; cases a <;> cases a' <;> simp [sideN] at h ⊢

/-- The code of a raw link: a tag and up to six numbers. -/
def encRL : RL x C b m → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | .notice i v w => (0, i, v, w, 0, 0, 0)
  | .copyL i u v => (1, i, u, v, 0, 0, 0)
  | .copyW i u y => (2, i, u, y, 0, 0, 0)
  | .cert i kd u j role y => (3, i, kdN kd, u, j, if role then 1 else 0, y)
  | .edgeH z z' => (4, z, z', 0, 0, 0, 0)
  | .edgeP t => (5, t, 0, 0, 0, 0, 0)
  | .dummy v => (6, v, 0, 0, 0, 0, 0)
  | .copy v => (7, v, 0, 0, 0, 0, 0)
  | .outcome t => (8, t, 0, 0, 0, 0, 0)
  | .asmT kk z p => (9, kk, z, p, 0, 0, 0)
  | .asmP kk q p => (10, kk, q, p, 0, 0, 0)
  | .request ς q => (11, ς, q, 0, 0, 0, 0)
  | .base s q => (12, sideN s, q, 0, 0, 0, 0)
  | .arrF s j v y => (13, sideN s, j, v, y, 0, 0)
  | .arrS s j v y => (14, sideN s, j, v, y, 0, 0)
  | .junc s v w => (15, sideN s, v, w, 0, 0, 0)

@[simp] lemma kdN_eq_iff {a a' : Option (Option (Fin (keyData x C).n))} : kdN a = kdN a' ↔ a = a' :=
  ⟨fun h => kdN_inj h, fun h => h ▸ rfl⟩

@[simp] lemma sideN_eq_iff {a a' : Side} : sideN a = sideN a' ↔ a = a' :=
  ⟨fun h => sideN_inj h, fun h => h ▸ rfl⟩

@[simp] lemma ite_bool_eq_iff {r r' : Bool} :
    ((if r = true then 1 else 0 : ℕ) = if r' = true then 1 else 0) ↔ r = r' := by
  cases r <;> cases r' <;> simp

lemma encRL_inj : Function.Injective (encRL (x := x) (C := C) (b := b) (m := m)) := by
  intro l l' h
  cases l <;> cases l' <;> simp only [encRL, Prod.mk.injEq] at h <;>
    (try omega) <;> simp_all [Fin.ext_iff]

variable (x C b m) in
/-- A bound on every entry of the code of a raw link. -/
def MRL : ℕ := (keyData x C).n + (params x).h + nPV x C b + 2 * (keyData x C).r' + (KmaxG x + 1) +
  m + M0 (params x) b + 2

lemma kdN_lt (kd : Option (Option (Fin (keyData x C).n))) : kdN kd < (keyData x C).n + 2 := by
  rcases kd with _ | _ | v <;> simp [kdN]

lemma sideN_le (s : Side) : sideN s ≤ 1 := by cases s <;> simp [sideN]

lemma encRL_mem (l : RL x C b m) : encRL l ∈ range 16 ×ˢ range (MRL x C b m) ×ˢ range (MRL x C b m) ×ˢ
    range (MRL x C b m) ×ˢ range (MRL x C b m) ×ˢ range (MRL x C b m) ×ˢ range (MRL x C b m) := by
  have hh : (params x).hbar ≤ (params x).h := Nat.div_le_self _ _
  cases l <;> simp only [encRL, Finset.mem_product, Finset.mem_range, MRL] <;>
    (try have := kdN_lt (x := x) (C := C) ‹_›) <;> (try have := sideN_le ‹_›) <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try split_ifs) <;> omega

/-- `|RL| ≤ 16 M⁶`. -/
lemma card_RL_le : Fintype.card (RL x C b m) ≤ 16 * MRL x C b m ^ 6 := by
  have h := Finset.card_le_card (s := (Finset.univ : Finset (RL x C b m)).image encRL)
    (t := range 16 ×ˢ range (MRL x C b m) ×ˢ range (MRL x C b m) ×ˢ
      range (MRL x C b m) ×ˢ range (MRL x C b m) ×ˢ range (MRL x C b m) ×ˢ range (MRL x C b m))
    (fun e he => by
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 he
      exact encRL_mem l)
  rw [Finset.card_image_of_injective _ encRL_inj, Finset.card_univ] at h
  simp only [Finset.card_product, Finset.card_range] at h
  refine h.trans (le_of_eq ?_); ring

lemma lam_le_ell (N : ℕ) : lam N ≤ ell N := by
  unfold lam
  exact Nat.clog_le_of_le_pow (Enc8Numbers.two_mul_le_two_pow _)

lemma KmaxG_le (x : RedInput) : KmaxG x ≤ ell x.Ngen ^ 2 := by
  show Nat.log 2 (ell x.Ngen ^ 2) ≤ _
  exact (Nat.log_lt_self 2 (by have := Enc8Final.ell_pos' x.Ngen; positivity)).le

set_option maxHeartbeats 1000000 in
/-- The arithmetic of `MRL_le`. -/
lemma mrl_arith (n h pv r km m M0 Hr ks cl N ℓ A β w : ℕ) (hℓ : 1 ≤ ℓ)
    (hn : n ≤ 2 * N + 1) (hr : r ≤ 3 * β * N) (hh : h ≤ 2 * ℓ) (hkm : km ≤ ℓ ^ 2)
    (hM0 : M0 ≤ n * ℓ ^ 2) (hks : ks ≤ N + 1) (hm : m ≤ 3 * (Hr + ks * cl + 2))
    (hcl : cl ≤ M0 + 1) (hpv : pv + 1 ≤ 2 ^ w) (hw : w ≤ A * ℓ) (hHr : Hr ≤ A * ((N + 1) * ℓ))
    (hNl : N + 2 ≤ 2 ^ ℓ) :
    n + h + pv + 2 * r + (km + 1) + m + M0 + 2 ≤ 2 ^ ((6 * β + 4 * A + 46) * ℓ) := by
  set K := 6 * β + 3 * A + 40
  set P := (N + 2) ^ 2 * ℓ ^ 2
  set Q := (N + 2) * P
  have hP1 : (N + 2) * ℓ ^ 2 ≤ P := Nat.mul_le_mul_right _ (by nlinarith)
  have hl2' : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hP2 : (N + 2) * ℓ ≤ P := le_trans (Nat.mul_le_mul_left _ hl2') hP1
  have hP3 : N + 2 ≤ P := le_trans (Nat.le_mul_of_pos_right _ hℓ) hP2
  have hP4 : ℓ ^ 2 ≤ P := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hP1
  have hPN : P ≤ Q := Nat.le_mul_of_pos_left _ (by omega)
  have hMM : M0 ≤ 2 * P := by
    have : n * ℓ ^ 2 ≤ 2 * ((N + 2) * ℓ ^ 2) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hHr' : Hr ≤ A * Q := by
    refine hHr.trans (Nat.mul_le_mul_left _ ?_)
    have : (N + 1) * ℓ ≤ (N + 2) * ℓ := Nat.mul_le_mul_right _ (by omega)
    omega
  have hkc : ks * cl ≤ (N + 2) * (2 * P + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hNP : (N + 2) * (2 * P + 1) ≤ 3 * Q := by
    have : N + 2 ≤ (N + 2) * P := Nat.le_mul_of_pos_right _ (by omega)
    have e : (N + 2) * (2 * P + 1) = 2 * ((N + 2) * P) + (N + 2) := by ring
    omega
  have hβN : 3 * β * N ≤ 3 * β * Q := Nat.mul_le_mul_left _ (by omega)
  have hQ : 4 ≤ Q := by
    have : 2 ≤ P := by omega
    have : 2 * 2 ≤ (N + 2) * P := Nat.mul_le_mul (by omega) this
    omega
  have eK : K * Q = 6 * β * Q + 3 * (A * Q) + 40 * Q := by simp only [K]; ring
  have e6 : 2 * (3 * β * Q) = 6 * β * Q := by ring
  have hsum : n + h + pv + 2 * r + (km + 1) + m + M0 + 2 ≤ K * Q + 2 ^ (A * ℓ) := by
    have : 2 ^ w ≤ 2 ^ (A * ℓ) := Nat.pow_le_pow_right (by norm_num) hw
    have : 2 * r ≤ 2 * (3 * β * Q) := by omega
    omega
  have hl2 : ℓ ≤ 2 ^ ℓ := (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
  have hP5 : Q ≤ 2 ^ (5 * ℓ) := by
    have : Q = (N + 2) ^ 3 * ℓ ^ 2 := by simp only [Q, P]; ring
    rw [this]
    calc (N + 2) ^ 3 * ℓ ^ 2 ≤ (2 ^ ℓ) ^ 3 * (2 ^ ℓ) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hNl 3) (Nat.pow_le_pow_left hl2 2)
      _ = 2 ^ (5 * ℓ) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have hKl : 2 ^ K ≤ 2 ^ (K * ℓ) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hℓ)
  have h1 : K * Q ≤ 2 ^ (K * ℓ + 5 * ℓ) := by
    rw [pow_add]; exact Nat.mul_le_mul (hK.trans hKl) hP5
  have eE : (6 * β + 4 * A + 46) * ℓ = (K + A + 5) * ℓ + ℓ := by simp only [K]; ring
  have h2 : 2 ^ (K * ℓ + 5 * ℓ) ≤ 2 ^ ((K + A + 5) * ℓ) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h3 : 2 ^ (A * ℓ) ≤ 2 ^ ((K + A + 5) * ℓ) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h4 : 2 ^ ((K + A + 5) * ℓ) * 2 ≤ 2 ^ ((6 * β + 4 * A + 46) * ℓ) := by
    rw [← pow_succ, eE]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `M ≤ 2^{Aℓ}` for the rows of a branch. -/
theorem MRL_le (B C : ℕ) (hC : 1 ≤ C) : ∃ A : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ m ≤ nrw (P := params x) b,
      MRL x C b m ≤ 2 ^ (A * ell x.Ngen) := by
  obtain ⟨A, hA⟩ := Enc8Final.basic_A B C hC
  refine ⟨6 * (max B 2) ^ 2 + 4 * A + 46, fun x hx b hb m hm => ?_⟩
  obtain ⟨hH, hM, hW⟩ := hA x hx
  have hPV : nPV x C b + 1 ≤ 2 ^ wNu (keyData x C) (params x) := by
    have := Enc8Naming.nPV_le hb
    have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) (VpotMax (keyData x C) (params x) + 1)
    unfold wNu; omega
  have hlam := lam_le_ell x.Ngen
  have hHr : Hrec (keyData x C) (params x) ≤ A * ((x.Ngen + 1) * ell x.Ngen) :=
    hH.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlam))
  exact mrl_arith _ _ _ _ _ _ _ _ _ _ x.Ngen (ell x.Ngen) A _ _ (Enc8Final.ell_pos' x.Ngen)
    Enc8PayloadG.n_le_N (Enc8PayloadG.r'_le_N hx) ((Enc8Final.h_le' x).trans (by omega))
    (KmaxG_le x) (Enc8Blocks.M0_le hb) (Enc8Final.kstar_le x)
    (hm.trans (Enc8Blocks.nrw_le (K := keyData x C) (P := params x) b))
    (Enc8Blocks.clog_lt_self _) hPV hW hHr Enc8Numbers.N_le_ell

end

end Enc8ParamsG

end G

end PaperII.Batch8
