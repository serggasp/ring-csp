/-
Paper II, Appendix A, Part G, `enc:payload`: the number of task-cell values within the pointer
domains (`≤ 2^{Q^{14}}`), the rows of `𝒮_𝔟` (candidate rows) and `⌈M_0/k_*⌉ ≤ Q`.
-/
import PaperII.Proofs.Enc8PayloadG8
import PaperII.Proofs.Enc8Rows
import PaperII.Proofs.Enc8Blocks

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-! ### Rows -/

lemma rows_iter_cand (K : KeyData) (P : GParams) (b : ExtBranch K) :
    ∀ j, ∀ ς ∈ (rowStep (P := P) b)^[j] [], ∃ c, ς = candRow (P := P) b c := by
  intro j
  induction j with
  | zero => intro ς h; simp at h
  | succ j ih =>
    intro ς h
    rw [Function.iterate_succ_apply'] at h
    unfold rowStep at h
    split at h
    · rcases List.mem_append.1 h with h | h
      · exact ih ς h
      · exact ⟨_, List.mem_singleton.1 h⟩
    · exact ih ς h

lemma rowsOf_spec (K : KeyData) (P : GParams) (b : ExtBranch K) :
    ∀ ς ∈ rowsOf (P := P) b, ς ⊆ G0 P b ∧ ς.card ≤ dc (P := P) b := by
  intro ς h
  obtain ⟨c, rfl⟩ := rows_iter_cand K P b _ ς h
  exact ⟨Enc8Rows.candRow_sub c, Enc8Rows.card_candRow c⟩

lemma four_cube_le_Q : 4 * ell x.Ngen ^ 3 ≤ Q B C x := by
  have h1 := ell_le_pow (N := x.Ngen)
  have h2 : 4 * ell x.Ngen ^ 3 ≤ 4 * (2 ^ lam x.Ngen) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
  have h3 : 4 * (2 ^ lam x.Ngen) ^ 3 = 2 ^ (3 * lam x.Ngen + 2) := by
    rw [← pow_mul, pow_add]; ring
  have h4 := pow_lam_le_cube (N := x.Ngen) 5
  have h5 : 3 * lam x.Ngen + 2 ≤ 5 * lam x.Ngen := by have := lam_pos (N := x.Ngen); omega
  have h6 : 2 ^ (3 * lam x.Ngen + 2) ≤ 2 ^ (5 * lam x.Ngen) := Nat.pow_le_pow_right (by norm_num) h5
  refine le_Q (a := 5) ?_ (by have := KB_ge B C; omega)
  rw [params_lam]
  omega

lemma dc_le_Q (hb : b ∈ extBranches (keyData x C) (params x)) : dc (P := params x) b ≤ Q B C x := by
  have hM := Enc8Blocks.M0_le hb
  have hn := n_le_N (x := x) (C := C)
  set N := x.Ngen
  set l := ell N
  have hl : 1 ≤ l := ell_pos
  have hks : (params x).kstar = (N + l - 1) / l := rfl
  have hΔ : (params x).Δs = l ^ 2 := rfl
  have hdc : dc (P := params x) b = (M0 (params x) b + (params x).kstar - 1) / (params x).kstar := rfl
  have hQ : 4 * l ^ 3 ≤ Q B C x := four_cube_le_Q
  rcases Nat.eq_zero_or_pos (params x).kstar with hk | hk
  · rw [hdc, hk]; simp
  · rw [hdc]
    -- `N ≤ k_* ℓ`
    have hN : N ≤ (params x).kstar * l := by
      rw [hks]
      have e1 := Nat.div_add_mod (N + l - 1) l
      have e2 := Nat.mod_lt (N + l - 1) (by omega : 0 < l)
      rw [mul_comm] at e1
      omega
    apply Nat.div_le_of_le_mul
    have hM' : M0 (params x) b ≤ (2 * N + 1) * l ^ 2 := by
      rw [hΔ] at hM; exact hM.trans (Nat.mul_le_mul_right _ hn)
    have hX : (2 * N + 1) * l ^ 2 ≤ (params x).kstar * (3 * l ^ 3) := by
      have h1 : 2 * N * l ^ 2 ≤ (params x).kstar * (2 * l ^ 3) := by
        calc 2 * N * l ^ 2 ≤ 2 * ((params x).kstar * l) * l ^ 2 := by gcongr
          _ = (params x).kstar * (2 * l ^ 3) := by ring
      have h2 : l ^ 2 ≤ (params x).kstar * l ^ 3 := by
        calc l ^ 2 ≤ 1 * l ^ 3 := by rw [one_mul]; exact Nat.pow_le_pow_right hl (by norm_num)
          _ ≤ (params x).kstar * l ^ 3 := Nat.mul_le_mul_right _ hk
      nlinarith
    have hY : (params x).kstar * (3 * l ^ 3) + (params x).kstar ≤ (params x).kstar * Q B C x := by
      rw [← Nat.mul_add_one]
      apply Nat.mul_le_mul_left
      have : 1 ≤ l ^ 3 := Nat.one_le_pow _ _ hl
      omega
    omega

/-! ### Task cells within the pointer domains -/

/-- The pointer domains of the slots of a task cell. -/
def CoreDom (core : TaskCore x C) : Prop := ∀ i : Fin (params x).h, SlotDom ((params x).t i) (core.sl i)

lemma coreDom_of {m : ℕ} {v : Fin (keyData x C).n} {core : TaskCore x C} {rd : RL x C b m → Option (List Bool)}
    (h : CoreChk b m v core rd) : CoreDom core := by
  intro i
  obtain ⟨hD, -, -, -, -, hct, -⟩ := h
  obtain ⟨-, -, hc, -, -, -, -, hcp, -⟩ := hD i
  refine ⟨hc, fun w hw => ⟨hcp w hw, ?_⟩⟩
  have := (hct i).2.1 w
  cases e : (core.sl i).ctL w
  · rfl
  · rw [e] at this; exact absurd (this.1 rfl) hw

/-- The encoding of the task core. -/
abbrev TCE (x : RedInput) (C : ℕ) :=
  ((i : Fin (params x).h) → SlotE (keyData x C).n i ((params x).t i)) ×
    (Side → Fin (params x).hbar → Option (Fin (keyData x C).n)) ×
    Option (Side → Fin ((params x).h - (params x).hbar) → Option (Fin (keyData x C).n)) ×
    (Side → Fin (params x).hbar → Batch7.PF.BW (WLG x C)) × (Side → Batch7.PF.BW (WLG x C)) ×
    (Side → Fin ((params x).h - (params x).hbar) → Batch7.PF.BW (WLG x C))

/-- The encoding map. -/
noncomputable def encT (core : TaskCore x C) : TCE x C :=
  (fun i => encS ((params x).t i) (core.sl i), core.af, core.as, core.lf, core.ljn, core.ls)

lemma encT_inj {core core' : TaskCore x C} (h : CoreDom core) (h' : CoreDom core')
    (e : encT core = encT core') : core = core' := by
  simp only [encT, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  have hs : core.sl = core'.sl := funext fun i => encS_inj (h i) (h' i) (congrFun e1 i)
  cases core; cases core'
  simp only at hs e2 e3 e4 e5 e6
  subst hs e2 e3 e4 e5 e6
  rfl

lemma card_side : Fintype.card Side = 2 := rfl

lemma n_le_two_pow_Q : (keyData x C).n + 1 ≤ 2 ^ (Q B C x + 1) :=
  (n_le_pow (x := x) (C := C)).trans (Nat.pow_le_pow_right (by norm_num)
    (by have := two_pow_lam_le_Q B C x; omega))

lemma card_slotE_Q {i : ℕ} (hi : i ≤ (params x).h) :
    Fintype.card (SlotE (keyData x C).n i ((params x).t i)) ≤ 2 ^ (Q B C x ^ 4) := by
  refine bits_mono (card_SlotE_le (n_le_two_pow_Q (B := B))) ?_
  have hT := t_le_Q B C x hi
  have hh := (h_le_Q B C x)
  set q := Q B C x
  have h4 : 4096 ≤ q := Q_ge B C x 4096 le_rfl
  set T := (params x).t i
  clear_value q T
  have hi' : i ≤ q := hi.trans hh
  have e : q ^ 4 = q * q * q * q := by ring
  rw [e]
  have a1 : T * (q + 1 + (q + 1) + (2 * i * (q + 1) + 1) + 1) ≤ q * (2 * q * (q + 1) + 2 * q + 4) := by
    apply Nat.mul_le_mul hT
    have : 2 * i * (q + 1) ≤ 2 * q * (q + 1) := by gcongr
    omega
  have a2 : 2 * (2 * i * (q + 1) + 1) ≤ 2 * (2 * q * (q + 1) + 1) := by gcongr
  have b1 : q * q * q * 4096 ≤ q * q * q * q := Nat.mul_le_mul_left _ h4
  have b2 : q * q * 4096 ≤ q * q * q := Nat.mul_le_mul_left _ h4
  have b3 : q * 4096 ≤ q * q := Nat.mul_le_mul_left _ h4
  nlinarith

lemma card_TCE_le (hC : 1 ≤ C) : Fintype.card (TCE x C) ≤ 2 ^ (Q B C x ^ 13) := by
  have hh := h_le_Q B C x
  have hhb : (params x).hbar ≤ Q B C x := (Nat.div_le_self _ _).trans hh
  have hhs : (params x).h - (params x).hbar ≤ Q B C x := (Nat.sub_le _ _).trans hh
  have hn : Fintype.card (Option (Fin (keyData x C).n)) ≤ 2 ^ (Q B C x + 1) := by
    rw [Fintype.card_option, Fintype.card_fin]; exact n_le_two_pow_Q
  have hW := WLG_le_Q (B := B) (x := x) hC
  have hc := bits_prod (bits_pi (ι := Fin (params x).h) fun i => card_slotE_Q (B := B) (C := C) (x := x) (i := i) i.2.le)
    (bits_prod (bits_fun (ι := Side) (bits_fun (ι := Fin (params x).hbar) hn))
    (bits_prod (bits_option (bits_fun (ι := Side) (bits_fun (ι := Fin ((params x).h - (params x).hbar)) hn)))
    (bits_prod (bits_fun (ι := Side) (bits_fun (ι := Fin (params x).hbar) (bits_BW (WLG x C))))
    (bits_prod (bits_fun (ι := Side) (bits_BW (WLG x C)))
      (bits_fun (ι := Side) (bits_fun (ι := Fin ((params x).h - (params x).hbar)) (bits_BW (WLG x C))))))))
  refine bits_mono hc ?_
  simp only [Fintype.card_fin, card_side]
  set q := Q B C x
  have h4 : 4096 ≤ q := Q_ge B C x 4096 le_rfl
  set w := WLG x C
  set a := (params x).h
  set c1 := (params x).hbar
  set c2 := (params x).h - (params x).hbar
  clear_value q w a c1 c2
  have p4 : q ^ 5 ≤ q ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : a * q ^ 4 ≤ q ^ 5 := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hh
  have e2 : c1 * (q + 1) ≤ q * (q + 1) := Nat.mul_le_mul_right _ hhb
  have e3 : c2 * (q + 1) ≤ q * (q + 1) := Nat.mul_le_mul_right _ hhs
  have e4 : c1 * (2 * w + 1) ≤ q * (2 * q ^ 10 + 1) := Nat.mul_le_mul hhb (by omega)
  have e5 : c2 * (2 * w + 1) ≤ q * (2 * q ^ 10 + 1) := Nat.mul_le_mul hhs (by omega)
  have e6 : q * (2 * q ^ 10 + 1) ≤ 3 * q ^ 11 := by
    have : q ≤ q ^ 11 := Nat.le_self_pow (by norm_num) _
    rw [pow_succ] at *; nlinarith
  have e7 : q * (q + 1) ≤ 2 * q ^ 11 := by
    have : q * (q + 1) ≤ 2 * q ^ 2 := by nlinarith
    have : q ^ 2 ≤ q ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have e8 : 2 * w + 1 ≤ 3 * q ^ 11 := by
    have : q ^ 10 ≤ q ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : 1 ≤ q ^ 10 := Nat.one_le_pow _ _ (by omega)
    omega
  have e9 : 64 * q ^ 12 ≤ q ^ 13 := by rw [pow_succ q 12, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have e10 : q ^ 11 ≤ q ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end Enc8PayloadG

end G

end PaperII.Batch8
