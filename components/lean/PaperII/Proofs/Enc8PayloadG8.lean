/-
Paper II, Appendix A, Part G, `enc:payload`: counting bits of finite types, and the number of local
values of a present vertex (`|VValG z| ≤ 2^{Q³}`).
-/
import PaperII.Proofs.Enc8PayloadG7

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

/-! ### A calculus of bit counts -/

lemma bits_prod {α β : Type*} [Fintype α] [Fintype β] {a c : ℕ} (ha : Fintype.card α ≤ 2 ^ a)
    (hb : Fintype.card β ≤ 2 ^ c) : Fintype.card (α × β) ≤ 2 ^ (a + c) := by
  rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul ha hb

lemma bits_fun {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] {c : ℕ}
    (hb : Fintype.card β ≤ 2 ^ c) : Fintype.card (ι → β) ≤ 2 ^ (Fintype.card ι * c) := by
  rw [Fintype.card_fun, mul_comm, pow_mul]; exact Nat.pow_le_pow_left hb _

lemma bits_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)] {c : ℕ}
    (hb : ∀ i, Fintype.card (β i) ≤ 2 ^ c) : Fintype.card ((i : ι) → β i) ≤ 2 ^ (Fintype.card ι * c) := by
  rw [Fintype.card_pi]
  calc ∏ i, Fintype.card (β i) ≤ ∏ _i : ι, 2 ^ c := Finset.prod_le_prod' fun i _ => hb i
    _ = 2 ^ (Fintype.card ι * c) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma bits_option {α : Type*} [Fintype α] {a : ℕ} (ha : Fintype.card α ≤ 2 ^ a) :
    Fintype.card (Option α) ≤ 2 ^ (a + 1) := by
  rw [Fintype.card_option, pow_succ]; have := Nat.one_le_two_pow (n := a); omega

lemma bits_fin {n a : ℕ} (h : n ≤ 2 ^ a) : Fintype.card (Fin n) ≤ 2 ^ a := by simpa using h

lemma bits_mono {α : Type*} [Fintype α] {a c : ℕ} (ha : Fintype.card α ≤ 2 ^ a) (h : a ≤ c) :
    Fintype.card α ≤ 2 ^ c := ha.trans (Nat.pow_le_pow_right (by norm_num) h)

lemma bits_bool : Fintype.card Bool ≤ 2 ^ 1 := by simp

lemma bits_BW (m : ℕ) : Fintype.card (Batch7.PF.BW m) ≤ 2 ^ (2 * m + 1) := card_BW m

/-! ### Finite sets with a function, as a list -/

section FS

variable {α β : Type*} [LinearOrder α]

/-- A finite set with a function on it, as a list of at most `T` entries. -/
def encFS (T : ℕ) (s : Finset α) (f : α → β) : Fin T → Option (α × β) :=
  fun k => ((s.sort (· ≤ ·))[(k : ℕ)]?).map fun a => (a, f a)

lemma encFS_inj {T : ℕ} {d : β} {s s' : Finset α} {f f' : α → β} (hs : s.card ≤ T) (hs' : s'.card ≤ T)
    (hf : ∀ a ∉ s, f a = d) (hf' : ∀ a ∉ s', f' a = d) (e : encFS T s f = encFS T s' f') :
    s = s' ∧ f = f' := by
  set l := s.sort (· ≤ ·)
  set l' := s'.sort (· ≤ ·)
  have hl : l.length ≤ T := by simp only [l, length_sort]; exact hs
  have hl' : l'.length ≤ T := by simp only [l', length_sort]; exact hs'
  have hk : ∀ k : ℕ, (l[k]?.map fun a => (a, f a)) = (l'[k]?.map fun a => (a, f' a)) := by
    intro k
    by_cases hk : k < T
    · exact congrFun e ⟨k, hk⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
  have hll : l = l' := by
    apply List.ext_getElem?
    intro k
    have := congrArg (Option.map Prod.fst) (hk k)
    simpa [Option.map_map, Function.comp_def] using this
  have hss : s = s' := by
    rw [← sort_toFinset (r := (· ≤ ·)) s, ← sort_toFinset (r := (· ≤ ·)) s']
    exact congrArg List.toFinset hll
  refine ⟨hss, funext fun a => ?_⟩
  by_cases ha : a ∈ s
  · have hal : a ∈ l := by simp only [l, mem_sort]; exact ha
    obtain ⟨k, hk', hka⟩ := List.getElem_of_mem hal
    have h1 := hk k
    rw [List.getElem?_eq_getElem hk', ← hll, List.getElem?_eq_getElem hk'] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, hka] at h1
    exact h1.2
  · rw [hf a ha, hf' a (hss ▸ ha)]

end FS

/-! ### The local values of a present vertex -/

section VVal

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma card_le_massG (S : Finset (PV x C b)) : S.card ≤ massG S := by
  unfold massG
  rw [card_eq_sum_ones]
  refine sum_le_sum fun y _ => ?_
  unfold pMass potMass
  split_ifs
  · exact Nat.one_le_pow _ _ (by norm_num)
  · exact le_rfl

/-- The encoding of the computed fields. -/
abbrev CompE (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C)) :=
  Option (Batch7.PF.BW (WcG x C)) × Batch7.PF.BW (rmaxG x C b) × Bool ×
    (Fin (params x).Be → Option (PV x C b × Batch7.PF.BW (rmaxG x C b))) ×
    Option (PV x C b × Fin (KmaxG x + 1)) × Fin (DG x C * (params x).Be + 1)

/-- The encoding map of the computed fields. -/
noncomputable def encC (c : CompG b) : CompE x C b :=
  (c.copy, c.rcd, c.act, encFS (params x).Be c.S c.srec, c.ptr, c.Fv)

lemma encC_inj {z : PV x C b} {c c' : CompG b} (hc : CompShapeG z c) (hc' : CompShapeG z c')
    (e : encC c = encC c') : c = c' := by
  simp only [encC, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  have hs := (card_le_massG c.S).trans hc.2.2.1
  have hs' := (card_le_massG c'.S).trans hc'.2.2.1
  obtain ⟨eS, ef⟩ := encFS_inj hs hs' hc.2.2.2.2.2.1 hc'.2.2.2.2.2.1 e4
  cases c; cases c'
  simp only at e1 e2 e3 e5 e6 eS ef
  subst e1 e2 e3 e5 e6 eS ef
  rfl

/-- The encoding of a present vertex's local value. -/
noncomputable def encV {z : PV x C b} (v : VValG b z) : PrimG x C × CompE x C b := (v.1.1, encC v.1.2)

lemma encV_inj {z : PV x C b} : Function.Injective (encV (z := z)) := by
  intro v v' e
  simp only [encV, Prod.mk.injEq] at e
  apply Subtype.ext
  exact Prod.ext e.1 (encC_inj v.2.2 v'.2.2 e.2)

lemma card_codeW_le (w : ℕ) : Fintype.card (CodeW w) ≤ 2 ^ (20 * (w + 1)) := by
  rw [Fintype.card_coe]
  have : Batch7.PF.codeSet w ⊆ codesM w := fun κ h => mem_codesM le_rfl h
  have := card_codesM_le w
  have := card_le_card ‹Batch7.PF.codeSet w ⊆ codesM w›
  omega

lemma card_EI_le (hx : x.Hyp B C) (hC : 1 ≤ C) : Fintype.card (EI x C) ≤ 2 ^ (50 * Q B C x + 30) := by
  have e : Fintype.card (EI x C) = Fintype.card (Fin (DG x C) × Bool × Bool × Option (CodeW (wN x C))) :=
    Fintype.card_congr ⟨fun e => (e.j, e.b, e.mb, e.code), fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [e]
  have hD : DG x C ≤ 2 ^ Q B C x := by
    unfold DG; exact (D_le_Q hC).trans (Nat.lt_two_pow_self).le
  have hw := wN_le_Q (C := C) hx
  refine bits_mono (bits_prod (bits_fin hD) (bits_prod bits_bool (bits_prod bits_bool
    (bits_option (card_codeW_le _))))) ?_
  omega

lemma card_PrimG_le (hx : x.Hyp B C) (hC : 1 ≤ C) : Fintype.card (PrimG x C) ≤ 2 ^ (64 * Q B C x) := by
  have e : Fintype.card (PrimG x C) = Fintype.card (EI x C × Option (Fin (DG x C)) × Option (Fin (DG x C))) :=
    Fintype.card_congr ⟨fun e => (e.own, e.bdm, e.bdp), fun p => ⟨p.1, p.2.1, p.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [e]
  have hD : DG x C ≤ 2 ^ Q B C x := by
    unfold DG; exact (D_le_Q hC).trans (Nat.lt_two_pow_self).le
  have h40 := Q_ge B C x 40 (by norm_num)
  refine bits_mono (bits_prod (card_EI_le hx hC) (bits_prod (bits_option (bits_fin hD))
    (bits_option (bits_fin hD)))) ?_
  omega

lemma Be_le_Q : (params x).Be ≤ Q B C x := by
  have h1 : (params x).Be = ell x.Ngen ^ 2 := rfl
  have h2 := four_ell_sq_le (N := x.Ngen)
  have h3 := pow_lam_le_cube (N := x.Ngen) 2
  refine le_Q (a := 2) ?_ (by have := KB_ge B C; omega)
  rw [params_lam]; omega

lemma Kmax_le : KmaxG x ≤ Q B C x :=
  (Nat.log_le_self 2 _).trans Be_le_Q

lemma succ_le_two_pow_Q {m : ℕ} (h : m ≤ Q B C x ^ 3) : m + 1 ≤ 2 ^ Q B C x := by
  have := Q_pow_le_two_pow_Q B C x 4 (by norm_num)
  have h2 : Q B C x ^ 3 < Q B C x ^ 4 :=
    Nat.pow_lt_pow_right (by have := Q_ge B C x 2 (by norm_num); omega) (by norm_num)
  omega

lemma card_VValG_le (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    (z : PV x C b) : Fintype.card (VValG b z) ≤ 2 ^ (Q B C x ^ 3) := by
  refine (Fintype.card_le_of_injective _ (encV_inj (z := z))).trans ?_
  have hW := WcG_le hx hC
  have hr := rmaxG_le hx hC hb
  have hPV : nPV x C b ≤ 2 ^ (2 * Q B C x) := by have := nPV_le_Q hx hb; omega
  have hK : KmaxG x + 1 ≤ 2 ^ Q B C x := succ_le_two_pow_Q ((Kmax_le (B := B) (C := C)).trans (le_Q_pow (a := 1) (by simp) (by norm_num)))
  have hBe := Be_le_Q (B := B) (C := C) (x := x)
  have hF : DG x C * (params x).Be + 1 ≤ 2 ^ Q B C x := by
    apply succ_le_two_pow_Q
    have hD : DG x C ≤ Q B C x := by unfold DG; exact D_le_Q hC
    calc DG x C * (params x).Be ≤ Q B C x * Q B C x := Nat.mul_le_mul hD hBe
      _ ≤ Q B C x ^ 3 := by
        rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (Q_pos B C x)
  have hc := bits_prod (card_PrimG_le hx hC) (bits_prod (bits_option (bits_BW (WcG x C)))
    (bits_prod (bits_BW (rmaxG x C b)) (bits_prod bits_bool (bits_prod
      (bits_fun (ι := Fin (params x).Be) (bits_option (bits_prod (bits_fin hPV) (bits_BW (rmaxG x C b)))))
      (bits_prod (bits_option (bits_prod (bits_fin hPV) (bits_fin hK))) (bits_fin (by omega : DG x C * (params x).Be + 1 ≤ 2 ^ Q B C x)))))))
  refine bits_mono hc ?_
  rw [Fintype.card_fin]
  set q := Q B C x with hq
  have h4 : 4096 ≤ q := Q_ge B C x 4096 le_rfl
  clear_value q
  have e1 : (params x).Be * (2 * q + (2 * rmaxG x C b + 1) + 1) ≤ q * (143 * q + 2) :=
    Nat.mul_le_mul hBe (by omega)
  have e2 : q ^ 3 = q * q * q := by ring
  rw [e2]
  nlinarith

end VVal

end Enc8PayloadG

end G

end PaperII.Batch8
