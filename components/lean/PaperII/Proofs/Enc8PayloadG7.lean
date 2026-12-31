/-
Paper II, Appendix A, Part G, `enc:payload`: counting local values. The slots of one level that pass
the pointer domains are at most `2^{Q⁴}`; the values of the vertex part of a potential vertex are at
most `2^{Q³}`; bounded words of width `m` are at most `2^{2m+1}`.
-/
import PaperII.Proofs.Enc8PayloadG6

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

/-! ### Generic -/

lemma card_filter_le_of_injOn {α β : Type*} [Fintype α] [Fintype β] (p : α → Prop) (f : α → β)
    (hf : ∀ a, p a → ∀ a', p a' → f a = f a' → a = a') : (univ.filter p).card ≤ Fintype.card β := by
  refine card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro a ha a' ha' e
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
  exact hf a ha a' ha' e

lemma card_BW (m : ℕ) : Fintype.card (Batch7.PF.BW m) ≤ 2 ^ (2 * m + 1) := by
  have e : Fintype.card (Batch7.PF.BW m) = Fintype.card (Σ l : Fin (m + 1), (Fin l → Bool)) :=
    Fintype.card_congr ⟨fun w => ⟨w.1, w.2⟩, fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [e, Fintype.card_sigma]
  calc ∑ l : Fin (m + 1), Fintype.card (Fin l → Bool) ≤ ∑ _l : Fin (m + 1), 2 ^ m := by
        refine sum_le_sum fun l _ => ?_
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (m + 1) * 2 ^ m := by simp
    _ ≤ 2 ^ (m + 1) * 2 ^ m := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

lemma prod_le_two_pow {ι : Type*} [Fintype ι] (f : ι → ℕ) (E : ℕ) (h : ∀ i, f i ≤ 2 ^ E) :
    ∏ i, f i ≤ 2 ^ (E * Fintype.card ι) := by
  calc ∏ i, f i ≤ (2 ^ E) ^ (univ : Finset ι).card := Finset.prod_le_pow_card _ _ _ fun i _ => h i
    _ = 2 ^ (E * Fintype.card ι) := by rw [← pow_mul, card_univ]

/-! ### Slots -/

section Slots

variable {n : ℕ}

/-- The encoding of a slot whose list has at most `T` entries. -/
abbrev SlotE (n i T : ℕ) := Bool × Option (Fin n) × Option (Fin n) × Option (Fin n) × Option (Fin n) ×
  Option (Cert n i) × Option (Cert n i) × (Fin T → Option (Fin n × Option (Fin n) × Option (Cert n i)))

/-- The encoding map. -/
def encS {i : ℕ} (T : ℕ) (s : Slot n i) : SlotE n i T :=
  (s.sel, s.own, s.thr, s.wit, s.cpW, s.ctO, s.ctW,
    fun k => ((s.lst.sort (· ≤ ·))[(k : ℕ)]?).map fun w => (w, s.cpL w, s.ctL w))

/-- The pointer domain of a slot used for counting. -/
def SlotDom {i : ℕ} (T : ℕ) (s : Slot n i) : Prop :=
  s.lst.card ≤ T ∧ ∀ w, w ∉ s.lst → s.cpL w = none ∧ s.ctL w = none

lemma encS_inj {i T : ℕ} {s s' : Slot n i} (hs : SlotDom T s) (hs' : SlotDom T s')
    (e : encS T s = encS T s') : s = s' := by
  simp only [encS, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  set l := s.lst.sort (· ≤ ·)
  set l' := s'.lst.sort (· ≤ ·)
  have hl : l.length ≤ T := by simp only [l, length_sort]; exact hs.1
  have hl' : l'.length ≤ T := by simp only [l', length_sort]; exact hs'.1
  have hk : ∀ k : ℕ, (l[k]?.map fun w => (w, s.cpL w, s.ctL w)) = (l'[k]?.map fun w => (w, s'.cpL w, s'.ctL w)) := by
    intro k
    by_cases hk : k < T
    · exact congrFun e8 ⟨k, hk⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
  have hll : l = l' := by
    apply List.ext_getElem?
    intro k
    have := congrArg (Option.map Prod.fst) (hk k)
    simpa [Option.map_map, Function.comp_def] using this
  have hlst : s.lst = s'.lst := by
    rw [← sort_toFinset (r := (· ≤ ·)) s.lst, ← sort_toFinset (r := (· ≤ ·)) s'.lst]
    exact congrArg List.toFinset hll
  have hcp : ∀ w, s.cpL w = s'.cpL w ∧ s.ctL w = s'.ctL w := by
    intro w
    by_cases hw : w ∈ s.lst
    · have hwl : w ∈ l := by simp only [l, mem_sort]; exact hw
      obtain ⟨k, hk', hkw⟩ := List.getElem_of_mem hwl
      have h1 := hk k
      rw [List.getElem?_eq_getElem hk', ← hll, List.getElem?_eq_getElem hk'] at h1
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, hkw] at h1
      exact ⟨h1.2.1, h1.2.2⟩
    · have hw' : w ∉ s'.lst := hlst ▸ hw
      exact ⟨(hs.2 w hw).1.trans (hs'.2 w hw').1.symm, (hs.2 w hw).2.trans (hs'.2 w hw').2.symm⟩
  apply (Slot.equiv n i).injective
  simp only [Slot.equiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  exact ⟨e1, e2, hlst, e3, e4, funext fun w => (hcp w).1, e5, e6, funext fun w => (hcp w).2, e7⟩

lemma card_cert_le {i A : ℕ} (hn : n + 1 ≤ 2 ^ A) : Fintype.card (Cert n i) + 1 ≤ 2 ^ (2 * i * A + 1) := by
  simp only [Cert, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  have h1 : (n * n) ^ i ≤ (2 ^ A * 2 ^ A) ^ i := Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _
  have e : (2 ^ A * 2 ^ A) ^ i = 2 ^ (2 * i * A) := by rw [← pow_add, ← pow_mul]; congr 1; ring
  rw [e] at h1
  have : 2 ^ (2 * i * A + 1) = 2 * 2 ^ (2 * i * A) := by rw [pow_succ]; ring
  have := Nat.one_le_two_pow (n := 2 * i * A)
  omega

lemma card_SlotE_le {i T A : ℕ} (hn : n + 1 ≤ 2 ^ A) :
    Fintype.card (SlotE n i T) ≤ 2 ^ (1 + 4 * A + 2 * (2 * i * A + 1) + T * (A + A + (2 * i * A + 1) + 1)) := by
  have hc := card_cert_le (i := i) hn
  have ho : Fintype.card (Option (Fin n)) ≤ 2 ^ A := by simp; omega
  have hco : Fintype.card (Option (Cert n i)) ≤ 2 ^ (2 * i * A + 1) := by rw [Fintype.card_option]; omega
  have hen : Fintype.card (Option (Fin n × Option (Fin n) × Option (Cert n i))) ≤
      2 ^ (A + A + (2 * i * A + 1) + 1) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h1 : n * ((n + 1) * (Fintype.card (Cert n i) + 1)) ≤ 2 ^ A * (2 ^ A * 2 ^ (2 * i * A + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul hn hc)
    have e : 2 ^ A * (2 ^ A * 2 ^ (2 * i * A + 1)) = 2 ^ (A + A + (2 * i * A + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [e] at h1
    have : 2 ^ (A + A + (2 * i * A + 1) + 1) = 2 * 2 ^ (A + A + (2 * i * A + 1)) := by rw [pow_succ]; ring
    have := Nat.one_le_two_pow (n := A + A + (2 * i * A + 1))
    omega
  simp only [SlotE, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  calc 2 * (Fintype.card (Option (Fin n)) * (Fintype.card (Option (Fin n)) * (Fintype.card (Option (Fin n)) *
      (Fintype.card (Option (Fin n)) * (Fintype.card (Option (Cert n i)) * (Fintype.card (Option (Cert n i)) *
        Fintype.card (Option (Fin n × Option (Fin n) × Option (Cert n i))) ^ T))))))
      ≤ 2 * (2 ^ A * (2 ^ A * (2 ^ A * (2 ^ A * (2 ^ (2 * i * A + 1) * (2 ^ (2 * i * A + 1) *
        (2 ^ (A + A + (2 * i * A + 1) + 1)) ^ T)))))) := by
        gcongr
    _ = 2 ^ (1 + 4 * A + 2 * (2 * i * A + 1) + T * (A + A + (2 * i * A + 1) + 1)) := by
        rw [← pow_mul]
        simp only [← pow_add, ← pow_succ']
        congr 1; ring

end Slots

end Enc8PayloadG

end G

end PaperII.Batch8
