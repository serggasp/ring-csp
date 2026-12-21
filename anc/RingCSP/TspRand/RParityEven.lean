module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- **M11.** -/
theorem colourings_even {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Fin n) (hb : Function.Bijective s)
    (hs : ¬ ∀ v w : Fin n, ∃ j : ℕ, s^[j] v = w) :
    Even (Finset.univ.filter fun κ : Fin n → Bool => ColOK s κ).card := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  -- `s` has finite order
  obtain ⟨k, hk1, hkid⟩ : ∃ k : ℕ, 1 ≤ k ∧ ∀ x, s^[k] x = x := by
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s hb
    refine ⟨orderOf σ, orderOf_pos σ, fun x => ?_⟩
    have h1 : (⇑σ)^[orderOf σ] = ⇑(σ ^ orderOf σ) := (Equiv.Perm.coe_pow σ _).symm
    have h2 : (⇑σ : Fin n → Fin n) = s := rfl
    rw [← h2, h1, pow_orderOf_eq_one]; rfl
  let U : Fin n → Prop := fun w => ∃ j, s^[j] z = w
  have hUs : ∀ v, U (s v) ↔ U v := by
    intro v
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨k - 1 + j, ?_⟩
      rw [Function.iterate_add_apply, hj, ← Function.iterate_succ_apply,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hk1, hkid]
    · rintro ⟨j, hj⟩
      exact ⟨j + 1, by rw [Function.iterate_succ_apply', hj]⟩
  have hUz : U z := ⟨0, rfl⟩
  -- some vertex outside the cycle of `0`
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, ¬ U v₁ := by
    by_contra hcon
    push Not at hcon
    apply hs
    intro v w
    obtain ⟨a, ha⟩ := hcon v
    obtain ⟨b, hb'⟩ := hcon w
    have hz' : s^[k * a - a] v = z := by
      rw [← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel
        (Nat.le_mul_of_pos_left a hk1)]
      clear ha hb'
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hkid, ih]
    exact ⟨b + (k * a - a), by rw [Function.iterate_add_apply, hz', hb']⟩
  let f : (Fin n → Bool) → (Fin n → Bool) := fun κ v => if U v then κ v else !κ v
  have hf_ok : ∀ κ, ColOK s κ → ColOK s (f κ) := by
    intro κ hκ
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · simp only [f, hUs v, hκ.1 v]
    · have : v = z := Fin.ext (by simp [hz, hv])
      subst this
      simp [f, hUz, hκ.2 _ hv]
  have hff : ∀ κ, f (f κ) = κ := by
    intro κ; funext v; by_cases h : U v <;> simp [f, h]
  have hfv : ∀ κ, f κ v₁ = !κ v₁ := by intro κ; simp [f, hv₁]
  set S := Finset.univ.filter fun κ : Fin n → Bool => ColOK s κ
  have hcard : (S.filter fun κ => κ v₁ = false).card = (S.filter fun κ => ¬ κ v₁ = false).card := by
    refine Finset.card_nbij' f f ?_ ?_ (fun κ _ => hff κ) (fun κ _ => hff κ)
    · intro κ hκ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ,
        true_and] at hκ ⊢
      exact ⟨hf_ok κ hκ.1, by rw [hfv, hκ.2]; simp⟩
    · intro κ hκ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ,
        true_and] at hκ ⊢
      exact ⟨hf_ok κ hκ.1, by rw [hfv]; simpa using hκ.2⟩
  rw [← Finset.card_filter_add_card_filter_not (fun κ => κ v₁ = false), hcard]
  exact ⟨_, rfl⟩

end RingCSP.TspRand
