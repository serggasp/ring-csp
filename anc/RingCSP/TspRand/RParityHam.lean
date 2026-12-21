module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- **M10.** -/
theorem colourings_ham {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Fin n)
    (hs : ∀ v w : Fin n, ∃ j : ℕ, s^[j] v = w) :
    (Finset.univ.filter fun κ : Fin n → Bool => ColOK s κ).card = 1 := by
  -- `κ` is constant along orbits of `s`
  have RParityHam_iter : ∀ κ : Fin n → Bool, ColOK s κ → ∀ (j : ℕ) (v : Fin n),
      κ (s^[j] v) = κ v := by
    intro κ hκ j
    induction j with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply', hκ.1, ih]
  let RParityHam_z : Fin n := ⟨0, hn⟩
  -- every admissible `κ` is the constant `false`
  have RParityHam_key : ∀ κ : Fin n → Bool, ColOK s κ → κ = fun _ => false := by
    intro κ hκ
    funext v
    show κ v = false
    obtain ⟨j, hj⟩ := hs RParityHam_z v
    rw [← hj, RParityHam_iter κ hκ j RParityHam_z]
    exact hκ.2 RParityHam_z rfl
  rw [Finset.card_eq_one]
  refine ⟨fun _ => false, ?_⟩
  ext κ
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hκ⟩
    exact RParityHam_key κ hκ
  · rintro rfl
    exact ⟨Finset.mem_univ _, fun v => rfl, fun v _ => rfl⟩

end RingCSP.TspRand
