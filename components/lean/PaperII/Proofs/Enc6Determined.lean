/-
Proofs of `enc:determined` (Paper II, Appendix A): `EncDeterminedM`, `EncDeterminedComputedM`,
`EncDeterminedUnusedM`. Do not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.DeterminedProof

open PaperII.Batch6 Loc Loc.LocalSystem

open Classical

variable {nU : ℕ} {L : LocalSystem nU} (E : FieldExt L)

/-- The second component of a term of `ℒ^+`. -/
def sndOf (t : E.sys.Term) : (δ : L.Cell) → E.Z δ := fun δ => (t δ).2

lemma pair_fst_snd (t : E.sys.Term) : E.pair (E.fst t) (sndOf E t) = t := by
  funext δ; rfl

lemma mem_ext (x : L.Term) (z : (δ : L.Cell) → E.Z δ) :
    z ∈ (Finset.univ.filter fun z => E.sys.Valid (E.pair x z)) ↔ E.sys.Valid (E.pair x z) := by
  simp

lemma fst_pair (x : L.Term) (z : (δ : L.Cell) → E.Z δ) : E.fst (E.pair x z) = x := by
  funext δ; rfl

theorem encDeterminedM : EncDeterminedM := by
  intro nU L E P
  simp only
  constructor
  · intro sound uniq
    refine ⟨?_, ?_, fun t => rfl⟩
    · intro t t' ht ht' he
      have hV := sound t ht
      have h1 := uniq _ hV
      unfold FieldExt.nExt at h1
      obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp h1
      have m1 := (mem_ext E (E.fst t) (sndOf E t)).mpr (by rw [pair_fst_snd]; exact ht)
      have m2 := (mem_ext E (E.fst t) (sndOf E t')).mpr (by rw [he, pair_fst_snd]; exact ht')
      rw [hz0, Finset.mem_singleton] at m1 m2
      rw [← pair_fst_snd E t, ← pair_fst_snd E t', he, m1, m2]
    · intro x
      constructor
      · intro hV
        have h1 := uniq _ hV
        unfold FieldExt.nExt at h1
        obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp h1
        have : z0 ∈ (Finset.univ.filter fun z => E.sys.Valid (E.pair x z)) := by
          rw [hz0]; exact Finset.mem_singleton_self _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact ⟨_, this, fst_pair E x z0⟩
      · rintro ⟨t, ht, rfl⟩; exact sound t ht
  · intro sound A
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter E.sys.Valid)
      (t := Finset.univ.filter fun x => L.Valid x ∧ P x) (g := E.fst)
      (fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢;
                      exact sound t ht)]
    apply Finset.sum_congr rfl
    intro x _
    have hc : ∀ t ∈ (Finset.univ.filter E.sys.Valid).filter (fun t => E.fst t = x),
        A (E.sys.out t) = A (L.out x) := by
      intro t ht
      simp only [Finset.mem_filter] at ht
      rw [← ht.2]; rfl
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    congr 1
    norm_cast
    unfold FieldExt.nExt
    apply Finset.card_nbij' (sndOf E) (fun z => E.pair x z)
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ht
      rw [Finset.mem_coe, mem_ext, ← ht.2, pair_fst_snd]; exact ht.1.2
    · intro z hz
      rw [Finset.mem_coe, mem_ext] at hz
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hz⟩, fst_pair E x z⟩
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      show E.pair x (sndOf E t) = t
      rw [← ht.2, pair_fst_snd]
    · intro z _; rfl

theorem encDeterminedComputedM : EncDeterminedComputedM := by
  intro nU L δ0 Z _ h NL _ nrcv hne NT _ nty npay hZ
  simp only
  constructor
  · intro t ht δ
    have := ht δ
    simp only [FieldExt.sys, computedExt, Bool.and_eq_true] at this
    exact this.1
  · intro x hx
    set E := computedExt L δ0 Z h NL nrcv hne NT nty npay
    let hval : Z δ0 := h (x δ0) (fun ψ => L.pay ψ.1 (x (L.snd ψ.1)))
    have hne' : ∀ δ, Nonempty (Z δ) := by
      intro δ
      by_cases hd : δ = δ0
      · subst hd; exact ⟨hval⟩
      · exact Fintype.card_pos_iff.mp (by rw [hZ δ hd]; omega)
    let z0 : (δ : L.Cell) → Z δ :=
      Function.update (fun δ => Classical.choice (hne' δ)) δ0 hval
    -- validity of `(x, z)` characterised
    have key : ∀ z : (δ : L.Cell) → Z δ, E.sys.Valid (E.pair x z) ↔ z δ0 = hval := by
      intro z
      constructor
      · intro hv
        have := hv δ0
        simp only [E, FieldExt.sys, computedExt, FieldExt.pair, Bool.and_eq_true] at this
        have h2 := this.2
        simp only [dite_true, Sum.elim_inl] at h2
        exact of_decide_eq_true h2
      · intro hz (δ : L.Cell)
        simp only [E, FieldExt.sys, computedExt, FieldExt.pair, Bool.and_eq_true]
        refine ⟨hx δ, ?_⟩
        by_cases hd : δ = δ0
        · rw [dite_cond_eq_true (eq_true hd)]
          cases hd
          exact decide_eq_true hz
        · rw [dite_cond_eq_false (eq_false hd)]
    unfold FieldExt.nExt
    rw [Finset.card_eq_one]
    refine ⟨z0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key z0).mpr (by simp [z0])⟩
    · intro z hz
      have hz2 := (key z).mp (Finset.mem_filter.mp hz).2
      funext δ
      by_cases hd : δ = δ0
      · subst hd; simp [z0, hz2]; rfl
      · exact Fintype.card_le_one_iff.mp (le_of_eq (hZ δ hd)) (z δ) (z0 δ)

/-- Validity of `(x, z)` does not change when `z` is changed at an unused field. -/
lemma valid_update (δ : L.Cell)
    (hchk : ∀ x z z' p, E.chk δ (x, z) p = E.chk δ (x, z') p)
    (hpay : ∀ ψ, E.snd ψ = δ → ∀ x z z', E.pay ψ (x, z) = E.pay ψ (x, z'))
    (x : L.Term) (z z' : (δ : L.Cell) → E.Z δ) (hzz : ∀ δ', δ' ≠ δ → z δ' = z' δ') :
    E.sys.Valid (E.pair x z) ↔ E.sys.Valid (E.pair x z') := by
  have hp : (fun ψ : E.Link => E.pay ψ (x (E.snd ψ), z (E.snd ψ))) =
      fun ψ => E.pay ψ (x (E.snd ψ), z' (E.snd ψ)) := by
    funext ψ
    by_cases hs : E.snd ψ = δ
    · exact hpay ψ hs _ _ _
    · rw [hzz _ hs]
  have hv : ∀ w : (δ : L.Cell) → E.Z δ, E.sys.Valid (E.pair x w) ↔
      ∀ δ', E.chk δ' (x δ', w δ') (fun ψ => E.pay ψ.1 (x (E.snd ψ.1), w (E.snd ψ.1))) = true :=
    fun w => Iff.rfl
  rw [hv, hv]
  apply forall_congr'
  intro δ'
  have hp' : (fun ψ : {ψ // E.rcv ψ = δ'} => E.pay ψ.1 (x (E.snd ψ.1), z (E.snd ψ.1))) =
      fun ψ => E.pay ψ.1 (x (E.snd ψ.1), z' (E.snd ψ.1)) := by
    funext ψ; exact congrFun hp ψ.1
  rw [hp']
  by_cases hd : δ' = δ
  · subst hd; rw [hchk]
  · rw [hzz _ hd]

theorem encDeterminedUnusedM : EncDeterminedUnusedM := by
  intro nU L E δ hchk hpay
  have hdvd : ∀ x, Fintype.card (E.Z δ) ∣ E.nExt x := by
    intro x
    unfold FieldExt.nExt
    rw [Finset.card_filter]
    let e := Equiv.piSplitAt δ E.Z
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    apply Finset.dvd_sum
    intro r _
    have hinv : ∀ a a' : E.Z δ, E.sys.Valid (E.pair x (e.symm (a, r))) ↔
        E.sys.Valid (E.pair x (e.symm (a', r))) := by
      intro a a'
      apply valid_update E δ hchk hpay
      intro δ' hd
      simp [e, Equiv.piSplitAt, hd]
    by_cases hn : Nonempty (E.Z δ)
    · obtain ⟨a0⟩ := hn
      rw [Finset.sum_congr rfl (fun a _ => by
        rw [show (if E.sys.Valid (E.pair x (e.symm (a, r))) then 1 else 0) =
          (if E.sys.Valid (E.pair x (e.symm (a0, r))) then 1 else 0) from by
            simp only [hinv a a0]])]
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
      exact dvd_mul_right _ _
    · rw [not_nonempty_iff] at hn
      simp
  refine ⟨hdvd, ?_⟩
  intro h2 P ⟨x, hx⟩ hall
  have := Nat.le_of_dvd one_pos (hall x hx ▸ hdvd x)
  omega

end PaperII.Batch6.DeterminedProof

#print axioms PaperII.Batch6.DeterminedProof.encDeterminedM
#print axioms PaperII.Batch6.DeterminedProof.encDeterminedComputedM
#print axioms PaperII.Batch6.DeterminedProof.encDeterminedUnusedM
