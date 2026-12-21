module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private lemma balMaps_classCard_comp {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (π : ι → Fin K) (σ : Equiv.Perm ι) (A : Fin K) :
    (Finset.univ.filter fun a => (π ∘ σ.symm) a = A).card =
      (Finset.univ.filter fun a => π a = A).card := by
  symm
  refine Finset.card_equiv σ ?_
  intro i
  simp

private lemma balMaps_filter_comp {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (π : ι → Fin K) (σ : Equiv.Perm ι) (A : Fin K) :
    (Finset.univ.filter fun a => (π ∘ σ.symm) a = A) =
      (Finset.univ.filter fun a => π a = A).map σ.toEmbedding := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_map,
    Equiv.coe_toEmbedding]
  constructor
  · intro h; exact ⟨σ.symm x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

private lemma balMaps_exists_perm {ι : Type} [Fintype ι] [DecidableEq ι] (U U' : Finset ι)
    (h : U.card = U'.card) : ∃ σ : Equiv.Perm ι, U.map σ.toEmbedding = U' := by
  have h1 : Fintype.card {x // x ∈ U} = Fintype.card {x // x ∈ U'} := by simpa using h
  have h2 : Fintype.card {x // ¬ x ∈ U} = Fintype.card {x // ¬ x ∈ U'} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h1) (Fintype.equivOfCardEq h2), ?_⟩
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_map, h])
  intro y hy
  simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp [Equiv.subtypeCongr, Equiv.sumCompl, hx]

private lemma balMaps_fiberCard_le {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (A : Fin K)
    (U U' : Finset ι) (h : U.card = U'.card) :
    ((balMaps ι K).filter fun π => (Finset.univ.filter fun a => π a = A) = U).card ≤
      ((balMaps ι K).filter fun π => (Finset.univ.filter fun a => π a = A) = U').card := by
  obtain ⟨σ, hσ⟩ := balMaps_exists_perm U U' h
  refine Finset.card_le_card_of_injOn (fun π => π ∘ σ.symm) ?_ ?_
  · intro π hπ
    rw [Finset.mem_coe] at hπ ⊢
    simp only [balMaps, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    refine ⟨fun B => by rw [balMaps_classCard_comp]; exact hπ.1 B, ?_⟩
    rw [balMaps_filter_comp, hπ.2, hσ]
  · intro π _ π' _ he
    funext x
    have := congrFun he (σ x)
    simpa using this

private lemma balMaps_fiberCard_mul {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (A : Fin K)
    (U : Finset ι) (hU : U.card = Fintype.card ι / K) :
    ((balMaps ι K).filter fun π => (Finset.univ.filter fun a => π a = A) = U).card *
        (Fintype.card ι).choose (Fintype.card ι / K) = (balMaps ι K).card := by
  have hmaps : Set.MapsTo (fun π : ι → Fin K => Finset.univ.filter fun a => π a = A)
      (balMaps ι K : Set (ι → Fin K))
      ((Finset.univ : Finset ι).powersetCard (Fintype.card ι / K) : Set (Finset ι)) := by
    intro π hπ
    rw [Finset.mem_coe] at hπ ⊢
    simp only [balMaps, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ] at hπ ⊢
    exact hπ A
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl (g := fun _ => ((balMaps ι K).filter fun π =>
      (Finset.univ.filter fun a => π a = A) = U).card)]
  · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]
  · intro U' hU'
    rw [Finset.mem_powersetCard] at hU'
    exact le_antisymm (balMaps_fiberCard_le K A U' U (by rw [hU'.2, hU]))
      (balMaps_fiberCard_le K A U U' (by rw [hU'.2, hU]))

theorem balMaps_nonempty {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (hK : 1 ≤ K)
    (hdiv : K ∣ Fintype.card ι) : (balMaps ι K).Nonempty := by
  obtain ⟨m, hm⟩ := hdiv
  have hm' : Fintype.card ι / K = m := by
    rw [hm, Nat.mul_div_cancel_left _ (by omega)]
  have hc : Fintype.card ι = Fintype.card (Fin K × Fin m) := by simp [hm]
  set e := Fintype.equivOfCardEq hc
  refine ⟨fun a => (e a).1, ?_⟩
  simp only [balMaps, Finset.mem_filter, Finset.mem_univ, true_and, hm']
  intro A
  rw [Finset.card_equiv e (t := Finset.univ.filter fun x : Fin K × Fin m => x.1 = A)
    (by intro i; simp)]
  rw [show (Finset.univ.filter fun x : Fin K × Fin m => x.1 = A) = {A} ×ˢ Finset.univ by
    ext ⟨a, b⟩; simp [eq_comm]]
  simp

theorem balMaps_fiber {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (hK : 1 ≤ K)
    (hdiv : K ∣ Fintype.card ι) (A : Fin K) (p : Finset ι → Prop) [DecidablePred p] :
    (((balMaps ι K).filter fun π => p (Finset.univ.filter fun a => π a = A)).card : ℝ) *
        ((Fintype.card ι).choose (Fintype.card ι / K) : ℕ) =
      ((balMaps ι K).card : ℝ) *
        (((Finset.univ : Finset ι).powersetCard (Fintype.card ι / K)).filter p).card := by
  norm_cast
  set S := ((Finset.univ : Finset ι).powersetCard (Fintype.card ι / K)).filter p
  have hmaps : Set.MapsTo (fun π : ι → Fin K => Finset.univ.filter fun a => π a = A)
      (((balMaps ι K).filter fun π => p (Finset.univ.filter fun a => π a = A)) :
        Set (ι → Fin K)) (S : Set (Finset ι)) := by
    intro π hπ
    rw [Finset.mem_coe] at hπ ⊢
    simp only [balMaps, Finset.mem_filter, Finset.mem_univ, true_and, S,
      Finset.mem_powersetCard, Finset.subset_univ] at hπ ⊢
    exact ⟨hπ.1 A, hπ.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul, Finset.card_eq_sum_ones S,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  simp only [S, Finset.mem_filter, Finset.mem_powersetCard] at hU
  rw [Finset.filter_filter, mul_one, ← balMaps_fiberCard_mul K A U hU.1.2]
  congr 2
  ext π
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h0, _, h⟩; exact ⟨h0, h⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, h ▸ hU.2, h⟩

end RingCSP.A3
