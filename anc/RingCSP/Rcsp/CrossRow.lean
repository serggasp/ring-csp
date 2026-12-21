module

public import RingCSP.Rcsp.OneBit

@[expose] public section

namespace RingCSP.Rcsp.Cross

open Finset

variable {lam : ℕ}

/-- Product over `univ` split along `S`, for a function that is `A` on `S` and `B` off `S`. -/
private lemma prod_ite_split' (S : Finset (Fin lam)) {M : Type*} [CommMonoid M]
    (A B : Fin lam → M) :
    ∏ i, (if i ∈ S then A i else B i) = (∏ i ∈ S, A i) * ∏ i ∈ Sᶜ, B i := by
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · exact Finset.prod_congr rfl (fun i hi => by simp [hi])
  · exact Finset.prod_congr rfl (fun i hi => by simp [Finset.mem_compl.mp hi])

/-- Product over `univ` split along `S`. -/
private lemma prod_univ_split' (S : Finset (Fin lam)) (F : Fin lam → ℤ) :
    ∏ i, F i = (∏ i ∈ S, F i) * ∏ i ∈ Sᶜ, F i :=
  (Finset.prod_mul_prod_compl S F).symm

/-- The one-letter weight: on `i ∈ S` only the letter `s` survives, with weight `Δ₁`;
off `S` the letter `ψ` contributes `ψ(x,y) ψ̃(u,v)`. -/
private def Hl (S : Finset (Fin lam)) (x y u v : Word lam) (i : Fin lam) (ψ : RL) : ℤ :=
  if i ∈ S then (if ψ = RL.s then sgn (x i) (y i) * -(sgn (u i) (v i)) else 0)
  else ψ.val (x i) (y i) * ψ.partner (u i) (v i)

private lemma term_eq_sum_Hl (S : Finset (Fin lam)) (x y u v : Word lam) :
    term S x y u v = ∑ ω : Fin lam → RL, ∏ i, Hl S x y u v i (ω i) := by
  have hG : ∀ i : Fin lam,
      (if i ∈ S then D1 (x i) (y i) (u i) (v i) else D0 (x i) (y i) (u i) (v i))
        = ∑ ψ : RL, Hl S x y u v i ψ := by
    intro i
    by_cases hi : i ∈ S
    · simp [Hl, hi, D1_row]
    · simp only [Hl, hi, ↓reduceIte, D0_row]
  have hterm : term S x y u v
      = ∏ i, (if i ∈ S then D1 (x i) (y i) (u i) (v i) else D0 (x i) (y i) (u i) (v i)) := by
    unfold term
    rw [← prod_ite_split' S]
  rw [hterm]
  simp only [hG]
  rw [Fintype.prod_sum]

private lemma prod_Hl_eq (S : Finset (Fin lam)) (x y u v : Word lam) (ω : Fin lam → RL) :
    ∏ i, Hl S x y u v i (ω i) =
      if (∀ i ∈ S, ω i = RL.s) then
        tauRow ω x y * ((∏ i ∈ S, -(sgn (u i) (v i))) * ∏ i ∈ Sᶜ, (ω i).partner (u i) (v i))
      else 0 := by
  simp only [Hl]
  rw [prod_ite_split' S]
  unfold tauRow
  rw [prod_univ_split' S]
  rw [Finset.prod_ite_zero]
  split_ifs with h
  · have hS : ∏ i ∈ S, (ω i).val (x i) (y i) = ∏ i ∈ S, sgn (x i) (y i) :=
      Finset.prod_congr rfl (fun i hi => by rw [h i hi]; rfl)
    rw [hS, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  · simp

private lemma betaRow_eq_zero_of_not_mem (ω : Fin lam → RL) (h : ω ∉ Lrow lam)
    (u v : Word lam) : betaRow ω u v = 0 := by
  unfold betaRow
  apply Finset.sum_eq_zero
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨hsub, hcard⟩ := hS
  exfalso
  apply h
  unfold Lrow
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  have hSZ : S ⊆ univ.filter (fun i => ω i = RL.s) := by
    intro i hi
    simp [Finset.mem_filter, hsub i hi]
  have hc := Finset.card_le_card hSZ
  have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin lam)))
    (fun i => ω i = RL.s)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma sum_fixed_omega (x y u v : Word lam) (ω : Fin lam → RL) :
    ∑ S ∈ (univ : Finset (Finset (Fin lam))).filter (fun S => lam ≤ 2 * S.card),
        ∏ i, Hl S x y u v i (ω i)
      = tauRow ω x y * betaRow ω u v := by
  simp only [prod_Hl_eq]
  unfold betaRow
  simp only [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h1 : ∀ i ∈ S, ω i = RL.s <;> by_cases h2 : lam ≤ 2 * S.card <;> simp [h1, h2]

theorem Trow_eq_sum {lam : ℕ} (x y u v : Word lam) :
    Trow x y u v = ∑ ω ∈ Lrow lam, tauRow ω x y * betaRow ω u v := by
  unfold Trow
  simp only [term_eq_sum_Hl]
  rw [Finset.sum_comm]
  simp only [sum_fixed_omega]
  symm
  apply Finset.sum_subset (Finset.subset_univ (Lrow lam))
  intro ω _ hω
  rw [betaRow_eq_zero_of_not_mem ω hω, mul_zero]

end RingCSP.Rcsp.Cross
