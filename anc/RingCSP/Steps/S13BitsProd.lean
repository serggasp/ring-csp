module

public import RingCSP.Steps.BitsDefs
public import RingCSP.Steps.S12BitsT
public import RingCSP.Rcsp.PcB3Coord
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- The join of two partitions: the parts of `β` and `γ` together. -/
private def FILE_join {E E' : ℕ} (β : Nat.Partition E) (γ : Nat.Partition E') :
    Nat.Partition (E + E') where
  parts := β.parts + γ.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.1 hi with h | h
    · exact β.parts_pos h
    · exact γ.parts_pos h
  parts_sum := by
    rw [Multiset.sum_add, β.parts_sum, γ.parts_sum]

private theorem FILE_eP_join {E E' : ℕ} (β : Nat.Partition E) (γ : Nat.Partition E') :
    eP (FILE_join β γ) = eP β * eP γ := by
  unfold eP eM
  show ((β.parts + γ.parts).map eN).prod = ((β.parts.map eN).prod) * ((γ.parts.map eN).prod)
  rw [Multiset.map_add, Multiset.prod_add]

private theorem FILE_el1_nonneg (E : ℕ) (q : V) : 0 ≤ el1 E q := by
  unfold el1
  exact Finset.sum_nonneg fun β _ => abs_nonneg _

theorem el1_mul_le (E E' : ℕ) (q q' : V) (hq : q ∈ VE E) (hq' : q' ∈ VE E') :
    el1 (E + E') (q * q') ≤ el1 E q * el1 E' q' := by
  have hexp : q * q' = ∑ β : Nat.Partition E, ∑ γ : Nat.Partition E',
      (coordE E β q * coordE E' γ q') • eP (FILE_join β γ) := by
    conv_lhs => rw [coordE_expand E q hq]
    conv_lhs => rw [coordE_expand E' q' hq']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [FILE_eP_join, smul_mul_smul_comm]
  have hcoord : ∀ δ : Nat.Partition (E + E'), coordE (E + E') δ (q * q') =
      ∑ β : Nat.Partition E, ∑ γ : Nat.Partition E',
        (coordE E β q * coordE E' γ q') * (if FILE_join β γ = δ then 1 else 0) := by
    intro δ
    rw [hexp, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul, coordE_eP, smul_eq_mul]
  have hind : ∀ β : Nat.Partition E, ∀ γ : Nat.Partition E',
      ∑ δ : Nat.Partition (E + E'), (if FILE_join β γ = δ then (1 : ℚ) else 0) = 1 := by
    intro β γ
    simp
  unfold el1
  simp only [hcoord]
  calc ∑ δ : Nat.Partition (E + E'), |∑ β : Nat.Partition E, ∑ γ : Nat.Partition E',
        (coordE E β q * coordE E' γ q') * (if FILE_join β γ = δ then 1 else 0)|
      ≤ ∑ δ : Nat.Partition (E + E'), ∑ β : Nat.Partition E, ∑ γ : Nat.Partition E',
        |coordE E β q| * |coordE E' γ q'| * (if FILE_join β γ = δ then 1 else 0) := by
        refine Finset.sum_le_sum fun δ _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
        rw [abs_mul]
        split_ifs <;> simp [abs_mul]
    _ = ∑ β : Nat.Partition E, ∑ γ : Nat.Partition E', ∑ δ : Nat.Partition (E + E'),
        |coordE E β q| * |coordE E' γ q'| * (if FILE_join β γ = δ then 1 else 0) :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun β _ => Finset.sum_comm)
    _ = ∑ β : Nat.Partition E, ∑ γ : Nat.Partition E', |coordE E β q| * |coordE E' γ q'| := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
        rw [← Finset.mul_sum, hind β γ, mul_one]
    _ = (∑ β : Nat.Partition E, |coordE E β q|) * (∑ γ : Nat.Partition E', |coordE E' γ q'|) := by
        rw [Finset.sum_mul_sum]

private theorem FILE_el1_one : el1 0 1 ≤ 1 := by
  let ρ : Nat.Partition 0 := ⟨0, fun {i} hi => by simp at hi, by simp⟩
  have hρ : (1 : V) = eP ρ := by
    unfold eP eM
    show (1 : V) = ((0 : Multiset ℕ).map eN).prod
    simp
  rw [hρ]
  unfold el1
  simp only [coordE_eP]
  have habs : ∀ x : Nat.Partition 0, |(if ρ = x then (1 : ℚ) else 0)| =
      (if ρ = x then 1 else 0) := fun x => by split_ifs <;> simp
  simp only [habs]
  rw [Finset.sum_ite_eq]
  split_ifs <;> norm_num

private theorem FILE_card_le : ∀ σ : Multiset ℕ, PosParts σ → Multiset.card σ ≤ σ.sum := by
  intro σ
  induction σ using Multiset.induction_on with
  | empty => intro _; simp
  | cons a σ ih =>
    intro hσ
    have ha : 1 ≤ a := hσ a (Multiset.mem_cons_self a σ)
    have h' : PosParts σ := fun p hp => hσ p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.card_cons, Multiset.sum_cons]
    have := ih h'
    omega

private theorem FILE_le_sum : ∀ σ : Multiset ℕ, PosParts σ → ∀ k ∈ σ, k ≤ σ.sum := by
  intro σ
  induction σ using Multiset.induction_on with
  | empty => intro _ k hk; simp at hk
  | cons a σ ih =>
    intro hσ k hk
    have h' : PosParts σ := fun p hp => hσ p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.sum_cons]
    rcases Multiset.mem_cons.1 hk with rfl | hk
    · omega
    · have := ih h' k hk
      omega

/-- `∑_{k ∈ σ} (k+1)^c ≤ (∑ σ + 1)^(c+1)` for positive parts. -/
private theorem FILE_sum_bound (c : ℕ) (σ : Multiset ℕ) (hσ : PosParts σ) :
    (σ.map fun k => (k + 1) ^ c).sum ≤ (σ.sum + 1) ^ (c + 1) := by
  have hcard := FILE_card_le σ hσ
  have hmem : ∀ x ∈ σ.map (fun k => (k + 1) ^ c), x ≤ (σ.sum + 1) ^ c := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
    have hks := FILE_le_sum σ hσ k hk
    exact Nat.pow_le_pow_left (by omega) c
  have h1 := Multiset.sum_le_card_nsmul _ _ hmem
  rw [Multiset.card_map, smul_eq_mul] at h1
  calc (σ.map fun k => (k + 1) ^ c).sum ≤ Multiset.card σ * (σ.sum + 1) ^ c := h1
    _ ≤ σ.sum * (σ.sum + 1) ^ c := Nat.mul_le_mul_right _ hcard
    _ ≤ (σ.sum + 1) * (σ.sum + 1) ^ c := Nat.mul_le_mul_right _ (by omega)
    _ = (σ.sum + 1) ^ (c + 1) := by ring

theorem bits_tpowM : ∃ c : ℕ, ∀ σ : Multiset ℕ, PosParts σ →
    el1 σ.sum (tpowM σ) ≤ 2 ^ ((σ.sum + 1) ^ c) := by
  obtain ⟨c, hc⟩ := bits_t
  refine ⟨c + 1, fun σ hσ => ?_⟩
  have key : ∀ τ : Multiset ℕ, PosParts τ →
      el1 τ.sum (tpowM τ) ≤ 2 ^ (τ.map fun k => (k + 1) ^ c).sum := by
    intro τ
    induction τ using Multiset.induction_on with
    | empty =>
      intro _
      have h0 : tpowM (0 : Multiset ℕ) = 1 := by simp [tpowM]
      simp only [Multiset.sum_zero, Multiset.map_zero, pow_zero, h0]
      exact FILE_el1_one
    | cons a τ ih =>
      intro hτ
      have ha : 1 ≤ a := hτ a (Multiset.mem_cons_self a τ)
      have hτ' : PosParts τ := fun p hp => hτ p (Multiset.mem_cons_of_mem hp)
      have hT : tpowM (a ::ₘ τ) = t a * tpowM τ := by
        unfold tpowM
        rw [Multiset.map_cons, Multiset.prod_cons]
      have hmul := el1_mul_le a τ.sum (t a) (tpowM τ) (t_mem_VE a ha) (tpowM_mem_VE τ hτ')
      have hb := hc a ha
      rw [hT, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      calc el1 (a + τ.sum) (t a * tpowM τ) ≤ el1 a (t a) * el1 τ.sum (tpowM τ) := hmul
        _ ≤ 2 ^ ((a + 1) ^ c) * 2 ^ ((τ.map fun k => (k + 1) ^ c).sum) :=
            mul_le_mul hb (ih hτ') (FILE_el1_nonneg _ _) (by positivity)
        _ = 2 ^ ((a + 1) ^ c + (τ.map fun k => (k + 1) ^ c).sum) := (pow_add _ _ _).symm
  refine (key σ hσ).trans ?_
  apply pow_le_pow_right₀ (by norm_num)
  exact FILE_sum_bound c σ hσ

end RingCSP.Steps
