/-
Paper II, Appendix A, Part G, `enc:parameters` (`G.EncParametersGM`), generic part: for a local
system and outer data that are admissible in the sense of `G.AdmG`, nonempty message domains, the
scope sizes, the number of variables by types, and the number of admissible outer data.
-/
import PaperII.Proofs.Enc7PFNX
import PaperII.Spec.Batch8h

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Loc Loc.LocalSystem PaperII.Batch7.Proofs

open Classical

section Generic

variable {nU : ℕ} (L : LocalSystem nU) {kd : L.Ty → Fin 8} {cT lT : Fin 8 → ℕ} {tc : L.Ty → ℕ}
  {aw : L.Ty → ℕ} {aB : ℕ} {o : L.OuterData}

variable {L}

lemma admG_cnt_le (h : AdmG L kd cT lT tc aw aB o) (γ : L.Chan) :
    o.cnt γ ≤ (L.potLinks γ).card := (h.2.1 γ).1

lemma admG_len_zero (h : AdmG L kd cT lT tc aw aB o) (γ : L.Chan) :
    o.cnt γ = 0 → o.len γ = 0 := fun h0 => by
  have := (h.2.1 γ).2; rw [h0, zero_mul] at this; omega

lemma admG_nonempty (h : AdmG L kd cT lT tc aw aB o) (γ : L.Chan) :
    (L.domain o γ).Nonempty :=
  domain_nonempty L o γ (admG_len_zero h γ) (admG_cnt_le h γ)

lemma sum_filter_eq (f : L.Chan → ℕ) (F : Finset L.Chan) (p : L.Chan → Prop) [DecidablePred p]
    (hF : ∀ γ, γ ∈ F ↔ p γ) : ∑ γ ∈ F, f γ = ∑ γ ∈ univ.filter p, f γ := by
  congr 1; ext γ; rw [hF]; simp

/-- **Scopes.** The scope of the constraint of block `g` has at most
`(4 + ⌈log₂|Link|⌉)(2W|Ξ_g|) + 3(2W|Ξ_g|) + |Chan| + b` variables, `W = WGof L`, when at most `b`
cells `δ_u` lie in `g`. -/
theorem scope_le_admG (h : AdmG L kd cT lT tc aw aB o) (g : Fin L.J) (bu : ℕ)
    (hu : (Finset.univ.filter fun u => L.blk (L.cellU u) = g).card ≤ bu) :
    (L.scope o g).card ≤
      (4 + Nat.clog 2 (Fintype.card L.Link)) * (2 * (WGof L * blkSizeOf L g)) +
        3 * (2 * (WGof L * blkSizeOf L g)) + Fintype.card L.Chan + bu := by
  have hcf := (h.2.2.1 g).1
  have hlf := (h.2.2.1 g).2.1
  have hci := (h.2.2.1 g).2.2.1
  have hli := (h.2.2.1 g).2.2.2
  set K := 4 + Nat.clog 2 (Fintype.card L.Link)
  set Δ := WGof L * blkSizeOf L g
  refine (scope_card L o g).trans ?_
  have hch : ∀ γ, L.nVar o γ ≤ o.cnt γ * K + 3 * o.len γ + 1 := fun γ =>
    nvar_chan L o γ (admG_cnt_le h γ)
  have hsum := Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ.filter
    (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g)) => hch γ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hcnt := sum_filter_or_le o.cnt (fun γ : L.Chan => γ.1.1 = g) (fun γ => γ.1.2.1 = g)
  have hlen := sum_filter_or_le o.len (fun γ : L.Chan => γ.1.1 = g) (fun γ => γ.1.2.1 = g)
  have hcard : (Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g)).card ≤
      Fintype.card L.Chan := Finset.card_le_univ _
  have hc2 : ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g),
      o.cnt γ ≤ 2 * Δ := by omega
  have hl2 : ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g),
      o.len γ ≤ 2 * Δ := by omega
  have := Nat.mul_le_mul_right K hc2
  have := Nat.mul_le_mul_left 3 hl2
  rw [mul_comm (2 * Δ) K] at *
  omega

lemma sum_by_kind8 (f : L.Chan → ℕ) (bd : Fin 8 → ℕ)
    (hb : ∀ κ : Fin 8, ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => kd γ.1.2.2 = κ), f γ ≤ bd κ) :
    ∑ γ, f γ ≤ ∑ κ, bd κ := by
  rw [← Finset.sum_fiberwise Finset.univ (fun γ : L.Chan => kd γ.1.2.2) f]
  exact Finset.sum_le_sum fun κ _ => hb κ

lemma admG_cnt_sum (h : AdmG L kd cT lT tc aw aB o) : ∑ γ, o.cnt γ ≤ ∑ κ, cT κ :=
  sum_by_kind8 o.cnt cT fun κ => (h.2.2.2.1 κ).1

lemma admG_len_sum (h : AdmG L kd cT lT tc aw aB o) : ∑ γ, o.len γ ≤ ∑ κ, lT κ :=
  sum_by_kind8 o.len lT fun κ => (h.2.2.2.1 κ).2

/-- The weighted counts: if `m θ ≤ m₁ θ + K aw θ`, then `Σ_γ cnt_γ m(ϑ_γ) ≤ Σ_θ tc θ m₁ θ + K aB`. -/
lemma admG_weighted (h : AdmG L kd cT lT tc aw aB o) (m m1 : L.Ty → ℕ) (K : ℕ)
    (hm : ∀ θ, m θ ≤ m1 θ + K * aw θ) :
    ∑ γ : L.Chan, o.cnt γ * m γ.1.2.2 ≤ ∑ θ, tc θ * m1 θ + K * aB := by
  have h1 : ∑ γ : L.Chan, o.cnt γ * m γ.1.2.2 ≤
      ∑ γ : L.Chan, o.cnt γ * m1 γ.1.2.2 + K * ∑ γ : L.Chan, aw γ.1.2.2 * o.cnt γ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun γ _ => ?_
    have := Nat.mul_le_mul_left (o.cnt γ) (hm γ.1.2.2)
    nlinarith
  have h2 : ∑ γ : L.Chan, o.cnt γ * m1 γ.1.2.2 ≤ ∑ θ, tc θ * m1 θ := by
    rw [← Finset.sum_fiberwise Finset.univ (fun γ : L.Chan => γ.1.2.2)]
    refine Finset.sum_le_sum fun θ _ => ?_
    have e : ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ * m1 γ.1.2.2 =
        (∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ) * m1 θ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.1 hγ).2]
    rw [e]
    exact Nat.mul_le_mul_right _ (h.2.2.2.2.1 θ)
  have h3 := h.2.2.2.2.2
  have := Nat.mul_le_mul_left K h3
  omega

/-- **The number of variables** of `𝒬_o`, by types: if the potential links of type `θ` crossing
blocks are at most `a θ 2^{m θ}`, then
`nX ≤ nU + 2Σ_θ a θ + Σ_γ cnt_γ m(ϑ_γ) + 3Σ_κ lT κ + 2Σ_κ cT κ + |Ty| J(J - 1)`. -/
theorem nX_le_admG (h : AdmG L kd cT lT tc aw aB o) (a m : L.Ty → ℕ)
    (hpot : ∀ θ, (Finset.univ.filter fun ψ => L.ty ψ = θ ∧ L.blk (L.snd ψ) ≠ L.blk (L.rcv ψ)).card ≤
      a θ * 2 ^ m θ) :
    (((L.inst o).nX : ℕ) : ℝ) ≤ (nU : ℝ) + 2 * ((∑ θ, a θ : ℕ) : ℝ) +
      ((∑ γ : L.Chan, o.cnt γ * m γ.1.2.2 : ℕ) : ℝ) + 3 * ((∑ κ, lT κ : ℕ) : ℝ) +
      2 * ((∑ κ, cT κ : ℕ) : ℝ) + (Fintype.card L.Ty : ℝ) * ((L.J : ℝ) * ((L.J : ℝ) - 1)) := by
  rw [nX_eq]
  have hfib := Finset.sum_fiberwise Finset.univ (fun γ : L.Chan => γ.1.2.2) (L.nVar o)
  rw [← hfib]
  have hθ : ∀ θ : L.Ty, ((∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ),
      L.nVar o γ : ℕ) : ℝ) ≤
      2 * a θ + (∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) * m θ +
      3 * (∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.len γ : ℕ) +
      2 * (∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) +
      (L.J : ℝ) * ((L.J : ℝ) - 1) := fun θ =>
    nvar_type L o θ (a θ) (m θ) (hpot θ) (fun γ _ => admG_nonempty h γ)
  have hcm : ∑ θ : L.Ty, (∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ) *
      m θ = ∑ γ : L.Chan, o.cnt γ * m γ.1.2.2 := by
    calc _ = ∑ θ : L.Ty, ∑ γ ∈ Finset.univ.filter
          (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ * m θ := by
          simp only [Finset.sum_mul]
      _ = ∑ θ : L.Ty, ∑ γ ∈ Finset.univ.filter
          (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ * m γ.1.2.2 := by
          refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun γ hγ => ?_
          rw [(Finset.mem_filter.1 hγ).2]
      _ = _ := Finset.sum_fiberwise Finset.univ (fun γ : L.Chan => γ.1.2.2)
            (fun γ => o.cnt γ * m γ.1.2.2)
  have hc := Finset.sum_fiberwise Finset.univ (fun γ : L.Chan => γ.1.2.2) o.cnt
  have hl := Finset.sum_fiberwise Finset.univ (fun γ : L.Chan => γ.1.2.2) o.len
  have hcnt := admG_cnt_sum h
  have hlen := admG_len_sum h
  have hsum := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => hθ θ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have e1 : ∑ θ : L.Ty, ((∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) : ℝ) *
      ((m θ : ℕ) : ℝ) = ((∑ γ : L.Chan, o.cnt γ * m γ.1.2.2 : ℕ) : ℝ) := by
    rw [← hcm]; push_cast; rfl
  have e2 : ∑ θ : L.Ty, ((∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.len γ : ℕ) : ℝ)
      = ((∑ γ : L.Chan, o.len γ : ℕ) : ℝ) := by rw [← hl]; push_cast; rfl
  have e3 : ∑ θ : L.Ty, ((∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) : ℝ)
      = ((∑ γ : L.Chan, o.cnt γ : ℕ) : ℝ) := by rw [← hc]; push_cast; rfl
  have e4 : ∑ θ : L.Ty, ((a θ : ℕ) : ℝ) = ((∑ θ, a θ : ℕ) : ℝ) := by push_cast; rfl
  rw [e1, e2, e3, e4] at hsum
  have hcnt' : ((∑ γ : L.Chan, o.cnt γ : ℕ) : ℝ) ≤ ((∑ κ, cT κ : ℕ) : ℝ) := by exact_mod_cast hcnt
  have hlen' : ((∑ γ : L.Chan, o.len γ : ℕ) : ℝ) ≤ ((∑ κ, lT κ : ℕ) : ℝ) := by exact_mod_cast hlen
  push_cast at hsum hcnt' hlen' ⊢
  have eJ : (L.J : ℝ) * ((Fintype.card L.Ty : ℝ) * ((L.J : ℝ) - 1)) =
      (Fintype.card L.Ty : ℝ) * ((L.J : ℝ) * ((L.J : ℝ) - 1)) := by ring
  linarith

/-- **The number of admissible outer data.** -/
theorem admSetOf_card (tc : L.Ty → ℕ) (aw : L.Ty → ℕ) (aB : ℕ) :
    (admSetOf L kd cT lT tc aw aB).card ≤
      (subBOf L + 1) ^ (L.J * L.k) * (∑ κ, cT κ + 1) ^ Fintype.card L.Chan *
        (∑ κ, lT κ + 1) ^ Fintype.card L.Chan := by
  unfold admSetOf
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_assoc, mul_comm L.k L.J]

end Generic

end Enc8ParamsG

end G

end PaperII.Batch8
