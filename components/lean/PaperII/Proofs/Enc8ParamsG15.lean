/-
Paper II, Appendix A, Part G, `enc:parameters`: the anchor counts `a_ϑ` and the widths `m_ϑ` of
the types ("the number `s`"), and the bound `pot_ϑ ≤ a_ϑ 2^{m_ϑ}` of `nX_le_admG` for
`ℒ_{𝔟,F,𝔛}` and for the trial systems.
-/
import PaperII.Proofs.Enc8ParamsG14

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-- The anchor count of a type: the number of senders (or sender pairs) that the links of the
type are indexed by, before the widths of `tab:enc-G-links` are counted. -/
def aG (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C)) (ϑ : TyG x) : ℕ :=
  if (ϑ.1 : ℕ) ≤ 4 then (keyData x C).n
  else if (ϑ.1 : ℕ) = 5 then (keyData x C).r' + (keyData x C).n
  else if (ϑ.1 : ℕ) = 6 then (keyData x C).n
  else if (ϑ.1 : ℕ) = 7 then (keyData x C).r'
  else if (ϑ.1 : ℕ) = 8 then 2 * ((keyData x C).n + 2 * (keyData x C).r')
  else if (ϑ.1 : ℕ) = 9 then nrw (P := params x) b
  else if (ϑ.1 : ℕ) = 10 then 2 * (keyData x C).n
  else if (ϑ.1 : ℕ) = 11 then (keyData x C).n
  else if (ϑ.1 : ℕ) = 12 then (keyData x C).n
  else 0

/-- The width of a type (`c_a = ca` of `enc:assembly`). -/
def mG (x : RedInput) (ca : ℕ) (ϑ : TyG x) : ℕ :=
  if (ϑ.1 : ℕ) ≤ 2 then
    (if (ϑ.2 : ℕ) < (params x).h then (2 * lam x.Ngen + 1) * 4 ^ ((ϑ.2 : ℕ)) else 0)
  else if (ϑ.1 : ℕ) = 3 then
    (if (ϑ.2 : ℕ) < (params x).h then
      4 * ((2 * lam x.Ngen + 1) * 4 ^ ((ϑ.2 : ℕ))) + (params x).h + 2 else 0)
  else if (ϑ.1 : ℕ) = 4 then
    (if (ϑ.2 : ℕ) < (params x).h then
      (2 * lam x.Ngen + 1) * (2 * 4 ^ ((ϑ.2 : ℕ))) + (2 ^ ((ϑ.2 : ℕ)) + (ϑ.2 : ℕ) + 3) else 0)
  else if (ϑ.1 : ℕ) = 8 then ca * 2 ^ ((ϑ.2 : ℕ)) * (params x).lam
  else if (ϑ.1 : ℕ) = 9 then (if (ϑ.2 : ℕ) = 0 then 3 * lam x.Ngen + 4 else 0)
  else if (ϑ.1 : ℕ) = 10 then (if (ϑ.2 : ℕ) ≤ 1 then 2 * lam x.Ngen else 0)
  else if (ϑ.1 : ℕ) = 11 then
    (if (ϑ.2 : ℕ) / 2 ≤ (params x).h then (2 * lam x.Ngen + 1) * 4 ^ ((ϑ.2 : ℕ) / 2) else 0)
  else if (ϑ.1 : ℕ) = 12 then
    (if (ϑ.2 : ℕ) ≤ 1 then (2 * lam x.Ngen + 1) * 4 ^ (params x).hbar else 0)
  else 0

/-- The width of a type without the assembly part (`m = m₁ + c_a λ · aw`). -/
def m1G (x : RedInput) (ca : ℕ) (ϑ : TyG x) : ℕ :=
  if (ϑ.1 : ℕ) = 8 then 0 else mG x ca ϑ

lemma mG_split (ca : ℕ) (ϑ : TyG x) :
    mG x ca ϑ ≤ m1G x ca ϑ + (ca * (params x).lam) * awG x ϑ := by
  unfold m1G awG
  by_cases h : (ϑ.1 : ℕ) = 8
  · rw [if_pos h, if_pos h]
    have : mG x ca ϑ = ca * 2 ^ ((ϑ.2 : ℕ)) * (params x).lam := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
    rw [this]; ring_nf; omega
  · rw [if_neg h, if_neg h]; omega

/-! ### The potential links of a type are at most `a 2^m` -/

variable {S : List (Row (keyData x C))}

/-- The tags beyond `12` have no links. -/
lemma potFin_empty {ϑ : TyG x} (htag : 13 ≤ (ϑ.1 : ℕ)) : potFin (b := b) S ϑ = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro l hl
  have ht := tagOf_eq (mem_potFin hl).2
  cases l <;> simp [tagOf] at ht <;> omega

/-- The levels of the record and edge types are below `h`. -/
lemma potFin_empty_lvl {ϑ : TyG x} (htag : (ϑ.1 : ℕ) ≤ 4)
    (hlvl : ¬ ((ϑ.2 : ℕ) < (params x).h)) : potFin (b := b) S ϑ = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro l hl
  have ht := tagOf_eq (mem_potFin hl).2
  have hi := idxOf_eq (mem_potFin hl).2
  cases l with
  | notice i _ _ => exact hlvl (by simpa [idxOf] using hi ▸ i.2)
  | copyL i _ _ => exact hlvl (by simpa [idxOf] using hi ▸ i.2)
  | copyW i _ _ => exact hlvl (by simpa [idxOf] using hi ▸ i.2)
  | cert i _ _ _ _ _ => exact hlvl (by simpa [idxOf] using hi ▸ i.2)
  | edgeH z z' =>
      obtain ⟨i, ρ, k, y, w, hi', -, -, -, -, -, -, hcl, -⟩ :=
        hosted_shape (mem_potFin hl).1.1.1
      refine hlvl ?_
      have : idxOf (RL.edgeH z z' : RL x C b S.length) = pCls z := rfl
      omega
  | _ => simp [tagOf] at ht <;> omega

lemma potFin_empty_req {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 9) (hc : (ϑ.2 : ℕ) ≠ 0) :
    potFin (b := b) S ϑ = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro l hl
  have ht := tagOf_eq (mem_potFin hl).2
  have hi := idxOf_eq (mem_potFin hl).2
  rw [htag] at ht
  cases l with
  | request ς q => exact hc (by simpa [idxOf] using hi.symm)
  | _ => simp [tagOf] at ht

lemma potFin_empty_side {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 10 ∨ (ϑ.1 : ℕ) = 12)
    (hc : ¬ ((ϑ.2 : ℕ) ≤ 1)) : potFin (b := b) S ϑ = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro l hl
  have ht := tagOf_eq (mem_potFin hl).2
  have hi := idxOf_eq (mem_potFin hl).2
  cases l with
  | base s q =>
      have := Enc8ParamsG.sideN_le s
      have : idxOf (RL.base s q : RL x C b S.length) = sideN s := rfl
      exact hc (by omega)
  | junc s v w =>
      have := Enc8ParamsG.sideN_le s
      have : idxOf (RL.junc s v w : RL x C b S.length) = sideN s := rfl
      exact hc (by omega)
  | _ => rcases htag with h | h <;> rw [h] at ht <;> simp [tagOf] at ht

lemma potFin_empty_arr {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 11)
    (hlvl : ¬ ((ϑ.2 : ℕ) / 2 ≤ (params x).h)) : potFin (b := b) S ϑ = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro l hl
  rcases tag_arr htag hl with ⟨s, j, v, y, rfl, hidx, -⟩ | ⟨s, j, v, y, rfl, hidx, -⟩
  · have hs := Enc8ParamsG.sideN_le s
    have hj := j.2
    have : (params x).hbar ≤ (params x).h := Nat.div_le_self _ _
    exact hlvl (by omega)
  · have hs := Enc8ParamsG.sideN_le s
    have hj := j.2
    exact hlvl (by omega)

/-! ### The bound `pot_ϑ ≤ a_ϑ 2^{m_ϑ}` -/

lemma dc_le_pow (hb : b ∈ extBranches (keyData x C) (params x)) :
    dc (P := params x) b ≤ 2 ^ (3 * lam x.Ngen + 4) := by
  have h1 := Enc8Final.clog_dc_le (x := x) (C := C) hb
  have h2 : 3 * dc (P := params x) b + 1 ≤ 2 ^ (Nat.clog 2 (3 * dc (P := params x) b + 1)) :=
    Nat.le_pow_clog (by norm_num) _
  have h3 : 2 ^ (Nat.clog 2 (3 * dc (P := params x) b + 1)) ≤ 2 ^ (3 * lam x.Ngen + 4) :=
    Nat.pow_le_pow_right (by norm_num) h1
  omega

lemma M0_le_pow (hb : b ∈ extBranches (keyData x C) (params x)) :
    2 * M0 (params x) b ≤ 2 * (keyData x C).n * 2 ^ (2 * lam x.Ngen) := by
  have h1 : M0 (params x) b ≤ (keyData x C).n * (params x).Δs := Enc8Blocks.M0_le hb
  have hΔ : (params x).Δs = ell x.Ngen ^ 2 := rfl
  have h2 : 2 * ell x.Ngen ≤ 2 ^ lam x.Ngen := Enc8Numbers.two_ell_le
  have h3 : ell x.Ngen ^ 2 ≤ 2 ^ (2 * lam x.Ngen) := by
    have := Nat.pow_le_pow_left h2 2
    rw [show (2 * ell x.Ngen) ^ 2 = 4 * ell x.Ngen ^ 2 by ring,
      show ((2 : ℕ) ^ lam x.Ngen) ^ 2 = 2 ^ (2 * lam x.Ngen) by rw [← pow_mul, mul_comm]] at this
    omega
  calc 2 * M0 (params x) b ≤ 2 * ((keyData x C).n * (params x).Δs) := by omega
    _ ≤ 2 * ((keyData x C).n * 2 ^ (2 * lam x.Ngen)) := by
        rw [hΔ]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = 2 * (keyData x C).n * 2 ^ (2 * lam x.Ngen) := by ring

/-- **The potential links of a type**: at most `a_ϑ 2^{m_ϑ}`. -/
theorem pot_le (hb : b ∈ extBranches (keyData x C) (params x)) {ca : ℕ}
    (hasm : ∀ k : ℕ, (potPairs x C b k).Finite ∧ (potPairs x C b k).ncard ≤
      ((keyData x C).n + 2 * (keyData x C).r') * 2 ^ (ca * 2 ^ k * (params x).lam))
    (hrows : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b)
    (hlen : S.length ≤ nrw (P := params x) b) (ϑ : TyG x) :
    (potFin (b := b) S ϑ).card ≤ aG x C b ϑ * 2 ^ mG x ca ϑ := by
  classical
  set t := (ϑ.1 : ℕ) with hts
  set c := (ϑ.2 : ℕ) with hcs
  set L := 2 * lam x.Ngen + 1 with hL
  -- the record and edge types with a level beyond `h`, and the tags beyond `12`, are empty
  by_cases hbig : 13 ≤ t
  · rw [potFin_empty hbig]; simp
  by_cases hlvl : t ≤ 4 ∧ ¬ (c < (params x).h)
  · rw [potFin_empty_lvl hlvl.1 hlvl.2]; simp
  by_cases harr : t = 11 ∧ ¬ (c / 2 ≤ (params x).h)
  · rw [potFin_empty_arr harr.1 harr.2]; simp
  by_cases hreq : t = 9 ∧ c ≠ 0
  · rw [potFin_empty_req hreq.1 hreq.2]; simp
  by_cases hside : (t = 10 ∨ t = 12) ∧ ¬ (c ≤ 1)
  · rw [potFin_empty_side hside.1 hside.2]; simp
  -- the remaining types
  rcases Nat.lt_or_ge t 3 with h3 | h3
  · have hlvl' : c < (params x).h := by by_contra h; exact hlvl ⟨by omega, h⟩
    have := card_tag012 (S := S) hb (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = (keyData x C).n := by unfold aG; rw [if_pos (by omega)]
    have hm : mG x ca ϑ = L * 4 ^ c := by unfold mG; rw [if_pos (by omega), if_pos hlvl']
    rw [ha, hm]; exact this
  rcases Nat.eq_or_lt_of_le h3 with h4 | h4
  · -- `t = 3`
    have ht3 : t = 3 := h4.symm
    have hlvl' : c < (params x).h := by by_contra h; exact hlvl ⟨by omega, h⟩
    have := card_tag3 (S := S) hb (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = (keyData x C).n := by unfold aG; rw [if_pos (by omega)]
    have hm : mG x ca ϑ = 4 * (L * 4 ^ c) + (params x).h + 2 := by
      unfold mG; rw [if_neg (by omega), if_pos (by omega), if_pos hlvl']
    rw [ha, hm]; exact this
  rcases Nat.lt_or_ge t 5 with h5 | h5
  · -- `t = 4`
    have ht4 : t = 4 := by omega
    have hlvl' : c < (params x).h := by by_contra h; exact hlvl ⟨by omega, h⟩
    have hcard := card_tag4 (S := S) hb (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = (keyData x C).n := by unfold aG; rw [if_pos (by omega)]
    have hm : mG x ca ϑ = L * (2 * 4 ^ c) + (2 ^ c + c + 3) := by
      unfold mG; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos hlvl']
    rw [ha, hm]
    refine hcard.trans (le_of_eq ?_)
    have ht : (params x).t c = 2 ^ (2 ^ c + c + 1) := rfl
    rw [ht, pow_add, pow_add, pow_add, pow_add]
    ring
  rcases Nat.lt_or_ge t 6 with h6 | h6
  · have ht5 : t = 5 := by omega
    have hcard := card_tag5 (b := b) (S := S) (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = (keyData x C).r' + (keyData x C).n := by
      unfold aG; rw [if_neg (by omega), if_pos (by omega)]
    have hm : mG x ca ϑ = 0 := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [ha, hm]; simpa using hcard
  rcases Nat.lt_or_ge t 7 with h7 | h7
  · have ht6 : t = 6 := by omega
    have hcard := card_tag6 (b := b) (S := S) (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = (keyData x C).n := by
      unfold aG; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hm : mG x ca ϑ = 0 := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [ha, hm]; simpa using hcard
  rcases Nat.lt_or_ge t 8 with h8 | h8
  · have ht7 : t = 7 := by omega
    have hcard := card_tag7 (b := b) (S := S) (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = (keyData x C).r' := by
      unfold aG; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hm : mG x ca ϑ = 0 := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [ha, hm]; simpa using hcard
  rcases Nat.lt_or_ge t 9 with h9 | h9
  · have ht8 : t = 8 := by omega
    have hcard := card_tag8 (b := b) (S := S) (ϑ := ϑ) (by omega) (hasm c).1
    have ha : aG x C b ϑ = 2 * ((keyData x C).n + 2 * (keyData x C).r') := by
      unfold aG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    have hm : mG x ca ϑ = ca * 2 ^ c * (params x).lam := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [ha, hm]
    calc (potFin (b := b) S ϑ).card ≤ 2 * (potPairs x C b c).ncard := hcard
      _ ≤ 2 * (((keyData x C).n + 2 * (keyData x C).r') * 2 ^ (ca * 2 ^ c * (params x).lam)) :=
          Nat.mul_le_mul_left _ (hasm c).2
      _ = 2 * ((keyData x C).n + 2 * (keyData x C).r') * 2 ^ (ca * 2 ^ c * (params x).lam) := by
          ring
  rcases Nat.lt_or_ge t 10 with h10 | h10
  · have ht9 : t = 9 := by omega
    have hcard := card_tag9 (b := b) (S := S) (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = nrw (P := params x) b := by
      unfold aG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
    have hc0 : c = 0 := by by_contra h; exact hreq ⟨by omega, h⟩
    have hm : mG x ca ϑ = 3 * lam x.Ngen + 4 := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), if_pos hc0]
    rw [ha, hm]
    refine hcard.trans ?_
    calc ∑ ς : Fin S.length, (S.get ς).card
        ≤ ∑ _ς : Fin S.length, 2 ^ (3 * lam x.Ngen + 4) :=
          sum_le_sum fun ς _ => (hrows _ (List.get_mem S ς)).trans (dc_le_pow hb)
      _ = S.length * 2 ^ (3 * lam x.Ngen + 4) := by simp [mul_comm]
      _ ≤ nrw (P := params x) b * 2 ^ (3 * lam x.Ngen + 4) := Nat.mul_le_mul_right _ hlen
  rcases Nat.lt_or_ge t 11 with h11 | h11
  · have ht10 : t = 10 := by omega
    have hcard := card_tag10 (b := b) (S := S) (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = 2 * (keyData x C).n := by
      unfold aG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hc1 : c ≤ 1 := by by_contra h; exact hside ⟨Or.inl (by omega), h⟩
    have hm : mG x ca ϑ = 2 * lam x.Ngen := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), if_pos hc1]
    rw [ha, hm]
    exact hcard.trans (M0_le_pow hb)
  rcases Nat.lt_or_ge t 12 with h12 | h12
  · have ht11 : t = 11 := by omega
    have harr' : c / 2 ≤ (params x).h := by by_contra h; exact harr ⟨by omega, h⟩
    have hcard := card_tag11 (S := S) hb (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = (keyData x C).n := by
      unfold aG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hm : mG x ca ϑ = L * 4 ^ (c / 2) := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos harr']
    rw [ha, hm]; exact hcard
  · have ht12 : t = 12 := by omega
    have hcard := card_tag12 (S := S) hb (ϑ := ϑ) (by omega)
    have ha : aG x C b ϑ = (keyData x C).n := by
      unfold aG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
    have hc1 : c ≤ 1 := by by_contra h; exact hside ⟨Or.inr (by omega), h⟩
    have hm : mG x ca ϑ = L * 4 ^ (params x).hbar := by
      unfold mG
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_pos hc1]
    rw [ha, hm]; exact hcard

/-! ### The hypothesis of `nX_le_admG` for both systems -/

lemma link_le {nU : ℕ} (L : Loc.LocalSystem nU) (P : L.Link → Prop) [DecidablePred P] (ϑ : TyG x)
    (g : L.Link → RL x C b S.length) (hg : Function.Injective g)
    (hpot : ∀ ψ, P ψ → OKpot S (g ψ) ∧ tyR (g ψ) = ϑ) :
    ((univ : Finset L.Link).filter P).card ≤ (potFin (b := b) S ϑ).card := by
  refine card_le_card_of_injOn g ?_ ?_
  · intro ψ hψ
    exact mem_filter.2 ⟨mem_univ _, hpot ψ (mem_filter.1 hψ).2⟩
  · intro ψ _ ψ' _ h; exact hg h

/-- **The potential links per type** of `ℒ_{𝔟,F,𝔛}`. -/
theorem pot_main (hb : b ∈ extBranches (keyData x C) (params x)) {ca : ℕ}
    (hasm : ∀ k : ℕ, (potPairs x C b k).Finite ∧ (potPairs x C b k).ncard ≤
      ((keyData x C).n + 2 * (keyData x C).r') * 2 ^ (ca * 2 ^ k * (params x).lam))
    (hrows : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b)
    (hlen : S.length ≤ nrw (P := params x) b) (X : Expo.Cand (nPV x C b)) (ϑ : TyG x) :
    ((univ : Finset (Lsys b S X).Link).filter fun ψ => (Lsys b S X).ty ψ = ϑ ∧
      (Lsys b S X).blk ((Lsys b S X).snd ψ) ≠ (Lsys b S X).blk ((Lsys b S X).rcv ψ)).card ≤
      aG x C b ϑ * 2 ^ mG x ca ϑ := by
  refine le_trans ?_ (pot_le hb hasm hrows hlen ϑ)
  refine link_le (Lsys b S X) _ ϑ (fun ψ => ψ.1) (fun ψ ψ' h => Subtype.ext h) ?_
  intro ψ hψ
  exact ⟨ψ.2.1, hψ.1⟩

/-- **The potential links per type** of the trial system. -/
theorem pot_trial (hb : b ∈ extBranches (keyData x C) (params x)) {ca : ℕ}
    (hasm : ∀ k : ℕ, (potPairs x C b k).Finite ∧ (potPairs x C b k).ncard ≤
      ((keyData x C).n + 2 * (keyData x C).r') * 2 ^ (ca * 2 ^ k * (params x).lam))
    (hrows : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b)
    (hlen : S.length ≤ nrw (P := params x) b) (ϑ : TyG x) :
    ((univ : Finset (Ltr b S).Link).filter fun ψ => (Ltr b S).ty ψ = ϑ ∧
      (Ltr b S).blk ((Ltr b S).snd ψ) ≠ (Ltr b S).blk ((Ltr b S).rcv ψ)).card ≤
      aG x C b ϑ * 2 ^ mG x ca ϑ := by
  refine le_trans ?_ (pot_le hb hasm hrows hlen ϑ)
  refine link_le (Ltr b S) _ ϑ (fun ψ => ψ.1) (fun ψ ψ' h => Subtype.ext h) ?_
  intro ψ hψ
  exact ⟨ψ.2.1.1, hψ.1⟩

end

end Enc8ParamsG

end G

end PaperII.Batch8
