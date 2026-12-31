/-
Paper II, Appendix A, Part G, `enc:parameters`: `I_0 = O(λ)`. The headers of the instructions of
a transcript are Elias gamma lists of numbers of `O(2^j + j + log λ)` bits at level `j`, at most
`140` instructions per level, so their total is `O(2^h + h² + h log λ + λ) = O(λ)`.
-/
import PaperII.Proofs.Enc8ParamsG19

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

noncomputable section

variable {B C : ℕ} {x : RedInput}

/-- The largest number of an obligation. -/
def mxOb (ob : Oblig) : ℕ := (serOb ob).foldr max 0

lemma le_foldr_max : ∀ (l : List ℕ) (q : ℕ), q ∈ l → q ≤ l.foldr max 0
  | [], q, h => by simp at h
  | a :: l, q, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max l q h).trans (le_max_right _ _)

lemma foldr_max_le : ∀ (l : List ℕ) (M : ℕ), (∀ q ∈ l, q ≤ M) → l.foldr max 0 ≤ M
  | [], M, _ => by simp
  | a :: l, M, h => by
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (foldr_max_le l M fun q hq => h q (by simp [hq]))

/-- The header bound of an obligation with largest number `M`. -/
def Fh (M : ℕ) : ℕ := 35 + 16 * (2 * Nat.size M + 2)

/-- The header of an instruction (with the terminating bit). -/
def hdrf (ins : InsC) : ℕ :=
  (Batch7.RedF.listCode ([sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob)).length + 1

lemma hdrf_le (ins : InsC) (hs : sideN ins.1.side ∈ serOb ins.1.ob)
    (hl : ins.1.lvl ∈ serOb ins.1.ob) : hdrf ins ≤ Fh (mxOb ins.1.ob) := by
  unfold hdrf Fh
  set M := mxOb ins.1.ob
  set l := [sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob with hl'
  have hnums : ∀ q ∈ l, q ≤ M := by
    intro q hq
    simp only [hl', List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · exact le_foldr_max _ _ hs
    · exact le_foldr_max _ _ hl
    · exact le_foldr_max _ _ hq
  have hlen := serOb_length ins.1.ob
  have hl16 : l.length ≤ 16 := by simp only [hl', List.length_append]; simp; omega
  have hg : (l.map Batch7.Proofs.RedBounds.gl).sum ≤ l.length * (2 * Nat.size M + 2) :=
    Batch7.Proofs.RedBounds.sum_map_le_length_mul l _ _ fun q hq =>
      (Batch7.Proofs.RedBounds.gl_le_size q).trans (by
        have := Nat.size_le_size (hnums q hq); omega)
  have ha := (Batch7.Proofs.RedBounds.gl_le l.length).trans (show 2 * l.length + 2 ≤ 34 by omega)
  have hb : l.length * (2 * Nat.size M + 2) ≤ 16 * (2 * Nat.size M + 2) :=
    Nat.mul_le_mul_right _ hl16
  rw [Batch7.Proofs.RedBounds.listCode_length]
  omega

lemma instrs_sum : ∀ (obs : List Oblig) (cs : List Codes.Code),
    ((instrsC obs cs).map hdrf).sum ≤ 2 * (obs.map fun ob => Fh (mxOb ob)).sum
  | [], cs => by simp [instrsC]
  | ob :: obs, cs => by
    have key : ∀ (cs' : List Codes.Code) (o : Option Codes.Code),
        (((obInstrs ob).map (fun i => (i, o)) ++ instrsC obs cs').map hdrf).sum ≤
          2 * ((ob :: obs).map fun ob => Fh (mxOb ob)).sum := by
      intro cs' o
      have ih := instrs_sum obs cs'
      have h1 : ((obs.map fun ob => Fh (mxOb ob)).sum) ≥ 0 := Nat.zero_le _
      have : (((obInstrs ob).map (fun i => (i, o))).map hdrf).sum ≤ 2 * Fh (mxOb ob) := by
        rw [List.map_map]
        refine (Batch7.Proofs.RedBounds.sum_map_le_length_mul _ _ (Fh (mxOb ob)) ?_).trans ?_
        · intro i hi
          obtain ⟨e1, e2, e3⟩ := (obInstrs_spec ob).2 i hi
          have := hdrf_le (i, o) (by simpa [e1] using e2) (by simpa [e1] using e3)
          simpa [e1] using this
        · exact Nat.mul_le_mul_right _ (obInstrs_spec ob).1
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have ih' := instrs_sum obs cs'
      omega
    cases ob with
    | pref o1 o2 L => simp only [instrsC]; exact key _ _
    | sread hm d v => simp only [instrsC]; exact key _ _
    | half o j bit => simp only [instrsC]; exact key _ _

/-- `I_0` level by level. -/
lemma I0G_levels : I0G x C ≤
    2 * ((∑ j ∈ range (params x).h, 70 * Fh (Ml (params x) j)) +
      7 * Fh (MD (params x) (keyData x C))) := by
  unfold I0G
  refine Finset.sup_le fun pc hpc => ?_
  unfold trCodeSet at hpc
  obtain ⟨t, ht, hpc⟩ := mem_biUnion.1 hpc
  obtain ⟨cs, hcs, rfl⟩ := mem_image.1 hpc
  obtain ⟨obs, bits, hr⟩ := mem_trSet ht
  have hins : insOf (x := x) (C := C) (t, cs) = instrsC obs cs := by
    unfold insOf; simp only; rw [hr]
  rw [hins]
  have h1 := instrs_sum obs cs
  have h2 := replay_levels (P := params x) (K := keyData x C) (fun ob => Fh (mxOb ob)) Fh
    (fun M ob hob => by
      unfold Fh
      have := Nat.size_le_size (foldr_max_le _ _ hob)
      unfold mxOb; omega)
    (params x).h 0 (by omega) t obs bits hr
  simp only [Nat.zero_add] at h2
  have e : ((instrsC obs cs).map fun ins =>
      (Batch7.RedF.listCode ([sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob)).length + 1) =
      (instrsC obs cs).map hdrf := rfl
  rw [e]
  omega

lemma geom2 : ∀ k : ℕ, ∑ j ∈ range k, 2 ^ j + 1 = 2 ^ k
  | 0 => by simp
  | k + 1 => by rw [sum_range_succ, pow_succ]; have := geom2 k; omega

lemma sq_le_pow : ∀ s : ℕ, (s + 1) * (s + 1) ≤ 4 * 2 ^ s
  | 0 => by norm_num
  | s + 1 => by
    have ih := sq_le_pow s
    have h1 : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
    rw [pow_succ]
    nlinarith

/-- The size of `M_j`. -/
lemma size_Ml (j : ℕ) :
    Nat.size (Ml (params x) j) ≤ 2 ^ j + 2 * j + (Nat.log 2 (lam x.Ngen) + 1) + 12 := by
  set s := Nat.log 2 (lam x.Ngen) + 1
  have hL1 : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  have hs : lam x.Ngen < 2 ^ s := Nat.lt_pow_succ_log_self (by norm_num) _
  have hw := Enc8CheckProg.wcol_std_le (ℓ := ell x.Ngen) x.Ngen (Enc8Final.ell_pos' x.Ngen) s
    (show lam x.Ngen ≤ 2 ^ s by omega) j
  have hh := Enc8Final.h_le' x
  rw [Nat.size_le]
  unfold Ml
  have hj0 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hj1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  set E0 := 2 ^ j + 2 * j + s + 10
  have ht : (params x).t j = 2 ^ (2 ^ j + j + 1) := rfl
  have hwc : wcol (params x) j ≤ 2 ^ (2 * j + s + 8) := hw
  have a1 : 2 ^ (s + 5) ≤ 2 ^ E0 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 2 ^ (2 ^ j + j + 1) ≤ 2 ^ E0 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a3 : 2 ^ (2 * j + s + 9) ≤ 2 ^ E0 := Nat.pow_le_pow_right (by norm_num) (by
    have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    omega)
  have b1 : 2 * 2 ^ (2 * j + s + 8) = 2 ^ (2 * j + s + 9) := by rw [pow_succ]; ring
  have b2 : 2 ^ (s + 5) = 32 * 2 ^ s := by rw [pow_add]; ring
  have b3 : 2 ^ (2 ^ j + 2 * j + s + 12) = 4 * 2 ^ E0 := by
    rw [show 2 ^ j + 2 * j + s + 12 = E0 + 2 by omega, pow_add]; ring
  rw [b3, ht]
  omega

/-- The size of `M_D`. -/
lemma size_MD (hC : 1 ≤ C) : Nat.size (MD (params x) (keyData x C)) ≤ lam x.Ngen + C + 7 := by
  rw [Nat.size_le]
  unfold MD
  have hD := D_le' (x := x) hC
  have hl := ell_le_pow (N := x.Ngen)
  have hh := Enc8Final.h_le' x
  have hL : lam x.Ngen < 2 ^ lam x.Ngen := Nat.lt_two_pow_self
  have hC2 : C + 2 ≤ 2 ^ (C + 1) := Nat.lt_two_pow_self
  have h1 : (C + 2) * ell x.Ngen ≤ 2 ^ (C + 1) * 2 ^ lam x.Ngen := Nat.mul_le_mul hC2 hl
  have e1 : 2 ^ (lam x.Ngen + C + 7) = 64 * (2 ^ (C + 1) * 2 ^ lam x.Ngen) := by
    rw [show lam x.Ngen + C + 7 = (C + 1) + lam x.Ngen + 6 by omega, pow_add, pow_add]; ring
  have e2 : 1 ≤ 2 ^ (C + 1) := Nat.one_le_two_pow
  have e3 : 2 ^ lam x.Ngen ≤ 2 ^ (C + 1) * 2 ^ lam x.Ngen := Nat.le_mul_of_pos_left _ (by omega)
  rw [e1]
  omega

/-- **`I_0 = O(λ)`**: `I_0 ≤ (300000 + 500C) λ`. -/
theorem I0G_le_lam (hC : 1 ≤ C) : I0G x C ≤ (300000 + 500 * C) * lam x.Ngen := by
  refine I0G_levels.trans ?_
  set L := lam x.Ngen
  set h := (params x).h
  set s := Nat.log 2 L + 1
  have hL1 : 1 ≤ L := Enc8Final.lam_pos x.Ngen
  have hs2 : 2 ^ s ≤ 2 * L := by
    have := Nat.pow_log_le_self 2 (show L ≠ 0 by omega)
    rw [pow_succ]; omega
  have hsL : L < 2 ^ s := Nat.lt_pow_succ_log_self (by norm_num) _
  have hh2 : 2 ^ h ≤ 4 * L := two_pow_h_le
  have hhL := Enc8Final.h_le' x
  have hhs : h ≤ s + 1 := by
    have : 2 ^ h < 2 ^ (s + 2) := by rw [pow_add]; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  have hsq := sq_le_pow s
  have hhh : h * h ≤ 8 * L := le_trans (Nat.mul_le_mul hhs hhs) (by omega)
  have hhs' : h * s ≤ 8 * L := le_trans (Nat.mul_le_mul hhs (by omega : s ≤ s + 1)) (by omega)
  -- the sum over the levels
  have hsum : ∑ j ∈ range h, 70 * Fh (Ml (params x) j) ≤
      70 * (451 * h + 32 * 2 ^ h + 64 * (h * h) + 32 * (h * s)) := by
    rw [← mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    have hj : ∀ j ∈ range h, Fh (Ml (params x) j) ≤ 451 + 32 * 2 ^ j + 64 * h + 32 * s := by
      intro j hj
      have : Nat.size (Ml (params x) j) ≤ 2 ^ j + 2 * j + s + 12 := size_Ml (x := x) j
      have hjh := mem_range.1 hj
      unfold Fh; omega
    refine (sum_le_sum hj).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_range, smul_eq_mul]
    have := geom2 h
    have e : h * (64 * h) = 64 * (h * h) := by ring
    have e' : h * (32 * s) = 32 * (h * s) := by ring
    omega
  have hMD := size_MD (x := x) hC
  have hF : Fh (MD (params x) (keyData x C)) ≤ 291 + 32 * L + 32 * C := by unfold Fh; omega
  have hCL : C ≤ C * L := Nat.le_mul_of_pos_right _ (by omega)
  have e : (300000 + 500 * C) * L = 300000 * L + 500 * (C * L) := by ring
  rw [e]
  omega

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.I0G_le_lam
