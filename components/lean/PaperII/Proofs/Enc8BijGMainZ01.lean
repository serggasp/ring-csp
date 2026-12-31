import PaperII.Proofs.Enc8BijGMainV06
import PaperII.Proofs.Enc8BijGMainX02
import PaperII.Proofs.Enc8BijGMainLenAsmD
import PaperII.Proofs.Enc6Assembly
import PaperII.Proofs.Enc8Numbers

/-! `enc:bijection` (Part G), vertex part: **the canonical assembly data of `(𝔣, T)`.** For a
record `𝔯 ∈ 𝓡_𝔟`, fields `𝔣` and a spanning tree `T` of `Γ(𝔟,𝔯)`, the assembly data of
`enc:assembly-fixed` (`Asm.canon` for the frame `frD 𝔣`, `ℓ_0 = 1`) satisfy (A1)-(A4) for the
exterior data of `T` and the conclusions (a)-(d) (`asmData_facts`). Every vertex of `Γ(𝔟,𝔯)` has
mass at most `B_e` (`frame_mass_le_Be`: a port of level `i < h` has mass `4^i ≤ P_i < ℓ² = B_e`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-! ### Masses at most `B_e` -/

lemma four_pow_le_PStd (i : ℕ) : 4 ^ i ≤ PStd i := by
  induction i with
  | zero => simp [PStd]
  | succ k ih =>
    rw [Enc8Numbers.PStd_succ, pow_succ]
    have : 4 ≤ tStd k := by
      unfold tStd
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 ^ k + k + 1) := Nat.pow_le_pow_right (by norm_num) (by
          have := Nat.one_le_two_pow (n := k); omega)
    exact Nat.mul_le_mul ih this

lemma four_pow_lt_Be {i : ℕ} (hi : i < (params x).h) : 4 ^ i < (params x).Be :=
  (four_pow_le_PStd i).trans_lt (Enc8Numbers.PStd_lt_of_lt_h hi)

lemma CG_mass_le_Be (i : ℕ) : (CG b r).mass i ≤ (params x).Be := by
  show (if i < (keyData x C).r' then 1 else
    (((retList x C b r)[i - (keyData x C).r']?).map fun e => 4 ^ e.lvl).getD 1) ≤ _
  split_ifs
  · exact Be_pos' x
  · cases h : (retList x C b r)[i - (keyData x C).r']? with
    | none => exact Be_pos' x
    | some e =>
      simp only [Option.map_some, Option.getD_some]
      have he : e ∈ retList x C b r := List.mem_of_getElem? h
      exact (four_pow_lt_Be (lvl_lt_of_retained (mem_retList he))).le

/-- **Every vertex of `Γ(𝔟,𝔯)` has mass at most `B_e`.** -/
lemma frame_mass_le_Be (𝔣 : (CG b r).Fields) (y : Fin (CG b r).nV) :
    (CopyData.frame 𝔣).mass y ≤ (params x).Be := by
  rw [frame_mass]
  split_ifs
  · exact Be_pos' x
  · exact CG_mass_le_Be _

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-! ### The canonical assembly data -/

/-- **The assembly data of `(𝔣, T)`**: `Asm.canon` for the frame `frD 𝔣`, the tree `T` and
`ℓ_0 = 1`. -/
@[irreducible] def asmA (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) : Asm.AsmData (CG b r).nV :=
  Asm.canon (frD hb hr 𝔣) ((CG b r).gr T) 1 (params x).Be

lemma asmA_eq (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) :
    asmA hb hr 𝔣 T = Asm.canon (frD hb hr 𝔣) ((CG b r).gr T) 1 (params x).Be := by
  unfold asmA; rfl

lemma h0_frD (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r)) :
    ExpoBase.H0 (frD hb hr 𝔣) ((CG b r).gr T) :=
  ⟨stc_tree hT, frD_mass_pos hb hr 𝔣⟩

lemma frD_mass_le_Be (𝔣 : (CG b r).Fields) (y : Fin (CG b r).nV) :
    (frD hb hr 𝔣).mass y ≤ (params x).Be := by
  rw [frD_mass]; exact frame_mass_le_Be 𝔣 y

/-- **`enc:assembly-fixed` for `(𝔣, T)`**: (A1)-(A4) for the exterior data of `T`, `out_v = S_v`,
`out_h` the piece of a host, the kept parent at a non-host, and (b), (c), (d). -/
theorem asmData_facts (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)}
    (hT : T ∈ CopyData.STC (CG b r)) :
    Asm.Conds (frD hb hr 𝔣) ((CG b r).gr T) 1 (params x).Be (extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be 0) (asmA hb hr 𝔣 T) ∧
    (∀ v, (asmA hb hr 𝔣 T).out v = (asmA hb hr 𝔣 T).S v ∧
      ((∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q v) → (asmA hb hr 𝔣 T).out v = pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be v) ∧
      ((¬ ∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q v) → ∃ p k, (asmA hb hr 𝔣 T).ptr v = some (p, k) ∧
        Asm.KeptParent (frD hb hr 𝔣) ((CG b r).gr T) 1 (pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be v) ((asmA hb hr 𝔣 T).out v) ((asmA hb hr 𝔣 T).S p) ∧ (asmA hb hr 𝔣 T).act p = true ∧
        k = Nat.log 2 ((frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).S p)))) ∧
    (∑ k ∈ Finset.range ((params x).Be + 1),
        2 ^ k * (Finset.univ.filter fun v => ∃ p, (asmA hb hr 𝔣 T).ptr v = some (p, k)).card ≤
      4 ^ 1 * Asm.dd 1 (params x).Be * (frD hb hr 𝔣).massOf Finset.univ) ∧
    (∀ v, (Finset.univ.filter fun w => (asmA hb hr 𝔣 T).ptr w ≠ none ∧ v ∈ (asmA hb hr 𝔣 T).out w).card ≤ Asm.dd 1 (params x).Be + 1) ∧
    (∀ v p k, (asmA hb hr 𝔣 T).ptr v = some (p, k) →
      2 * (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).out v) ≤ (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).S p) ∧ (frD hb hr 𝔣).massOf ((asmA hb hr 𝔣 T).S p) < 2 ^ (k + 1) ∧
      (∃ w : (restr ((CG b r).gr T) ((asmA hb hr 𝔣 T).S p)).Walk p v, w.IsPath ∧
        ∑ z ∈ w.support.toFinset, (frD hb hr 𝔣).mass z < 2 ^ (k + 1))) := by
  set F := frD hb hr 𝔣
  set G := (CG b r).gr T
  set Be := (params x).Be
  have hh := h0_frD hb hr 𝔣 hT
  have hE := Exposure2.part_ii (Be := Be) hh 0
  have hcuts : ∀ e ∈ (extData F G Be 0).cuts, e.u < e.v := by
    intro e he
    simp only [extData, mem_image, mem_filter, mem_univ, true_and] at he
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := he
    exact hp
  have hA := Assembly.encAssemblyFixedM (CG b r).nV F (Enc8CopyGraph.CG.Gam (CG b r)) G Be 1
    (extData F G Be 0) (gammaHyp_frD hb hr 𝔣) (Be_pos' x) le_rfl
    (Enc8CopyGraph.CG.gr_le_gam _ T) hE.1 hE.2.1 hcuts
  have hag : (extData F G Be 0).AgreeCore (extData F G Be 0) := ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨huniq, hdesc, -, -, -, hb2, hc, hd, -⟩ := hA.2 hh.tree hag
  rw [asmA_eq]
  refine ⟨(huniq _).2 rfl, hdesc, hb2, hc, fun v p k h => ?_⟩
  obtain ⟨d1, d2, d3, -⟩ := hd v p k h
  exact ⟨d1, d2, d3⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.frame_mass_le_Be
#print axioms PaperII.Batch8.G.BijG.asmData_facts
