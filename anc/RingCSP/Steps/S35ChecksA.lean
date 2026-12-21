module

public import RingCSP.Steps.S31SfullXsum
public import RingCSP.Steps.S32LightStruct
public import RingCSP.Steps.S34Queries
public import RingCSP.Steps.S36ParPoly
public import VariableBound.Search.Correct
public import VariableBound.Search.Cert
public import VariableBound.Field.Family
public import VariableBound.Family.Main
public import VariableBound.Field.Cert
public import VariableBound.Count.Correct
public import VariableBound.Params.Ineq
public import ClauseBound.ParityChecks.CertLib

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps PaddedDescent.F Groundwork

private theorem S35_card (n : ℕ) (F : FmlS) (hF : FmlOK n F) : (fmlSet n F).card = F.length := by
  unfold fmlSet
  rw [List.toFinset_card_of_nodup hF.1, List.length_map]

private theorem S35_nb (n k Δ nb : ℕ) (F : FmlS) (hS : SettingP n k Δ nb (fmlSet n F)) : 2 ≤ nb := by
  obtain ⟨_, _, hΔ, hn40, _, _, h1, _⟩ := hS
  have hlg : (2 : ℝ) ≤ Real.logb 2 (2 * Δ) := VariableBound.Ineq.two_le_lg hΔ
  have hpos : (0 : ℝ) < 2 * Real.logb 2 (2 * Δ) := by linarith
  have h20 : (20 : ℝ) ≤ (n : ℝ) / (2 * Real.logb 2 (2 * Δ)) := by
    rw [le_div_iff₀ hpos]; nlinarith
  have : (20 : ℝ) < nb := lt_of_le_of_lt h20 h1
  exact_mod_cast (show (2 : ℝ) ≤ nb by linarith)

private theorem S35_len (n m nb rb : ℕ) (hnb : 1 ≤ nb) (hrb : rb ≤ 10 * n) (tb : ℕ) (L : List (List ℕ))
    (hL : VariableBound.StructD m nb rb tb L) (c : ℕ) (hc : 2568 ≤ c) : len L ≤ c * (n + m + 1) ^ c := by
  have h := VariableBound.Count.len_le (10 * n) (16 * m) m L (hL.1.trans hrb) fun l hl => by
    obtain ⟨_, hE, hlen⟩ := hL.2.1 l hl
    refine ⟨?_, fun E hE' => (hE E hE').le⟩
    nlinarith
  have hz : Nat.size m ≤ m := Nat.size_le.2 (Nat.lt_two_pow_self)
  set N := n + m + 1
  have hN : 1 ≤ N := by omega
  have h3 : 8 * (10 * n + 1) * (16 * m + 1) * (Nat.size m + 2) ≤ 8 * (10 * N) * (16 * N) * (2 * N) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
  have h4 : 8 ≤ 8 * N ^ 3 := by have := Nat.one_le_pow 3 N hN; omega
  have h5 : N ^ 3 ≤ N ^ c := Nat.pow_le_pow_right hN (by omega)
  have h7 : 2568 * N ^ c ≤ c * N ^ c := Nat.mul_le_mul_right _ hc
  have h6 : 8 * (10 * N) * (16 * N) * (2 * N) = 2560 * N ^ 3 := by ring
  omega

theorem propChecksA : PropChecksA := by
  refine ⟨srchA, ?_, 2568, ?_⟩
  · intro α _ pad ev nn nbb F hp hev hn hnb hF
    obtain ⟨hm, hβ, hrb, htb⟩ := parA_unary nn nbb F hn hnb hF
    unfold srchA
    exact VariableBound.stCertSearchD α pad
      (fun x => evW (ev x) (parA (nn x) (nbb x) (F x)).1 (nbb x) (parA (nn x) (nbb x) (F x)).2.2.1
        (parA (nn x) (nbb x) (F x)).2.2.2)
      (fun x => VariableBound.Fld.famD (parA (nn x) (nbb x) (F x)).1 (Nat.log 2 (nbb x)))
      (fun x => (parA (nn x) (nbb x) (F x)).1) nbb (fun x => (parA (nn x) (nbb x) (F x)).2.1)
      (fun x => (parA (nn x) (nbb x) (F x)).2.2.1) (fun x => (parA (nn x) (nbb x) (F x)).2.2.2) hp
      (evW_polyT ev (fun x => (parA (nn x) (nbb x) (F x)).1) nbb
        (fun x => (parA (nn x) (nbb x) (F x)).2.2.1) (fun x => (parA (nn x) (nbb x) (F x)).2.2.2)
        hev hm hnb hrb htb)
      (VariableBound.Fld.Cert.stCertFamD α (fun x => (parA (nn x) (nbb x) (F x)).1)
        (fun x => Nat.log 2 (nbb x)) hm (ClauseBound.ParityChecks.CertLib.log_unary hnb))
      hm hnb hβ hrb htb
  intro n k Δ nb F hF hS hm pad hpad ev hev
  have hcard := S35_card n F hF
  have hnb2 := S35_nb n k Δ nb F hS
  obtain ⟨hR, hT, h10, -⟩ := parA_spec n k Δ nb F hF hS hm
  obtain ⟨e, he⟩ := hS.2.2.2.2.2.1
  have hlog : Nat.log 2 nb = e := by rw [he, Nat.log_pow (by norm_num)]
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at he; omega
    · exact h
  have he2 : 2 ^ e ≤ F.length := by rw [← he, ← hcard]; exact hm.le
  have hfam := VariableBound.Fld.stFamD VariableBound.lemFamily F.length e he1 he2
  have hstruct : ∀ L, VariableBound.StructD F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L →
      structB F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L = true := fun L hL => by
    unfold structB; exact decide_eq_true hL
  have hstruct' : ∀ L, structB F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L = true →
      VariableBound.StructD F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L := fun L hL => by
    unfold structB at hL; exact of_decide_eq_true hL
  have hidx : ∀ L, VariableBound.StructD F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L →
      ∀ l ∈ L, ∀ i ∈ l, i < F.length := fun L hL l hl i hi => (hL.2.1 l hl).2.1 i hi
  have horacle : ∀ L, VariableBound.StructD F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L →
      evW ev F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L =
        AppVariables.Xsum (violIdx n F) nb (VariableBound.chksD F.length L) := fun L hL => by
    unfold evW
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hstruct L hL)), hev L (light_of_struct n k Δ nb F hF hS hm L hL)]
    exact sfull_eq_xsum n nb F hF L (hidx L hL)
  have hmain := VariableBound.stSearchD (Asg n) F.length (violIdx n F) n nb (parA n nb F).2.2.1
    (parA n nb F).2.2.2 pad (evW ev F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2)
    (VariableBound.Fld.famD F.length e) (by simp) (by omega) hR hT hfam.1
    (fun l hl => ⟨(hfam.2.2.1 l hl).1, (hfam.2.2.1 l hl).2.2⟩) (by rw [he]; exact hfam.2.2.2)
    horacle (fun L hL => (S35_len n F.length nb _ (by omega) h10 _ L hL 2568 le_rfl).trans hpad)
  have hsr : srchA pad ev n nb F = VariableBound.searchD pad
      (evW ev F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2) (VariableBound.Fld.famD F.length e)
      F.length nb (AppVariables.beta n F.length nb) (parA n nb F).2.2.1 (parA n nb F).2.2.2 := by
    unfold srchA; rw [hlog]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hsr]; exact light_of_struct n k Δ nb F hF hS hm _ hmain.1
  · rw [hsr, sfull_eq_xsum n nb F hF _ (hidx _ hmain.1)]; exact hmain.2
  refine ⟨(queriesD pad (evW ev F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2)
    (VariableBound.Fld.famD F.length e) F.length nb (AppVariables.beta n F.length nb)
    (parA n nb F).2.2.1 (parA n nb F).2.2.2).filter (structB F.length nb (parA n nb F).2.2.1
    (parA n nb F).2.2.2), ?_, ?_, ?_⟩
  · refine (List.length_filter_le _ _).trans ((queriesD_length _ _ _ _ _ _ _ _).trans ?_)
    rw [hcard]
    have h1 : (VariableBound.Fld.famD F.length e).length + 1 ≤ (32 * F.length) ^ 4 := hfam.2.1
    calc (parA n nb F).2.2.1 * ((VariableBound.Fld.famD F.length e).length + 1)
        ≤ 10 * n * (32 * F.length) ^ 4 := Nat.mul_le_mul h10 h1
      _ ≤ _ := Nat.le_add_right _ _
  · intro L hL
    exact light_of_struct n k Δ nb F hF hS hm L (hstruct' L (List.of_mem_filter hL))
  · intro ev' hev'
    rw [hsr]
    have hsr' : srchA pad ev' n nb F = VariableBound.searchD pad
        (evW ev' F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2) (VariableBound.Fld.famD F.length e)
        F.length nb (AppVariables.beta n F.length nb) (parA n nb F).2.2.1 (parA n nb F).2.2.2 := by
      unfold srchA; rw [hlog]; rfl
    rw [hsr']
    refine searchD_congr _ _ _ _ _ _ _ _ _ fun L hL => ?_
    unfold evW
    by_cases hb : structB F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      exact hev' L (List.mem_filter.2 ⟨hL, hb⟩)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ite_eq_right_of_eq_false _ _ (eq_false hb)]

end RingCSP.Steps
