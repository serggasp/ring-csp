module

public import RingCSP.WR.WRDefs
public import VariableBound.StepChoice
public import VariableBound.StepParity
public import VariableBound.Search.Correct
public import VariableBound.Count.Correct
public import VariableBound.Net.Main
public import VariableBound.Params.Ineq
public import VariableBound.Field.Family
import VariableBound.Family.Main
import VariableBound.Params.Spec

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

theorem chk_spec {k n Δ : ℕ} (Φ : Fml) (hψ : WfL k n [Φ]) (hocc : ∀ v, (occ Φ v).length ≤ Δ)
    (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ) (hn : 29 * LD Δ + 19 ≤ n) : ChkOK k n Δ Φ := by
  have hIneq := paramIneq
  have hSpec := stParamSpec
  have hlg := Count.lg_le_LD Δ (by omega)
  have hsq : (2 * Δ) ^ 2 ≤ 2 ^ n := Count.sq_le n Δ (by omega)
  have h2Δ : 2 * Δ ≤ 2 ^ n := le_trans (by nlinarith) hsq
  have hNb : AppVariables.IsNb n Δ (nbD n Δ) := hSpec.1 n Δ (by omega) h2Δ
  have hnb2 : 2 ≤ nbD n Δ := hSpec.2.1 n Δ (by omega) hsq
  have hRb : AppVariables.IsRb (AppVariables.beta n Φ.length (nbD n Δ))
      (rbD (AppVariables.beta n Φ.length (nbD n Δ))) := hSpec.2.2.1 _
  have hTbI : AppVariables.IsTb Φ.length (nbD n Δ) (rbD (AppVariables.beta n Φ.length (nbD n Δ)))
      (tbD Φ.length (nbD n Δ) (rbD (AppVariables.beta n Φ.length (nbD n Δ)))) :=
    hSpec.2.2.2 _ _ _ hnb2
  have hnR : (29 : ℝ) * LD Δ + 19 ≤ n := by exact_mod_cast hn
  have eNb : nbW n Δ = nbD n Δ := rfl
  have eRb : rbW n Δ Φ = rbD (AppVariables.beta n Φ.length (nbD n Δ)) := rfl
  have eTb : tbW n Δ Φ = tbD Φ.length (nbD n Δ) (rbD (AppVariables.beta n Φ.length (nbD n Δ))) := rfl
  have hobj := Net.Main.nPr
  by_cases hc : Φ.length ≤ nbW n Δ
  · have hchk : chk n Δ Φ = [] := by simp [chk, hc]
    have hβ1 : AppVariables.beta n Φ.length (nbD n Δ) = n + 1 := by
      rw [eNb] at hc
      unfold AppVariables.beta
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.clog_of_right_le_one (by omega)]
    have hr := hIneq.rb_le _ _ hRb
    rw [hβ1] at hr
    refine ⟨?_, ?_, ?_, ?_, ?_, hNb, hnb2, ?_, ?_, ?_, ?_⟩ <;> try rw [hchk]
    · exact ⟨hψ, by simp⟩
    · exact emptyList (Fin n → Bool) (Fin Φ.length) (Vof (n := n) Φ) _ (by rw [Fintype.card_fin]; exact hc)
    · simp
    · rw [eRb, hβ1]
      have h19 : (19 : ℝ) ≤ n := by
        have : (0 : ℝ) ≤ LD Δ := by positivity
        linarith
      have : ((rbD (n + 1) : ℕ) : ℝ) ≤ ((13 * n : ℕ) : ℝ) := by
        push_cast; push_cast at hr; linarith
      exact_mod_cast this
    · simp
    · simp
    · simp
    · intro e _; simp [colD]
    · have := (hobj 0 (Φ, []) 0 (by simp)).1
      simp only [List.length_nil, zero_mul, zero_add] at this
      refine this.trans (hm.trans ?_)
      unfold objMax; omega
  · rw [eNb] at hc
    have hlt : nbD n Δ < Φ.length := by omega
    have h1m : 1 ≤ Φ.length := by omega
    obtain ⟨hrb10, -⟩ := hIneq.large n Δ Φ.length (nbD n Δ) _ hΔ hlt hm hNb hRb (by linarith)
    have htb : tbD Φ.length (nbD n Δ) (rbD (AppVariables.beta n Φ.length (nbD n Δ))) ≤ tbMax n Δ :=
      Net.Main.tbMax n Δ Φ.length _ h1m hm (hIneq.tb_le n Δ Φ.length (nbD n Δ) _ _ hΔ h1m hNb hrb10 hTbI)
    -- the existence of a good list, from the search of Step 2
    have hex : ∃ L, StructD Φ.length (nbW n Δ) (rbW n Δ Φ) (tbW n Δ Φ) L ∧
        AppVariables.Xsum (Vof (n := n) Φ) (nbW n Δ) (chksD Φ.length L) = 0 := by
      rw [eNb, eRb, eTb]
      obtain ⟨a, ha⟩ := hNb.1
      have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · rw [ha, h] at hnb2; norm_num at hnb2
        · exact h
      obtain ⟨hne, -, hinc, hfam⟩ := Fld.stFamD lemFamily Φ.length a ha1 (by rw [← ha]; omega)
      rw [← ha] at hfam
      have hres := stSearchD (Fin n → Bool) Φ.length (Vof (n := n) Φ) n (nbD n Δ)
        (rbD (AppVariables.beta n Φ.length (nbD n Δ)))
        (tbD Φ.length (nbD n Δ) (rbD (AppVariables.beta n Φ.length (nbD n Δ))))
        (List.replicate (8 * (rbD (AppVariables.beta n Φ.length (nbD n Δ)) + 1) * (16 * Φ.length + 1) *
          (Nat.size Φ.length + 2) + 8) ())
        (fun L => AppVariables.Xsum (Vof (n := n) Φ) (nbD n Δ) (chksD Φ.length L)) (Fld.famD Φ.length a)
        (by simp) (by omega) hRb hTbI hne (fun l hl => ⟨(hinc l hl).1, (hinc l hl).2.2⟩) hfam
        (fun _ _ => rfl)
        (fun L hL => by
          rw [List.length_replicate]
          refine Count.len_le _ (16 * Φ.length) Φ.length L hL.1 fun l hl => ⟨?_, fun E hE => ?_⟩
          · have := (hL.2.1 l hl).2.2
            nlinarith
          · exact Nat.le_of_lt ((hL.2.1 l hl).2.1 E hE))
      exact ⟨_, hres⟩
    have hspec := Classical.epsilon_spec hex
    have hchk : chk n Δ Φ = Classical.epsilon fun L =>
        StructD Φ.length (nbW n Δ) (rbW n Δ Φ) (tbW n Δ Φ) L ∧
          AppVariables.Xsum (Vof (n := n) Φ) (nbW n Δ) (chksD Φ.length L) = 0 := by
      have hc' : ¬ Φ.length ≤ nbW n Δ := by rw [eNb]; exact hc
      simp only [chk, hc', ↓reduceIte]
    rw [← hchk] at hspec
    obtain ⟨⟨hL1, hL2, hL3⟩, hX⟩ := hspec
    rw [eRb] at hL1
    rw [eTb] at hL3
    have hsb : ∀ L ∈ chk n Δ Φ, L.length ≤ sbMax Δ := fun l hl =>
      Count.row_le hIneq n Δ Φ.length (nbD n Δ) l.length hΔ hm hNb (hL2 l hl).2.2
    refine ⟨⟨hψ, fun l hl => ⟨(hL2 l hl).1.nodup, (hL2 l hl).2.1⟩⟩, hX, ?_, ?_, ?_, hNb, hnb2,
      fun l hl => (hL2 l hl).2.2, hsb, ?_, ?_⟩
    · rw [eRb]; exact hL1
    · rw [eRb]; omega
    · omega
    · intro e he
      exact (hL3 e he).trans (by omega)
    · have := (hobj 0 (Φ, chk n Δ Φ) (sbMax Δ) hsb).1
      refine this.trans ?_
      unfold objMax
      have : (chk n Δ Φ).length * sbMax Δ ≤ 10 * n * sbMax Δ := Nat.mul_le_mul_right _ (by omega)
      simp only at this ⊢
      omega

end RingCSP.WR
