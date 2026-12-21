module

public import RingCSP.Sparse3.HBRows
public import RingCSP.Sparse3.HParams
public import RingCSP.Sparse3.HGCntG
public import RingCSP.Sparse.CSSteps

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

theorem HBInv_Dpos (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) : 0 < hsD k s := by
  unfold hsD hsLs
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 2)) (by omega))
    (by omega)

theorem HBInv_dl (N k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) : 0 < hcDl (hcOf N k s) := by
  rw [HBRows_dl N k s hk]
  have hk' := (HMono_hsK N k hk).1
  have h1 := HBInv_Dpos (hsK N k) s hk' hs
  unfold hsDl
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (pow_pos h1 _)

theorem HBInv_card (N k : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hH : HsWF N k H) :
    ∀ E ∈ hPlus (hsK N k) (hgOf N H), E.card = hsK N k :=
  HGPad_unif (hsK N k) (HMono_hsK N k hk).1 (hgOf N H) (HBEnc_hgOf N k H hH).1

theorem HBInv_cs (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (x : Finset (VP (Fin N) (hsK N k))) (t : ℕ) :
    ∀ E ∈ (runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) x t).2,
      E.Nonempty ∧ E.card ≤ hsK N k := by
  have hk' := (HMono_hsK N k hk).1
  have hD := HBInv_Dpos (hsK N k) s hk' hs
  have hp0 : (0 : ℚ) < 1 / (hsD (hsK N k) s : ℚ) :=
    one_div_pos.mpr (by exact_mod_cast hD)
  have hinv := CSStep_inv (hsK N k) hk' _ hp0 _
    (HRuleCS_main N (hsK N k) (hsD (hsK N k) s) hk' hD) (hPlus (hsK N k) (hgOf N H))
    (HBInv_card N k H hk hH) x t
  exact hinv.2.1

theorem HBInv_G (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (S : Finset (VP (Fin N) (hsK N k))) (g : List (List ℕ))
    (hg : row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) = some g) :
    RepG (fun v : Fin N => v.val) g
        (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) ∧
      ∀ E ∈ hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S,
        E.Nonempty ∧ E.card ≤ hsK N k := by
  have hk' := (HMono_hsK N k hk).1
  have hsome : (row1L (hcOf N k s) (hPlusL (hcOf N k s) H)
      (encG (vnum N (hsK N k)) S)).isSome = true := by
    rw [hg]; rfl
  have hempty := ((HBRows_row1 N k s H hk hs hH S).1.mp hsome).2
  have hD := HBInv_Dpos (hsK N k) s hk' hs
  have hGc := HGCntG_edge (hsK N k) (hsPr (hsK N k) s) hk' (HParams_all (hsK N k) s hk' hs).1
    (HParams_all (hsK N k) s hk' hs).2.1 (csRuleC N (hsK N k) (hsD (hsK N k) s))
    (HRuleCS_main N (hsK N k) (hsD (hsK N k) s) hk' hD) (hgOf N H)
    (HBEnc_hgOf N k H hH).1 S
  have hne : ∀ E ∈ hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S,
      E.Nonempty := fun E hE => Finset.nonempty_iff_ne_empty.2 fun h => hempty (h ▸ hE)
  exact ⟨((HBRows_row1 N k s H hk hs hH S).2 g hg).2, fun E hE => ⟨hne E hE, hGc E hE⟩⟩

theorem HBInv_deg (N k Δ : ℕ) (hΔ : 1 ≤ Δ) (G : Hyp (Fin N))
    (hG : ∀ E ∈ G, E.Nonempty ∧ E.card ≤ k) (x : Finset (Fin N)) (t : ℕ) :
    ∀ E ∈ (runN (degRuleC N Δ) G x t).2, E.card ≤ k := by
  intro E hE
  obtain ⟨-, E', hE', hsub⟩ :=
    (HGDegRule_inv Δ hΔ (degRuleC N Δ) (HRuleDeg_main N Δ) G (fun E hE => (hG E hE).1) x t).1 E hE
  exact (Finset.card_le_card hsub).trans (hG E' hE').2

theorem HBInv_run1 (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (x : Finset (VP (Fin N) (hsK N k))) (t : ℕ) (st : List ℕ × List (List ℕ))
    (hst : st = run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x) t) :
    st.1.Pairwise (· < ·) ∧ (∀ v ∈ st.1, v < N + hsK N k - 1) ∧ st.2.Nodup ∧
      ∀ e ∈ st.2, e.Pairwise (· < ·) ∧ e.length ≤ hsK N k ∧ ∀ v ∈ e, v < N + hsK N k - 1 := by
  have hk' := (HMono_hsK N k hk).1
  have hcs := HBInv_cs N k s H hk hs hH x t
  have hR := HBRun1_run N k s H hk hs hH x t
  subst hst
  refine ⟨?_, ?_, hR.2.1, ?_⟩
  · rw [hR.1]; exact HBEnc_pw _ _
  · intro v hv
    rw [hR.1] at hv
    obtain ⟨w, -, rfl⟩ := (HBEnc_mem _ _ _).1 hv
    exact HBEnc_vnum_lt N (hsK N k) (by omega) w
  · intro e he
    obtain ⟨E, hE, rfl⟩ := (hR.2.2 e).1 he
    refine ⟨HBEnc_pw _ _, ?_, ?_⟩
    · rw [HBEnc_length _ (HBEnc_vnum_inj N _) E]; exact (hcs E hE).2
    · intro v hv
      obtain ⟨w, -, rfl⟩ := (HBEnc_mem _ _ _).1 hv
      exact HBEnc_vnum_lt N (hsK N k) (by omega) w

theorem HBInv_stop1 (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (x : Finset (VP (Fin N) (hsK N k))) :
    csRuleL (hcOf N k s) (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x)
      (t1N N (hsK N k))).2 = none := by
  have hk' := (HMono_hsK N k hk).1
  have hD := HBInv_Dpos (hsK N k) s hk' hs
  have hp0 : (0 : ℚ) < 1 / (hsD (hsK N k) s : ℚ) :=
    one_div_pos.mpr (by exact_mod_cast hD)
  have hstop := CSSteps_stop (hsK N k) hk' _ hp0 _
    (HRuleCS_main N (hsK N k) (hsD (hsK N k) s) hk' hD) (hPlus (hsK N k) (hgOf N H))
    (HBInv_card N k H hk hH)
  have hnone : csRuleC N (hsK N k) (hsD (hsK N k) s)
      (runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) x
        (t1N N (hsK N k))).1
      (runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) x
        (t1N N (hsK N k))).2 = none := by
    rw [HBRun1_t1N N (hsK N k) (by omega)]
    exact hstop x
  have hrel := HBRule1_main N k s hk hs _ _ (HBRun1_run N k s H hk hs hH x (t1N N (hsK N k))).2
    (HBInv_cs N k s H hk hs hH x (t1N N (hsK N k)))
    (runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) x
      (t1N N (hsK N k))).1
  rw [hnone] at hrel
  rcases hcl : csRuleL (hcOf N k s) (run1L (hcOf N k s) (hPlusL (hcOf N k s) H)
      (encG (vnum N (hsK N k)) x) (t1N N (hsK N k))).2 with _ | ⟨a, b⟩
  · rfl
  · rw [hcl] at hrel; cases hrel

theorem HBInv_run2 (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (S : Finset (VP (Fin N) (hsK N k))) (g : List (List ℕ))
    (hg : row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) = some g)
    (x : Finset (Fin N)) (t : ℕ) (st : List ℕ × List (List ℕ))
    (hst : st = run2L (hcDl (hcOf N k s)) g (encG (fun v : Fin N => v.val) x) t) :
    st.1.Pairwise (· < ·) ∧ (∀ v ∈ st.1, v < N) ∧ st.2.Nodup ∧
      ∀ e ∈ st.2, e.Pairwise (· < ·) ∧ e.length ≤ hsK N k ∧ ∀ v ∈ e, v < N := by
  have hk' := (HMono_hsK N k hk).1
  obtain ⟨hRep, hGb⟩ := HBInv_G N k s H hk hs hH S g hg
  have hdeg := HBInv_deg N (hsK N k) (hcDl (hcOf N k s)) (HBInv_dl N k s hk hs) _ hGb x t
  have hR := HBStage2_run N (hcDl (hcOf N k s)) g _ hRep x t
  subst hst
  refine ⟨?_, ?_, hR.2.1, ?_⟩
  · rw [hR.1]; exact HBEnc_pw _ _
  · intro v hv
    rw [hR.1] at hv
    obtain ⟨w, -, rfl⟩ := (HBEnc_mem _ _ _).1 hv
    exact w.isLt
  · intro e he
    obtain ⟨E, hE, rfl⟩ := (hR.2.2 e).1 he
    refine ⟨HBEnc_pw _ _, ?_, ?_⟩
    · rw [HBEnc_length _ Fin.val_injective E]; exact hdeg E hE
    · intro v hv
      obtain ⟨w, -, rfl⟩ := (HBEnc_mem _ _ _).1 hv
      exact w.isLt

theorem HBInv_stop2 (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (S : Finset (VP (Fin N) (hsK N k))) (g : List (List ℕ))
    (hg : row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) = some g)
    (x : Finset (Fin N)) :
    degRuleL (hcDl (hcOf N k s)) (run2L (hcDl (hcOf N k s)) g (encG (fun v : Fin N => v.val) x) N).1
      (run2L (hcDl (hcOf N k s)) g (encG (fun v : Fin N => v.val) x) N).2 = none := by
  obtain ⟨hRep, hGb⟩ := HBInv_G N k s H hk hs hH S g hg
  have hΔ := HBInv_dl N k s hk hs
  have hstop := HGDegRule_stop (hcDl (hcOf N k s)) hΔ (degRuleC N (hcDl (hcOf N k s)))
    (HRuleDeg_main N (hcDl (hcOf N k s)))
    _ (fun E hE => (hGb E hE).1) x
  rw [Fintype.card_fin] at hstop
  have hR := HBStage2_run N (hcDl (hcOf N k s)) g _ hRep x N
  have hr := HBStage2_rule N (hcDl (hcOf N k s))
    (run2L (hcDl (hcOf N k s)) g (encG (fun v : Fin N => v.val) x) N).2
    (runN (degRuleC N (hcDl (hcOf N k s)))
      (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) x N).2 hR.2
    (runN (degRuleC N (hcDl (hcOf N k s)))
      (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) x N).1
  rw [hR.1]
  exact hr.1.mpr hstop

end RingCSP.Sparse3
