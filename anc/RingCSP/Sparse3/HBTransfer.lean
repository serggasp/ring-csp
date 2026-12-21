module

public import RingCSP.Sparse3.HBRows

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

theorem HBTransfer_tf {W : Type} [Fintype W] [DecidableEq W] (num : W → ℕ) (S : Finset W) :
    (encG num S).toFinset = S.image num := by
  ext n
  rw [List.mem_toFinset, HBEnc_mem, Finset.mem_image]

theorem HBTransfer_entry (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hH : HsWF N k H) (x : Finset (VP (Fin N) (hsK N k)) × Finset (Fin N)) :
    (hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H) x).1 =
        encG (fun v : Fin N => v.val) (hsEntry (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
          (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) x).1 ∧
      RepG (fun v : Fin N => v.val) (hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H) x).2
        (hsEntry (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
          (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) x).2 := by
  have hK1 : 1 ≤ hsK N k := by unfold hsK; omega
  simp only [hsEntL, hsEntry]
  rw [HBRun1_t1N N (hsK N k) hK1, HBRows_dl N k s hk]
  refine ⟨?_, ?_⟩
  · rw [HBEnc_left]
    have hA := HBEnc_pw (fun v : Fin N => v.val) x.1.toLeft
    have hU := HBEnc_pw (fun v : Fin N => v.val) (x.1.toLeft ∪ x.2)
    refine (HBSet_ext _ _ (HBSet_lunion _ _ hA).1 hU).2 ?_
    rw [(HBSet_lunion _ _ hA).2]
    simp only [HBTransfer_tf, Finset.image_union]
  · have hR := HBRun1_run N k s H hk hs hH x.1 (hsT1 (Fin N) (hsK N k))
    have hG := HBStage2_G N (hsK N k) _ _ hR.2
      (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x.1)
        (hsT1 (Fin N) (hsK N k))).1 x.1
    have hG' : RepG (fun v : Fin N => v.val)
        (hsGL N (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x.1)
          (hsT1 (Fin N) (hsK N k))) (encG (vnum N (hsK N k)) x.1))
        (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) x.1) := hG
    have hrun2 := HBStage2_run N (hsDl (hsK N k) s) _ _ hG' x.2 N
    have hout := HBStage2_out N (run2L (hsDl (hsK N k) s)
        (hsGL N (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x.1)
          (hsT1 (Fin N) (hsK N k))) (encG (vnum N (hsK N k)) x.1))
        (encG (fun v : Fin N => v.val) x.2) N)
      (runN (degRuleC N (hsDl (hsK N k) s))
        (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) x.1) x.2 N).2
      hrun2.2 x.2
    unfold hsOutH hsRun2
    rw [Fintype.card_fin]
    exact hout

end RingCSP.Sparse3
