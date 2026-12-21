module

public import RingCSP.Sparse3.HBLink
public import RingCSP.Sparse3.HRuleDeg

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

theorem HBStage2_single (N : ℕ) (w : Fin N) :
    encG (fun v : Fin N => v.val) ({w} : Finset (Fin N)) = [w.val] := by
  simp [encG]

theorem HBStage2_lins (N : ℕ) (A : Finset (Fin N)) (w : Fin N) :
    lins w.val (encG (fun v : Fin N => v.val) A) = encG (fun v : Fin N => v.val) (A ∪ {w}) := by
  refine (HBSet_ext _ _ (HBSet_lins _ _ (HBEnc_pw _ _)).1 (HBEnc_pw _ _)).mpr ?_
  rw [(HBSet_lins _ _ (HBEnc_pw _ _)).2]
  simp only [HBLink_tf]
  ext n
  simp [Finset.mem_image]

theorem HBStage2_G (N k : ℕ) (K : Hyp (VP (Fin N) k)) (hl : List (List ℕ))
    (hK : RepG (vnum N k) hl K) (r : List ℕ) (S : Finset (VP (Fin N) k)) :
    RepG (fun v : Fin N => v.val) (hsGL N (r, hl) (encG (vnum N k) S))
      (K.image fun E => E.toLeft \ S.toLeft) := by
  have hnum : Function.Injective (fun v : Fin N => v.val) := Fin.val_injective
  have key : ∀ E : Finset (VP (Fin N) k),
      ldiff ((encG (vnum N k) E).filter (fun v => decide (v < N)))
        ((encG (vnum N k) S).filter (fun v => decide (v < N)))
        = encG (fun v : Fin N => v.val) (E.toLeft \ S.toLeft) := by
    intro E
    rw [HBEnc_left, HBEnc_left]
    exact HBLink_ldiff (fun v : Fin N => v.val) hnum E.toLeft S.toLeft
  refine ⟨(HBHyp_hdedup _).1, fun e => ?_⟩
  unfold hsGL
  rw [(HBHyp_hdedup _).2 e, List.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    obtain ⟨E, hE, rfl⟩ := (hK.2 e').mp he'
    exact ⟨E.toLeft \ S.toLeft, Finset.mem_image.mpr ⟨E, hE, rfl⟩, key E⟩
  · rintro ⟨E', hE', rfl⟩
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hE'
    exact ⟨encG (vnum N k) E, (hK.2 _).mpr ⟨E, hE, rfl⟩, key E⟩

theorem HBStage2_hi (N Δ : ℕ) (g : List (List ℕ)) (G : Hyp (Fin N))
    (hG : RepG (fun v : Fin N => v.val) g G) :
    hsHiL Δ g = encG (fun v : Fin N => v.val) (univ.filter fun v => Δ < deg G v) := by
  have hnum : Function.Injective (fun v : Fin N => v.val) := Fin.val_injective
  have hdeg : ∀ w : Fin N, degL w.val g = deg G w := fun w =>
    HBLink_deg (fun v : Fin N => v.val) hnum g G hG w
  have hpos : ∀ w : Fin N, Δ < deg G w → ∃ E ∈ G, w ∈ E := by
    intro w hw
    have hc : 0 < (G.filter fun E => w ∈ E).card := by
      unfold deg at hw; omega
    obtain ⟨E, hE⟩ := Finset.card_pos.mp hc
    rw [Finset.mem_filter] at hE
    exact ⟨E, hE.1, hE.2⟩
  unfold hsHiL
  refine (HBSet_ext _ _ ((HBSet_vertsL g).1.filter _) (HBEnc_pw _ _)).mpr ?_
  ext n
  simp only [List.mem_toFinset, HBEnc_mem, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [List.mem_filter]
  constructor
  · rintro ⟨hn, hd⟩
    have hd' : Δ < degL n g := of_decide_eq_true hd
    obtain ⟨e, he, hne⟩ := ((HBSet_vertsL g).2 n).mp hn
    obtain ⟨E, hE, rfl⟩ := (hG.2 e).mp he
    obtain ⟨w, hw, hwn⟩ := (HBEnc_mem _ E n).mp hne
    refine ⟨w, ?_, hwn⟩
    rw [← hwn] at hd'
    rw [← hdeg w]
    exact hd'
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨E, hE, hwE⟩ := hpos w hw
    refine ⟨((HBSet_vertsL g).2 _).mpr ⟨encG (fun v : Fin N => v.val) E,
      (hG.2 _).mpr ⟨E, hE, rfl⟩, (HBEnc_memw _ hnum E w).mpr hwE⟩, ?_⟩
    show decide (Δ < degL w.val g) = true
    rw [hdeg w]
    exact decide_eq_true hw

theorem HBStage2_rule (N Δ : ℕ) (g : List (List ℕ)) (G : Hyp (Fin N))
    (hG : RepG (fun v : Fin N => v.val) g G) (S : Finset (Fin N)) :
    (degRuleL Δ (encG (fun v : Fin N => v.val) S) g = none ↔ degRuleC N Δ S G = none) ∧
    ∀ v, degRuleL Δ (encG (fun v : Fin N => v.val) S) g = some v →
      ∃ w : Fin N, w.val = v ∧ degRuleC N Δ S G = some ({w}, link {w} G) := by
  have hnum : Function.Injective (fun v : Fin N => v.val) := Fin.val_injective
  have hdeg : ∀ w : Fin N, degL w.val g = deg G w := fun w =>
    HBLink_deg (fun v : Fin N => v.val) hnum g G hG w
  have hpos : ∀ w : Fin N, Δ < deg G w → ∃ E ∈ G, w ∈ E := by
    intro w hw
    have hc : 0 < (G.filter fun E => w ∈ E).card := by
      unfold deg at hw; omega
    obtain ⟨E, hE⟩ := Finset.card_pos.mp hc
    rw [Finset.mem_filter] at hE
    exact ⟨E, hE.1, hE.2⟩
  have hcont : ∀ n : ℕ, (encG (fun v : Fin N => v.val) S).contains n = true ↔
      ∃ w ∈ S, w.val = n := by
    intro n
    rw [List.contains_iff_mem, HBEnc_mem]
  have hF : ((vertsL g).filter fun v =>
      !(encG (fun v : Fin N => v.val) S).contains v && decide (Δ < degL v g))
      = encG (fun v : Fin N => v.val) (univ.filter fun v => v ∉ S ∧ Δ < deg G v) := by
    refine (HBSet_ext _ _ ((HBSet_vertsL g).1.filter _) (HBEnc_pw _ _)).mpr ?_
    ext n
    simp only [List.mem_toFinset, HBEnc_mem, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [List.mem_filter]
    constructor
    · rintro ⟨hn, hp⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
      have hnS : ∀ w ∈ S, w.val ≠ n := fun w hw heq => by
        have h := (hcont n).mpr ⟨w, hw, heq⟩
        rw [hp.1] at h
        simp at h
      obtain ⟨e, he, hne⟩ := ((HBSet_vertsL g).2 n).mp hn
      obtain ⟨E, hE, rfl⟩ := (hG.2 e).mp he
      obtain ⟨w, hw, hwn⟩ := (HBEnc_mem _ E n).mp hne
      refine ⟨w, ⟨fun hwS => hnS w hwS hwn, ?_⟩, hwn⟩
      have hd : Δ < degL w.val g := by
        have h := hp.2
        rw [← hwn] at h
        exact h
      rw [← hdeg w]
      exact hd
    · rintro ⟨w, ⟨hwS, hd⟩, rfl⟩
      obtain ⟨E, hE, hwE⟩ := hpos w hd
      refine ⟨((HBSet_vertsL g).2 _).mpr ⟨encG (fun v : Fin N => v.val) E,
        (hG.2 _).mpr ⟨E, hE, rfl⟩, (HBEnc_memw _ hnum E w).mpr hwE⟩, ?_⟩
      have hnot : w.val ∉ encG (fun v : Fin N => v.val) S := fun hm =>
        hwS ((HBEnc_memw _ hnum S w).mp hm)
      simp [hnot, hdeg w, hd]
  have hL : degRuleL Δ (encG (fun v : Fin N => v.val) S) g
      = (encG (fun v : Fin N => v.val) (univ.filter fun v => v ∉ S ∧ Δ < deg G v)).head? := by
    unfold degRuleL
    rw [← hF, List.head?_filter]
  have hb : ∀ v, degRuleL Δ (encG (fun v : Fin N => v.val) S) g = some v →
      ∃ w : Fin N, w.val = v ∧ degRuleC N Δ S G = some ({w}, link {w} G) := by
    intro v hv
    rw [hL] at hv
    obtain ⟨a, l', hx⟩ : ∃ a l', encG (fun v : Fin N => v.val)
        (univ.filter fun v => v ∉ S ∧ Δ < deg G v) = a :: l' := by
      rcases h : encG (fun v : Fin N => v.val) (univ.filter fun v => v ∉ S ∧ Δ < deg G v)
        with _ | ⟨a, l'⟩
      · rw [h] at hv; simp at hv
      · exact ⟨a, l', rfl⟩
    rw [hx] at hv
    have hav : a = v := by simpa using hv
    have hpw := HBEnc_pw (fun v : Fin N => v.val) (univ.filter fun v => v ∉ S ∧ Δ < deg G v)
    rw [hx] at hpw
    have hmem0 : a ∈ encG (fun v : Fin N => v.val) (univ.filter fun v => v ∉ S ∧ Δ < deg G v) := by
      rw [hx]; exact List.mem_cons_self
    obtain ⟨w0, hw0, hw0v⟩ := (HBEnc_mem _ _ a).mp hmem0
    have hw0v' : w0.val = a := hw0v
    have hTne : (univ.filter fun v => v ∉ S ∧ Δ < deg G v).Nonempty := ⟨w0, hw0⟩
    have hmin : ∀ w ∈ (univ.filter fun v => v ∉ S ∧ Δ < deg G v), a ≤ w.val := by
      intro w hw
      have hmem : w.val ∈ encG (fun v : Fin N => v.val)
          (univ.filter fun v => v ∉ S ∧ Δ < deg G v) := (HBEnc_mem _ _ _).mpr ⟨w, hw, rfl⟩
      rw [hx] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · exact le_of_lt ((List.pairwise_cons.mp hpw).1 w.val h)
    refine ⟨(univ.filter fun v => v ∉ S ∧ Δ < deg G v).min' hTne, ?_, ?_⟩
    · apply le_antisymm
      · have h2 := Fin.le_iff_val_le_val.mp (Finset.min'_le _ w0 hw0)
        omega
      · rw [← hav]
        exact hmin _ (Finset.min'_mem _ hTne)
    · unfold degRuleC
      rw [dif_pos hTne]
  refine ⟨?_, hb⟩
  rw [hL]
  unfold degRuleC
  by_cases hT : (univ.filter fun v => v ∉ S ∧ Δ < deg G v).Nonempty
  · rw [dif_pos hT]
    have hne : encG (fun v : Fin N => v.val) (univ.filter fun v => v ∉ S ∧ Δ < deg G v) ≠ [] := by
      intro h
      obtain ⟨w, hw⟩ := hT
      have hm := (HBEnc_mem _ _ w.val).mpr ⟨w, hw, rfl⟩
      rw [h] at hm
      simp at hm
    exact ⟨fun h => absurd (List.head?_eq_none_iff.mp h) hne,
      fun h => absurd h (Option.some_ne_none _)⟩
  · rw [dif_neg hT]
    have hE0 : encG (fun v : Fin N => v.val) (univ.filter fun v => v ∉ S ∧ Δ < deg G v) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro n hn
      obtain ⟨w, hw, _⟩ := (HBEnc_mem _ _ n).mp hn
      exact hT ⟨w, hw⟩
    exact iff_of_true (by rw [hE0]; rfl) rfl

theorem HBStage2_run_succ (Δ : ℕ) (g : List (List ℕ)) (y : List ℕ) (t : ℕ) :
    run2L Δ g y (t + 1) = run2StepL Δ y (run2L Δ g y t) := by
  unfold run2L
  exact Function.iterate_succ_apply' _ _ _

theorem HBStage2_runN_succ (N Δ : ℕ) (G : Hyp (Fin N)) (x : Finset (Fin N)) (t : ℕ) :
    runN (degRuleC N Δ) G x (t + 1) = runStep (degRuleC N Δ) x (runN (degRuleC N Δ) G x t) := by
  unfold runN
  exact Function.iterate_succ_apply' _ _ _

theorem HBStage2_step (N Δ : ℕ) (x : Finset (Fin N))
    (st : List ℕ × List (List ℕ)) (Q : Finset (Fin N) × Hyp (Fin N))
    (h1 : st.1 = encG (fun v : Fin N => v.val) Q.1)
    (h2 : RepG (fun v : Fin N => v.val) st.2 Q.2) :
    (run2StepL Δ (encG (fun v : Fin N => v.val) x) st).1 =
        encG (fun v : Fin N => v.val) (runStep (degRuleC N Δ) x Q).1 ∧
      RepG (fun v : Fin N => v.val) (run2StepL Δ (encG (fun v : Fin N => v.val) x) st).2
        (runStep (degRuleC N Δ) x Q).2 := by
  have hnum : Function.Injective (fun v : Fin N => v.val) := Fin.val_injective
  obtain ⟨hr1, hr2⟩ := HBStage2_rule N Δ st.2 Q.2 h2 Q.1
  have hl2 : degRuleL Δ (encG (fun v : Fin N => v.val) Q.1) st.2 = degRuleL Δ st.1 st.2 := by
    rw [h1]
  unfold run2StepL runStep
  rcases hl : degRuleL Δ st.1 st.2 with _ | v
  · have hn : degRuleC N Δ Q.1 Q.2 = none := hr1.mp (by rw [hl2, hl])
    rw [hn]
    exact ⟨h1, h2⟩
  · obtain ⟨w, rfl, hc⟩ := hr2 v (by rw [hl2]; exact hl)
    rw [hc]
    dsimp only
    by_cases hwx : w ∈ x
    · have hc1 : (encG (fun v : Fin N => v.val) x).contains w.val = true :=
        List.contains_iff_mem.mpr ((HBEnc_memw _ hnum x w).mpr hwx)
      have hs : ({w} : Finset (Fin N)) ⊆ x := Finset.singleton_subset_iff.mpr hwx
      rw [if_pos hc1, if_pos hs]
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [h1]
        exact HBStage2_lins N Q.1 w
      · dsimp only
        rw [← HBStage2_single N w]
        exact HBLink_min _ hnum _ _
          (HBLink_union _ hnum st.2 _ Q.2 _ h2 (HBLink_link _ hnum st.2 Q.2 {w} h2))
    · have hc0 : ¬ ((encG (fun v : Fin N => v.val) x).contains w.val = true) := fun h =>
        hwx ((HBEnc_memw _ hnum x w).mp (List.contains_iff_mem.mp h))
      have hs : ¬ ({w} : Finset (Fin N)) ⊆ x := fun h => hwx (Finset.singleton_subset_iff.mp h)
      rw [if_neg hc0, if_neg hs]
      refine ⟨?_, ?_⟩
      · dsimp only
        exact h1
      · dsimp only
        rw [← HBStage2_single N w]
        exact HBLink_min _ hnum _ _ (HBLink_ins _ hnum st.2 Q.2 {w} h2)

theorem HBStage2_run (N Δ : ℕ) (g : List (List ℕ)) (G : Hyp (Fin N))
    (hG : RepG (fun v : Fin N => v.val) g G) (x : Finset (Fin N)) (t : ℕ) :
    (run2L Δ g (encG (fun v : Fin N => v.val) x) t).1 =
        encG (fun v : Fin N => v.val) (runN (degRuleC N Δ) G x t).1 ∧
      RepG (fun v : Fin N => v.val) (run2L Δ g (encG (fun v : Fin N => v.val) x) t).2
        (runN (degRuleC N Δ) G x t).2 := by
  induction t with
  | zero =>
    refine ⟨?_, hG⟩
    show ([] : List ℕ) = encG (fun v : Fin N => v.val) (∅ : Finset (Fin N))
    simp [encG]
  | succ t ih =>
    rw [HBStage2_run_succ, HBStage2_runN_succ]
    exact HBStage2_step N Δ x _ _ ih.1 ih.2

theorem HBStage2_out (N : ℕ) (r2 : List ℕ × List (List ℕ)) (K : Hyp (Fin N))
    (hK : RepG (fun v : Fin N => v.val) r2.2 K) (S'' : Finset (Fin N)) :
    RepG (fun v : Fin N => v.val) (outHL r2 (encG (fun v : Fin N => v.val) S''))
      (K.image fun E => E \ S'') := by
  have hnum : Function.Injective (fun v : Fin N => v.val) := Fin.val_injective
  have key : ∀ E : Finset (Fin N),
      ldiff (encG (fun v : Fin N => v.val) E) (encG (fun v : Fin N => v.val) S'')
        = encG (fun v : Fin N => v.val) (E \ S'') :=
    fun E => HBLink_ldiff (fun v : Fin N => v.val) hnum E S''
  refine ⟨(HBHyp_hdedup _).1, fun e => ?_⟩
  unfold outHL
  rw [(HBHyp_hdedup _).2 e, List.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    obtain ⟨E, hE, rfl⟩ := (hK.2 e').mp he'
    exact ⟨E \ S'', Finset.mem_image.mpr ⟨E, hE, rfl⟩, key E⟩
  · rintro ⟨E', hE', rfl⟩
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hE'
    exact ⟨encG (fun v : Fin N => v.val) E, (hK.2 _).mpr ⟨E, hE, rfl⟩, key E⟩

end RingCSP.Sparse3
