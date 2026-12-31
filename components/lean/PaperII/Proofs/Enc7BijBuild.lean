import PaperII.Proofs.Enc7BijSound
import PaperII.Proofs.Enc7BijXofC

/-! `enc:bijection-fixed`: the term of valid fixed data (primary fields of the fixed data, the
canonical computed fields of `enc:tree-part` (ii), the relations `oc_u` at the test cells); it is
locally valid with kept outer data and gives back the fixed data. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart PaperII.Batch6.Expo

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- Terms of `ℒ_{F,𝔛}` (the same type for every candidate). -/
abbrev TermF (x : RedInput) (C : ℕ) := (δ : Cell x) → LV x C δ

/-- The compressed trees of all exterior data `𝔛(𝔣, T)` are trees (proved in `Enc7BijTree`). -/
def TreeAll (x : RedInput) (C : ℕ) : Prop :=
  ∀ (𝔣 : Fields x C) (T : Finset (Fin (M1 x))), T ∈ STC x →
    ∀ h ∈ (Xof 𝔣 T).hosts, TreeClause (Xof 𝔣 T) h

lemma fd_primOf {a : FD x C} (hT : a.2.1 ∈ STC x) (hm : Match a.2.1 a.2.2) :
    (primData (primOf a)).1 = a.1 ∧ (primData (primOf a)).2.1 = a.2.1 := by
  have h := (primData_primOf hT hm).1
  exact ⟨congrArg (fun b => b.1) h, congrArg (fun b => b.2.1) h⟩

/-- The hypotheses of `enc:tree-part` (ii) for valid fixed data. -/
lemma hyp2_of {F : ℕ} {s : Bool} {E : ℕ} (hTree : TreeAll x C) {a : FD x C}
    (ha : PL F s E a) : Hyp2 (Xof a.1 a.2.1) (primOf a) := by
  obtain ⟨-, -, hST, hPin, -, hm, -, -, hck, -, -⟩ := ha
  obtain ⟨h1, h2⟩ := fd_primOf hST hm
  refine ⟨xof_mem_candSet a.1 hST (hTree a.1 a.2.1 hST), xof_E a.1 hST hPin,
    primShape_primOf hm, ?_, ?_, ?_, ?_⟩
  · rw [h2]; exact hST
  · rw [h1, h2]
  · rw [h1, h2]; exact hPin
  · intro e he cd hcd
    rw [h2] at he
    rw [(primData_primOf hST hm).2 e he, if_neg he] at hcd
    rw [h1, h2]
    exact hck e cd hcd

/-- The term of valid fixed data. -/
def tmOf (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a)) : TermF x C
  | .inl v => (⟨(primOf a v, cpOf (Xof a.1 a.2.1) (primOf a) v), H.hP v, H.compShape v⟩ :
      VVal (C := C) v)
  | .inr (.inl _) => ()
  | .inr (.inr u) => oc a.1 (itemOfTest x (tU u))

lemma zOf_tmOf (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a)) :
    zOf (tmOf a H) = zz (primOf a) (cpOf (Xof a.1 a.2.1) (primOf a)) := rfl

lemma isItem_of_isArcE {e : Fin (M1 x)} (h : IsArcE x e) : IsItemE x e := by
  unfold IsArcE at h; unfold IsItemE
  have : m1 x ≤ nI x := by rw [nI_eq]; omega
  omega

lemma v12_primOf {a : FD x C} (hA : a.1.Allowed) (hD : a.1.Dir) (hm : Match a.2.1 a.2.2)
    (v : Fin (nV x)) : VChecks12 x C v (primOf a v) := by
  refine ⟨fun e hd => ⟨fun harc => ?_, ?_⟩, fun hv => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · have hi := isItem_of_isArcE harc
    simp only [primOf]; rw [hd]
    show (einfoOf a.1 a.2.1 a.2.2 e).b = false
    unfold einfoOf; rw [dif_pos hi]
    exact hD _ (isArc_of_isArcE e hi harc)
  · have := (primShape_primOf hm v).1
    rw [hd] at this
    exact this.1
  · simp only [primOf] at hj; rw [dif_pos hv] at hj
    exact (hA ⟨v, hv⟩).1 j hj
  · simp only [primOf] at hj; rw [dif_pos hv] at hj
    exact (hA ⟨v, hv⟩).2 j hj

lemma varpiC_one {B : ℕ} (hx : x.Hyp B C) {𝔣 : Fields x C} (h : varpi 𝔣 = 1) (c : Fin (nc x)) :
    varpiC 𝔣 c = 1 := by
  rcases Proofs.varpiC01 hx 𝔣 c with h0 | h1
  · exfalso
    unfold varpi at h
    rw [Finset.prod_eq_zero (Finset.mem_univ c) h0] at h
    exact zero_ne_one h
  · exact h1

/-- The term of valid fixed data is locally valid. -/
theorem tmOf_valid {B F : ℕ} {s : Bool} {E : ℕ} (hx : PFHyp B C x) (hTree : TreeAll x C)
    {a : FD x C} (ha : PL F s E a) :
    (Lsys x C (Xof a.1 a.2.1)).Valid (tmOf a (hyp2_of hTree ha)) := by
  have H := hyp2_of hTree ha
  obtain ⟨hA, hD, hST, -, -, hm, -, hvp, -, -, -⟩ := id ha
  obtain ⟨h1, -⟩ := fd_primOf hST hm
  intro δ
  simp only [Lsys, decide_eq_true_eq]
  rcases δ with v | c | u
  · refine ⟨v12_primOf hA hD hm v, ?_⟩
    erw [recvE_eq, recvA_eq]
    exact H.vchecks v
  · refine (chk_con_iff _ (tmOf a H) c).2 ?_
    change varpiC (primData (primOf a)).1 c = 1
    rw [h1]
    exact varpiC_one hx.1 hvp c
  · refine (chk_test_iff _ (tmOf a H) u).2 ?_
    change oc a.1 _ = oc (primData (primOf a)).1 _
    rw [h1]

lemma psi_tmOf {F : ℕ} {s : Bool} {E : ℕ} (hTree : TreeAll x C) {a : FD x C}
    (ha : PL F s E a) : psi (C := C) ⟨Xof a.1 a.2.1, tmOf a (hyp2_of hTree ha)⟩ = a :=
  (primData_primOf ha.2.2.1 ha.2.2.2.2.2.1).1

/-- The outer data of the term of valid fixed data are kept. -/
theorem tmOf_kept {F : ℕ} {s : Bool} {E : ℕ} (hTree : TreeAll x C) {a : FD x C}
    (ha : PL F s E a) :
    Kept x C F s E ⟨Xof a.1 a.2.1, (Lsys x C (Xof a.1 a.2.1)).outer (tmOf a (hyp2_of hTree ha))⟩ := by
  have H := hyp2_of hTree ha
  obtain ⟨-, -, hST, hPin, hF, hm, hR, -, -, hs, hE⟩ := id ha
  obtain ⟨h1, h2⟩ := fd_primOf hST hm
  have hfd : fdOf (fun w => (zOf (C := C) (tmOf a H) w).1) = a := psi_tmOf hTree ha
  have hsub : ∀ i, subTot (C := C) ⟨Xof a.1 a.2.1, (Lsys x C (Xof a.1 a.2.1)).outer (tmOf a H)⟩ i =
      ∑ δ, add x C δ (tmOf a H δ) i := fun i => subTot_eq _ _ i
  refine ⟨xof_E a.1 hST hPin, ?_, ?_, ?_, ?_⟩
  · rw [hsub]; erw [sum_code _ 0 (by decide)]; rw [hfd, ← rhoS_eq]; exact_mod_cast hR
  · rw [hsub]; erw [sum_code _ 1 (by decide)]; rw [hfd, ← expS_eq]; exact_mod_cast hE
  · rw [hsub]; erw [sum_code _ 2 (by decide)]; rw [hfd, ← negS_eq]; exact (parity_iff _ _).2 hs
  · rw [hsub]; erw [sum_Fv]
    have hFv := fun v => (good_descr H.hX H.hE H.hP H.compShape H.vchecks v).2.2.2
    refine Eq.trans (sum_Fv_hosts _ _ hFv) ?_
    have hsplit := fcount_split a.1 hST hPin
    rw [hF] at hsplit
    simp only [h1, h2]
    rw [hsplit]
    push_cast
    ring

end

end PaperII.Batch7.Proofs.Bij
