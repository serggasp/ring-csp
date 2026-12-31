import PaperII.Proofs.Enc7BijAdm7
import PaperII.Proofs.Enc7BijMain

/-! `enc:bijection-fixed`, admissibility for the term of valid fixed data: the *assembly* lengths
(by `enc:assembly-fixed` (c)) and the weighted count `Σ_k 2^k cnt_k` (by `enc:assembly-fixed` (b)). -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart PaperII.Batch6.Expo PaperII.Batch6.Asm
open PaperII.Batch6.CentroidsProof PaperII.Batch6.ExpoBase

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C}

/-- `enc:assembly-fixed` (b) and (c) for the canonical assembly data. -/
lemma asm_bc (H : Hyp2 X pr) :
    (∑ k ∈ Finset.range (Be x + 1),
        2 ^ k * (Finset.univ.filter fun v => ∃ p, (cAD pr).ptr v = some (p, k)).card ≤
      4 ^ ℓ0 x * dd x * nV x) ∧
    ∀ y, (Finset.univ.filter fun w => (cAD pr).ptr w ≠ none ∧ y ∈ (cAD pr).out w).card ≤
      dd x + 1 := by
  have hA := Assembly.encAssemblyFixedM (nV x) (frame (primData pr).1) (Γ x)
    (gr x (primData pr).2.1) (Be x) (ℓ0 x) X (gammaHyp _) Be_pos' ℓ0_pos (gr_le_Γ _) H.hE.1
    H.hE.2.1 (candSet_spec H.hX).1.2.2.1
  obtain ⟨-, -, -, -, -, hb2, hc, -, -⟩ := hA.2 H.tree H.agree
  refine ⟨?_, hc⟩
  have hm : (frame (primData pr).1).massOf Finset.univ = nV x := by
    rw [massOf_frame]; exact Finset.card_univ.trans (Fintype.card_fin _)
  rw [hm] at hb2
  exact hb2

lemma ptrSet_card (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a)) (kk : Fin (Kmax x + 1)) :
    (ptrSet (C := C) (tmOf a H) kk).card =
      (Finset.univ.filter fun v => ∃ p, (cAD (primOf a)).ptr v = some (p, (kk : ℕ))).card := by
  unfold ptrSet
  congr 1
  refine Finset.filter_congr fun v _ => ?_
  show (∃ p, (cpOf (Xof a.1 a.2.1) (primOf a) v).ptr = some (p, kk)) ↔ _
  exact exists_congr fun p => H.ptr_iff

/-- **The weighted count of pointers** of the term of valid fixed data. -/
theorem wsum_tm_le (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a)) :
    ∑ kk : Fin (Kmax x + 1), 2 ^ (kk : ℕ) * (ptrSet (C := C) (tmOf a H) kk).card ≤
      4 ^ ℓ0 x * dd x * nV x := by
  simp only [ptrSet_card a H]
  set f : ℕ → ℕ := fun k =>
    2 ^ k * (Finset.univ.filter fun v => ∃ p, (cAD (primOf a)).ptr v = some (p, k)).card with hf
  rw [Fin.sum_univ_eq_sum_range f (Kmax x + 1)]
  have hK : Kmax x ≤ Be x := Nat.log_le_self 2 (Be x)
  refine le_trans (Finset.sum_le_sum_of_subset fun k hk => ?_) (asm_bc H).1
  rw [Finset.mem_range] at hk ⊢
  omega

lemma sv_injOn (t : (δ : Cell x) → LV x C δ) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ kindOf (ty x ψ) = 2) : Set.InjOn sv (A : Set (Link x)) := by
  intro ψ hψ ψ' hψ' h
  have hψ1 := Finset.mem_coe.1 hψ
  have hψ1' := Finset.mem_coe.1 hψ'
  have hsnd : snd x ψ' = snd x ψ := by
    rw [snd_sv (hA ψ hψ1).2, snd_sv (hA ψ' hψ1').2, h]
  have h1 := send_le_one t (snd x ψ) 2 (A.filter fun φ => snd x φ = snd x ψ) fun φ hφ =>
    ⟨(hA φ (Finset.mem_filter.1 hφ).1).1, (hA φ (Finset.mem_filter.1 hφ).1).2,
      (Finset.mem_filter.1 hφ).2⟩
  exact Finset.card_le_one.1 h1 _ (Finset.mem_filter.2 ⟨hψ1, rfl⟩) _
    (Finset.mem_filter.2 ⟨hψ1', hsnd⟩)

/-- The weight of a stored node of the term of valid fixed data. -/
def Wt (a : FD x C) (v : Fin (nV x)) : ℕ :=
  ∑ y ∈ (cAD (primOf a)).S v, ((trueRec (primOf a) y).length + 3)

lemma plen_kind2 (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a))
    (ψ : Link x) (hs : ψ ∈ SLx (C := C) (tmOf a H)) (hk : kindOf (ty x ψ) = 2) :
    ((pay x C ψ (tmOf a H (snd x ψ))).getD []).length ≤ Wt a (sv ψ) ∧
      (cAD (primOf a)).ptr (sv ψ) ≠ none := by
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t' | ⟨kk, v, p⟩ <;> try (simp only [ty, kindOf] at hk; exact absurd hk (by decide))
  have hptr := asm_pay_spec (tmOf a H) kk v p hl (mem_SLx.1 hs)
  change (cpOf (Xof a.1 a.2.1) (primOf a) v).ptr = some (p, kk) at hptr
  refine ⟨?_, ?_⟩
  · show ((pay x C ⟨.inr (.inr (kk, v, p)), hl⟩ (tmOf a H (.inl v))).getD []).length ≤ Wt a v
    have hpay : pay x C ⟨.inr (.inr (kk, v, p)), hl⟩ (tmOf a H (.inl v)) =
        some (nodeWord x v ((cpOf (Xof a.1 a.2.1) (primOf a) v).out v)
          (cpOf (Xof a.1 a.2.1) (primOf a) v).recs) := by
      simp only [pay]
      exact if_pos hptr
    rw [hpay, Option.getD_some]
    refine (nodeWord_lenW v _ _).trans (le_of_eq ?_)
    have hvS : v ∈ (cAD (primOf a)).S v := (H.compShape v).2.1
    rw [H.out_eq v, Finset.insert_eq_of_mem hvS]
    unfold Wt
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [H.recs_S v y hy]
  · show (cAD (primOf a)).ptr v ≠ none
    rw [← H.ptr_map v, hptr]
    simp

lemma sumP_le (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a)) :
    ∑ v ∈ Finset.univ.filter (fun v => (cAD (primOf a)).ptr v ≠ none), Wt a v ≤
      (dd x + 1) * ∑ y, ((trueRec (primOf a) y).length + 3) := by
  set P := Finset.univ.filter (fun v => (cAD (primOf a)).ptr v ≠ none) with hP
  set w : Fin (nV x) → ℕ := fun y => (trueRec (primOf a) y).length + 3 with hw
  unfold Wt
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun y => P.filter fun v => y ∈ (cAD (primOf a)).S v)
    (by intro v y; simp only [Finset.mem_filter, Finset.mem_univ, and_true])]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card fun v hv => ?_) ((asm_bc H).2 y))
  rw [Finset.mem_filter] at hv ⊢
  refine ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv.1).2, ?_⟩
  rw [((H.asm_facts.2.1 v).1)]
  exact hv.2

set_option maxHeartbeats 1000000 in
/-- **The lengths of the *assembly* kinds** are at most `len^max`. -/
theorem len_kind2_le (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a))
    (hR : rhoS a.2.2 ≤ R1 x C) :
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C (Xof a.1 a.2.1)).Chan => kindOf γ.1.2.2 = 2),
      ((Lsys x C (Xof a.1 a.2.1)).outer (tmOf a H)).len γ ≤ lenMax x C 2 := by
  refine (LS.sum_len_le (Lsys x C (Xof a.1 a.2.1)) (tmOf a H) _
    (fun ψ => kd (Xof a.1 a.2.1) ψ = 2)
    fun γ hγ ψ hψ => (kd_pot hψ).trans (Finset.mem_filter.1 hγ).2).trans ?_
  refine (Finset.sum_le_sum (g := fun ψ => Wt a (sv ψ)) ?_).trans ?_
  · intro ψ hψ
    exact (plen_kind2 a H ψ (memF hψ).1 (memF hψ).2).1
  refine (le_of_eq (Finset.sum_image (f := Wt a) (g := sv) ?_).symm).trans ?_
  · intro ψ hψ ψ' hψ' h
    refine sv_injOn (C := C) (tmOf a H) _ ?_ hψ hψ' h
    intro φ hφ
    exact ⟨(memF hφ).1, (memF hφ).2⟩
  refine (Finset.sum_le_sum_of_subset fun v hv => ?_).trans ((sumP_le a H).trans ?_)
  · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (plen_kind2 a H ψ (memF hψ).1 (memF hψ).2).2⟩
  · show _ ≤ (dd x + 1) * (nV x * (r0 x C + 3) + 2 * bmax x C)
    refine Nat.mul_le_mul_left _ ((sum_trueRec_le a).trans ?_)
    have := sum_cpl_le a hR
    omega

/-- **`AdmAll`**: the term of valid fixed data has admissible outer data. -/
theorem admAll {B : ℕ} (hx : PFHyp B C x) (hTree : TreeAll x C) : AdmAll B C x hTree := by
  intro F s E a ha
  apply mem_admSet
  have hR : rhoS a.2.2 ≤ R1 x C := ha.2.2.2.2.2.2.1
  refine ⟨fun g i => sub_bounds _ g i, fun γ => ⟨cnt_le_pot _ γ, len_le_pay _ γ⟩,
    cap_from B _, cap_into hx.1 _ (tmOf_valid hx hTree ha), fun κ => ⟨cnt_kind_le _ κ, ?_⟩,
    (wsum_le _).trans (wsum_tm_le a _)⟩
  fin_cases κ
  · exact len_kind0_le a _ hR
  · exact len_kind1_le _
  · exact len_kind2_le a _ hR

end

end PaperII.Batch7.Proofs.Bij

#print axioms PaperII.Batch7.Proofs.Bij.admAll
