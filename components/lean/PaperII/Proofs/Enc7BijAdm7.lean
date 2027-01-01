import PaperII.Proofs.Enc7BijAdm6
import PaperII.Proofs.Enc7BijBuild

/-! `enc:bijection-fixed`, admissibility for the term of valid fixed data: the code parts have
total length at most `b_max`, and the records total at most `|V(Γ)| r_0 + 2 b_max`. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The length of the code part of edge `e` for fixed data. -/
def cpl (a : FD x C) (e : Fin (M1 x)) : ℕ := (codePart (einfoOf a.1 a.2.1 a.2.2 e)).length

lemma cpl_le (a : FD x C) (e : Fin (M1 x)) :
    cpl a e ≤ (a.2.2 e).elim 0 fun cd => 2 * cd.1.ρ + 3 * lν x + 1 := by
  unfold cpl codePart einfoOf
  by_cases hT : e ∈ a.2.1
  · split_ifs <;> simp_all
  · split_ifs <;>
      (rcases a.2.2 e with _ | cd
       · simp
       · simpa using codeWord_len_le cd)

/-- **The code parts total at most `b_max`.** -/
lemma sum_cpl_le (a : FD x C) (hR : rhoS a.2.2 ≤ R1 x C) : ∑ e, cpl a e ≤ bmax x C := by
  have h1 : ∀ e, cpl a e ≤ 2 * ((a.2.2 e).elim 0 fun cd => cd.1.ρ) + (3 * lν x + 1) := by
    intro e
    refine (cpl_le a e).trans ?_
    rcases a.2.2 e with _ | cd <;> simp
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  unfold bmax
  have : ∑ e, ((a.2.2 e).elim 0 fun cd => cd.1.ρ) = rhoS a.2.2 := rfl
  rw [this]
  nlinarith

lemma cp_own (a : FD x C) (y : Fin (nV x)) :
    (codePart (primOf a y).own).length = (desEdge x y).elim 0 (cpl a) := by
  simp only [primOf]
  rcases desEdge x y with _ | e
  · simp [codePart, EInfo.dflt]
  · rfl

lemma ocp_inc (a : FD x C) (y : Fin (nV x)) :
    ocp ((inEdge x y).map fun e => (primOf a (ends x e).1).own) = (inEdge x y).elim 0 (cpl a) := by
  rcases h : inEdge x y with _ | e
  · simp [ocp]
  · simp only [ocp, Option.map_some, Option.getD_some, Option.elim_some]
    rw [own_primOf_ends e (inEdge_eq_some.1 h).1]
    rfl

lemma trueRec_len (a : FD x C) (y : Fin (nV x)) :
    (trueRec (primOf a) y).length ≤ r0 x C + (desEdge x y).elim 0 (cpl a) +
      (inEdge x y).elim 0 (cpl a) := by
  have := recWord_lenC (C := C) y (trueD (primOf a) y)
  unfold trueRec
  simp only [trueD] at this ⊢
  rw [cp_own, ocp_inc] at this
  exact this

lemma sum_opt_inj (f : Fin (nV x) → Option (Fin (M1 x))) (π : Fin (M1 x) → Fin (nV x))
    (hf : ∀ y e, f y = some e → y = π e) (g : Fin (M1 x) → ℕ) :
    ∑ y, (f y).elim 0 g ≤ ∑ e, g e := by
  have h1 : ∀ y, (f y).elim 0 g = ∑ e, if f y = some e then g e else 0 := by
    intro y
    rcases f y with _ | e0
    · simp
    · simp only [Option.elim_some, Option.some.injEq]
      rw [Finset.sum_ite_eq]; simp
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ => ?_
  calc ∑ y, (if f y = some e then g e else 0) ≤ ∑ y, (if y = π e then g e else 0) :=
        Finset.sum_le_sum fun y _ => by
          by_cases h : f y = some e
          · rw [if_pos h, if_pos (hf y e h)]
          · rw [if_neg h]; exact Nat.zero_le _
    _ = g e := by rw [Finset.sum_ite_eq']; simp

/-- **The records total at most `|V(Γ)|(r_0 + 3) + 2 Σ_e cpl_e`** (with `3` per vertex). -/
lemma sum_trueRec_le (a : FD x C) :
    ∑ y, ((trueRec (primOf a) y).length + 3) ≤ nV x * (r0 x C + 3) + 2 * ∑ e, cpl a e := by
  have h1 := sum_opt_inj (desEdge x) (fun e => (ends x e).1)
    (fun y e h => ((desEdge_eq_some.1 h).2).symm) (cpl a)
  have h2 := sum_opt_inj (inEdge x) (fun e => (ends x e).2)
    (fun y e h => ((inEdge_eq_some.1 h).2).symm) (cpl a)
  calc ∑ y, ((trueRec (primOf a) y).length + 3)
      ≤ ∑ y, ((r0 x C + 3) + ((desEdge x y).elim 0 (cpl a) + (inEdge x y).elim 0 (cpl a))) :=
        Finset.sum_le_sum fun y _ => by have := trueRec_len a y; omega
    _ = nV x * (r0 x C + 3) + (∑ y, (desEdge x y).elim 0 (cpl a) +
          ∑ y, (inEdge x y).elim 0 (cpl a)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        ring
    _ ≤ _ := by omega

lemma payWord_lenC (e : Fin (M1 x)) (ei : EInfo x C) :
    (payWord C e ei).length ≤ dB x C + 2 + (codePart ei).length := by
  unfold payWord
  split_ifs
  · simp only [List.length_append, natBits_length, List.length_cons, List.length_nil]; omega
  · simp only [List.length_cons]; omega

/-- The code-part length of an *edge* link. -/
def c0 (a : FD x C) (ψ : Link x) : ℕ :=
  match ψ.1 with
  | .inl e => cpl a e
  | _ => 0

lemma sum_c0_le (a : FD x C) (A : Finset (Link x)) : ∑ ψ ∈ A, c0 a ψ ≤ ∑ e, cpl a e := by
  set g : Fin (M1 x) ⊕ Fin (r' x) ⊕ (Fin (Kmax x + 1) × Fin (nV x) × Fin (nV x)) → ℕ :=
    fun l => match l with | .inl e => cpl a e | _ => 0 with hg
  have h1 : ∑ ψ ∈ A, c0 a ψ = ∑ l ∈ A.map (Function.Embedding.subtype _), g l := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    obtain ⟨l, hl⟩ := ψ
    rcases l with e | t | q <;> rfl
  rw [h1]
  refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (le_of_eq ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hg]

lemma sum_const_add {α : Type*} (S : Finset α) (c : ℕ) (f : α → ℕ) :
    ∑ a ∈ S, (c + f a) = S.card * c + ∑ a ∈ S, f a := by
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

lemma plen_kind0 (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a))
    (ψ : (Lsys x C (Xof a.1 a.2.1)).Link) (hk : kd (Xof a.1 a.2.1) ψ = 0) :
    LS.plen (Lsys x C (Xof a.1 a.2.1)) (tmOf a H) ψ ≤ dB x C + 2 + c0 a ψ := by
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t' | ⟨kk, v, p⟩ <;> try (simp only [kd, ty, kindOf] at hk; exact absurd hk (by decide))
  show ((pay x C ⟨.inl e, hl⟩ (tmOf a H (snd x ⟨.inl e, hl⟩))).getD []).length ≤ dB x C + 2 + cpl a e
  simp only [pay, Option.getD_some]
  have h1 : ((tmOf a H (snd x ⟨.inl e, hl⟩) : LV x C (.inl (ends x e).1)) :
      VVal (C := C) (ends x e).1).1.1.own = (primOf a (ends x e).1).own := rfl
  rw [h1, own_primOf_ends e hl]
  exact payWord_lenC e _

set_option maxHeartbeats 1000000 in
/-- **The lengths of the *edge* kind** are at most `len^max`. -/
theorem len_kind0_le (a : FD x C) (H : Hyp2 (Xof a.1 a.2.1) (primOf a))
    (hR : rhoS a.2.2 ≤ R1 x C) :
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C (Xof a.1 a.2.1)).Chan => kindOf γ.1.2.2 = 0),
      ((Lsys x C (Xof a.1 a.2.1)).outer (tmOf a H)).len γ ≤ lenMax x C 0 := by
  refine (LS.sum_len_le (Lsys x C (Xof a.1 a.2.1)) (tmOf a H) _
    (fun ψ => kd (Xof a.1 a.2.1) ψ = 0)
    fun γ hγ ψ hψ => (kd_pot hψ).trans (Finset.mem_filter.1 hγ).2).trans ?_
  refine (Finset.sum_le_sum (g := fun ψ => dB x C + 2 + c0 a ψ) ?_).trans ?_
  · intro ψ hψ
    exact plen_kind0 a H ψ (memF hψ).2
  refine (sum_const_add _ _ _).le.trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_right (dB x C + 2) ?_)
    ((sum_c0_le a _).trans (sum_cpl_le a hR))).trans (le_of_eq rfl)
  exact kind0_card (C := C) (tmOf a H) _ fun ψ hψ => ⟨(memF hψ).1, (memF hψ).2⟩

end

end PaperII.Batch7.Proofs.Bij

#print axioms PaperII.Batch7.Proofs.Bij.sum_trueRec_le
#print axioms PaperII.Batch7.Proofs.Bij.len_kind0_le
