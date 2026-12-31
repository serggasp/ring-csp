/-
Paper II, Appendix A, Part G, `enc:parameters`: the bound `subBOf` on the subtotals of
`ℒ_{𝔟,F,𝔛}` and of the trial systems (number of cells times the largest additive quantity).
-/
import PaperII.Proofs.Enc8ParamsG7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

/-- `subBOf` from a bound on the additive quantities. -/
lemma subBOf_le {nU : ℕ} (L : Loc.LocalSystem nU) (V : ℕ) (h : ∀ δ z i, L.add δ z i ≤ (V : ℤ)) :
    subBOf L ≤ Fintype.card L.Cell * V := by
  unfold subBOf
  refine Nat.mul_le_mul_left _ (Finset.sup_le fun q _ => Finset.sup_le fun i _ => ?_)
  exact Int.toNat_le.2 (h q.1 q.2 i)

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-- The bound on `vAdd`. -/
def VB (x : RedInput) (C : ℕ) : ℕ := wN x C + Codes.lamW (wN x C) + DG x C * (params x).Be + 1

lemma cexp_le (w : ℕ) (κ : Codes.Code) : Batch7.PF.cexp w κ ≤ w + Codes.lamW w := by
  unfold Batch7.PF.cexp; split_ifs <;> omega

lemma codeExpo_le (w : ℕ) (κ : Codes.Code) : codeExpo w κ ≤ w + Codes.lamW w := by
  unfold codeExpo; split_ifs <;> omega

lemma vAdd_le {z : PV x C b} (val : VValG b z) (i : Fin 11) : vAdd val i ≤ (VB x C : ℤ) := by
  unfold vAdd VB
  have hF := (val.1.2.Fv).2
  split
  · rename_i cd _ _ _
    have := (Batch7.Proofs.mem_codeSet cd.2).2.1
    push_cast; omega
  · rename_i cd _ _ _
    have := cexp_le (wN x C) cd.1
    push_cast; omega
  · split_ifs <;> push_cast <;> omega
  · push_cast; omega
  · push_cast; omega

/-- The bound on the additive quantities of a position cell. -/
def PB (x : RedInput) (C : ℕ) : ℕ := Lo x * (3 * MM x C + 3)

lemma posAdd_le (pv : PosV x C) (i : Fin 11) : posAdd pv i ≤ (PB x C : ℤ) := by
  -- the pairs (width, code) of the position
  have key : ∀ cs : List (ℕ × Codes.Code), cs.length ≤ Lo x → (∀ e ∈ cs, e.1 ≤ MM x C ∧ e.2.ρ ≤ MM x C) →
      ((cs.map fun e => (e.2.ρ : ℤ))).sum ≤ PB x C ∧
      ((cs.map fun e => (codeExpo e.1 e.2 : ℤ))).sum ≤ PB x C ∧
      ((cs.map fun e => if e.2.plus then (0 : ℤ) else 1)).sum ≤ PB x C := by
    intro cs hl hE
    have hlam : Codes.lamW (MM x C) ≤ 2 * MM x C + 1 := by
      have := Enc8Blocks.clog_lt_self (2 * MM x C); unfold Codes.lamW; omega
    have bnd : ∀ f : ℕ × Codes.Code → ℤ, (∀ e ∈ cs, f e ≤ 3 * MM x C + 3) →
        (cs.map f).sum ≤ PB x C := by
      intro f hf
      have h1 : (cs.map f).sum ≤ cs.length * (3 * (MM x C : ℤ) + 3) := by
        have := List.sum_le_length_nsmul (cs.map f) (3 * (MM x C : ℤ) + 3) (by
          intro a ha; obtain ⟨e, he', rfl⟩ := List.mem_map.1 ha; exact hf e he')
        simpa using this
      have h2 : (cs.length : ℤ) * (3 * (MM x C : ℤ) + 3) ≤ (Lo x : ℤ) * (3 * (MM x C : ℤ) + 3) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
      have e : ((PB x C : ℕ) : ℤ) = (Lo x : ℤ) * (3 * (MM x C : ℤ) + 3) := by
        unfold PB; push_cast; ring
      rw [e]; linarith
    refine ⟨bnd _ fun e he => ?_, bnd _ fun e he => ?_, bnd _ fun e he => ?_⟩
    · have := (hE e he).2; push_cast; omega
    · have h1 := codeExpo_le e.1 e.2
      have h2 := (hE e he).1
      have h3 : Codes.lamW e.1 ≤ Codes.lamW (MM x C) := Nat.clog_mono_right _ (by omega)
      push_cast; omega
    · split_ifs <;> omega
  have hPB : (0 : ℤ) ≤ PB x C := by positivity
  unfold posAdd
  rcases hpv : pv.2 with _ | pc
  · simp only [List.zip_nil_right, List.map_nil, List.sum_nil]
    split <;> first | omega | (split_ifs <;> (unfold PB; push_cast; nlinarith [Nat.zero_le (Lo x)])) |
      skip
    all_goals (unfold PB; push_cast; nlinarith [show (1 : ℤ) ≤ Lo x by unfold Lo; push_cast; omega])
  · simp only
    obtain ⟨t, ht, hpc⟩ := mem_biUnion.1 pc.2
    obtain ⟨cs, hcs, hpc⟩ := mem_image.1 hpc
    obtain ⟨obs, bits, hr⟩ := mem_trSet ht
    obtain ⟨-, h2, -, h4⟩ := replay_checkProg_numbers hr
    have hpl := prefLs_eq hr
    have hcl := mem_codeLists _ cs hcs
    rw [← hpc] at *
    simp only
    have hlen : ((prefLs x C t).zip cs).length ≤ Lo x := by
      have hpt : (prefTests obs).length ≤ obs.length := by
        unfold prefTests; exact List.length_filterMap_le _ _
      have hz : ((prefLs x C t).zip cs).length ≤ (prefTests obs).length := by
        calc ((prefLs x C t).zip cs).length ≤ (prefLs x C t).length := by
              rw [List.length_zip]; exact min_le_left _ _
          _ = (prefTests obs).length := by rw [hpl, List.length_map]
      have : Lo x = 7 * (10 * (params x).h + 1) := rfl
      omega
    have hel : ∀ e ∈ (prefLs x C t).zip cs, e.1 ≤ MM x C ∧ e.2.ρ ≤ MM x C := by
      intro e he
      have h1 := List.of_mem_zip he
      have hw : e.1 ≤ MM x C := by
        rw [hpl] at h1
        obtain ⟨f, hf, hfe⟩ := List.mem_map.1 h1.1
        rw [← hfe]
        exact width_le_of_pref (h4 _ (mem_prefTests hf))
      refine ⟨hw, ?_⟩
      obtain ⟨w, hw', hκ⟩ := hcl.2 e.2 h1.2
      have : w ≤ MM x C := by
        rw [hpl] at hw'
        obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hw'
        rw [← hfe]
        exact width_le_of_pref (h4 _ (mem_prefTests hf))
      have := (Batch7.Proofs.mem_codeSet hκ).2.1
      omega
    obtain ⟨k1, k2, k3⟩ := key _ hlen hel
    split
    · split_ifs <;> (unfold PB; push_cast; nlinarith [show (1 : ℤ) ≤ Lo x by unfold Lo; push_cast; omega])
    · exact k1
    · exact k2
    · exact k3
    · exact hPB

lemma rowAdd_le (Y : Row (keyData x C)) (i : Fin 11) : rowAdd Y i ≤ ((keyData x C).n ^ 2 : ℕ) := by
  have h : Y.card ≤ (keyData x C).n ^ 2 := by
    have := Finset.card_le_univ Y
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    rw [sq]; exact this
  unfold rowAdd
  split <;> push_cast
  · exact_mod_cast h
  · have := Nat.sub_le Y.card 1; exact_mod_cast this.trans h
  · have := Nat.mod_le Y.card 2; exact_mod_cast this.trans h
  · positivity

/-- The bound on the additive quantities of `ℒ_{𝔟,F,𝔛}`. -/
def AB (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C)) : ℕ :=
  nPV x C b * VB x C + (keyData x C).n ^ 2 + PB x C

lemma addM_le (m : ℕ) (δ : GCell x C b m) (z : LVm b m δ) (i : Fin 11) :
    addM b m δ z i ≤ (AB x C b : ℤ) := by
  have hV : (0 : ℤ) ≤ VB x C := by positivity
  have hP : (0 : ℤ) ≤ PB x C := by positivity
  rcases δ with v | q | c | u | ς | p
  · simp only [addM]
    refine le_trans (Finset.sum_le_sum (g := fun _ => (VB x C : ℤ)) fun a _ => ?_) ?_
    · split
      · exact vAdd_le _ i
      · exact hV
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 : Fintype.card (AtTask b v) ≤ nPV x C b := by
      refine (Fintype.card_subtype_le _).trans (le_of_eq ?_); simp
    have h4 : ((Fintype.card (AtTask b v) : ℕ) : ℤ) * (VB x C : ℤ) ≤ (nPV x C b : ℤ) * VB x C :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hV
    unfold AB; push_cast; nlinarith [sq_nonneg ((keyData x C).n : ℤ)]
  · simp only [addM]
    split
    · rename_i zz _
      have hn : (1 : ℤ) ≤ nPV x C b := by exact_mod_cast Fin.pos zz.1
      have := vAdd_le ((z : PX b q) zz) i
      unfold AB; push_cast; nlinarith [sq_nonneg ((keyData x C).n : ℤ)]
    · unfold AB; positivity
  · show (0 : ℤ) ≤ _; unfold AB; positivity
  · show (0 : ℤ) ≤ _; unfold AB; positivity
  · show rowAdd z i ≤ _
    have := rowAdd_le z i
    unfold AB; push_cast at this ⊢; nlinarith
  · show posAdd z i ≤ _
    have := posAdd_le z i
    unfold AB; push_cast; nlinarith [sq_nonneg ((keyData x C).n : ℤ)]

lemma addT_le (m : ℕ) (δ : GCell x C b m) (z : LVt b m δ) (i : Fin 11) :
    addT b m δ z i ≤ (AB x C b : ℤ) := by
  rcases δ with v | q | c | u | ς | p
  · show (0 : ℤ) ≤ _; unfold AB; positivity
  · show (0 : ℤ) ≤ _; unfold AB; positivity
  · show (0 : ℤ) ≤ _; unfold AB; positivity
  · show (0 : ℤ) ≤ _; unfold AB; positivity
  · show rowAdd z i ≤ _
    have := rowAdd_le z i
    unfold AB; push_cast at this ⊢; nlinarith
  · show posAdd z i ≤ _
    have := posAdd_le z i
    unfold AB; push_cast; nlinarith [sq_nonneg ((keyData x C).n : ℤ)]

lemma subB_Lsys (S : List (Row (keyData x C))) (X : Expo.Cand (nPV x C b)) :
    subBOf (Lsys b S X) ≤ Fintype.card (GCell x C b S.length) * AB x C b :=
  subBOf_le (Lsys b S X) _ fun δ z i => addM_le S.length δ z i

lemma subB_Ltr (S : List (Row (keyData x C))) :
    subBOf (Ltr b S) ≤ Fintype.card (GCell x C b S.length) * AB x C b :=
  subBOf_le (Ltr b S) _ fun δ z i => addT_le S.length δ z i

/-- The number of cells, crudely. -/
lemma card_GCell_le (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    {A : ℕ} (hA : Hrec (keyData x C) (params x) ≤ A * ((x.Ngen + 1) * lam x.Ngen))
    (m : ℕ) (hm : m ≤ nrw (P := params x) b) :
    Fintype.card (GCell x C b m) ≤ (6 * (max B 2) ^ 2 + 3 * A + 60) * Zs B C x 0 ^ 3 := by
  simp only [GCell, Fintype.card_sum, Fintype.card_fin]
  set Z := Zs B C x 0
  have hZ : 4096 ≤ Z := Z_big 0
  have hn : (keyData x C).n ≤ Z := n_le_Z 0
  have hr : (keyData x C).r' ≤ 3 * (max B 2) ^ 2 * Z := r'_le_Z hx 0
  have hNZ : x.Ngen + 2 ≤ Z := by have := N_le_Z (B := B) (C := C) (x := x) 0; omega
  have hnc : (NF.I1 x).further.length ≤ x.I0.r + 2 * x.I0.n0 := Batch7.Proofs.nc_le x
  have hk : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
  have hN : x.Ngen = x.I0.n0 + x.I0.r := rfl
  have hM0 : M0 (params x) b ≤ (keyData x C).n * (params x).Δs := Enc8Blocks.M0_le hb
  have hΔ : (params x).Δs ≤ Z ^ 2 := by
    show ell x.Ngen ^ 2 ≤ _; exact Nat.pow_le_pow_left (ell_le_Z 0) 2
  have hnrw := (hm.trans (Enc8Blocks.nrw_le b))
  have hks := Enc8Final.kstar_mul_clog hb
  have hl : lam x.Ngen ≤ Z := lam_le_Z (B := B) (C := C) 0
  have hH : Hrec (keyData x C) (params x) ≤ A * (Z * Z) :=
    hA.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hl))
  have h1 : M0 (params x) b ≤ Z * Z ^ 2 := hM0.trans (Nat.mul_le_mul hn hΔ)
  have e3 : Z ^ 3 = Z * Z ^ 2 := by ring
  have e2 : Z ^ 2 = Z * Z := by ring
  have hZ2 : Z ≤ Z ^ 2 := by rw [e2]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hZ3 : Z ^ 2 ≤ Z ^ 3 := by rw [e3]; exact Nat.le_mul_of_pos_left _ (by omega)
  have : 3 * (max B 2) ^ 2 * Z ≤ 3 * (max B 2) ^ 2 * Z ^ 3 :=
    Nat.mul_le_mul_left _ (hZ2.trans hZ3)
  have : A * (Z * Z) ≤ A * Z ^ 3 := Nat.mul_le_mul_left _ (by rw [← e2]; exact hZ3)
  have : 16 * x.Ngen + 6 ≤ 16 * Z ^ 3 := by omega
  have e : (6 * (max B 2) ^ 2 + 3 * A + 60) * Z ^ 3 =
      2 * (3 * (max B 2) ^ 2 * Z ^ 3) + 3 * (A * Z ^ 3) + 60 * Z ^ 3 := by ring
  rw [e]
  omega

end

end Enc8ParamsG

end G

end PaperII.Batch8
