module

public import RingCSP.LastA.GroupedF
public import RingCSP.Rcsp.GeneralS

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp

theorem general_F (K : ℕ) (hK : 1 ≤ K) (F : ℕ → ℕ) (Lam : ℕ)
    (hA : ∀ lam : ℕ, 1 ≤ lam → lam ≤ Lam → ∀ d : Sym2 (Fin K) → ℕ,
      (∀ E, ¬ E.IsDiag → 1 ≤ d E ∧ d E ≤ 2 ^ lam) → OCost (ZNF K d) (F lam))
    (S : Shape) (hS : S.Reduced)
    (hLamB : gLam K (2 * S.totalWidth) (2 * tau S.totalWidth S.maxWidth (K ^ 6)) (K ^ 6) ≤ Lam) :
    OCost (specZ S)
      (costF F (gLam K (2 * S.totalWidth) (2 * tau S.totalWidth S.maxWidth (K ^ 6)) (K ^ 6))
        (gT (gLam K (2 * S.totalWidth) (2 * tau S.totalWidth S.maxWidth (K ^ 6)) (K ^ 6)) (K ^ 6)
          (t2 S.totalWidth S.maxWidth (K ^ 6) S.m))) := by
  have hK0 : 0 < K := lt_of_lt_of_le Nat.one_pos hK
  have hg : 0 < K ^ 6 := pow_pos hK0 6
  have hcardι : Fintype.card ((RT.rtGI S).merge (RT.blockOf S (K ^ 6) hg)).ι =
      K ^ 6 := Fintype.card_fin _
  have hLamB' : gLam K (2 * S.totalWidth) (2 * tau S.totalWidth S.maxWidth (K ^ 6))
      (Fintype.card ((RT.rtGI S).merge (RT.blockOf S (K ^ 6) hg)).ι) ≤ Lam := by
    rw [hcardι]; exact hLamB
  have h := cost_Z_grouped_F ((RT.rtGI S).merge (RT.blockOf S (K ^ 6) hg)) K hK F Lam hA
    (t2 S.totalWidth S.maxWidth (K ^ 6) S.m)
    (RT.blocks_FCost S (K ^ 6) hg hS) (RT.one_le_card_blockD S (K ^ 6) hg)
    (2 * S.totalWidth) (2 * tau S.totalWidth S.maxWidth (K ^ 6))
    (RT.blocks_W S (K ^ 6) hg hS) (RT.blocks_P S (K ^ 6) hg hS) hLamB'
  have hZ : OVal.Eq ((RT.rtGI S).merge (RT.blockOf S (K ^ 6) hg)).Z (specZ S) :=
    fun R _ env => (GI.Z_merge (RT.rtGI S) (RT.blockOf S (K ^ 6) hg) R env).trans
      (RT.Z_rtGI S hS.2.2.2 R env)
  have h2 := OCost.congr h hZ
  rw [hcardι] at h2
  exact h2

end RingCSP.LastA
