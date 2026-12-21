module

public import RingCSP.Rcsp.RTZ
public import RingCSP.Rcsp.Blocks
public import RingCSP.Rcsp.GroupSolve
public import RingCSP.Rcsp.Iterate
public import RingCSP.Rcsp.GIMerge

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

theorem general (j : ℕ) (S : Shape) (hS : S.Reduced) :
    OCost (specZ S) (generalCost j S.totalWidth S.maxWidth S.m) := by
  have hK0 : 0 < Kseq j := lt_of_lt_of_le (by positivity) (Kseq_ge j)
  have hg : 0 < Kseq j ^ 6 := pow_pos hK0 6
  have h := cost_Z_grouped ((RT.rtGI S).merge (RT.blockOf S (Kseq j ^ 6) hg)) (Kseq j) hK0
    (achievable_seq j) (t2 S.totalWidth S.maxWidth (Kseq j ^ 6) S.m)
    (RT.blocks_FCost S (Kseq j ^ 6) hg hS) (RT.one_le_card_blockD S (Kseq j ^ 6) hg)
    (2 * S.totalWidth) (2 * tau S.totalWidth S.maxWidth (Kseq j ^ 6))
    (RT.blocks_W S (Kseq j ^ 6) hg hS) (RT.blocks_P S (Kseq j ^ 6) hg hS)
  have hZ : OVal.Eq ((RT.rtGI S).merge (RT.blockOf S (Kseq j ^ 6) hg)).Z (specZ S) :=
    fun R _ env => (GI.Z_merge (RT.rtGI S) (RT.blockOf S (Kseq j ^ 6) hg) R env).trans
      (RT.Z_rtGI S hS.2.2.2 R env)
  have hcardι : Fintype.card ((RT.rtGI S).merge (RT.blockOf S (Kseq j ^ 6) hg)).ι =
      Kseq j ^ 6 := Fintype.card_fin _
  have h2 := OCost.congr h hZ
  rw [hcardι] at h2
  unfold generalCost
  exact h2

end RingCSP.Rcsp
