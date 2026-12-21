module

public import RingCSP.Rcsp.GroupedS
public import RingCSP.Rcsp.RTZ
public import RingCSP.Rcsp.Blocks
public import RingCSP.Rcsp.GIMerge
public import RingCSP.Rcsp.IterArith

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

theorem general_S (K : ℕ) (hK : 1 ≤ K) {e D : ℝ} (hA : AchievableS K e D) (S : Shape)
    (hS : S.Reduced) : OCost (specZ S) (generalCostG K e D S.totalWidth S.maxWidth S.m) := by
  have hK0 : 0 < K := lt_of_lt_of_le Nat.one_pos hK
  have hg : 0 < K ^ 6 := pow_pos hK0 6
  have h := cost_Z_grouped_S ((RT.rtGI S).merge (RT.blockOf S (K ^ 6) hg)) K hK hA
    (t2 S.totalWidth S.maxWidth (K ^ 6) S.m)
    (RT.blocks_FCost S (K ^ 6) hg hS) (RT.one_le_card_blockD S (K ^ 6) hg)
    (2 * S.totalWidth) (2 * tau S.totalWidth S.maxWidth (K ^ 6))
    (RT.blocks_W S (K ^ 6) hg hS) (RT.blocks_P S (K ^ 6) hg hS)
  have hZ : OVal.Eq ((RT.rtGI S).merge (RT.blockOf S (K ^ 6) hg)).Z (specZ S) :=
    fun R _ env => (GI.Z_merge (RT.rtGI S) (RT.blockOf S (K ^ 6) hg) R env).trans
      (RT.Z_rtGI S hS.2.2.2 R env)
  have hcardι : Fintype.card ((RT.rtGI S).merge (RT.blockOf S (K ^ 6) hg)).ι =
      K ^ 6 := Fintype.card_fin _
  have h2 := OCost.congr h hZ
  rw [hcardι] at h2
  unfold generalCostG
  exact h2

end RingCSP.Rcsp
