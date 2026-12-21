module

public import RingCSP.Zamir.ZPolyHash

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- A polynomial hash injective on `Y` exists if `|Y|² L < p`. -/
theorem polyHash_inj_exists (p : ℕ) (hp : p.Prime) (L : ℕ) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, y < 2 ^ L) (hc : Y.card * Y.card * L < p) :
    ∃ a < p, Set.InjOn (fun z => polyHash p a z L) (↑Y : Set ℕ) := by
  have hp0 : 0 < p := hp.pos
  have hbad_card : (Y.offDiag.biUnion (fun q : ℕ × ℕ =>
      (Finset.range p).filter fun a => polyHash p a q.1 L = polyHash p a q.2 L)).card < p := by
    calc (Y.offDiag.biUnion (fun q : ℕ × ℕ =>
          (Finset.range p).filter fun a => polyHash p a q.1 L = polyHash p a q.2 L)).card
        ≤ ∑ q ∈ Y.offDiag, ((Finset.range p).filter fun a =>
            polyHash p a q.1 L = polyHash p a q.2 L).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Y.offDiag, (L - 1) := by
          apply Finset.sum_le_sum
          intro q hq
          obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hq
          exact polyHash_coll_card p hp L q.1 q.2 (hY _ h1) (hY _ h2) hne
      _ = Y.offDiag.card * (L - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (Y.card * Y.card - Y.card) * (L - 1) := by rw [Finset.offDiag_card]
      _ ≤ (Y.card * Y.card) * L := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = Y.card * Y.card * L := rfl
      _ < p := hc
  obtain ⟨a, ha_mem, ha_bad⟩ : ∃ a ∈ Finset.range p,
      a ∉ Y.offDiag.biUnion (fun q : ℕ × ℕ =>
        (Finset.range p).filter fun a => polyHash p a q.1 L = polyHash p a q.2 L) := by
    by_contra h
    push Not at h
    have hsub : Finset.range p ⊆ Y.offDiag.biUnion (fun q : ℕ × ℕ =>
        (Finset.range p).filter fun a => polyHash p a q.1 L = polyHash p a q.2 L) :=
      fun a ha => h a ha
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  refine ⟨a, Finset.mem_range.mp ha_mem, ?_⟩
  intro y1 hy1 y2 hy2 heq
  by_contra hne
  apply ha_bad
  rw [Finset.mem_biUnion]
  refine ⟨(y1, y2), Finset.mem_offDiag.mpr ⟨Finset.mem_coe.mp hy1, Finset.mem_coe.mp hy2, hne⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨ha_mem, heq⟩

end RingCSP.Zamir
