module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem CoreCount_ind (V : List ℕ) (hV : V.Nodup) (a : ℕ) :
    (V.map fun v => if a = v then 1 else 0).sum ≤ 1 := by
  induction V with
  | nil => simp
  | cons x V ih =>
    rw [List.nodup_cons] at hV
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : a = x
    · subst hx
      have : (V.map fun v => if a = v then 1 else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro n hn
        simp only [List.mem_map] at hn
        obtain ⟨v, hv, rfl⟩ := hn
        have : a ≠ v := fun h => hV.1 (h ▸ hv)
        simp [this]
      simp [this]
    · simpa [hx] using ih hV.2

private theorem CoreCount_sum (V : List ℕ) (hV : V.Nodup) (E : List (ℕ × ℕ)) :
    (V.map fun v => degIn E v).sum ≤ 2 * E.length := by
  induction E with
  | nil => simp [degIn]
  | cons e E ih =>
    have hstep : ∀ v, degIn (e :: E) v ≤
        degIn E v + ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) := by
      intro v
      unfold degIn
      rw [List.filter_cons]
      split_ifs <;> simp_all
    calc (V.map fun v => degIn (e :: E) v).sum
        ≤ (V.map fun v => degIn E v + ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))).sum :=
          List.sum_le_sum (fun v _ => hstep v)
      _ = (V.map fun v => degIn E v).sum + ((V.map fun v => if e.1 = v then 1 else 0).sum
            + (V.map fun v => if e.2 = v then 1 else 0).sum) := by
          rw [List.sum_map_add, List.sum_map_add]
      _ ≤ 2 * E.length + (1 + 1) := by
          have h1 := CoreCount_ind V hV e.1
          have h2 := CoreCount_ind V hV e.2
          omega
      _ = 2 * (e :: E).length := by simp; ring

/-- **H11.** -/
theorem card_core (s : CoreSt) (h : StInv s) (hdeg : ∀ v ∈ s.2.1, s.1 ≤ degIn s.2.2 v) :
    s.1 * s.2.1.length ≤ 2 * s.2.2.length := by
  calc s.1 * s.2.1.length = (s.2.1.map fun _ => s.1).sum := by
        simp [List.sum_replicate, mul_comm]
    _ ≤ (s.2.1.map fun v => degIn s.2.2 v).sum := List.sum_le_sum (fun v hv => hdeg v hv)
    _ ≤ 2 * s.2.2.length := CoreCount_sum s.2.1 h.1 s.2.2

end RingCSP.Chrom
