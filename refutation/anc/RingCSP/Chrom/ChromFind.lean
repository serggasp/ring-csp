module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

/-- **H04a.** -/
theorem chrom_nil (G : Graph) (hE : G.E = []) : G.chrom = min G.n 1 := by
  have h1 : G.Colourable 1 := ⟨fun _ => 0, fun _ _ => Nat.one_pos, by simp [hE]⟩
  unfold Graph.chrom
  rcases Nat.eq_zero_or_pos G.n with h0 | hpos
  · have h0c : G.Colourable 0 := ⟨fun _ => 0, fun x hx => by omega, by simp [hE]⟩
    rw [h0]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0c)
  · have hmin : min G.n 1 = 1 := by omega
    rw [hmin]
    apply le_antisymm (Nat.sInf_le h1)
    have hne : ({q : ℕ | G.Colourable q} : Set ℕ).Nonempty := ⟨1, h1⟩
    have hmem := Nat.sInf_mem hne
    by_contra hlt
    have hz : sInf {q : ℕ | G.Colourable q} = 0 := by omega
    rw [hz] at hmem
    obtain ⟨φ, hφ, _⟩ := hmem
    exact absurd (hφ 0 hpos) (Nat.not_lt_zero _)

/-- **H04b.** -/
theorem find_chrom (g : CG) (hg : CGOK g) :
    (List.range (g.1 + 1)).find? (fun q => colAns g q) = some (toGraph g).chrom := by
  have hn : (toGraph g).Colourable g.1 :=
    ⟨id, fun x hx => hx, fun e he => (hg e he).2.2⟩
  have hne : ({q : ℕ | (toGraph g).Colourable q} : Set ℕ).Nonempty := ⟨g.1, hn⟩
  have hmem : (toGraph g).Colourable (toGraph g).chrom := Nat.sInf_mem hne
  have hle : (toGraph g).chrom ≤ g.1 := Nat.sInf_le hn
  rw [List.find?_range_eq_some]
  refine ⟨(colAns_eq_true g _).2 hmem, List.mem_range.2 (by omega), fun j hj => ?_⟩
  have hnot : ¬ (toGraph g).Colourable j := fun hc => by
    have h2 : (toGraph g).chrom ≤ j := Nat.sInf_le (s := {q | (toGraph g).Colourable q}) hc
    omega
  have : colAns g j ≠ true := fun h => hnot ((colAns_eq_true g j).1 h)
  simpa using this

end RingCSP.Chrom
