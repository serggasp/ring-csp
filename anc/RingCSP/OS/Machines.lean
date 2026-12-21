module

public import RingCSP.OS.Parse
public import RingCSP.OS.PolyPar
public import RingCSP.OS.PolyBr
public import RingCSP.OS.Machine

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify RingCSPSpecUniform Groundwork

theorem norm_tm : ∃ c e : ℕ,
    TMOn (fun x : ℕ × CNF => encNats (cnfNats x.1 x.2))
      (fun x => encNats (cnfNats x.1 (normF x.2)))
      (fun x => c * ((encNats (cnfNats x.1 x.2)).length + 1) ^ e) := by
  have h : ∀ x : ℕ × CNF, normW (encNats (cnfNats x.1 x.2)) =
      encNats (cnfNats x.1 (normF x.2)) := by
    intro x
    simp only [normW, RingCSP.Group3.decNats_encNats, parseCNF_cnfNats]
  exact tmOn_of_polyT normW normW_polyT (fun x : ℕ × CNF => encNats (cnfNats x.1 x.2))
    (fun x => encNats (cnfNats x.1 (normF x.2))) h

theorem par_tm (k : ℕ) : ∃ c e : ℕ,
    TMOn (fun x : ℕ × ℕ => encNats [x.1, x.2])
      (fun x => encNats [(par k x.1 x.2).1, (par k x.1 x.2).2])
      (fun x => c * ((encNats [x.1, x.2]).length + 1) ^ e) := by
  have h : ∀ x : ℕ × ℕ, parW k (encNats [x.1, x.2]) =
      encNats [(par k x.1 x.2).1, (par k x.1 x.2).2] := by
    intro x
    simp [parW, RingCSP.Group3.decNats_encNats]
  exact tmOn_of_polyT (parW k) (parW_polyT k) (fun x : ℕ × ℕ => encNats [x.1, x.2])
    (fun x => encNats [(par k x.1 x.2).1, (par k x.1 x.2).2]) h

theorem br_tm (k : ℕ) : ∃ c e : ℕ,
    TMOn (fun x : ℕ × ℕ × CNF => encNats (x.1 :: cnfNats x.2.1 x.2.2))
      (fun x => brWord x.2.1 (br k x.1 x.2.2))
      (fun x => c * ((encNats (x.1 :: cnfNats x.2.1 x.2.2)).length + 1) ^ e) := by
  have h : ∀ x : ℕ × ℕ × CNF, brW k (encNats (x.1 :: cnfNats x.2.1 x.2.2)) =
      brWord x.2.1 (br k x.1 x.2.2) := by
    intro x
    simp only [brW, RingCSP.Group3.decNats_encNats, List.headD_cons, List.drop_one, List.tail_cons,
      parseCNF_cnfNats]
  exact tmOn_of_polyT (brW k) (brW_polyT k)
    (fun x : ℕ × ℕ × CNF => encNats (x.1 :: cnfNats x.2.1 x.2.2))
    (fun x => brWord x.2.1 (br k x.1 x.2.2)) h

end RingCSP.OS
