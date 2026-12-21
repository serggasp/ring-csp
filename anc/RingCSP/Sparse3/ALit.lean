module

public import RingCSP.Sparse3.ADefs
public import RingCSP.Sparse3.HMParse
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Sparse3

open RingCSPSpecOaiSparsify

theorem ALit_natLit (l : Lit) : natLit (litNat l) = l := by
  obtain ⟨a, b⟩ := l
  cases b with
  | false => simp [litNat, natLit]
  | true =>
    simp only [litNat, natLit, ite_true]
    refine Prod.ext ?_ ?_
    · show (2 * a + 1) / 2 = a
      omega
    · show ((2 * a + 1) % 2 == 1) = true
      simp [Nat.add_mod]

theorem ALit_litNat (m : ℕ) : litNat (natLit m) = m := by
  unfold litNat natLit
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · simp [h]
    omega
  · simp [h]
    omega

theorem ALit_negL (m : ℕ) :
    natLit (negL m) = ((natLit m).1, !(natLit m).2) ∧ negL (negL m) = m ∧ negL m ≠ m ∧
      (negL m) / 2 = m / 2 := by
  have hn : negL m / 2 = m / 2 := by unfold negL; split_ifs <;> omega
  have hn2 : negL (negL m) = m := by unfold negL; split_ifs <;> omega
  have hne : negL m ≠ m := by unfold negL; split_ifs <;> omega
  refine ⟨?_, hn2, hne, hn⟩
  have hb : (negL m % 2 == 1) = !(m % 2 == 1) := by
    unfold negL
    split_ifs with h
    · simp [Nat.add_mod, h]
    · have : m % 2 = 1 := by omega
      simp [this]
      omega
  unfold natLit
  exact Prod.ext hn hb

theorem ALit_aDec (t i n : ℕ) (F : CNF) :
    aDec (RingCSPSpecUniform.encNats (t :: i :: cnfNats n F)) = (t, i, n, F) := by
  have hl : RingCSP.Group3.decNats (RingCSPSpecUniform.encNats (t :: i :: cnfNats n F)) =
      t :: i :: n :: RingCSPSpecSparsify2.hgNats (F.map fun C => C.map litNat) := by
    rw [RingCSP.Group3.decNats_encNats]
    simp [cnfNats, RingCSPSpecSparsify2.hgNats, List.map_map, Function.comp_def]
  have hF : ((F.map fun C => C.map litNat)).map (fun e => e.map natLit) = F := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id F]
    apply List.map_congr_left
    intro C _
    simp [List.map_map, Function.comp_def, ALit_natLit]
  unfold aDec
  rw [hl]
  simp only [List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
    List.drop_zero, HMParse_hgNats, hF]

end RingCSP.Sparse3
