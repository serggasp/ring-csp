module

public import RingCSP.WR.OInt

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q : Type}

private theorem WRN3_congr {Q : Type} {P : List (OInstr Q)} {v v' : OVal Q}
    (hP : OComputes P v) (he : ∀ (R : Type) [CommRing R] (h : Q → R), v R h = v' R h) :
    OComputes P v' := by
  unfold OComputes at hP ⊢
  intro R _ h
  rw [← he R h]
  exact hP R h

private theorem WRN3_list_prod_range {R : Type} [CommRing R] (f : ℕ → R) (N : ℕ) :
    ((List.range N).map f).prod = ∏ r ∈ Finset.range N, f r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

private theorem WRN3_prog_length {Q : Type} (x : WE Q) : x.prog.length = 1 := by
  cases x <;> rfl

private theorem WRN3_obinop_length {Q : Type} (op : ℕ → ℕ → OInstr Q) (P P' : List (OInstr Q)) :
    (obinop op P P').length = P.length + P'.length + 1 := by
  simp [obinop, oshift]
  omega

theorem nodeProg_computes (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) :
    OComputes (nodeProg g n D y w q) (fun R _ h => nodeVal R h g n D y w q.1 q.2) := by
  have hterm : ∀ z : List Bool, OComputes
      (obinop .mul (oInt (WD g n D y true q.1 z))
        (oprodProg (fun r : ℕ => if hr : q.1.val * qv g n + r < n then
            (w ⟨_, hr⟩ (z.getD r false)).prog else [.one]) (List.range (qv g n))))
      (fun R _ h => ((WD g n D y true q.1 z : ℤ) : R) * uA h g w q.1 z) := by
    intro z
    have hp := ocomputes_oprodProg (Q := Q)
      (P := fun r : ℕ => if hr : q.1.val * qv g n + r < n then
            (w ⟨_, hr⟩ (z.getD r false)).prog else [.one])
      (v := fun (r : ℕ) (R : Type) [CommRing R] (h : Q → R) =>
            if hr : q.1.val * qv g n + r < n then (w ⟨_, hr⟩ (z.getD r false)).ev h else 1)
      (List.range (qv g n)) (by
        intro r _
        by_cases hr : q.1.val * qv g n + r < n
        · simpa [hr] using ocomputes_WE_prog (w ⟨_, hr⟩ (z.getD r false))
        · simpa [hr] using (ocomputes_one (Q := Q)))
    have h1 := OComputes.obinop_mul (ocomputes_oInt (Q := Q) (WD g n D y true q.1 z)) hp
    refine WRN3_congr h1 ?_
    intro R _ h
    simp only [WRN3_list_prod_range, uA]
  unfold nodeProg
  have hL := ocomputes_osumProg (Q := Q)
    (P := fun z : List Bool => obinop .mul (oInt (WD g n D y true q.1 z))
      (oprodProg (fun r : ℕ => if hr : q.1.val * qv g n + r < n then
          (w ⟨_, hr⟩ (z.getD r false)).prog else [.one]) (List.range (qv g n))))
    (v := fun (z : List Bool) (R : Type) [CommRing R] (h : Q → R) =>
          ((WD g n D y true q.1 z : ℤ) : R) * uA h g w q.1 z)
    (agreeZ g n D y q.1 q.2).toList (fun z _ => hterm z)
  refine WRN3_congr hL ?_
  intro R _ h
  simp only [nodeVal, Finset.sum_map_toList]

theorem length_nodeProg_le (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) (B P : ℕ)
    (hW : ∀ z, |WD g n D y true q.1 z| ≤ 2 ^ B) (hP : qv g n + (tch g n D q.1).length ≤ P) :
    (nodeProg g n D y w q).length ≤ 2 ^ P * (3 * B + 2 * qv g n + 12) + 1 := by
  have hone : ∀ z : List Bool, ∀ r : ℕ,
      (if hr : q.1.val * qv g n + r < n then (w ⟨_, hr⟩ (z.getD r false)).prog
        else [.one]).length = 1 := by
    intro z r
    split
    · exact WRN3_prog_length _
    · rfl
  have hterm : ∀ z : List Bool,
      (obinop .mul (oInt (WD g n D y true q.1 z))
        (oprodProg (fun r : ℕ => if hr : q.1.val * qv g n + r < n then
            (w ⟨_, hr⟩ (z.getD r false)).prog else [.one]) (List.range (qv g n)))).length
        ≤ 3 * B + 2 * qv g n + 7 := by
    intro z
    rw [WRN3_obinop_length, length_oprodProg]
    have hz : (WD g n D y true q.1 z).natAbs ≤ 2 ^ B := by
      have := hW z
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    have hsz : Nat.size (WD g n D y true q.1 z).natAbs ≤ B + 1 := by
      rw [Nat.size_le]
      have hpos : 0 < 2 ^ B := by positivity
      rw [pow_succ]
      linarith
    have hlo := length_oInt_le (Q := Q) (WD g n D y true q.1 z)
    simp only [hone z, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
      mul_one] at hlo ⊢
    omega
  have hcard : (agreeZ g n D y q.1 q.2).card ≤ 2 ^ P := by
    calc (agreeZ g n D y q.1 q.2).card
        ≤ (words (qv g n + (tch g n D q.1).length)).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ (qv g n + (tch g n D q.1).length) := card_words _
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP
  have hsum : ((agreeZ g n D y q.1 q.2).toList.map fun i =>
      (obinop .mul (oInt (WD g n D y true q.1 i))
        (oprodProg (fun r : ℕ => if hr : q.1.val * qv g n + r < n then
            (w ⟨_, hr⟩ (i.getD r false)).prog else [.one]) (List.range (qv g n)))).length).sum
      ≤ (agreeZ g n D y q.1 q.2).card * (3 * B + 2 * qv g n + 7) := by
    rw [Finset.sum_map_toList]
    have := Finset.sum_le_card_nsmul (agreeZ g n D y q.1 q.2) _ _ (fun z _ => hterm z)
    simpa [smul_eq_mul] using this
  have h2 : (agreeZ g n D y q.1 q.2).card * (3 * B + 2 * qv g n + 8) ≤
      2 ^ P * (3 * B + 2 * qv g n + 12) := Nat.mul_le_mul hcard (by omega)
  unfold nodeProg
  rw [length_osumProg, Finset.length_toList]
  nlinarith [hsum, h2]

end RingCSP.WR
