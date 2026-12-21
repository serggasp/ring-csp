module

public import RingCSP.WR.WRDefs
public import VariableBound.Net.Main

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q R : Type} [CommRing R]

private theorem WRN1_ofDigits (l : List Bool) :
    Nat.ofDigits 2 (l.map fun x => if x then 1 else 0) = Groundwork.ofWord l := by
  induction l with
  | nil => simp [Groundwork.ofWord]
  | cons b l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih, Groundwork.ofWord]
    cases b <;> simp

private theorem WRN1_capD_symm (g n : ℕ) (D : Dat) (y a b : ℕ) :
    capD g n D y a b = capD g n D y b a := by
  unfold capD tst mu
  rw [min_comm, max_comm]

private theorem WRN1_labNum_lt (g n : ℕ) (D : Dat) (y a b : ℕ) (z : List Bool) :
    labNum g n D y a b z < 2 ^ (capD g n D y a b + 1) := by
  have h := Groundwork.ofWord_lt (labD g n D y a b z)
  rw [VariableBound.Net.Main.lab.len] at h
  rw [labNum, WRN1_ofDigits, pow_succ]
  omega

private theorem WRN1_labNum_eq_iff (g n : ℕ) (D : Dat) (y a b : ℕ) (z z' : List Bool) :
    labNum g n D y a b z = labNum g n D y b a z' ↔
      labD g n D y a b z = labD g n D y b a z' := by
  constructor
  · intro h
    rw [labNum, labNum, WRN1_ofDigits, WRN1_ofDigits] at h
    have hl : (labD g n D y a b z).length = (labD g n D y b a z').length := by
      rw [VariableBound.Net.Main.lab.len, VariableBound.Net.Main.lab.len, WRN1_capD_symm]
    rw [← Groundwork.toWord_ofWord (labD g n D y a b z),
      ← Groundwork.toWord_ofWord (labD g n D y b a z'), hl, h]
  · intro h
    rw [labNum, labNum, h]

private theorem WRN1_lt (g : ℕ) (i : Fin (prs g).card) : (prOf g i).1 < (prOf g i).2 := by
  have h := ((prEq g).symm i).2
  simp only [prs, pairs, Finset.mem_filter] at h
  exact h.2

private theorem WRN1_prOf (g : ℕ) (p : Fin g × Fin g) (hp : p ∈ prs g) :
    prOf g (prEq g ⟨p, hp⟩) = p := by
  simp [prOf]

private theorem WRN1_mem_scope (g n : ℕ) (D : Dat) (y : ℕ) (a : Fin g) (i : Fin (prs g).card) :
    i ∈ (netShape g n D y).scope a ↔ (prOf g i).1 = a ∨ (prOf g i).2 = a := by
  show i ∈ univ.filter _ ↔ _
  simp

/-- The pair conditions of a full assignment. -/
private noncomputable def WRN1_P (g n : ℕ) (D : Dat) (y : ℕ) (z : Fin g → List Bool) (i : Fin (prs g).card)
    (v : ℕ) : Prop :=
  v = labNum g n D y (prOf g i).1 (prOf g i).2 (z (prOf g i).1) ∧
    v = labNum g n D y (prOf g i).2 (prOf g i).1 (z (prOf g i).2)

private noncomputable instance WRN1_P_dec (g n : ℕ) (D : Dat) (y : ℕ) (z : Fin g → List Bool)
    (i : Fin (prs g).card) (v : ℕ) : Decidable (WRN1_P g n D y z i v) := by
  unfold WRN1_P; infer_instance

private theorem WRN1_sum_pair (g n : ℕ) (D : Dat) (y : ℕ) (z : Fin g → List Bool)
    (i : Fin (prs g).card) :
    ∑ v : Fin (2 ^ (capD g n D y (prOf g i).1 (prOf g i).2 + 1)),
        (if WRN1_P g n D y z i v then (1 : R) else 0) =
      if labD g n D y (prOf g i).1 (prOf g i).2 (z (prOf g i).1) =
          labD g n D y (prOf g i).2 (prOf g i).1 (z (prOf g i).2) then 1 else 0 := by
  set v0 : Fin (2 ^ (capD g n D y (prOf g i).1 (prOf g i).2 + 1)) :=
    ⟨_, WRN1_labNum_lt g n D y (prOf g i).1 (prOf g i).2 (z (prOf g i).1)⟩ with hv0
  by_cases hL : labNum g n D y (prOf g i).1 (prOf g i).2 (z (prOf g i).1) =
      labNum g n D y (prOf g i).2 (prOf g i).1 (z (prOf g i).2)
  · rw [ite_eq_left ((WRN1_labNum_eq_iff ..).1 hL)]
    have : ∀ v : Fin (2 ^ (capD g n D y (prOf g i).1 (prOf g i).2 + 1)),
        (if WRN1_P g n D y z i v then (1 : R) else 0) = if v = v0 then 1 else 0 := by
      intro v
      congr 1
      simp only [WRN1_P, hv0, Fin.ext_iff, ← hL, and_self]
    rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_ite_eq' univ v0]
    simp
  · rw [ite_eq_right (mt (WRN1_labNum_eq_iff ..).2 hL)]
    apply Finset.sum_eq_zero
    intro v _
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hL (h1 ▸ h2)

private theorem WRN1_reindex (g : ℕ) (F : Fin g × Fin g → R) :
    ∏ i : Fin (prs g).card, F (prOf g i) = ∏ p ∈ prs g, F p := by
  rw [← Finset.prod_coe_sort (prs g)]
  exact Equiv.prod_comp (prEq g).symm (fun x => F x.1)

private theorem WRN1_C_iff (g n : ℕ) (D : Dat) (y : ℕ) (φ : (netShape g n D y).FullAssign)
    (z : Fin g → List Bool) :
    (∀ a : Fin g, ∀ i ∈ (netShape g n D y).scope a,
        ((φ i : ℕ) = labNum g n D y a (other g a i) (z a))) ↔
      ∀ i, WRN1_P g n D y z i (φ i) := by
  constructor
  · intro h i
    have hlt := WRN1_lt g i
    have h1 := h (prOf g i).1 i ((WRN1_mem_scope g n D y _ i).2 (Or.inl rfl))
    have h2 := h (prOf g i).2 i ((WRN1_mem_scope g n D y _ i).2 (Or.inr rfl))
    have o1 : other g (prOf g i).1 i = (prOf g i).2 := by simp [other]
    have o2 : other g (prOf g i).2 i = (prOf g i).1 := by
      simp [other, hlt.ne]
    rw [o1] at h1
    rw [o2] at h2
    exact ⟨h1, h2⟩
  · intro h a i hi
    have hlt := WRN1_lt g i
    replace hi := (WRN1_mem_scope g n D y a i).1 hi
    by_cases h1 : (prOf g i).1 = a
    · subst h1
      have o1 : other g (prOf g i).1 i = (prOf g i).2 := by simp [other]
      rw [o1]; exact (h i).1
    · have h2 : (prOf g i).2 = a := hi.resolve_left h1
      subst h2
      have o2 : other g (prOf g i).2 i = (prOf g i).1 := by simp [other, h1]
      rw [o2]; exact (h i).2

theorem partitionFn_netShape (h : Q → R) (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n) :
    partitionFn (netShape g n D y) R (nodeVal R h g n D y w) = VW R h g n D y w := by
  set G : Fin g → List Bool → R := fun a z => ((WD g n D y true a z : ℤ) : R) * uA h g w a z
    with hG
  have step1 : ∀ φ : (netShape g n D y).FullAssign,
      (∏ a : Fin g, ∑ z ∈ agreeZ g n D y a (fun x => φ x), G a z) =
        ∑ z ∈ Fintype.piFinset fun a : Fin g => words (qv g n + (tch g n D a).length),
          (∏ a : Fin g, G a (z a)) *
            ∏ i : Fin (prs g).card, (if WRN1_P g n D y z i (φ i) then (1 : R) else 0) := by
    intro φ
    rw [Finset.prod_univ_sum]
    have hpi : (Fintype.piFinset fun a : Fin g => agreeZ g n D y a (fun x => φ x)) =
        (Fintype.piFinset fun a : Fin g => words (qv g n + (tch g n D a).length)).filter
          (fun z => ∀ i, WRN1_P g n D y z i (φ i)) := by
      ext z
      simp only [Fintype.mem_piFinset, mem_filter, agreeZ]
      rw [← WRN1_C_iff]
      constructor
      · intro hz
        exact ⟨fun a => (hz a).1, fun a i hi => (hz a).2 ⟨i, hi⟩⟩
      · rintro ⟨hz, hC⟩ a
        exact ⟨hz a, fun i => hC a i.1 i.2⟩
    rw [hpi, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.prod_boole]
    split_ifs <;> simp_all
  have step2 : ∀ z : Fin g → List Bool,
      ∑ φ : (netShape g n D y).FullAssign,
          ∏ i : Fin (prs g).card, (if WRN1_P g n D y z i (φ i) then (1 : R) else 0) =
        ∏ p ∈ pairs (Fin g),
          if labD g n D y p.1 p.2 (z p.1) = labD g n D y p.2 p.1 (z p.2) then (1 : R) else 0 := by
    intro z
    calc ∑ φ : (netShape g n D y).FullAssign,
          ∏ i : Fin (prs g).card, (if WRN1_P g n D y z i (φ i) then (1 : R) else 0)
        = ∏ i : Fin (prs g).card,
            ∑ v : Fin (2 ^ (capD g n D y (prOf g i).1 (prOf g i).2 + 1)),
              (if WRN1_P g n D y z i v then (1 : R) else 0) :=
          (Fintype.prod_sum (fun i (v : Fin (2 ^ (capD g n D y (prOf g i).1 (prOf g i).2 + 1)))
            => if WRN1_P g n D y z i v then (1 : R) else 0)).symm
      _ = ∏ i : Fin (prs g).card,
            if labD g n D y (prOf g i).1 (prOf g i).2 (z (prOf g i).1) =
              labD g n D y (prOf g i).2 (prOf g i).1 (z (prOf g i).2) then (1 : R) else 0 :=
          Finset.prod_congr rfl fun i _ => WRN1_sum_pair g n D y z i
      _ = _ := WRN1_reindex g (fun p =>
            if labD g n D y p.1 p.2 (z p.1) = labD g n D y p.2 p.1 (z p.2) then (1 : R) else 0)
  unfold partitionFn VW
  change ∑ φ : (netShape g n D y).FullAssign,
      ∏ a : Fin g, ∑ z ∈ agreeZ g n D y a (fun x => φ x), G a z = _
  rw [Finset.sum_congr rfl fun φ _ => step1 φ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum, step2 z]

end RingCSP.WR
