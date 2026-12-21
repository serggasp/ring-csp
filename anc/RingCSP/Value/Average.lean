module

public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- Fibre-size bound for restriction. -/
private theorem Average_fibre (S : Shape) (U : Finset (Fin S.n)) (y : S.Assign U) :
    Fintype.card S.FullAssign ≤
      Fintype.card (S.Assign U) *
        (Finset.univ.filter (fun φ : S.FullAssign => (fun x : U => φ x) = y)).card := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x : Fin S.n => x ∈ U) (fun x => Fin (S.dom x))
  have hA : Fintype.card S.FullAssign = Fintype.card (S.Assign U) *
      Fintype.card ((i : {x : Fin S.n // x ∉ U}) → Fin (S.dom i)) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hF : (Finset.univ.filter (fun φ : S.FullAssign => (fun x : U => φ x) = y)).card =
      Fintype.card ((i : {x : Fin S.n // x ∉ U}) → Fin (S.dom i)) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun φ => (e φ.1).2
        invFun := fun g => ⟨e.symm (y, g), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          funext x
          simp [e, Equiv.piEquivPiSubtypeProd, x.2]⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨φ, hφ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      apply Subtype.ext
      apply e.injective
      simp only [Equiv.apply_symm_apply]
      ext1
      · exact hφ.symm
      · rfl
    · intro g
      simp
  rw [hA, hF]

/-- **V06.** If every constraint has an assignment of cost `≥ 1`, every scope at most `D`
assignments, and `D h' ≤ m`, some full assignment has cost `≥ h'`. -/
theorem exists_ge_of_avg (S : Shape) (f : Fns S ℕ) (D h' : ℕ) (hD1 : 1 ≤ D)
    (hpos : ∀ c, ∃ y, 1 ≤ f c y) (hD : ∀ c, Fintype.card (S.Assign (S.scope c)) ≤ D)
    (hm : D * h' ≤ S.m) : ∃ φ : S.FullAssign, h' ≤ ∑ c, f c (fun x => φ x) := by
  classical
  set A := Fintype.card S.FullAssign with hAdef
  have hApos : 0 < A := Fintype.card_pos_iff.mpr ⟨fun x => ⟨0, S.dom_pos x⟩⟩
  -- per-constraint bound
  have hc : ∀ c, A ≤ D * ∑ φ : S.FullAssign, f c (fun x => φ x) := by
    intro c
    obtain ⟨y, hy⟩ := hpos c
    have h1 := Average_fibre S (S.scope c) y
    have h2 : (Finset.univ.filter (fun φ : S.FullAssign => (fun x : S.scope c => φ x) = y)).card
        ≤ ∑ φ : S.FullAssign, f c (fun x => φ x) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro φ _
      split_ifs with h
      · rw [h]; exact hy
      · exact Nat.zero_le _
    calc A ≤ _ := h1
      _ ≤ D * _ := Nat.mul_le_mul (hD c) h2
  have hsum : S.m * A ≤ D * ∑ φ : S.FullAssign, ∑ c, f c (fun x => φ x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc S.m * A = ∑ _c : Fin S.m, A := by simp
      _ ≤ _ := Finset.sum_le_sum (fun c _ => hc c)
  by_contra hne
  push Not at hne
  have hlt : ∑ φ : S.FullAssign, (∑ c, f c (fun x => φ x) + 1) ≤ ∑ _φ : S.FullAssign, h' :=
    Finset.sum_le_sum (fun φ _ => hne φ)
  rw [Finset.sum_add_distrib] at hlt
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hlt
  rw [← hAdef] at hlt
  have : D * (∑ φ : S.FullAssign, ∑ c, f c (fun x => φ x) + A) ≤ D * (A * h') :=
    Nat.mul_le_mul_left D hlt
  have h3 : D * (A * h') ≤ S.m * A := by
    calc D * (A * h') = (D * h') * A := by ring
      _ ≤ S.m * A := Nat.mul_le_mul_right A hm
  have h4 : 1 * 1 ≤ D * A := Nat.mul_le_mul hD1 hApos
  nlinarith

end RingCSP.Value
