module

public import RingCSP.Prog.BitDefs

@[expose] public section

namespace RingCSP.Prog.Bit

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg

variable {s N D : ℕ}

private theorem truncCoef_coeff_mem_zero (P : MvPolynomial (Fin s) (ZMod (2 ^ N))) (e : Exps s D)
    (hmem : P ∈ Ideal.span (Set.range fun i : Fin s =>
      (MvPolynomial.X i : MvPolynomial (Fin s) (ZMod (2 ^ N))) ^ (D + 1))) :
    P.coeff (expOf e) = 0 := by
  have hgen : Ideal.span (Set.range fun i : Fin s =>
        (MvPolynomial.X i : MvPolynomial (Fin s) (ZMod (2 ^ N))) ^ (D + 1))
      = Ideal.span ((fun e => (MvPolynomial.monomial e (1 : ZMod (2 ^ N)))) ''
          Set.range (fun i : Fin s => Finsupp.single i (D + 1))) := by
    rw [← Set.range_comp]
    congr 2
    funext i
    exact MvPolynomial.X_pow_eq_monomial
  rw [hgen, MvPolynomial.mem_ideal_span_monomial_image] at hmem
  by_contra hne
  have he : expOf e ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  obtain ⟨si, ⟨i, rfl⟩, hle⟩ := hmem _ he
  have h1 := hle i
  rw [Finsupp.single_eq_same] at h1
  have h2 : (expOf e) i = (e i : ℕ) := rfl
  have h3 := (e i).isLt
  omega

private theorem truncCoef_expOf_add {a e : Exps s D} (h : leE a e) :
    expOf a + expOf (subE e a) = expOf e := by
  ext i
  show (a i : ℕ) + ((e i : ℕ) - a i) = e i
  have := h i
  omega

private theorem truncCoef_expOf_inj {a b : Exps s D} (h : expOf a = expOf b) : a = b := by
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  exact this

theorem tcoef_mk (P : MvPolynomial (Fin s) (ZMod (2 ^ N))) (e : Exps s D) :
    tcoef (Ideal.Quotient.mk _ P : TruncRing s N D) e = P.coeff (expOf e) := by
  have hq := Classical.choose_spec (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk _ P : TruncRing s N D))
  unfold tcoef
  set Q := Classical.choose (Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk _ P : TruncRing s N D))
  have hm := Ideal.Quotient.eq.mp hq
  have := truncCoef_coeff_mem_zero (D := D) _ e hm
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at this
  exact this

theorem tcoef_zero (e : Exps s D) : tcoef (0 : TruncRing s N D) e = 0 := by
  rw [← map_zero (Ideal.Quotient.mk _), tcoef_mk]
  simp

theorem tcoef_one (e : Exps s D) : tcoef (1 : TruncRing s N D) e = if e = 0 then 1 else 0 := by
  rw [← map_one (Ideal.Quotient.mk _), tcoef_mk, MvPolynomial.coeff_one]
  by_cases he : e = 0
  · subst he
    rw [if_pos, if_pos rfl]
    ext i; rfl
  · rw [if_neg, if_neg he]
    intro h
    apply he
    exact truncCoef_expOf_inj (D := D) (by rw [← h]; ext i; rfl)

theorem tcoef_neg (x : TruncRing s N D) (e : Exps s D) : tcoef (-x) e = -tcoef x e := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_neg, tcoef_mk, tcoef_mk, MvPolynomial.coeff_neg]

theorem tcoef_add (x y : TruncRing s N D) (e : Exps s D) :
    tcoef (x + y) e = tcoef x e + tcoef y e := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, tcoef_mk, tcoef_mk, tcoef_mk, MvPolynomial.coeff_add]

theorem tcoef_mul (x y : TruncRing s N D) (e : Exps s D) :
    tcoef (x * y) e = ∑ t : Fin (KK s D),
      if leE ((eix s D).symm t) e then
        tcoef x ((eix s D).symm t) * tcoef y (subE e ((eix s D).symm t))
      else 0 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, tcoef_mk, MvPolynomial.coeff_mul]
  simp only [tcoef_mk]
  rw [(eix s D).symm.sum_comp (fun a => if leE a e then
    P.coeff (expOf a) * Q.coeff (expOf (subE e a)) else 0)]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => (expOf a, expOf (subE e a))) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact truncCoef_expOf_add ha.2
  · intro a _ b _ h
    exact truncCoef_expOf_inj (Prod.ext_iff.mp h).1
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle : ∀ i, p.1 i ≤ (e i : ℕ) := by
      intro i
      have := DFunLike.congr_fun hp i
      simp only [Finsupp.add_apply] at this
      have h2 : (expOf e) i = (e i : ℕ) := rfl
      omega
    let a : Exps s D := fun i => ⟨p.1 i, by have := hle i; have := (e i).isLt; omega⟩
    have hae : leE a e := hle
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hae⟩, ?_⟩
    have h1 : expOf a = p.1 := by ext i; rfl
    have h2 : expOf (subE e a) = p.2 := by
      have := truncCoef_expOf_add hae
      rw [← hp, h1] at this
      exact add_left_cancel this
    exact Prod.ext h1 h2
  · intro a _
    rfl

theorem tcoef_truncMap (P : MvPolynomial (Fin s) ℤ) (e : Exps s D) :
    tcoef (truncMap s N D P) e = ((P.coeff (expOf e) : ℤ) : ZMod (2 ^ N)) := by
  unfold truncMap
  rw [RingHom.comp_apply, tcoef_mk, MvPolynomial.coeff_map]
  rfl

end RingCSP.Prog.Bit
