module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD0Perp

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcO0Nord_monomial (m : ℕ ⊕ ℕ →₀ ℕ) (c : ℚ) :
    Nord (monomial m c) = c • (LinearMap.mulLeft ℚ
      (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).1 (1 : ℚ)) *
      dOp (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).2 1)) := by
  have : (monomial m c : Sym) = c • basisMonomials (ℕ ⊕ ℕ) ℚ m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, Nord, Module.Basis.constr_basis]

open IsMulCommutative in
private theorem PcO0Nord_dOp_X (i : ℕ) : dOp (X i) = pd i := by
  simp [dOp, dAlg]

private theorem PcO0Nord_e_add (a b : ℕ ⊕ ℕ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (a + b) =
      Finsupp.sumFinsuppEquivProdFinsupp a + Finsupp.sumFinsuppEquivProdFinsupp b := by
  ext x <;> simp

private theorem PcO0Nord_mm {σ : Type*} (a b : σ →₀ ℕ) :
    (monomial (a + b) (1 : ℚ)) = monomial a 1 * monomial b 1 := by
  rw [monomial_mul_monomial, one_mul]

theorem Nord_one : Nord 1 = 1 := by
  rw [← C_1, ← monomial_zero', PcO0Nord_monomial]
  have : Finsupp.sumFinsuppEquivProdFinsupp (0 : ℕ ⊕ ℕ →₀ ℕ) = 0 := by
    ext x <;> simp
  rw [this]
  simp only [Prod.fst_zero, Prod.snd_zero, monomial_zero', map_one, one_smul]
  ext; simp

theorem Nord_that_mul (l : ℕ) (hl : 1 ≤ l) (y : Sym) (f : V) :
    Nord (that l * y) f = t l * Nord y f := by
  induction y using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [that, X, monomial_mul_monomial, one_mul, PcO0Nord_monomial, PcO0Nord_monomial, PcO0Nord_e_add]
    have h1 : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl (l - 1)) 1 :
        ℕ ⊕ ℕ →₀ ℕ) = (Finsupp.single (l - 1) 1, 0) := by
      ext x <;> simp [Finsupp.single_apply]
    rw [h1]
    simp only [Prod.fst_add, Prod.snd_add, zero_add, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.mulLeft_apply, t, X]
    rw [PcO0Nord_mm, mul_assoc, mul_smul_comm]
  | add p q hp hq => simp [mul_add, hp, hq]

theorem Nord_dhat_mul (k : ℕ) (hk : 1 ≤ k) (y : Sym) (f : V) :
    Nord (dhat k * y) f = Nord y (pderiv (k - 1) f) := by
  induction y using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [dhat, X, monomial_mul_monomial, one_mul, PcO0Nord_monomial, PcO0Nord_monomial, PcO0Nord_e_add]
    have h1 : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr (k - 1)) 1 :
        ℕ ⊕ ℕ →₀ ℕ) = (0, Finsupp.single (k - 1) 1) := by
      ext x <;> simp [Finsupp.single_apply]
    rw [h1]
    simp only [Prod.fst_add, Prod.snd_add, zero_add, LinearMap.smul_apply, mul_apply_eq_comp,
      LinearMap.mulLeft_apply]
    rw [PcO0Nord_mm (Finsupp.single (k - 1) 1), ← X, mul_comm (X (k - 1) : V), map_mul,
      PcO0Nord_dOp_X]
    rfl
  | add p q hp hq => simp [mul_add, hp, hq]

private theorem PcO0Nord_e_map (a b : ℕ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.mapDomain Sum.inl a + Finsupp.mapDomain Sum.inr b) = (a, b) := by
  ext x
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective a,
      Finsupp.mapDomain_of_notMem_range _ _ (show Sum.inl x ∉ Set.range Sum.inr by simp)]
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective b,
      Finsupp.mapDomain_of_notMem_range _ _ (show Sum.inr x ∉ Set.range Sum.inl by simp)]

private theorem PcO0Nord_rr (f h v : V) :
    Nord (rename Sum.inl f * rename Sum.inr h) v = f * dOp h v := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    induction h using MvPolynomial.induction_on' with
    | monomial b c' =>
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, PcO0Nord_monomial,
        PcO0Nord_e_map]
      simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply]
      have ha : (monomial a c : V) = c • monomial a 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
      have hb : (monomial b c' : V) = c' • monomial b 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
      rw [ha, hb, map_smul, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_comm c c']
    | add p q hp hq => simp [mul_add, hp, hq]
  | add p q hp hq => simp [add_mul, hp, hq]

private theorem PcO0Nord_mulSym : mulSym = rename Sum.inl := by
  ext i; simp [mulSym]

private theorem PcO0Nord_perpSym : perpSym = (rename Sum.inr).comp scaleK := by
  ext i; simp [perpSym, scaleK]

theorem Nord_mulSym_perpSym (f g v : V) : Nord (mulSym f * perpSym g) v = f * perp g v := by
  rw [PcO0Nord_mulSym, PcO0Nord_perpSym, AlgHom.comp_apply, PcO0Nord_rr]
  rfl

end RingCSP.Rcsp.Pc
