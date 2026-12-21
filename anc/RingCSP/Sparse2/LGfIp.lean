module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LGfArith

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LGfIp_step : ∀ (a c g : Bool) (s : ZMod 2), (g = true ↔ s = 1) →
    (((a && c) != g) = true ↔
      ((if a then 1 else 0) * (if c then 1 else 0) + s : ZMod 2) = 1) := by
  decide

theorem LGfIp_bool : ∀ p q : Bool,
    ((if p then (1 : ZMod 2) else 0) = if q then 1 else 0) → p = q := by
  decide

theorem LGfIp_sum (n : ℕ) : ∀ (x y : List Bool), x.length = n → y.length = n →
    (gfIp x y = true ↔
      ∑ i : Fin n, ((if x.getD i false then 1 else 0) * (if y.getD i false then 1 else 0) : ZMod 2) = 1) := by
  induction n with
  | zero =>
    intro x y hx hy
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero hx
    subst hx0
    simp [gfIp]
  | succ n ih =>
    intro x y hx hy
    match x, y, hx, hy with
    | a :: x', c :: y', hx, hy =>
      have hx' : x'.length = n := by simpa using hx
      have hy' : y'.length = n := by simpa using hy
      have hcons : gfIp (a :: x') (c :: y') = ((a && c) != gfIp x' y') := by
        simp [gfIp]
      rw [hcons, Fin.sum_univ_succ]
      simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
      exact LGfIp_step a c _ _ (ih x' y' hx' hy')

theorem LGfIp_ip (fl : List Bool) (b : Module.Basis (Fin fl.length) (ZMod 2) (AdjoinRoot (polyOf fl)))
    (hb : ∀ x : List Bool, x.length = fl.length → ∀ i : Fin fl.length,
      b.repr (gfToF fl x) i = if x.getD i false then 1 else 0)
    (x y : List Bool) (hx : x.length = fl.length) (hy : y.length = fl.length) :
    gfIp x y = true ↔ ∑ i, b.repr (gfToF fl x) i * b.repr (gfToF fl y) i = 1 := by
  rw [LGfIp_sum fl.length x y hx hy]
  simp only [hb x hx, hb y hy]

theorem LGfIp_surj (fl : List Bool) (b : Module.Basis (Fin fl.length) (ZMod 2) (AdjoinRoot (polyOf fl)))
    (hb : ∀ x : List Bool, x.length = fl.length → ∀ i : Fin fl.length,
      b.repr (gfToF fl x) i = if x.getD i false then 1 else 0)
    (z : AdjoinRoot (polyOf fl)) : ∃ x : List Bool, x.length = fl.length ∧ gfToF fl x = z := by
  have hc : ∀ c : ZMod 2, (if c = 1 then (1 : ZMod 2) else 0) = c := by decide
  refine ⟨List.ofFn (fun i : Fin fl.length => decide (b.repr z i = 1)), by simp, ?_⟩
  apply b.repr.injective
  ext i
  have hlen : (List.ofFn (fun i : Fin fl.length => decide (b.repr z i = 1))).length = fl.length := by
    simp
  rw [hb _ hlen i]
  have hget : (List.ofFn (fun i : Fin fl.length => decide (b.repr z i = 1))).getD (i : ℕ) false
      = decide (b.repr z i = 1) := by
    rw [List.getD_eq_getElem _ _ (by simp [i.2])]
    simp
  rw [hget]
  simp only [decide_eq_true_eq]
  exact hc _

theorem LGfIp_inj (fl : List Bool) (b : Module.Basis (Fin fl.length) (ZMod 2) (AdjoinRoot (polyOf fl)))
    (hb : ∀ x : List Bool, x.length = fl.length → ∀ i : Fin fl.length,
      b.repr (gfToF fl x) i = if x.getD i false then 1 else 0)
    (x y : List Bool) (hx : x.length = fl.length) (hy : y.length = fl.length)
    (h : gfToF fl x = gfToF fl y) : x = y := by
  apply List.ext_getElem (by rw [hx, hy])
  intro n h1 h2
  have hn : n < fl.length := hx ▸ h1
  have e1 := congrArg (fun z => b.repr z ⟨n, hn⟩) h
  rw [hb x hx ⟨n, hn⟩, hb y hy ⟨n, hn⟩] at e1
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e1
  exact LGfIp_bool _ _ e1

theorem LGfIp_pow (fl ξ : List Bool) (h1 : 1 ≤ fl.length) (hξ : ξ.length = fl.length) (v : ℕ) :
    (gfPow fl ξ v).length = fl.length ∧ gfToF fl (gfPow fl ξ v) = gfToF fl ξ ^ v := by
  induction v with
  | zero =>
    have hone := LGfArith_one fl h1
    unfold gfPow
    simp only [Function.iterate_zero, id, pow_zero]
    exact hone
  | succ v ih =>
    have hgp : gfPow fl ξ (v + 1) = gfMul fl (gfPow fl ξ v) ξ := by
      unfold gfPow
      rw [Function.iterate_succ_apply']
    obtain ⟨hl, hv⟩ := ih
    obtain ⟨hl2, hv2⟩ := LGfArith_mul fl (gfPow fl ξ v) ξ h1 hl
    rw [hgp]
    refine ⟨hl2, ?_⟩
    rw [hv2, hv, pow_succ]

end RingCSP.Sparse2
