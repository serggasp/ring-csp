module

public import RingCSP.Sparse.LopBinom
public import RingCSP.Sparse.HashLen

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {μ : ℕ}
  (b : Module.Basis (Fin μ) (ZMod 2) F)

theorem LopLen_le (N a c : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) (hac : a ≤ c)
    (hF : (Fintype.card F : ℝ) ≤ 2 * N * 4 ^ a) :
    ((lopFam b N a c).card : ℝ) ≤ 16 * (N : ℝ) ^ 4 * (16 * Real.exp 1 * c / a) ^ a := by
  -- count the image by the product of the three index sets
  have h1 : (lopFam b N a c).card ≤
      ((hashList N).toFinset.card) *
        (((Icc 1 c).powerset.filter fun C => C.card ≤ a).card * (Fintype.card F * Fintype.card F)) := by
    have himg : (lopFam b N a c).card ≤
        (((hashList N).toFinset ×ˢ ((Icc 1 c).powerset.filter fun C => C.card ≤ a)) ×ˢ
          (univ : Finset (F × F))).card := card_image_le
    rw [card_product, card_product, Finset.card_univ, Fintype.card_prod, mul_assoc] at himg
    exact himg
  have hH : ((hashList N).toFinset.card : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
    have := (List.toFinset_card_le (hashList N)).trans (HashLen_lt N hN).le
    exact_mod_cast this
  have hC : (((Icc 1 c).powerset.filter fun C => C.card ≤ a).card : ℝ) ≤
      (Real.exp 1 * c / a) ^ a := LopBinom_le a c ha hac
  have hF0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  have hFF : ((Fintype.card F : ℝ) * (Fintype.card F : ℝ)) ≤ 4 * (N : ℝ) ^ 2 * 16 ^ a := by
    have hsq : ((Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ≤
        (2 * (N : ℝ) * 4 ^ a) * (2 * (N : ℝ) * 4 ^ a) :=
      mul_le_mul hF hF hF0 (by positivity)
    calc ((Fintype.card F : ℝ)) * (Fintype.card F : ℝ)
        ≤ (2 * (N : ℝ) * 4 ^ a) * (2 * (N : ℝ) * 4 ^ a) := hsq
      _ = 4 * (N : ℝ) ^ 2 * (4 ^ a * 4 ^ a) := by ring
      _ = 4 * (N : ℝ) ^ 2 * 16 ^ a := by
        rw [← mul_pow]; norm_num
  have hcast : ((lopFam b N a c).card : ℝ) ≤
      ((hashList N).toFinset.card : ℝ) *
        ((((Icc 1 c).powerset.filter fun C => C.card ≤ a).card : ℝ) *
          ((Fintype.card F : ℝ) * (Fintype.card F : ℝ))) := by
    exact_mod_cast h1
  have hX : (0 : ℝ) ≤ (Real.exp 1 * c / a) ^ a := by positivity
  calc ((lopFam b N a c).card : ℝ)
      ≤ ((hashList N).toFinset.card : ℝ) *
          ((((Icc 1 c).powerset.filter fun C => C.card ≤ a).card : ℝ) *
            ((Fintype.card F : ℝ) * (Fintype.card F : ℝ))) := hcast
    _ ≤ (4 * (N : ℝ) ^ 2) * ((Real.exp 1 * c / a) ^ a * (4 * (N : ℝ) ^ 2 * 16 ^ a)) :=
        mul_le_mul hH (mul_le_mul hC hFF (by positivity) hX) (by positivity) (by positivity)
    _ = 16 * (N : ℝ) ^ 4 * (16 * Real.exp 1 * c / a) ^ a := by
        rw [show 16 * Real.exp 1 * (c : ℝ) / a = 16 * (Real.exp 1 * c / a) by ring, mul_pow]
        ring

end RingCSP.Sparse
