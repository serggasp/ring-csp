module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.PPFrame

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem PPLoop_runs : ∃ C : ℕ, ∀ (ctx : PCtx) (ρ : ℕ) (g : List ℕ), PCtxOK ctx ρ →
    ∃ T S : ℕ, ppM.Runs (ctx, ρ, g) T S (ppVal ctx ρ g) ∧ T ≤ C * ppT ctx ρ ρ + C ∧
      S ≤ C * (ctx.1.length + size ctx.2.1 + size g + 2) ^ C := by
  obtain ⟨CP, hCP⟩ := PPFrame_runs
  refine ⟨CP + 200, ?_⟩
  intro ctx ρ g hok
  obtain ⟨X, hX⟩ : ∃ X, X = ctx.1.length + size ctx.2.1 + size g + 2 := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨hnL, -, hρn, hρ1, hd1, hdL, -⟩ := PPFrame_basic hok
  have hP : ctx.2.2.2 ≤ 2 * ctx.1.length := by
    rw [hok.2.2.2.2.2]
    have := S2Basic_leastPrime_le (piN ctx.2.1) (by omega)
    omega
  have hv : PPFrame_good (max ρ 1) (piSets ctx.2.1).length (ppVal ctx ρ g) :=
    PPFrame_rec_good ctx ρ ρ g
  have hvs := PPFrame_good_size hv (L := ρ + 1) (by omega)
  have hm : (piSets ctx.2.1).length ≤ size ctx.2.1 := by
    have h1 := PPFrame_length_le_size (piSets ctx.2.1)
    have h2 : size ctx.2.1 = size (piN ctx.2.1) + (size (piW ctx.2.1) +
        (size (piSets ctx.2.1) + size (piWt ctx.2.1))) := rfl
    omega
  have hsC : size ctx = size ctx.1 + size ctx.2.1 + size ctx.2.2.1 + size ctx.2.2.2 := by
    show size ctx.1 + (size ctx.2.1 + (size ctx.2.2.1 + size ctx.2.2.2)) = _
    omega
  have hpad : size ctx.1 ≤ ctx.1.length * (1 + 1) + 1 :=
    PPFrame_size_le ctx.1 1 (fun x _ => by simp [size_unit])
  have hdS : size ctx.2.2.1 ≤ ctx.1.length + 1 := by
    rw [size_nat]; have := PPFrame_natsize_le ctx.2.2.1; omega
  have hPS : size ctx.2.2.2 ≤ 2 * ctx.1.length + 1 := by
    rw [size_nat]; have := PPFrame_natsize_le ctx.2.2.2; omega
  have hsizeC : size ctx ≤ 5 * X + 3 := by omega
  have hm2 : (piSets ctx.2.1).length + 2 ≤ X := by omega
  have hρX : ρ + 1 ≤ X := by omega
  have hvX : size (ppVal ctx ρ g) ≤ X * X + 2 := by
    have hmul := Nat.mul_le_mul hρX hm2
    omega
  have hsz0 : size ((ctx, [], some (ppVal ctx ρ g)) : PS) = size ctx + size (ppVal ctx ρ g) + 2 := by
    rw [PPFrame_size_state]
    simp only [size_list, size_some, List.map_nil, List.sum_nil]
    omega
  have hinr : size (Sum.inr (ppVal ctx ρ g) : PS ⊕ Option (List ℕ)) = size (ppVal ctx ρ g) + 1 :=
    size_inr _
  have hsel : ppSel ((ctx, [], some (ppVal ctx ρ g)) : PS) =
      .inr ((ctx, [], some (ppVal ctx ρ g)) : PS) := rfl
  have hp : ppPure ((ctx, [], some (ppVal ctx ρ g)) : PS) = .inr (ppVal ctx ρ g) := rfl
  have h1 := Stepped.ofFun_runs ppPure ((ctx, [], some (ppVal ctx ρ g)) : PS)
  rw [hp] at h1
  have h2 : ppBody.Runs ((ctx, [], some (ppVal ctx ρ g)) : PS) 1
      (max (size ((ctx, [], some (ppVal ctx ρ g)) : PS))
        (size (Sum.inr (ppVal ctx ρ g) : PS ⊕ Option (List ℕ))) + 1 + 1)
      (Sum.inr (ppVal ctx ρ g)) := Stepped.branch_runs_inr hsel h1
  have h3 : (whileM ppBody).Runs ((ctx, [], some (ppVal ctx ρ g)) : PS) 2
      (size ctx + size (ppVal ctx ρ g) + 5) (ppVal ctx ρ g) :=
    (whileM_stop ppBody h2).mono (by omega) (by omega)
  obtain ⟨T, S, hr, hT, hS⟩ := hCP ctx ρ g [] 2 (size ctx + size (ppVal ctx ρ g) + 5)
    (ppVal ctx ρ g) hok h3
  have hn1 : size ([] : List PFr) = 1 := by simp [size_list]
  rw [hn1, ← hX] at hS
  refine ⟨T + 2, max S (size ctx + size (ppVal ctx ρ g) + 5), Stepped.mapIn_runs hr, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (ppT ctx ρ ρ) (show CP ≤ CP + 200 by omega)
    omega
  · have hX1 : 0 < X := by omega
    have hY1 : 1 ≤ X ^ (CP + 200) := Nat.one_le_pow _ _ hX1
    have hYc : X ^ CP ≤ X ^ (CP + 200) := Nat.pow_le_pow_right hX1 (by omega)
    have hY2 : X ^ 2 ≤ X ^ (CP + 200) := Nat.pow_le_pow_right hX1 (by omega)
    have hXX : X ^ 2 = X * X := sq X
    have hXle : X ≤ X * X := Nat.le_mul_self X
    have hpc : CP * X ^ CP ≤ CP * X ^ (CP + 200) := Nat.mul_le_mul_left _ hYc
    have e : (CP + 200) * X ^ (CP + 200) = CP * X ^ (CP + 200) + 200 * X ^ (CP + 200) := by ring
    apply max_le
    · omega
    · omega

end RingCSP.Sparse2
