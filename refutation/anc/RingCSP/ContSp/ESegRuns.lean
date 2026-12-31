module

public import RingCSP.ContSp.ETransfer
public import RingCSP.UnifSeg.SZFinal
public import RingCSP.UnifSeg.SPNodeSize
public import RingCSP.UnifSeg.SNReach
public import RingCSP.Alg.EvalStep
public import RingCSP.Alg.EvalSpace

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg Groundwork

private theorem E5_size_list_ge {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  show l.length ≤ (l.map fun x => size x + 1).sum + 1
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

set_option synthInstance.maxSize 4000 in
private theorem E5_height_le (x0 cp : ℕ) (sd : SData) :
    SNode.height (topS x0 cp sd) ≤ 8 * size (topS x0 cp sd) + 5 := by
  unfold topS
  rcases jSel x0 sd with _ | j
  · simp only [SNode.height]; omega
  · simp only [SNode.height]
    have h1 := E5_size_list_ge (ksSRep (ksS x0 j))
    have h2 : (ksSRep (ksS x0 j)).length = (ksS x0 j).length := by simp [ksSRep]
    have h3 : size (ksSRep (ksS x0 j)) ≤ size (SNode.root (ksS x0 j) (padTop x0 cp j) sd) := by
      show _ ≤ size (SNode.root (ksS x0 j) (padTop x0 cp j) sd).rep
      simp only [SNode.rep]
      show _ ≤ size (ksSRep (ksS x0 j), padTop x0 cp j, sd.rep) + 1 + 1 + 1 + 1 + 1
      show _ ≤ size (ksSRep (ksS x0 j)) + size (padTop x0 cp j, sd.rep) + 1 + 1 + 1 + 1 + 1
      omega
    omega

private theorem E5_size_two_pow (K : ℕ) : size (2 ^ K + 1) ≤ K + 3 := by
  show Nat.size (2 ^ K + 1) + 1 ≤ K + 3
  have : Nat.size (2 ^ K + 1) ≤ K + 2 := by
    rw [Nat.size_le]
    have : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega
  omega

private theorem E5_arith (a d s m D h : ℕ) (K : ℕ) (hK : K = a * (D + 1) ^ d) (hh : h ≤ 8 * K + 5) :
    (h + 2) * (s + K + 2 * (K + 3) + 2 * m + 2) ≤
      ((8 * a + 7) * (3 * a + 12)) * (s + m + D + 1) ^ (2 * d + 1) := by
  set X := s + m + D + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hDX : (D + 1) ^ d ≤ X ^ d := Nat.pow_le_pow_left (by omega) d
  have hKX : K ≤ a * X ^ d := by rw [hK]; exact Nat.mul_le_mul_left a hDX
  have hp1 : 1 ≤ X ^ d := Nat.one_le_pow _ _ hX1
  have hpd : X ^ d ≤ X ^ (d + 1) := Nat.pow_le_pow_right hX1 (by omega)
  have hpX : X ≤ X ^ (d + 1) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (d + 1) := Nat.pow_le_pow_right hX1 (by omega)
  have hA : h + 2 ≤ (8 * a + 7) * X ^ d := by nlinarith
  have hB : s + K + 2 * (K + 3) + 2 * m + 2 ≤ (3 * a + 12) * X ^ (d + 1) := by nlinarith
  calc (h + 2) * (s + K + 2 * (K + 3) + 2 * m + 2)
      ≤ ((8 * a + 7) * X ^ d) * ((3 * a + 12) * X ^ (d + 1)) := Nat.mul_le_mul hA hB
    _ = ((8 * a + 7) * (3 * a + 12)) * X ^ (2 * d + 1) := by ring

/-- **E5.** The streaming core: value of the tree modulo `md e`, time `≤ 2 TsqU c S`, space
polynomial in `size e`, `size (md e)`, `descLen S`. The constants `x0, c` do not depend on `cp`. -/
theorem segEvalM_runs (c1 : ℕ) (hc1 : C1OK c1) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ cp : ℕ, ∃ a d : ℕ,
      ∀ {E : Type} [HasSize E] (w : E → List Bool) (md : E → ℕ) (lf : E → UO → ℤ) (e : E)
        (S : Shape), S.Reduced → decodeShape (w e) = sdata S → 0 < md e →
        ∃ t Sz : ℕ, (segEvalM c1 cp x0 w md lf).Runs e t Sz
            (((toTS (uTreeS c1 cp) lf).valF
              ((toTS (uTreeS c1 cp) lf).height (e, segRoot x0 cp (w e)))
              (e, segRoot x0 cp (w e)) : ZMod (md e)).val) ∧
          (t : ℝ) ≤ 2 * TsqU c S ∧
          Sz ≤ a * (size e + size (md e) + descLen S + 1) ^ d := by
  obtain ⟨x0, hx0, c, hc, hZ⟩ := uwzS_top_le c1 hc1
  refine ⟨x0, hx0, c, hc, fun cp => ?_⟩
  obtain ⟨a, d, hN⟩ := node_sizeS c1 cp x0 hx0
  refine ⟨(8 * a + 7) * (3 * a + 12), 2 * d + 1, ?_⟩
  intro E _ w md lf e S hS hw hmd
  have : NeZero (md e) := ⟨hmd.ne'⟩
  set U := uTreeS c1 cp with hU
  set T := toTS U lf with hT
  set root := segRoot x0 cp (w e) with hroot
  have hroot' : root = topS x0 cp (sdata S) := by rw [hroot, segRoot, hw]
  have hh : ∀ m, T.Reach (e, root) m → T.HeightOK m := fun m _ =>
    toTS_heightOK U lf m (uTreeS_heightOK c1 cp m.2)
  set K := a * (descLen S + 1) ^ d with hK
  have hSz : ∀ m, T.Reach (e, root) m → size m ≤ size e + K := by
    intro m hm
    obtain ⟨h1, h2⟩ := toTS_reach U lf e root m hm
    obtain ⟨m1, m2⟩ := m
    simp only at h1 h2; subst h1
    rw [hroot'] at h2
    show size m1 + size m2 ≤ _
    have := (hN S hS m2 h2).1
    omega
  have hAr : ∀ m, T.Reach (e, root) m → T.arity m ≤ 2 ^ K := by
    intro m hm
    obtain ⟨_, h2⟩ := toTS_reach U lf e root m hm
    rw [hroot'] at h2
    exact (hN S hS m.2 h2).2
  have hRun := T.evalM_runs (md e) (e, root) hh _
    (T.evalM_size_le (md e) hmd (e, root) hh _ _ hSz hAr)
  refine ⟨_, _, Stepped.mapIn_runs hRun, ?_, ?_⟩
  · have h1 := toTS_tsize_le U lf (T.height (e, root)) (e, root)
    have h2 := hZ cp S hS
    have h3 : U.uwork (T.height (e, root)) root = uwzS c1 cp (topS x0 cp (sdata S)) := by
      rw [← hroot']; rfl
    rw [h3] at h1
    have h4 : ((2 * T.tsize (T.height (e, root)) (e, root) : ℕ) : ℝ) ≤
        2 * (uwzS c1 cp (topS x0 cp (sdata S)) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 h1
    linarith
  · have hH : T.height (e, root) ≤ 8 * K + 5 := by
      show SNode.height root ≤ _
      rw [hroot']
      have := E5_height_le x0 cp (sdata S)
      have := (hN S hS _ UTree.Reach.refl).1
      omega
    have hA := E5_size_two_pow K
    calc (T.height (e, root) + 2) * (size e + K + 2 * size (2 ^ K + 1) + 2 * size (md e) + 2)
        ≤ (T.height (e, root) + 2) * (size e + K + 2 * (K + 3) + 2 * size (md e) + 2) := by
          gcongr
      _ ≤ _ := E5_arith a d (size e) (size (md e)) (descLen S) _ K hK hH

end RingCSP.ContSp
