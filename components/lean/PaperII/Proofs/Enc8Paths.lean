/-
Paper II, Appendix A, Part G: proof of `enc:paths (i)` (`PaperII.Batch8.G.PathsM`).
-/
import PaperII.Spec.Batch8d

namespace PaperII.Batch8

namespace G

open Finset

namespace Enc8Paths

variable {K : KeyData} {P : GParams}

/-- One step of a path is `pstep`. -/
lemma pathFrom_succ (r : ORec K P) (s : Side) (j0 : ℕ) (v : Fin K.n) (k : ℕ) :
    pathFrom r s j0 v (k + 1) = (pathFrom r s j0 v k).bind (pstep r s (j0 + k)) := by
  cases s
  · simp only [pathFrom, tlFrom]
    cases tlFrom r j0 v k with
    | none => rfl
    | some x =>
      simp only [Option.bind_some, pstep]
  · simp only [pathFrom, hdFrom]
    cases hdFrom r j0 v k with
    | none => rfl
    | some x =>
      simp only [Option.bind_some, pstep]

lemma pathFrom_zero (r : ORec K P) (s : Side) (j0 : ℕ) (v : Fin K.n) :
    pathFrom r s j0 v 0 = some v := by
  cases s <;> rfl

lemma pathFrom_add (r : ORec K P) (s : Side) (j0 : ℕ) (v : Fin K.n) (a b : ℕ) :
    pathFrom r s j0 v (a + b) = (pathFrom r s j0 v a).bind fun w => pathFrom r s (j0 + a) w b := by
  induction b with
  | zero =>
    cases pathFrom r s j0 v a <;> simp [pathFrom_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, pathFrom_succ, ih]
    cases pathFrom r s j0 v a with
    | none => rfl
    | some w =>
      simp only [Option.bind_some, pathFrom_succ, Nat.add_assoc]

/-- `sel_j(y) = 1` forces `y ∈ V_j(𝔯)` (by (D7)). -/
lemma mem_Vr_of_sel {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) (j : ℕ) (hj : j < P.h)
    (y : Fin K.n) (hy : (r ⟨j, hj⟩ y).sel = true) : y ∈ Vr r (j + 1) := by
  have hmem : y ∈ Vr r j := by
    by_contra hn
    have := ((hD ⟨j, hj⟩ y).2.2.2.2.2.2.2.2.2.2.2.2.2) hn
    rw [this] at hy
    simp [Slot.fixed] at hy
  simp only [Vr, hj, dite_true, mem_filter]
  exact ⟨hmem, hy⟩

/-- A step lands in `V_{j+1}(𝔯)` and moves at most `2·4^j`. -/
lemma pstep_spec {b : ExtBranch K} {r : ORec K P} (hI : InDom b r) (hD : Direct b r) (s : Side)
    (j : ℕ) (x y : Fin K.n) (h : pstep r s j x = some y) :
    y ∈ Vr r (j + 1) ∧ (undir (G0 P b)).edist x y ≤ ((2 * 4 ^ j : ℕ) : ℕ∞) := by
  cases s with
  | hd =>
    unfold pstep at h
    split_ifs at h with hj hx <;> simp only at h <;>
    have hsel := (hD ⟨j, hj⟩ x).2.1 y h <;>
    refine ⟨mem_Vr_of_sel hD j hj y hsel, ?_⟩ <;>
    have hb := (hI ⟨j, hj⟩ x).1 y h <;>
    simp only [ball, mem_filter, mem_univ, true_and] at hb <;>
    refine hb.trans ?_ <;>
    exact_mod_cast (by omega : 4 ^ j ≤ 2 * 4 ^ j)
  | tl =>
    unfold pstep at h
    split_ifs at h with hj hx hs <;> simp only at h
    · cases h
      refine ⟨mem_Vr_of_sel hD j hj x hs, ?_⟩
      simp
    · have hD3 := hD ⟨j, hj⟩ x
      obtain ⟨-, -, -, hiff, -, -, hcw, -, hcp, -⟩ := hD3
      have hw : (r ⟨j, hj⟩ x).wit.isSome := by rw [← hiff, h]; rfl
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp hw
      have h1 := hcw hw
      rw [hcp, hy', h] at h1
      simp only [Option.bind_some] at h1
      have hsel := (hD ⟨j, hj⟩ y').2.1 y h1
      refine ⟨mem_Vr_of_sel hD j hj y hsel, ?_⟩
      have hb := (hI ⟨j, hj⟩ x).2.2.2.1 y h
      simp only [ball, mem_filter, mem_univ, true_and] at hb
      exact_mod_cast hb

/-- Distances along a path started at level `j0`. -/
lemma pathFrom_dist {b : ExtBranch K} {r : ORec K P} (hI : InDom b r) (hD : Direct b r) (s : Side)
    (j0 : ℕ) (v : Fin K.n) (k : ℕ) (x : Fin K.n) (h : pathFrom r s j0 v k = some x) :
    ∃ d : ℕ, (undir (G0 P b)).edist v x ≤ d ∧ 3 * d + 2 * 4 ^ j0 ≤ 2 * 4 ^ (j0 + k) := by
  induction k generalizing x with
  | zero =>
    rw [pathFrom_zero] at h
    cases h
    exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    rw [pathFrom_succ] at h
    cases hk : pathFrom r s j0 v k with
    | none => rw [hk] at h; cases h
    | some w =>
      rw [hk, Option.bind_some] at h
      obtain ⟨d, hd, hdb⟩ := ih w hk
      obtain ⟨-, hst⟩ := pstep_spec hI hD s _ w x h
      refine ⟨d + 2 * 4 ^ (j0 + k), ?_, ?_⟩
      · refine (SimpleGraph.edist_triangle (v := w)).trans ?_
        push_cast
        exact add_le_add hd (by exact_mod_cast hst)
      · rw [← Nat.add_assoc, pow_succ]
        omega

lemma lt_of_dist {d X : ℕ} (h : 3 * d + 2 * 4 ^ 0 ≤ 2 * X) : d < X := by
  simp at h; omega

/-- The array values given by the paths. -/
def A0 (r : ORec K P) : Arrays K P where
  first s k v := pathFrom r s 0 v (k + 1)
  second v := if v ∈ Vr r P.hbar then some fun s k => pathFrom r s P.hbar v (k + 1) else none

lemma A0_checks (r : ORec K P) : ArrayChecks r (A0 r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s v h0
    simp [A0, pathFrom_succ, pathFrom_zero]
  · intro v g hg s h0
    simp only [A0] at hg
    split_ifs at hg
    cases hg
    simp [pathFrom_succ, pathFrom_zero]
  · intro s v k hk h
    simp only [A0] at h ⊢
    rw [pathFrom_succ, h]; rfl
  · intro v g hg s k hk h
    simp only [A0] at hg
    split_ifs at hg
    cases hg
    simp only at h ⊢
    rw [pathFrom_succ, h]; rfl
  · intro s v k hk x h
    simp only [A0] at h ⊢
    rw [pathFrom_succ, h, Option.bind_some]
    congr 1; omega
  · intro v g hg s k hk x h
    simp only [A0] at hg
    split_ifs at hg
    cases hg
    simp only at h ⊢
    rw [pathFrom_succ, h, Option.bind_some]
    congr 1; omega
  · intro v
    simp only [A0]
    split_ifs with h <;> simp [h]

lemma checks_first (r : ORec K P) (A : Arrays K P) (hA : ArrayChecks r A) (s : Side)
    (k : Fin P.hbar) (v : Fin K.n) : A.first s k v = pathFrom r s 0 v (k + 1) := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    rw [hA.1 s v hk]
    simp [pathFrom_succ, pathFrom_zero]
  | succ k ih =>
    have ih := ih (by omega)
    simp only at ih ⊢
    rw [pathFrom_succ]
    cases h : A.first s ⟨k, by omega⟩ v with
    | none =>
      rw [hA.2.2.1 s v k hk h, ← ih, h]; rfl
    | some x =>
      rw [hA.2.2.2.2.1 s v k hk x h, ← ih, h, Option.bind_some]
      congr 1; omega

lemma checks_second (r : ORec K P) (A : Arrays K P) (hA : ArrayChecks r A) (v : Fin K.n) g
    (hg : A.second v = some g) (s : Side) (k : Fin (P.h - P.hbar)) :
    g s k = pathFrom r s P.hbar v (k + 1) := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero =>
    rw [hA.2.1 v g hg s hk]
    simp [pathFrom_succ, pathFrom_zero]
  | succ k ih =>
    have ih := ih (by omega)
    simp only at ih ⊢
    rw [pathFrom_succ]
    cases h : g s ⟨k, by omega⟩ with
    | none =>
      rw [hA.2.2.2.1 v g hg s k hk h, ← ih, h]; rfl
    | some x =>
      rw [hA.2.2.2.2.2.1 v g hg s k hk x h, ← ih, h, Option.bind_some]
      congr 1; omega

end Enc8Paths

open Enc8Paths in
/-- **enc:paths (i)** (`PathsM`). -/
theorem pathsM : PathsM := by
  intro K P _ _ b _ r hr
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  refine ⟨⟨A0 r, A0_checks r, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨f, g⟩ := A
    have hf := checks_first r _ hA
    have hs := checks_second r _ hA
    have h4 := hA.2.2.2.2.2.2
    simp only [A0, Arrays.mk.injEq]
    constructor
    · funext s k v; exact hf s k v
    · funext v
      have h4v := h4 v
      split_ifs with hv
      · obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp (h4v.mpr hv)
        simp only at hg' ⊢
        rw [hg']
        congr 1
        funext s k
        exact hs v g' hg' s k
      · simp only at h4v ⊢
        cases hgv : g v with
        | none => rfl
        | some _ => rw [hgv] at h4v; exact absurd (h4v.mp rfl) hv
  · intro A hA
    exact ⟨checks_first r A hA, checks_second r A hA⟩
  · intro s v w j hj hjh hw
    constructor
    · have := pathFrom_add r s 0 v P.hbar (j - P.hbar)
      rw [Nat.add_sub_cancel' hj.le, hw, Option.bind_some] at this
      simpa using this
    · rcases Nat.eq_zero_or_eq_succ_pred P.hbar with h0 | h0
      · rw [h0, pathFrom_zero] at hw
        rw [h0]
        cases hw
        simp [Vr]
      · rw [h0, pathFrom_succ] at hw
        cases hk : pathFrom r s 0 v (P.hbar.pred) with
        | none => rw [hk] at hw; cases hw
        | some u =>
          rw [hk, Option.bind_some] at hw
          have := (pstep_spec hI hD s _ u w hw).1
          rw [h0]
          simpa using this
  · intro s v j x _ hx
    obtain ⟨d, hd, hdb⟩ := pathFrom_dist hI hD s 0 v j x hx
    refine hd.trans_lt ?_
    have : d < 4 ^ j := by simp at hdb; omega
    exact_mod_cast this
  · intro s v j x _ hx
    obtain ⟨d, hd, hdb⟩ := pathFrom_dist hI hD s P.hbar v j x hx
    refine hd.trans_lt ?_
    have : 0 < 4 ^ P.hbar := by positivity
    have : d < 4 ^ (P.hbar + j) := by omega
    exact_mod_cast this

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.pathsM
