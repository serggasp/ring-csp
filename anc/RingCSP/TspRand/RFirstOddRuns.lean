module

public import RingCSP.TspRand.RMDefs
public import RingCSP.TspRand.RCoefRuns
public import RingCSP.WFree.WMin

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM RingCSP.WFree

private theorem RFirstOddRuns_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem RFirstOddRuns_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem RFirstOddRuns_size_succ (a : ℕ) : size (a + 1) ≤ size a + 1 := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have : a + 1 < 2 ^ (a.size + 1) := by rw [pow_succ]; omega
  have := Nat.size_le.2 this
  omega

private theorem RFirstOddRuns_size_t (t : DigT) :
    size t = size t.1 + (size t.2.1 + size t.2.2) := by
  rw [show t = (t.1, t.2.1, t.2.2) from rfl]; rfl

private theorem RFirstOddRuns_size_nW (t : DigT) : size (t.1 * t.2.1) ≤ size t := by
  have := RFirstOddRuns_size_mul t.1 t.2.1
  have := RFirstOddRuns_size_t t
  omega

private theorem RFirstOddRuns_rep_size (k : ℕ) : size (List.replicate k ()) ≤ 2 * k + 1 := by
  have := size_list_le' (List.replicate k ()) k 1 (by simp)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
  omega

private theorem RFirstOddRuns_rep_mem : ∀ k B : ℕ, List.replicate k 0 ∈ allLists k B
  | 0, _ => by simp [allLists]
  | k + 1, B => by
    rw [allLists, List.replicate_succ]
    exact List.mem_flatMap.2 ⟨0, List.mem_range.2 (Nat.succ_pos B),
      List.mem_map.2 ⟨_, RFirstOddRuns_rep_mem k B, rfl⟩⟩

private theorem RFirstOddRuns_rCountLam_pos (c : ℝ) (P : Digraph) : 1 ≤ rCountLam c P := by
  unfold rCountLam
  refine le_trans ?_ (List.le_sum_of_mem (List.mem_map.2
    ⟨List.replicate (tZ P.n * tZ P.n) 0, RFirstOddRuns_rep_mem _ _, rfl⟩))
  split_ifs
  · exact le_max_left _ _
  · exact le_refl _

/-- Folding `oddStep` from a value `some w` keeps it. -/
private theorem RFirstOddRuns_oddStep_some (v : ℕ → ℕ) (w : ℕ) : ∀ l : List ℕ,
    l.foldl (fun c y => oddStep c y (v y)) (some w) = some w
  | [] => rfl
  | y :: l => by
    have e1 : oddStep (some w) y (v y) = some w := by simp [oddStep]
    show List.foldl _ (oddStep (some w) y (v y)) l = some w
    rw [e1]
    exact RFirstOddRuns_oddStep_some v w l

/-- The streamed `oddStep` fold is `List.find?`. -/
private theorem RFirstOddRuns_fold_none (v : ℕ → ℕ) : ∀ l : List ℕ,
    l.foldl (fun c y => oddStep c y (v y)) none = l.find? (fun y => v y % 2 == 1)
  | [] => rfl
  | y :: l => by
    by_cases h : v y % 2 = 1
    · have e1 : oddStep none y (v y) = some y := by simp [oddStep, h]
      have hb : (v y % 2 == 1) = true := by simpa using h
      show List.foldl _ (oddStep none y (v y)) l = List.find? _ (y :: l)
      rw [e1, RFirstOddRuns_oddStep_some v y l]
      simp [hb]
    · have e1 : oddStep none y (v y) = none := by simp [oddStep, h]
      have hb : (v y % 2 == 1) = false := by simpa using h
      show List.foldl _ (oddStep none y (v y)) l = List.find? _ (y :: l)
      rw [e1, RFirstOddRuns_fold_none v l]
      simp [hb]

private theorem RFirstOddRuns_fold_value (P : Digraph) :
    (List.range (P.n * P.W + 1)).foldl (fun c y => oddStep c y (rCoef P y)) none =
      firstOddSpec P := by
  unfold firstOddSpec
  rw [RFirstOddRuns_fold_none]
  congr 1

private theorem RFirstOddRuns_fold_bound (v : ℕ → ℕ) (k : ℕ) :
    ∀ w, (List.range k).foldl (fun c y => oddStep c y (v y)) none = some w → w < k := by
  induction k with
  | zero => intro w h; simp at h
  | succ k ih =>
    intro w h
    rw [List.range_succ, List.foldl_append] at h
    simp only [List.foldl_cons, List.foldl_nil, oddStep] at h
    split at h
    · cases h; omega
    · have := ih w h; omega

/-- **R05.** -/
theorem firstOddW_runs (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed →
      2 ≤ t.1 →
      ∃ T S : ℕ, (firstOddW c1 cp x0).Runs (t, List.replicate (wPadLen t) ()) T S
          (firstOddSpec (toDig t)) ∧
        T ≤ c * (rCountLam c' (toDig t) * (size t + t.1 * t.2.1 + 2)) ^ e ∧
        S ≤ c * (size t + t.1 + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', c4, e4, hR⟩ := rCoefW_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', (c4 + 1) + (c4 + 12), e4 + 1, ?_⟩
  intro t hwf h2
  set σ := size t with hσ
  set N := t.1 * t.2.1 with hN
  set Λ := rCountLam c' (toDig t) with hΛ
  set X := σ + N + 2 with hX
  set Z := σ + t.1 + 2 with hZ
  set B0 := c4 * (Λ * X) ^ e4 with hB0
  set Sm := c4 * Z ^ e4 with hSm
  set a : TC := (t, List.replicate (wPadLen t) ()) with ha
  have hnD : nDeg a = N + 1 := rfl
  have hM : ∀ y < nDeg a, (rCoefW c1 cp x0).Runs (a, y) B0 Sm (rCoef (toDig t) y) := by
    intro y hy
    have hy' : y ≤ t.1 * t.2.1 := by
      have : nDeg a = t.1 * t.2.1 + 1 := rfl
      omega
    obtain ⟨T, S, hr, hT, hS⟩ := hR t hwf h2 y hy'
    exact Stepped.Runs.mono hr hT hS
  have hsN : size N ≤ σ := RFirstOddRuns_size_nW t
  have hval : (List.range (nDeg a)).foldl (fun c y => oddStep c y (rCoef (toDig t) y)) none =
      firstOddSpec (toDig t) := RFirstOddRuns_fold_value (toDig t)
  have hc : ∀ k ≤ nDeg a,
      size ((List.range k).foldl (fun c y => oddStep c y (rCoef (toDig t) y)) none) ≤ σ + 1 := by
    intro k hk
    cases h : (List.range k).foldl (fun c y => oddStep c y (rCoef (toDig t) y)) none with
    | none => simp
    | some w =>
      have hw := RFirstOddRuns_fold_bound (fun y => rCoef (toDig t) y) k w h
      have hk2 : k ≤ N + 1 := by rw [← hnD]; exact hk
      have : size w ≤ size N := RFirstOddRuns_size_mono (by omega)
      simp only [size_some]
      omega
  have hr := Stepped.foldRange_runs (N := nDeg) (M := rCoefW c1 cp x0) (g := oddStep)
    (c₀ := fun _ => none) (a := a) (fun _ => B0) (fun y => rCoef (toDig t) y) (σ + 1) Sm hM hc
  rw [hval] at hr
  have hΛ1 : 1 ≤ Λ := RFirstOddRuns_rCountLam_pos _ _
  have hX1 : 1 ≤ X := by omega
  have hY1 : 1 ≤ Λ * X := Nat.mul_pos hΛ1 hX1
  have hNX : nDeg a ≤ Λ * X := by
    have : nDeg a = N + 1 := rfl
    have : X ≤ Λ * X := Nat.le_mul_of_pos_left X hΛ1
    omega
  have hZ1 : 1 ≤ Z := by omega
  refine ⟨_, _, hr, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hp : 1 ≤ (Λ * X) ^ e4 := Nat.one_le_pow _ _ hY1
    have h1 : B0 + 1 ≤ (c4 + 1) * (Λ * X) ^ e4 := by rw [hB0]; nlinarith
    calc nDeg a * (B0 + 1) ≤ (Λ * X) * ((c4 + 1) * (Λ * X) ^ e4) := Nat.mul_le_mul hNX h1
      _ = (c4 + 1) * (Λ * X) ^ (e4 + 1) := by ring
      _ ≤ ((c4 + 1) + (c4 + 12)) * (Λ * X) ^ (e4 + 1) := Nat.mul_le_mul_right _ (by omega)
  · have hsa : size a = σ + size (List.replicate (wPadLen t) ()) := size_prod _
    have hrep := RFirstOddRuns_rep_size (wPadLen t)
    have hwp : wPadLen t = 2 * t.1 + 2 := rfl
    have hsNd : size (nDeg a) ≤ σ + 1 := by
      have : nDeg a = N + 1 := rfl
      rw [this]; have := RFirstOddRuns_size_succ N; omega
    have hZe : Z ^ e4 ≤ Z ^ (e4 + 1) := Nat.pow_le_pow_right hZ1 (by omega)
    have hZp : Z ≤ Z ^ (e4 + 1) := by
      calc Z = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ (e4 + 1) := Nat.pow_le_pow_right hZ1 (by omega)
    have h3 : c4 * Z ^ e4 ≤ c4 * Z ^ (e4 + 1) := Nat.mul_le_mul_left _ hZe
    have hbound : size a + size (nDeg a) + (σ + 1 + Sm) + 1 ≤ 12 * Z + c4 * Z ^ (e4 + 1) := by
      rw [hSm]; omega
    calc size a + size (nDeg a) + (σ + 1 + Sm) + 1 ≤ 12 * Z + c4 * Z ^ (e4 + 1) := hbound
      _ ≤ (c4 + 12) * Z ^ (e4 + 1) := by nlinarith
      _ ≤ ((c4 + 1) + (c4 + 12)) * Z ^ (e4 + 1) := Nat.mul_le_mul_right _ (by omega)

end RingCSP.TspRand
