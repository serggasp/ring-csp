module

public import RingCSP.Group3W.OSize
public import RingCSP.Group3W.OLeafRun
public import CountKSat.Walk

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.Sparsify RingCSP.Front RingCSP.Main UniformInK

/-- An element of a list is at most its `foldr max 0`. -/
private theorem OWalkRun_le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem OWalkRun_size_unit (u : List Unit) : size u = 2 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons a l ih =>
    have : size (a :: l) = size l + 2 := by
      show ((a :: l).map fun x => size x + 1).sum + 1 = (l.map fun x => size x + 1).sum + 1 + 2
      simp only [List.map_cons, List.sum_cons]
      show 1 + 1 + _ + 1 = _
      omega
    rw [this, ih]; simp; omega

/-- Final arithmetic. -/
private theorem OWalkRun_arith (c₁ d₁ Y Sx B sb : ℕ) (hY : 1 ≤ Y)
    (hSx : Sx ≤ 8 * Y ^ 3) (hB : B ≤ 9 * Y) (hsb : sb ≤ 9 * Y ^ 2) :
    Sx + (B + 1 + (c₁ * sb ^ d₁ + 1)) + 1 ≤ (20 + c₁ * 9 ^ d₁) * Y ^ (2 * d₁ + 3) := by
  have hp3 : Y ^ 3 ≤ Y ^ (2 * d₁ + 3) := Nat.pow_le_pow_right hY (by omega)
  have hp1 : Y ≤ Y ^ (2 * d₁ + 3) := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := Nat.pow_le_pow_right hY (by omega)
  have hp0 : 1 ≤ Y ^ (2 * d₁ + 3) := Nat.one_le_pow _ _ hY
  have hpd : Y ^ (2 * d₁) ≤ Y ^ (2 * d₁ + 3) := Nat.pow_le_pow_right hY (by omega)
  have hSm : c₁ * sb ^ d₁ ≤ c₁ * 9 ^ d₁ * Y ^ (2 * d₁ + 3) := by
    calc c₁ * sb ^ d₁ ≤ c₁ * (9 * Y ^ 2) ^ d₁ :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hsb _)
      _ = c₁ * 9 ^ d₁ * Y ^ (2 * d₁) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul le_rfl hpd
  nlinarith

/-- **The outer walk** returns the sum of the outer leaf values within `walkTO` steps and
polynomial space. -/
theorem oWalk_runs (k' : ℕ) (hk : 1 ≤ k') : ∃ c d : ℕ, ∀ (s n : ℕ) (F Ct : RCNF) (M : ℕ),
    s0U k' ≤ s → (∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) → 0 < M →
    (oWalk k' s).Runs (F, (List.replicate (n + 1) (), (Ct, M))) (walkTO k' s n F Ct)
      (c * (n + F.length + size F + size (Ct, M) + 2 ^ betaU k' s + s + 2) ^ d)
      (((oLeaves k' n F).map fun y =>
        oLeafV k' s (y, (List.replicate (n + 1) (), (Ct, M)))).sum) := by
  obtain ⟨c₁, d₁, hL⟩ := oLeafT_runs k' hk
  refine ⟨20 + c₁ * 9 ^ d₁, 2 * d₁ + 3, ?_⟩
  intro s n F Ct M hs hF hM
  set X : OX := (List.replicate (n + 1) (), (Ct, M)) with hXdef
  set m := (F.filter fun cl => decide (k' < cl.length)).length with hm
  set D := m + n / k' with hD
  set S := size F with hS
  set β := 2 ^ betaU k' s with hβ
  have hβ1 : 1 ≤ β := Nat.one_le_two_pow
  have hsX : size X = 2 * (n + 1) + 1 + size (Ct, M) := by
    show size (List.replicate (n + 1) ()) + size (Ct, M) = _
    rw [OWalkRun_size_unit, List.length_replicate]
  have hmF : m ≤ F.length := List.length_filter_le _ _
  obtain ⟨hlen, hnone, hinv⟩ := oLeaves_spec k' n hk F hF
  have hmem : Groundwork.Sparsify.leaves (oStep k') D (oRoot k' (F, X)) =
      (oLeaves k' n F).map fun z => (z, X) := leaves_oStep k' D _ X
  have hdd : ∀ x ∈ Groundwork.Sparsify.leaves (oStep k') D (oRoot k' (F, X)), oStep k' x = none := by
    rw [hmem]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simp [oStep, hnone y hy]
  set Sm := c₁ * (n + 1 + (n + F.length) + 3 * (S + n + 2) ^ 2 + size X + β + s + 2) ^ d₁ with hSm
  set Sx := (F.length + n + 2) * (3 * (S + n + 2) ^ 2 + size X + 2) with hSx
  set B := size X + D + n + 4 with hB
  have hMlt : M < 2 ^ size X := by
    have := Nat.lt_size_self M
    have h2 : size (Ct, M) = size Ct + size M := rfl
    have h3 : size M = M.size + 1 := rfl
    calc M < 2 ^ M.size := this
      _ ≤ 2 ^ size X := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hv : ∀ y ∈ oLeaves k' n F, oLeafV k' s (y, X) ≤ 2 ^ (n + 2) * 2 ^ size X := by
    intro y hy
    unfold oLeafV
    split_ifs with he
    · exact Nat.zero_le _
    · have hok := (oLeafF_ok k' n hk F hF y hy).2.1
      have hψ : ∀ cl ∈ oLeafF (y, X).1, cl ≠ [] ∧ cl.length ≤ k' ∧ ∀ l ∈ cl, l.1 < (y, X).2.1.length := by
        intro cl hcl
        refine ⟨?_, (hok cl hcl).1, ?_⟩
        · intro h0
          apply he
          exact List.any_eq_true.2 ⟨cl, hcl, by simp [h0]⟩
        · intro l hl
          have := (hok cl hcl).2 l hl
          simp [hXdef]; omega
      have hsl := (spLeaves_spec k' s _ hk hs _ hψ).1
      have hl2 : (spLeaves k' s (y, X).2.1.length (oLeafF (y, X).1)).length ≤ 2 ^ (n + 2) := by
        refine hsl.trans (Nat.pow_le_pow_right (by norm_num) ?_)
        have : (y, X).2.1.length = n + 1 := by simp [hXdef]
        rw [this]
        have := Nat.div_le_self (n + 1) (2 ^ s)
        omega
      have hs' := List.sum_le_length_nsmul ((spLeaves k' s (y, X).2.1.length (oLeafF (y, X).1)).map fun z =>
          ((cgZ (wLeafH k' (leafG z) (y, X).2.2.1) : ZMod (y, X).2.2.2).val)) (2 ^ size X)
        (by
          intro v hv'
          obtain ⟨z, -, rfl⟩ := List.mem_map.1 hv'
          have : NeZero (y, X).2.2.2 := ⟨by simp [hXdef]; omega⟩
          exact ((ZMod.val_lt _).trans (by simpa [hXdef] using hMlt)).le)
      rw [List.length_map, smul_eq_mul] at hs'
      exact hs'.trans (Nat.mul_le_mul hl2 le_rfl)
  have hlenD : (oLeaves k' n F).length ≤ 2 ^ D := by
    refine hlen.trans ?_
    rw [← Nat.sum_range_choose D]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have hrun := CountKSat.walkSum_runs (oStep k') (root := oRoot k') (T := oLeafT k' s)
    D (F, X) hdd (oLeafV k' s) (tLeafO k' s n F Ct) Sm Sx B
    (by
      rw [hmem]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, hok, hlF⟩ := oLeafF_ok k' n hk F hF y hy
      have hψ : ∀ cl ∈ oLeafF (y, X).1, cl.length ≤ k' ∧ ∀ l ∈ cl, l.1 < (y, X).2.1.length := by
        intro cl hcl
        refine ⟨(hok cl hcl).1, fun l hl => ?_⟩
        have := (hok cl hcl).2 l hl
        simp [hXdef]; omega
      have h := hL s (y, X) hs hψ (by simpa [hXdef] using hM)
      have hl1 : (y, X).2.1.length = n + 1 := by simp [hXdef]
      rw [hl1] at h
      refine h.mono ?_ ?_
      · exact OWalkRun_le_foldr_max (List.mem_map_of_mem
          (f := fun y => if (oLeafF y).any List.isEmpty then 1
            else walkTW k' s (n + 1) (oLeafF y) Ct) hy)
      · obtain ⟨p, t, hpt⟩ := hinv y hy
        have hsy : size y ≤ 3 * (S + n + 2) ^ 2 := oNode_size k' n hk F m y p t hpt
        have : size (y, X) = size y + size X := rfl
        refine Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left ?_ _)
        have : (oLeafF (y, X).1).length ≤ n + F.length := hlF
        omega)
    (fun i => oStack_size k' n hk F hF X i)
    (by
      rw [hmem, List.map_map]
      have hs' := List.sum_le_length_nsmul ((oLeaves k' n F).map (oLeafV k' s ∘ fun z => (z, X)))
        (2 ^ (n + 2) * 2 ^ size X)
        (by
          intro v hv'
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv'
          exact hv y hy)
      rw [List.length_map, smul_eq_mul] at hs'
      have h2 : (oLeaves k' n F).length * (2 ^ (n + 2) * 2 ^ size X) ≤
          2 ^ D * (2 ^ (n + 2) * 2 ^ size X) := Nat.mul_le_mul hlenD le_rfl
      have h3 : 2 ^ D * (2 ^ (n + 2) * 2 ^ size X) < 2 ^ B := by
        rw [← pow_add, ← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega)
  rw [hmem, List.map_map, List.length_map] at hrun
  have hcomp : (oLeafV k' s ∘ fun z => (z, X)) = fun y => oLeafV k' s (y, X) := rfl
  rw [hcomp] at hrun
  unfold walkTO
  refine hrun.mono le_rfl ?_
  clear_value X m D S β Sm Sx B
  subst hS hβ
  set Y := n + F.length + size F + size (Ct, M) + 2 ^ betaU k' s + s + 2 with hY
  have hY1 : 1 ≤ Y := by omega
  have hsXY : size X ≤ 3 * Y := by omega
  have hSnY : size F + n + 2 ≤ Y := by omega
  have hsq : (size F + n + 2) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hSnY 2
  have hYY : Y ≤ Y ^ 2 := by nlinarith
  have hSxY : Sx ≤ 8 * Y ^ 3 := by
    have h1 : F.length + n + 2 ≤ Y := by omega
    have h2 : 3 * (size F + n + 2) ^ 2 + size X + 2 ≤ 8 * Y ^ 2 := by nlinarith
    rw [hSx]
    calc _ ≤ Y * (8 * Y ^ 2) := Nat.mul_le_mul h1 h2
      _ = 8 * Y ^ 3 := by ring
  have hBY : B ≤ 9 * Y := by
    have : D ≤ F.length + n := by
      have := Nat.div_le_self n k'
      omega
    omega
  have hsb : n + 1 + (n + F.length) + 3 * (size F + n + 2) ^ 2 + size X + 2 ^ betaU k' s + s + 2 ≤ 9 * Y ^ 2 := by
    omega
  have := OWalkRun_arith c₁ d₁ Y Sx B _ hY1 hSxY hBY hsb
  rw [hSm]
  exact this

end RingCSP.Group3W
