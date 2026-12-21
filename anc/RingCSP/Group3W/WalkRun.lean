module

public import RingCSP.Group3W.LeafRun
public import RingCSP.Group3W.WWalk
public import RingCSP.Main.MainRun

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Main UniformInK

/-- An element of a list is at most its `foldr max 0`. -/
private theorem WalkRun_le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The arithmetic bound on `stackSz`. -/
private theorem WalkRun_stack_arith (P γ n m s e : ℕ) (hγ : 1 ≤ γ) (hn : n ≤ e) (hm : m ≤ e) :
    (γ * n + 1) * (P * (m + n + s + 3) ^ 2) + 1 ≤ (4 * P + 1) * (e + γ + s + 2) ^ 4 := by
  set X := e + γ + s + 2 with hX
  have hX1 : 1 ≤ X := by omega
  have h1 : γ * n + 1 ≤ X ^ 2 := by
    have : γ * n + 1 ≤ γ * (n + 1) := by nlinarith
    have h2 : γ * (n + 1) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    rw [sq]; omega
  have h2 : (m + n + s + 3) ^ 2 ≤ 4 * X ^ 2 := by
    have : m + n + s + 3 ≤ 2 * X := by omega
    calc (m + n + s + 3) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 4 * X ^ 2 := by ring
  have h3 : (γ * n + 1) * (P * (m + n + s + 3) ^ 2) ≤ X ^ 2 * (P * (4 * X ^ 2)) :=
    Nat.mul_le_mul h1 (Nat.mul_le_mul le_rfl h2)
  have h4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have h5 : X ^ 2 * (P * (4 * X ^ 2)) = 4 * P * X ^ 4 := by ring
  nlinarith

/-- Final arithmetic for the weighted walk. -/
private theorem WalkRun_size_arith (K c₁ d₁ Y Sx B st sX : ℕ) (hY : 2 ≤ Y)
    (hst : st ≤ K * Y ^ 4) (hsX : sX ≤ Y) (hB : B ≤ Y) (hSx : Sx = st * (sX + 2)) :
    Sx + (B + 1 + (c₁ * (st + sX + 2) ^ d₁ + 1)) + 1 + 1 ≤
      (2 * K + 8 + c₁ * (K + 2) ^ d₁) * Y ^ (4 * d₁ + 5) := by
  have hY1 : 1 ≤ Y := by omega
  have hp5 : Y ^ 5 ≤ Y ^ (4 * d₁ + 5) := Nat.pow_le_pow_right hY1 (by omega)
  have hp1 : Y ≤ Y ^ (4 * d₁ + 5) := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := Nat.pow_le_pow_right hY1 (by omega)
  have hp0 : 1 ≤ Y ^ (4 * d₁ + 5) := Nat.one_le_pow _ _ hY1
  have hpd : Y ^ (4 * d₁) ≤ Y ^ (4 * d₁ + 5) := Nat.pow_le_pow_right hY1 (by omega)
  have h4 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY1
  have hY4 : Y ≤ Y ^ 4 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ _ := Nat.pow_le_pow_right hY1 (by omega)
  have hst2 : st + sX + 2 ≤ (K + 2) * Y ^ 4 := by nlinarith
  have hSm : c₁ * (st + sX + 2) ^ d₁ ≤ c₁ * (K + 2) ^ d₁ * Y ^ (4 * d₁ + 5) := by
    calc c₁ * (st + sX + 2) ^ d₁ ≤ c₁ * ((K + 2) * Y ^ 4) ^ d₁ :=
          Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hst2 _)
      _ = c₁ * (K + 2) ^ d₁ * Y ^ (4 * d₁) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul le_rfl hpd
  have hSx2 : Sx ≤ 2 * K * Y ^ 5 := by
    rw [hSx]
    calc st * (sX + 2) ≤ (K * Y ^ 4) * (2 * Y) := Nat.mul_le_mul hst (by omega)
      _ = 2 * K * Y ^ 5 := by ring
  have : 2 * K * Y ^ 5 ≤ 2 * K * Y ^ (4 * d₁ + 5) := Nat.mul_le_mul le_rfl hp5
  nlinarith

/-- **The weighted walk** sums the leaf values (residues modulo `X.2`). -/
theorem wWalk_runs (k : ℕ) (hk : 1 ≤ k) : ∃ c d : ℕ, ∀ (s n : ℕ) (ψ : RCNF) (X : WX),
    s0U k ≤ s → (∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) → 0 < X.2 →
    (wWalk k).Runs (spIn s n ψ, X) (walkTW k s n ψ X.1)
      (c * (n + ψ.length + size X + 2 ^ betaU k s + s + 2) ^ d)
      (((spLeaves k s n ψ).map fun y => ((cgZ (wLeafH k (leafG y) X.1) : ZMod X.2).val)).sum) := by
  obtain ⟨c₁, d₁, hL⟩ := wLeafT_runs k
  set K := 4 * (2 ^ (k + 1) * (k + 2)) + 1 with hK
  refine ⟨2 * K + 8 + c₁ * (K + 2) ^ d₁, 4 * d₁ + 5, ?_⟩
  intro s n ψ X hs hψ hX0
  have : NeZero X.2 := ⟨by omega⟩
  obtain ⟨hlen, hspec, -⟩ := spLeaves_spec k s n hk hs ψ hψ
  obtain ⟨hmem, hsz⟩ := wLeaf_mem k s n hk hs ψ hψ X
  set Y := n + ψ.length + size X + 2 ^ betaU k s + s + 2 with hY
  have hp1 : 1 ≤ 2 ^ betaU k s := Nat.one_le_two_pow
  have hY2 : 2 ≤ Y := le_trans (by norm_num) (Nat.le_add_left 2 _)
  have hstack : stackSz k s n ψ.length ≤ K * Y ^ 4 := by
    unfold stackSz
    have := WalkRun_stack_arith (2 ^ (k + 1) * (k + 2)) (2 ^ betaU k s) n ψ.length s
      (n + ψ.length) Nat.one_le_two_pow (by omega) (by omega)
    have h2 : (n + ψ.length + 2 ^ betaU k s + s + 2) ≤ Y := by omega
    refine this.trans ?_
    rw [hK]
    exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) _)
  have hbase : (n + ψ.length + 2 ^ betaU k s + s + 2) ≤ Y := by omega
  have hdd : ∀ x ∈ Groundwork.Sparsify.leaves (wStep k) (bsumU (PaddedDescent.tauOf s) k * n)
      (wRoot (spIn s n ψ, X)), wStep k x = none := by
    rw [hmem]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := (hspec y hy).1
    simp [wStep, this]
  have hrun := CountKSat.walkSum_runs (wStep k) (root := wRoot) (T := wLeafT k)
    (bsumU (PaddedDescent.tauOf s) k * n) (spIn s n ψ, X) hdd
    (fun y => ((cgZ (wLeafH k (leafG y.1) X.1) : ZMod X.2).val))
    (tLeafW k s n ψ X.1) (c₁ * (stackSz k s n ψ.length + size X + 2) ^ d₁)
    (stackSz k s n ψ.length * (size X + 2)) (size X + n + 2)
    (by
      rw [hmem]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have h := hL (y, X) hX0
      refine h.mono ?_ ?_
      · have := WalkRun_le_foldr_max (List.mem_map_of_mem
          (f := fun y => 2 * RingCSP.Alg.tsz (RingCSP.Alg.leafRoot (wLeafH k (leafG y) X.1))) hy)
        unfold tLeafW
        exact this
      · have := hsz y hy
        exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) _))
    (fun i => wStack_size k s n hk hs ψ hψ X i)
    (by
      rw [hmem, List.map_map]
      have hX2 : X.2 < 2 ^ size X := by
        have := Nat.lt_size_self X.2
        have h2 : size X = size X.1 + size X.2 := rfl
        have h3 : size X.2 = X.2.size + 1 := rfl
        calc X.2 < 2 ^ X.2.size := this
          _ ≤ 2 ^ size X := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hv : ∀ y ∈ spLeaves k s n ψ, ((fun y : SNode => ((cgZ (wLeafH k (leafG y) X.1) : ZMod X.2).val)) y) ≤ 2 ^ size X := by
        intro y _
        exact (((ZMod.val_lt _).trans hX2).le)
      have := List.sum_le_length_nsmul ((spLeaves k s n ψ).map (fun y : SNode => ((cgZ (wLeafH k (leafG y) X.1) : ZMod X.2).val))) (2 ^ size X)
        (by
          intro v hv'
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv'
          exact hv y hy)
      rw [List.length_map, smul_eq_mul] at this
      have h1 : (spLeaves k s n ψ).length ≤ 2 ^ (n + 1) :=
        hlen.trans (Nat.pow_le_pow_right (by norm_num) (by have := Nat.div_le_self n (2 ^ s); omega))
      have h2 : (spLeaves k s n ψ).length * 2 ^ size X ≤ 2 ^ (n + 1) * 2 ^ size X :=
        Nat.mul_le_mul h1 le_rfl
      have h3 : 2 ^ (n + 1) * 2 ^ size X < 2 ^ (size X + n + 2) := by
        rw [← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      change ((spLeaves k s n ψ).map (fun y : SNode => ((cgZ (wLeafH k (leafG y) X.1) : ZMod X.2).val))).sum < _
      omega)
  rw [hmem, List.map_map, List.length_map] at hrun
  unfold walkTW
  refine hrun.mono le_rfl ?_
  have := WalkRun_size_arith K c₁ d₁ Y (stackSz k s n ψ.length * (size X + 2)) (size X + n + 2)
    (stackSz k s n ψ.length) (size X) hY2 hstack (by omega) (by omega) rfl
  refine le_trans (by omega) this

end RingCSP.Group3W
