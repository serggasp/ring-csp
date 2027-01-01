module

public import RingCSP.Main.Sparsify

@[expose] public section

namespace RingCSP.Main

open Groundwork Groundwork.Sparsify CountKSat UniformInK RingCSP.Front

private theorem spStack_list_le {α : Type} [HasSize α] (l : List α) (C : ℕ)
    (h : ∀ x ∈ l, size x + 1 ≤ C) : size l ≤ l.length * C + 1 := by
  induction l with
  | nil => simp [size]
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    change ((a :: t).map fun x => size x + 1).sum + 1 ≤ _
    change (t.map fun x => size x + 1).sum + 1 ≤ _ at h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem spStack_size_tau (s : ℕ) : size (PaddedDescent.tauOf s) = 4 * s + 19 := by
  show Nat.size _ + 1 = _
  rw [PaddedDescent.tauOf, Nat.size_pow]

private theorem spStack_size_rep (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  show ((List.replicate n ()).map fun x => size x + 1).sum + 1 = _
  simp [size]; ring

private theorem spStack_size_clause (n : ℕ) (C : PCl) (h : ∀ l ∈ C, l.1 < n) :
    size C ≤ C.length * (n + 3) + 1 := by
  apply spStack_list_le
  intro l hl
  have h1 : Nat.size l.1 ≤ n :=
    Nat.size_le.2 (lt_of_lt_of_le (h l hl) (Nat.lt_two_pow_self).le)
  show (Nat.size l.1 + 1) + 1 + 1 ≤ n + 3
  omega

private theorem spStack_size_fml (n w : ℕ) (F : PFml)
    (h : ∀ C ∈ F, C.length ≤ w ∧ ∀ l ∈ C, l.1 < n) :
    size F ≤ F.length * (w * (n + 3) + 2) + 1 := by
  apply spStack_list_le
  intro C hC
  have h1 := spStack_size_clause n C (h C hC).2
  have h2 := Nat.mul_le_mul_right (n + 3) (h C hC).1
  omega

private theorem spStack_size_node (s n : ℕ) (x : CNode) :
    size (((PaddedDescent.tauOf s, List.replicate n ()), x) : SNode) =
      4 * s + 19 + (2 * n + 1) + size x.1 + size x.2 := by
  show size (PaddedDescent.tauOf s) + size (List.replicate n ()) + (size x.1 + size x.2) = _
  rw [spStack_size_tau, spStack_size_rep]; ring

private theorem spStack_arith_node (k s n m P : ℕ) (hk : 1 ≤ k) (hP : 2 ≤ P) :
    4 * s + 19 + (2 * n + 1) + (m * P * (k * (n + 3) + 2) + 1) + (2 * n * (2 * (n + 3) + 2) + 1)
      + 1 ≤ 2 * P * (k + 2) * (m + n + s + 3) ^ 2 := by
  have hK : 6 ≤ P * (k + 2) := by nlinarith
  have hA : m * P * (k * (n + 3) + 2) ≤ P * (k + 2) * (m * (m + n + s + 3)) := by
    have : k * (n + 3) + 2 ≤ (k + 2) * (m + n + s + 3) := by nlinarith
    calc m * P * (k * (n + 3) + 2) ≤ m * P * ((k + 2) * (m + n + s + 3)) :=
          Nat.mul_le_mul_left _ this
      _ = P * (k + 2) * (m * (m + n + s + 3)) := by ring
  have hB : 4 * s + 19 + (2 * n + 1) + 1 + (2 * n * (2 * (n + 3) + 2) + 1) + 1
      ≤ P * (k + 2) * ((m + n + s + 3) * (m + n + s + 3)) := by
    have : 4 * s + 19 + (2 * n + 1) + 1 + (2 * n * (2 * (n + 3) + 2) + 1) + 1
        ≤ 6 * ((m + n + s + 3) * (m + n + s + 3)) := by nlinarith
    exact this.trans (Nat.mul_le_mul_right _ hK)
  have hC : P * (k + 2) * (m * (m + n + s + 3)) + P * (k + 2) * ((m + n + s + 3) * (m + n + s + 3))
      ≤ 2 * P * (k + 2) * (m + n + s + 3) ^ 2 := by
    have : m * (m + n + s + 3) ≤ (m + n + s + 3) * (m + n + s + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_le_mul_left (P * (k + 2)) this
    nlinarith
  omega

/-- **K01b.** Every stack of the walk has size at most `stackSz`. -/
theorem spStack_size (k s n : ℕ) (hk : 1 ≤ k) (hs : s0U k ≤ s) (ψ : RCNF)
    (hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) (i : ℕ) :
    size ((round (spStep k))^[i] ([spRoot (spIn s n ψ)], [])).1 ≤ stackSz k s n ψ.length := by
  obtain ⟨-, h2⟩ := stParU k s hk
  obtain ⟨hτ1, hτ2⟩ := h2 hs
  obtain ⟨-, -, -, hst⟩ := stTreeU stIfaceU k (PaddedDescent.tauOf s) n hk hτ1 hτ2 ψ hψ
  obtain ⟨hlen, hnodes⟩ := hst i
  have hr := round_spStep_iterate k i (spIn s n ψ).1 [rootC (List.replicate n (), ψ)] []
  have e : ((round (spStep k))^[i] ([spRoot (spIn s n ψ)], [])).1 =
      List.map (Prod.mk (spIn s n ψ).1)
        ((round (stepC (thetaU (PaddedDescent.tauOf s)) k))^[i]
          ([rootC (List.replicate n (), ψ)], [])).1 := by
    exact congrArg Prod.fst hr
  rw [e]
  have hP : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  refine (spStack_list_le _ (2 ^ (k + 1) * (k + 2) * (ψ.length + n + s + 3) ^ 2) ?_).trans ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a, b, c, d⟩ := hnodes x hx
    have h1 := spStack_size_fml n k x.1 c
    have h2 := spStack_size_fml n 2 x.2 d
    have e2 := spStack_size_node s n x
    have h3 : x.1.length * (k * (n + 3) + 2) ≤ ψ.length * 2 ^ k * (k * (n + 3) + 2) :=
      Nat.mul_le_mul_right _ a
    have h4 : x.2.length * (2 * (n + 3) + 2) ≤ 2 * n * (2 * (n + 3) + 2) :=
      Nat.mul_le_mul_right _ b
    have := spStack_arith_node k s n ψ.length (2 ^ k) hk hP
    rw [pow_succ]
    simp only [spIn] at e2 ⊢
    rw [e2]
    have e3 : 2 ^ k * 2 = 2 * 2 ^ k := by ring
    rw [e3]
    omega
  · rw [List.length_map]
    rw [Leaves.bsumU_tauOf] at hlen
    unfold stackSz
    have := Nat.mul_le_mul_right (2 ^ (k + 1) * (k + 2) * (ψ.length + n + s + 3) ^ 2) hlen
    omega

/-- **K01b.** Every leaf of the walk has size at most `stackSz`. -/
theorem spLeaf_size (k s n : ℕ) (hk : 1 ≤ k) (hs : s0U k ≤ s) (ψ : RCNF)
    (hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) :
    ∀ y ∈ spLeaves k s n ψ, size y ≤ stackSz k s n ψ.length := by
  intro y hy
  obtain ⟨hc, h2⟩ := stParU k s hk
  obtain ⟨hτ1, hτ2⟩ := h2 hs
  obtain ⟨-, hlv, -, -⟩ := stTreeU stIfaceU k (PaddedDescent.tauOf s) n hk hτ1 hτ2 ψ hψ
  unfold spLeaves at hy
  rw [leaves_spStep] at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨-, hlf, hx1, -, hx2⟩ := hlv x hx
  have h1 := spStack_size_fml n (k + 1) x.1 (fun C hC =>
    ⟨((hx1 C hC).2.1).trans (Nat.le_succ k), (hx1 C hC).2.2⟩)
  have h2 := spStack_size_fml n (k + 1) x.2 (fun C hC => by
    refine ⟨?_, (hx2 C hC).2⟩
    rcases (hx2 C hC).1 with ht | ⟨l, rfl⟩
    · simp only [taut, List.mem_map, List.mem_range] at ht
      obtain ⟨j, -, rfl⟩ := ht
      simp; omega
    · simp)
  have e2 := spStack_size_node s n x
  show size (((PaddedDescent.tauOf s, List.replicate n ()), x) : SNode) ≤ _
  rw [e2]
  have hL : x.1.length + x.2.length ≤ 2 ^ betaU k s * n := by
    have : (leafF x).length = x.2.length + x.1.length := by simp [leafF]
    have h5 := Nat.mul_le_mul_right n hc
    omega
  have hP : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set G := 2 ^ betaU k s
  set P := 2 ^ k
  set N := ψ.length + n + s + 3
  set Q := (k + 1) * (n + 3) + 2
  have hK : 2 ^ (k + 1) * (k + 2) * N ^ 2 = 2 * P * (k + 2) * (N * N) := by
    rw [pow_succ]; ring
  have hQ : Q ≤ 2 * P * (k + 2) * (N * N) := by
    have hQ1 : Q ≤ (k + 2) * N := by simp only [Q, N]; nlinarith
    have hN : 1 ≤ 2 * P * N := by simp only [N]; nlinarith
    calc Q ≤ (k + 2) * N * 1 := by simpa using hQ1
      _ ≤ (k + 2) * N * (2 * P * N) := Nat.mul_le_mul_left _ hN
      _ = 2 * P * (k + 2) * (N * N) := by ring
  have hR : 4 * s + 19 + (2 * n + 1) + 2 ≤ 2 * P * (k + 2) * (N * N) := by
    have : 4 * s + 19 + (2 * n + 1) + 2 ≤ 12 * (N * N) := by simp only [N]; nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (by nlinarith))
  have hm := Nat.mul_le_mul_right Q hL
  have hm2 := Nat.mul_le_mul_left (G * n) hQ
  unfold stackSz
  rw [hK]
  have e4 : (G * n + 1) * (2 * P * (k + 2) * (N * N)) =
      G * n * (2 * P * (k + 2) * (N * N)) + 2 * P * (k + 2) * (N * N) := by ring
  rw [e4]
  have e5 : (x.1.length + x.2.length) * Q = x.1.length * Q + x.2.length * Q := by ring
  omega

end RingCSP.Main
