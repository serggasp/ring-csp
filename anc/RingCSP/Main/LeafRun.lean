module

public import RingCSP.Main.MainDefs
public import RingCSP.Alg.LeafMachine
public import RingCSP.Front.Compress
public import RingCSP.Front.Count

@[expose] public section

namespace RingCSP.Main

open Groundwork RingCSP.Front

private theorem leafRun_size_nil {α : Type} [HasSize α] : size ([] : List α) = 1 := rfl

private theorem leafRun_size_cons {α : Type} [HasSize α] (a : α) (l : List α) :
    size (a :: l) = size a + 1 + size l := by
  show ((a :: l).map fun x => size x + 1).sum + 1 = size a + 1 + ((l.map fun x => size x + 1).sum + 1)
  simp only [List.map_cons, List.sum_cons]
  omega

private theorem leafRun_size_append {α : Type} [HasSize α] (l₁ l₂ : List α) :
    size (l₁ ++ l₂) + 1 = size l₁ + size l₂ := by
  induction l₁ with
  | nil => rw [List.nil_append, leafRun_size_nil]; omega
  | cons a l ih => rw [List.cons_append, leafRun_size_cons, leafRun_size_cons]; omega

private theorem leafRun_size_sublist {α : Type} [HasSize α] {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    size l₁ ≤ size l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [leafRun_size_cons]; omega
  | cons_cons a _ ih => rw [leafRun_size_cons, leafRun_size_cons]; omega

private theorem leafRun_size_map {α β : Type} [HasSize α] [HasSize β] (f : α → β) (K : ℕ)
    (hK : 1 ≤ K) (l : List α) (h : ∀ x ∈ l, size (f x) ≤ K * size x) :
    size (l.map f) ≤ K * size l := by
  induction l with
  | nil => rw [List.map_nil, leafRun_size_nil, leafRun_size_nil, mul_one]; exact hK
  | cons a l ih =>
    rw [List.map_cons, leafRun_size_cons, leafRun_size_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    nlinarith

private theorem leafRun_size_unit (u : List Unit) : size u = 2 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons a l ih => rw [leafRun_size_cons, ih]; simp [size]; omega

private theorem leafRun_size_nat_le {v m : ℕ} (h : v ≤ 2 ^ m) : size v ≤ m + 2 := by
  show v.size + 1 ≤ m + 2
  have : v.size ≤ m + 1 := Nat.size_le.2 (by
    have : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega)
  omega

/-- `size G ≤ size y`. -/
private theorem leafRun_size_leafG (y : SNode) : size (leafG y) ≤ size y := by
  obtain ⟨⟨τ, u⟩, A, B⟩ := y
  show size (CountKSatRate.sideU B ++ A) ≤ size τ + size u + (size A + size B)
  have h1 := leafRun_size_append (CountKSatRate.sideU B) A
  have h2 : size (CountKSatRate.sideU B) ≤ size B :=
    leafRun_size_sublist ((List.dedup_sublist _).trans List.filter_sublist)
  omega

/-- `size G' ≤ (n' + 2) · size G`. -/
private theorem leafRun_size_compress (G : RCNF) :
    size G.compress ≤ (G.occ.length + 2) * size G := by
  unfold RCNF.compress
  apply leafRun_size_map _ _ (by omega)
  intro cl hcl
  apply leafRun_size_map _ _ (by omega)
  intro l hl
  have hm : l.1 ∈ G.occ := (RCNF.mem_occ G _).2 ⟨cl, hcl, l, hl, rfl⟩
  have hlt : G.occ.idxOf l.1 < G.occ.length := List.idxOf_lt_length_of_mem hm
  have hs : size (G.occ.idxOf l.1) ≤ G.occ.length + 1 := by
    show (G.occ.idxOf l.1).size + 1 ≤ _
    have : (G.occ.idxOf l.1).size ≤ G.occ.length :=
      Nat.size_le.2 (lt_of_lt_of_le hlt (Nat.lt_two_pow_self).le)
    omega
  have hl1 : 1 ≤ size l := by show 1 ≤ size l.1 + size l.2; show 1 ≤ l.1.size + 1 + 1; omega
  show size (G.occ.idxOf l.1) + 1 ≤ _
  nlinarith

/-- **K02a.** The leaf sub-machine returns the exact count of the leaf formula. -/
theorem leafT_runs : ∃ c d : ℕ, ∀ (y : SNode) (n : ℕ), y.1.2.length = n → (leafG y).WF n →
    leafT.Runs y (2 * RingCSP.Alg.tsz (RingCSP.Alg.leafRoot (leafC y)) + 2)
      (c * (size y + 2) ^ d) ((leafG y).numSat n) := by
  obtain ⟨c₀, d₀, hM⟩ := RingCSP.Alg.leafM_runs
  refine ⟨c₀ + 4, 2 * d₀ + 1, fun y n hn hwf => ?_⟩
  set G := leafG y with hG
  set n' := G.occ.length with hn'
  have hcomp : leafC y = G.compress := rfl
  have h1 := hM n' G.compress (RCNF.compress_WF G) (RCNF.compress_covers G)
  have h1' : (Stepped.mapIn leafIn RingCSP.Alg.leafM).Runs y (2 * RingCSP.Alg.tsz (RingCSP.Alg.leafRoot (leafC y)))
      (c₀ * (size G.compress + n' + 2) ^ d₀) (G.compress.numSat n') :=
    Stepped.mapIn_runs (f := leafIn) h1
  have h2 := Stepped.ofFun_runs leafOut (y, G.compress.numSat n')
  have hout : leafOut (y, G.compress.numSat n') = G.numSat n := by
    rw [RCNF.numSat_compress n G hwf]
    show 2 ^ (y.1.2.length - n') * _ = _
    rw [hn]
  rw [hout] at h2
  have h3 := Stepped.bind_runs h1' h2
  refine h3.mono (by omega) ?_
  -- size bounds
  set X := size y with hX
  have hnX : n ≤ X := by
    have : size y.1.2 ≤ X := by
      obtain ⟨⟨τ, u⟩, A, B⟩ := y
      show size u ≤ size τ + size u + (size A + size B)
      omega
    rw [leafRun_size_unit, hn] at this
    omega
  have hn'n : n' ≤ n := RCNF.occ_length_le n G hwf
  have hGX : size G ≤ X := leafRun_size_leafG y
  have hG' : size G.compress ≤ (n' + 2) * size G := leafRun_size_compress G
  have hv : size (G.compress.numSat n') ≤ n' + 2 := leafRun_size_nat_le (numSat_le _ _)
  have ho : size (G.numSat n) ≤ n + 2 := leafRun_size_nat_le (numSat_le _ _)
  have hyv : size (y, G.compress.numSat n') = X + size (G.compress.numSat n') := rfl
  have hA : size G.compress + n' + 2 ≤ (X + 2) ^ 2 := by
    have : size G.compress ≤ (X + 2) * X :=
      hG'.trans (Nat.mul_le_mul (by omega) hGX)
    nlinarith
  have hB : c₀ * (size G.compress + n' + 2) ^ d₀ ≤ c₀ * (X + 2) ^ (2 * d₀ + 1) := by
    apply Nat.mul_le_mul_left
    calc (size G.compress + n' + 2) ^ d₀ ≤ ((X + 2) ^ 2) ^ d₀ := Nat.pow_le_pow_left hA _
      _ = (X + 2) ^ (2 * d₀) := by rw [← pow_mul]
      _ ≤ (X + 2) ^ (2 * d₀ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hC : X + 2 ≤ (X + 2) ^ (2 * d₀ + 1) := by
    calc X + 2 = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hyv]
  have : max (X + c₀ * (size G.compress + n' + 2) ^ d₀)
      (max (X + size (G.compress.numSat n')) (size (G.numSat n)) + 1) + 1 ≤
      X + c₀ * (size G.compress + n' + 2) ^ d₀ + X + n + 4 := by
    omega
  refine this.trans ?_
  rw [Nat.add_mul]
  nlinarith

end RingCSP.Main
