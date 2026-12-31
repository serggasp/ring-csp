/-
Proof of `cor:connected-local`, reduction form (`PaperII.Batch3.CorConnectedLocalR`). Does not
depend on `TandonHyp`.

* `count_eq`: the count is `Φ(s, h, 1)` (the assignments are the sets `U`, the constraints of `𝒞_k`
  multiply to `1[U respects 𝓡]`, and `k_1 = 1` says that `G[U]` is connected).
* `length_le`: `|𝓡| ≤ (k+1) n^k 2^{2^k}` for `𝓡` as in `LocalOk k` and `n ≥ 1`.
* `encLen_le`: the encoding bound.
-/
import PaperII.Proofs.ConnTools

namespace PaperII.Batch3.LocalProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.ConnTools

variable (X : VGraph)

lemma respC_eval (p : Finset (Fin X.n) × Finset (Finset (Fin X.n))) (φ : Fin X.n → Bool) :
    ((Local.respC X p).f fun x => φ x) =
      if (Finset.univ.filter fun v => φ v = true) ∩ p.1 ∈ p.2 then 1 else 0 := by
  unfold Local.respC bcOf
  simp only
  have : (p.1.filter fun v => (if h : v ∈ p.1 then φ v else false) = true) =
      (Finset.univ.filter fun v => φ v = true) ∩ p.1 := by
    ext v; by_cases hv : v ∈ p.1 <;> simp [hv, and_comm]
  rw [this]

lemma U_eq (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))) (φ : Fin X.n → Bool) :
    (Local.data X 𝓡).U φ = boolEquiv X.n φ := rfl

lemma kSel_eq (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))) (φ : Fin X.n → Bool)
    (i : Fin 1) : (Local.data X 𝓡).Dk.D.kSel φ i = kInd X.G (boolEquiv X.n φ : Set (Fin X.n)) := by
  simp only [ComponentRCSPInstance.kSel, Local.data, VGraph.graphData]
  congr 1; ext v; simp [boolEquiv]

lemma weight_eq (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))) (φ : Fin X.n → Bool) :
    (Local.data X 𝓡).Dk.weight φ = if ∀ p ∈ 𝓡, boolEquiv X.n φ ∩ p.1 ∈ p.2 then 1 else 0 := by
  have h1 : (Local.data X 𝓡).Dk.weight φ = (if ∀ c ∈ ([] : List (Clause X.n)), c.holds φ then 1 else 0) *
      1 * ((𝓡.map (Local.respC X)).map fun c => c.f fun x => φ x).prod := rfl
  rw [h1, if_pos (by simp), one_mul, one_mul, List.map_map]
  convert prod_map_eq_ite 𝓡 _ (fun p => boolEquiv X.n φ ∩ p.1 ∈ p.2) (fun p _ => respC_eval X p φ)
  rfl

lemma count_eq (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))) (s h : ℤ) :
    (Local.count X 𝓡 s h : ℚ) = (Local.data X 𝓡).Phi s h (fun _ => 1) := by
  classical
  rw [phi_eq_sum, Local.count, card_filter_eq_sum]
  refine (Equiv.sum_comp (boolEquiv X.n) _).symm.trans ?_
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [U_eq, weight_eq]
  simp only [kSel_eq]
  generalize boolEquiv X.n φ = U
  have hc : (kInd X.G (U : Set (Fin X.n)) : ℤ) = 1 ↔ X.Conn U := by
    rw [VGraph.Conn, ← kInd_eq_one_iff]; omega
  have hF : (Local.data X 𝓡).F = [] := rfl
  simp only [hF, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  by_cases h1 : (U.card : ℤ) = s <;> by_cases h2 : (costOf X.κ U : ℤ) = h <;>
    by_cases h3 : X.Conn U <;> by_cases h4 : ∀ p ∈ 𝓡, U ∩ p.1 ∈ p.2 <;>
    simp [h1, h2, h3, hc, Local.data]

/-- Sets of at most `k` elements of `Fin n`. -/
lemma card_small_le (n k : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter fun R : Finset (Fin n) => R.card ≤ k).card ≤ (k + 1) * n ^ k := by
  have hsub : (Finset.univ.filter fun R : Finset (Fin n) => R.card ≤ k) ⊆
      (Finset.range (k + 1)).biUnion fun j => Finset.powersetCard j Finset.univ := by
    intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨R.card, by omega, Finset.subset_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ j ∈ Finset.range (k + 1), (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card
      ≤ ∑ _j ∈ Finset.range (k + 1), n ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow n j).trans
          (Nat.pow_le_pow_right hn (by simp at hj; omega))
    _ = (k + 1) * n ^ k := by simp

lemma length_le (k : ℕ) (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n))))
    (h𝓡 : Local.LocalOk X k 𝓡) (hn : 1 ≤ X.n) :
    𝓡.length ≤ (k + 1) * X.n ^ k * 2 ^ 2 ^ k := by
  classical
  obtain ⟨hnd, hp⟩ := h𝓡
  rw [← List.toFinset_card_of_nodup hnd]
  let A := Finset.univ.filter fun R : Finset (Fin X.n) => R.card ≤ k
  have hsub : 𝓡.toFinset ⊆ A.biUnion fun R => R.powerset.powerset.image fun 𝒜 => (R, 𝒜) := by
    intro p hp'
    rw [List.mem_toFinset] at hp'
    obtain ⟨h1, h2⟩ := hp p hp'
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
    exact ⟨p.1, by simp [A, h1], p.2, h2, rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ R ∈ A, (R.powerset.powerset.image fun 𝒜 => (R, 𝒜)).card
      ≤ ∑ _R ∈ A, 2 ^ 2 ^ k := by
        refine Finset.sum_le_sum fun R hR => ?_
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_powerset, Finset.card_powerset]
        simp only [A, Finset.mem_filter] at hR
        exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hR.2)
    _ = A.card * 2 ^ 2 ^ k := by simp
    _ ≤ (k + 1) * X.n ^ k * 2 ^ 2 ^ k := Nat.mul_le_mul_right _ (card_small_le X.n k hn)

lemma pw {N a d : ℕ} (hN : 1 ≤ N) (h : a ≤ d) : N ^ a ≤ N ^ d := Nat.pow_le_pow_right hN h

lemma S_eq (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n)))) :
    (Local.data X 𝓡).S = 2 * X.n := by
  simp [VEData.S, ComponentRCSPInstance.S, Local.data, VGraph.graphData, BoolInst.totalWidth,
    ComponentRCSPInstance.n]
  ring

lemma encLen_le (k C : ℕ) (𝓡 : List (Finset (Fin X.n) × Finset (Finset (Fin X.n))))
    (hκ : CostsBounded X.κ X.n C) (h𝓡 : Local.LocalOk X k 𝓡) (hn : 1 ≤ X.n) :
    (Local.data X 𝓡).encLen ≤
      (14 + (k + 1) * 2 ^ 2 ^ k * (2 * k + 3 * 2 ^ k)) * X.n ^ (k + C + 2) := by
  have hlen := length_le X k 𝓡 h𝓡 hn
  have hsz : Nat.size X.n ≤ X.n := size_le_self X.n
  have hck : ((Local.data X 𝓡).Dk.Ck.map boolConsLen).sum ≤
      𝓡.length * (k * (X.n + 1) + 2 ^ k * 3) := by
    show ((𝓡.map (Local.respC X)).map boolConsLen).sum ≤ _
    rw [List.map_map]
    refine sum_map_le _ _ _ fun p hp => ?_
    refine boolConsLen_le _ k 3 ((h𝓡.2 p hp).1) fun x => ?_
    simp only [Local.respC, bcOf]
    exact ratBits_ite01 _
  have hκs : ∑ v, Nat.size (X.κ v) ≤ X.n * X.n ^ C := by
    calc ∑ v, Nat.size (X.κ v) ≤ ∑ _v : Fin X.n, X.n ^ C :=
          Finset.sum_le_sum fun v _ => (size_le_self _).trans (hκ v)
      _ = X.n * X.n ^ C := by simp
  have henc : (Local.data X 𝓡).encLen = (1 + X.n + (X.n + X.n ^ 2 + X.n * (Nat.size X.n + 1))) +
      ((Local.data X 𝓡).Dk.Ck.map boolConsLen).sum + X.n * (Nat.size X.n + 1) + 1 + 0 +
      ∑ v, Nat.size (X.κ v) := by
    simp [VEData.encLen, ComponentRCSPInstanceK.encLen, ComponentRCSPInstance.encLen, Local.data,
      VGraph.graphData]
    rfl
  rw [henc]
  have e1 : X.n ^ 2 ≤ X.n ^ (k + C + 2) := pw hn (by omega)
  have e0 : X.n ≤ X.n ^ (k + C + 2) := by simpa using pw (a := 1) hn (by omega)
  have e2 : X.n * X.n ^ C ≤ X.n ^ (k + C + 2) := by rw [← pow_succ']; exact pw hn (by omega)
  have e3 : X.n * (Nat.size X.n + 1) ≤ 2 * X.n ^ 2 := by
    calc X.n * (Nat.size X.n + 1) ≤ X.n * (2 * X.n) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * X.n ^ 2 := by ring
  have e4 : X.n ^ k * X.n ≤ X.n ^ (k + C + 2) := by rw [← pow_succ]; exact pw hn (by omega)
  have hck' : 𝓡.length * (k * (X.n + 1) + 2 ^ k * 3) ≤
      (k + 1) * 2 ^ 2 ^ k * (2 * k + 3 * 2 ^ k) * X.n ^ (k + C + 2) := by
    have hk1 : k * (X.n + 1) + 2 ^ k * 3 ≤ (2 * k + 3 * 2 ^ k) * X.n := by
      have := Nat.mul_le_mul_left k hn
      have := Nat.mul_le_mul_left (3 * 2 ^ k) hn
      nlinarith
    calc 𝓡.length * (k * (X.n + 1) + 2 ^ k * 3)
        ≤ ((k + 1) * X.n ^ k * 2 ^ 2 ^ k) * ((2 * k + 3 * 2 ^ k) * X.n) := Nat.mul_le_mul hlen hk1
      _ = (k + 1) * 2 ^ 2 ^ k * (2 * k + 3 * 2 ^ k) * (X.n ^ k * X.n) := by ring
      _ ≤ (k + 1) * 2 ^ 2 ^ k * (2 * k + 3 * 2 ^ k) * X.n ^ (k + C + 2) := Nat.mul_le_mul_left _ e4
  have h1 : 1 ≤ X.n ^ (k + C + 2) := Nat.one_le_pow _ _ hn
  nlinarith

theorem corConnectedLocalR : CorConnectedLocalR := by
  intro k C hk hC
  refine ⟨k + C + 2 + (14 + (k + 1) * 2 ^ 2 ^ k * (2 * k + 3 * 2 ^ k)), fun X 𝓡 hκ h𝓡 => ?_⟩
  refine ⟨fun s h _ => count_eq X 𝓡 s h, ?_, S_eq X 𝓡, fun hn => ?_⟩
  · show ∀ c ∈ 𝓡.map (Local.respC X), c.scope.card ≤ k ∧ ∀ b, c.f b = 0 ∨ c.f b = 1
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨p, hp, rfl⟩ := hc
    refine ⟨(h𝓡.2 p hp).1, fun b => ?_⟩
    simp only [Local.respC, bcOf]
    split_ifs <;> simp
  · have hS : (Local.data X 𝓡).S = 2 * X.n := S_eq X 𝓡
    refine ⟨le_rfl, fun c hc => by simp only [Local.data, VGraph.graphData] at hc; exact absurd hc List.not_mem_nil,
      fun a b h => h, fun v => ?_, ?_⟩
    · calc (Local.data X 𝓡).κ v = X.κ v := rfl
        _ ≤ X.n ^ C := hκ v
        _ ≤ (Local.data X 𝓡).S ^ C := Nat.pow_le_pow_left (by omega) C
    · refine absorb (by omega) ((encLen_le X k C 𝓡 hκ h𝓡 hn).trans ?_)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end PaperII.Batch3.LocalProof

#print axioms PaperII.Batch3.LocalProof.corConnectedLocalR
