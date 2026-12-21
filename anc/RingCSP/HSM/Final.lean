module

public import RingCSP.HSM.TopRuns
public import RingCSP.HSM.IsPoly
public import RingCSP.HSM.Ref
public import RingCSP.HS.EntryProps
public import RingCSP.Space2.BridgeSp
public import RingCSP.Space2.Determ

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

/-- The arithmetic of the bridge. -/
private theorem B18_arith (C q c e : ℕ) : ∃ c' e' : ℕ,
    (∀ n r len T S : ℕ, 1 ≤ r → T ≤ c * (n + 1) ^ (c * r) → S ≤ c * (n + len + 1) ^ e →
      C * (q * (T + 1) * (len + S + 1) ^ q + len + 1) ^ 2 ≤
        c' * (n + 1) ^ (c' * r) * (n + len + 1) ^ e') ∧
    (∀ n len S : ℕ, S ≤ c * (n + len + 1) ^ e →
      C * (q * (len + S + 1) ^ q + len + 1) ≤ c' * (n + len + 1) ^ e') := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = q * (c + 1) ^ (q + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c' = C * K ^ 2 + 2 * c := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by omega
  have hCK : C * K ≤ c' := by
    rw [hc']
    have : C * K ≤ C * K ^ 2 := Nat.mul_le_mul_left C (by rw [sq]; exact le_mul_of_one_le_left (Nat.zero_le _) hK1)
    omega
  have hCK2 : C * K ^ 2 ≤ c' := by rw [hc']; exact Nat.le_add_right _ _
  have hc2 : 2 * c ≤ c' := by rw [hc']; exact Nat.le_add_left _ _
  refine ⟨c', (e + 1) * (2 * q + 2), ?_, ?_⟩
  · intro n r len T S hr hT hS
    obtain ⟨X, hX⟩ : ∃ X : ℕ, X = n + len + 1 := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = (n + 1) ^ (c * r) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : ℕ, W = X ^ (e + 1) := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = W ^ (q + 1) := ⟨_, rfl⟩
    rw [← hX] at hS
    rw [← hZ] at hT
    have hX1 : 1 ≤ X := by omega
    have hZ1 : 1 ≤ Z := by rw [hZ]; exact Nat.one_le_pow _ _ (by omega)
    have hW1 : 1 ≤ W := by rw [hW]; exact Nat.one_le_pow _ _ hX1
    have hV1 : 1 ≤ V := by rw [hV]; exact Nat.one_le_pow _ _ hW1
    have hXW : X ≤ W := by
      rw [hW]
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (e + 1) := Nat.pow_le_pow_right hX1 (by omega)
    have hXeW : X ^ e ≤ W := by rw [hW]; exact Nat.pow_le_pow_right hX1 (by omega)
    have hSW : S ≤ c * W := le_trans hS (Nat.mul_le_mul_left c hXeW)
    have hlX : len + 1 ≤ X := by omega
    have hsum : len + S + 1 ≤ (c + 1) * W := by
      calc len + S + 1 = (len + 1) + S := by ring
        _ ≤ W + c * W := Nat.add_le_add (le_trans hlX hXW) hSW
        _ = (c + 1) * W := by ring
    have hTZ : T + 1 ≤ (c + 1) * Z := by
      calc T + 1 ≤ c * Z + 1 := Nat.add_le_add_right hT 1
        _ ≤ c * Z + Z := Nat.add_le_add_left hZ1 _
        _ = (c + 1) * Z := by ring
    have hpow : (len + S + 1) ^ q ≤ (c + 1) ^ q * W ^ q := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hsum q
    have hWq : W ^ q ≤ V := by
      rw [hV]; exact Nat.pow_le_pow_right hW1 (by omega)
    have hWV : W ≤ V := by
      rw [hV]
      calc W = W ^ 1 := (pow_one W).symm
        _ ≤ W ^ (q + 1) := Nat.pow_le_pow_right hW1 (by omega)
    have hC1 : (c + 1) ^ q ≤ (c + 1) ^ (q + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hI : q * (T + 1) * (len + S + 1) ^ q + len + 1 ≤ K * Z * V := by
      have h1 : q * (T + 1) * (len + S + 1) ^ q ≤
          q * ((c + 1) * Z) * ((c + 1) ^ q * W ^ q) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left q hTZ) hpow
      have h2 : q * ((c + 1) * Z) * ((c + 1) ^ q * W ^ q) ≤ q * (c + 1) ^ (q + 1) * Z * V := by
        have e1 : q * ((c + 1) * Z) * ((c + 1) ^ q * W ^ q) =
            q * (c + 1) ^ (q + 1) * Z * W ^ q := by ring
        rw [e1]
        exact Nat.mul_le_mul_left _ hWq
      have h3 : len + 1 ≤ Z * V :=
        le_trans (le_trans hlX hXW) (le_trans hWV (le_mul_of_one_le_left (Nat.zero_le _) hZ1))
      rw [hK]
      calc q * (T + 1) * (len + S + 1) ^ q + len + 1
          = q * (T + 1) * (len + S + 1) ^ q + (len + 1) := by ring
        _ ≤ q * (c + 1) ^ (q + 1) * Z * V + Z * V := Nat.add_le_add (le_trans h1 h2) h3
        _ = (q * (c + 1) ^ (q + 1) + 1) * Z * V := by ring
    have hE : V ^ 2 = X ^ ((e + 1) * (2 * q + 2)) := by
      rw [hV, hW, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have hZ2 : Z ^ 2 ≤ (n + 1) ^ (c' * r) := by
      rw [hZ, ← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      calc c * r * 2 = (2 * c) * r := by ring
        _ ≤ c' * r := Nat.mul_le_mul hc2 le_rfl
    rw [← hX]
    calc C * (q * (T + 1) * (len + S + 1) ^ q + len + 1) ^ 2
        ≤ C * (K * Z * V) ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hI 2)
      _ = (C * K ^ 2) * Z ^ 2 * V ^ 2 := by ring
      _ ≤ c' * (n + 1) ^ (c' * r) * V ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hCK2 hZ2) le_rfl
      _ = c' * (n + 1) ^ (c' * r) * X ^ ((e + 1) * (2 * q + 2)) := by rw [hE]
  · intro n len S hS
    obtain ⟨X, hX⟩ : ∃ X : ℕ, X = n + len + 1 := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : ℕ, W = X ^ (e + 1) := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = W ^ (q + 1) := ⟨_, rfl⟩
    rw [← hX] at hS
    rw [← hX]
    have hX1 : 1 ≤ X := by omega
    have hW1 : 1 ≤ W := by rw [hW]; exact Nat.one_le_pow _ _ hX1
    have hV1 : 1 ≤ V := by rw [hV]; exact Nat.one_le_pow _ _ hW1
    have hXW : X ≤ W := by
      rw [hW]
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (e + 1) := Nat.pow_le_pow_right hX1 (by omega)
    have hXeW : X ^ e ≤ W := by rw [hW]; exact Nat.pow_le_pow_right hX1 (by omega)
    have hSW : S ≤ c * W := le_trans hS (Nat.mul_le_mul_left c hXeW)
    have hlX : len + 1 ≤ X := by omega
    have hsum : len + S + 1 ≤ (c + 1) * W := by
      calc len + S + 1 = (len + 1) + S := by ring
        _ ≤ W + c * W := Nat.add_le_add (le_trans hlX hXW) hSW
        _ = (c + 1) * W := by ring
    have hpow : (len + S + 1) ^ q ≤ (c + 1) ^ q * W ^ q := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hsum q
    have hWq : W ^ q ≤ V := by
      rw [hV]; exact Nat.pow_le_pow_right hW1 (by omega)
    have hWV : W ≤ V := by
      rw [hV]
      calc W = W ^ 1 := (pow_one W).symm
        _ ≤ W ^ (q + 1) := Nat.pow_le_pow_right hW1 (by omega)
    have hC1 : (c + 1) ^ q ≤ (c + 1) ^ (q + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hI : q * (len + S + 1) ^ q + len + 1 ≤ K * V := by
      have h1 : q * (len + S + 1) ^ q ≤ q * ((c + 1) ^ q * W ^ q) :=
        Nat.mul_le_mul_left q hpow
      have h2 : q * ((c + 1) ^ q * W ^ q) ≤ q * (c + 1) ^ (q + 1) * V := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left q hC1) hWq
      have h3 : len + 1 ≤ V := le_trans (le_trans hlX hXW) hWV
      have e2 : (q * (c + 1) ^ (q + 1) + 1) * V = q * (c + 1) ^ (q + 1) * V + V := by ring
      rw [hK, e2]
      calc q * (len + S + 1) ^ q + len + 1
          = q * (len + S + 1) ^ q + (len + 1) := by ring
        _ ≤ q * (c + 1) ^ (q + 1) * V + V := Nat.add_le_add (le_trans h1 h2) h3
    have hE : V ^ 2 = X ^ ((e + 1) * (2 * q + 2)) := by
      rw [hV, hW, ← pow_mul, ← pow_mul]
      congr 1
      ring
    calc C * (q * (len + S + 1) ^ q + len + 1)
        ≤ C * (K * V) := Nat.mul_le_mul_left C hI
      _ = (C * K) * V := by ring
      _ ≤ c' * V := Nat.mul_le_mul hCK le_rfl
      _ ≤ c' * V ^ 2 := Nat.mul_le_mul_left c' (by rw [sq]; exact le_mul_of_one_le_left (Nat.zero_le _) hV1)
      _ = c' * X ^ ((e + 1) * (2 * q + 2)) := by rw [hE]

theorem alsxSparsify : RingCSPSpecHamSparse.AlsxSparsify := by
  obtain ⟨hP⟩ := hsTopM_isPolyT
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    RingCSP.Space2.stepped_singleTape_space hsTopM
  obtain ⟨c, e, hrun⟩ := hsTopM_runs
  obtain ⟨c', e', harT, harS⟩ := B18_arith C q c e
  refine ⟨Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, ?_⟩
  intro G hG h2 r hr1 hrn
  have hprops := ZDigraph.entry_props hG h2 hr1 hrn
  refine ⟨fun i => hsRef (alsxInput G r i), ?_, ?_, ?_⟩
  · intro i _
    obtain ⟨T, S, hR, hT, hS⟩ := hrun G hG h2 r hr1 hrn i
    exact RingCSP.Space2.OutputsWithinTimeSpace.mono (hTM _ T S _ hR)
      (harT _ _ _ T S hr1 hT hS) (harS _ _ S hS)
  · intro i mask _ hm
    change hsRef (alsxInput G r i) = some mask at hm
    rw [hsRef_alsxInput G hG h2 hr1 hrn] at hm
    split_ifs at hm
    exact hprops.1 i mask hm
  · rintro ⟨s, hs⟩
    have hnm : ¬ G.m < G.n := by
      have hc := ZDigraph.hamArcs_card hG hs
      have hsub : G.hamArcs s ⊆ Finset.range G.m := by
        intro j hj
        exact Finset.mem_range.2 ((ZDigraph.mem_hamArcs hG).1 hj).1
      have := Finset.card_le_card hsub
      rw [hc, Finset.card_range] at this
      omega
    obtain ⟨i, hi, mask, hm, hc⟩ := hprops.2 ⟨s, hs⟩
    refine ⟨i, hi, mask, ?_, hc⟩
    show hsRef (alsxInput G r i) = some mask
    rw [hsRef_alsxInput G hG h2 hr1 hrn]
    simp only [hnm, ite_false]
    exact hm

end RingCSP.HSM
