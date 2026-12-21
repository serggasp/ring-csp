module

public import RingCSP.Circ.MDefs

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Lengths of `encNats` and small numbers -/

private theorem X2_cost_eq (a : ℕ) : (encNat a).length = 2 * Nat.size a + 1 := by
  simp [encNat, List.length_flatMap, Nat.size_eq_bits_len]
  ring

private theorem X2_len (l : List ℕ) :
    (encNats l).length = (l.map fun a => 2 * Nat.size a + 1).sum := by
  simp [encNats, List.length_flatMap, X2_cost_eq]

private theorem X2_cons (a : ℕ) (l : List ℕ) :
    (encNats (a :: l)).length = (2 * Nat.size a + 1) + (encNats l).length := by
  simp [encNats, List.flatMap_cons, List.length_append, X2_cost_eq]

private theorem X2_le (l : List ℕ) (W : ℕ) (h : ∀ a ∈ l, 2 * Nat.size a + 1 ≤ W) :
    (encNats l).length ≤ l.length * W := by
  rw [X2_len]
  have := List.sum_le_length_nsmul (l.map fun a => 2 * Nat.size a + 1) W (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha)
  simpa [smul_eq_mul] using this

private theorem X2_lt_two_pow (a : ℕ) : a < 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

private theorem X2_succ_le_four_pow (a : ℕ) : a + 1 ≤ 4 ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

private theorem X2_size_le {a j : ℕ} (h : a < 2 ^ j) : 2 * Nat.size a + 1 ≤ 2 * j + 1 := by
  have := Nat.size_le.mpr h
  omega

private theorem X2_zcode {c : ℤ} {j : ℕ} (h : Nat.size c.natAbs ≤ j) :
    2 * Nat.size (zcode c) + 1 ≤ 2 * (j + 1) + 1 := by
  have h1 : c.natAbs < 2 ^ j := Nat.size_le.mp h
  have h2 : zcode c < 2 ^ (j + 1) := by
    unfold zcode
    rw [pow_succ]
    split_ifs <;> omega
  exact X2_size_le h2

private theorem X2_bit_elem {l : List Bool} {a : ℕ}
    (ha : a ∈ l.map fun b : Bool => if b then (1 : ℕ) else 0) : 2 * Nat.size a + 1 ≤ 3 := by
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp ha
  have h : (if β then (1 : ℕ) else 0) < 2 ^ 1 := by cases β <;> norm_num
  have := X2_size_le h
  omega

private theorem X2_len_le_of_nodup (l : List ℕ) (n : ℕ) (hnd : l.Nodup) (hl : ∀ q ∈ l, q < n) :
    l.length ≤ n := by
  have hsub : l.toFinset ⊆ Finset.range n := fun q hq =>
    Finset.mem_range.mpr (hl q (List.mem_toFinset.mp hq))
  have h2 := Finset.card_le_card hsub
  rwa [Finset.card_range, List.toFinset_card_of_nodup hnd] at h2

/-! ### Lengths of the lists of numbers -/

private theorem X2_flat_len {α : Type} (L : List α) (f : α → List ℕ) (w : ℕ)
    (hw : ∀ e ∈ L, (f e).length ≤ w) : ((L.map f).flatten).length ≤ L.length * w := by
  rw [List.length_flatten]
  have := List.sum_le_length_nsmul ((L.map f).map List.length) w (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, ⟨e, he, rfl⟩, rfl⟩ := hx
    exact hw e he)
  simpa [smul_eq_mul] using this

private theorem X2_piece_len {α : Type} (g : Gate α) (f : α → List ℕ) (w : ℕ)
    (hw : ∀ e ∈ g.mat, (f e).length ≤ w) :
    (g.qubits.length :: g.qubits ++ (g.mat.map f).flatten).length ≤
      1 + g.qubits.length + g.mat.length * w := by
  have := X2_flat_len g.mat f w hw
  simp only [List.length_cons, List.length_append]
  omega

private theorem X2_ratNats_flat (e : List ℚ) : (e.flatMap ratNats).length = 2 * e.length := by
  induction e with
  | nil => simp
  | cons q e ih => simp [ratNats, List.flatMap_cons] at ih ⊢; omega

private theorem X2_height {b : ℕ} {q : ℚ} (h : heightQ q ≤ b) :
    Nat.size q.num.natAbs ≤ b ∧ Nat.size q.den ≤ b := by
  unfold heightQ at h
  exact max_le_iff.mp h

/-- The numbers of one entry of part (a). -/
private theorem X2_entry_elem {b n : ℕ} {e : List ℚ} (he : ∀ q ∈ e, heightQ q ≤ b) {a : ℕ}
    (ha : a ∈ e.flatMap ratNats) : 2 * Nat.size a + 1 ≤ 3 * (n + b + 1) := by
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨h1, h2⟩ := X2_height (he q hq)
  simp [ratNats] at ha
  rcases ha with rfl | rfl
  · have := X2_zcode (j := b) h1
    omega
  · have := X2_size_le (Nat.size_le.mp h2)
    omega

/-- The description `exactInput` writes after `n` and `m`: the bits, then the gates. -/
private def X2_exR (C : Circ (List ℚ)) : List ℕ :=
  (C.x.map fun b : Bool => if b then (1 : ℕ) else 0) ++
    (C.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
    (C.gates.map fun g => g.qubits.length :: g.qubits ++
      (g.mat.map fun l => l.flatMap ratNats).flatten).flatten

private theorem X2_exact_elem (C : Circ (List ℚ)) (b : ℕ) (hsh : C.Shape) (hh : HeightLE b C)
    {a : ℕ} (ha : a ∈ X2_exR C) : 2 * Nat.size a + 1 ≤ 3 * (C.n + b + 1) := by
  unfold X2_exR at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · have := X2_bit_elem ha
      omega
    · have := X2_bit_elem ha
      omega
  · obtain ⟨l', hl', ha⟩ := List.mem_flatten.mp ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨hnd, hq, -⟩ := hsh.2.2 g hg
    rcases List.mem_cons.mp ha with rfl | ha
    · have hl := X2_len_le_of_nodup g.qubits C.n hnd hq
      have := X2_size_le (lt_of_le_of_lt hl (X2_lt_two_pow C.n))
      omega
    · rcases List.mem_append.mp ha with ha | ha
      · have := X2_size_le (lt_trans (hq a ha) (X2_lt_two_pow C.n))
        omega
      · obtain ⟨l'', hl'', ha⟩ := List.mem_flatten.mp ha
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl''
        exact X2_entry_elem (fun q hq => hh g hg e he q hq) ha

private theorem X2_exact_gate (C : Circ (List ℚ)) (d k : ℕ) (hsh : C.Shape)
    (hcl : CoordsLen d C) (hk : C.ArityLE k) (hd : 1 ≤ d) (g : Gate (List ℚ)) (hg : g ∈ C.gates) :
    (g.qubits.length :: g.qubits ++ (g.mat.map fun l => l.flatMap ratNats).flatten).length ≤
      3 * 4 ^ k * d := by
  have hmat : g.mat.length = 4 ^ g.arity := (hsh.2.2 g hg).2.2
  have hw : ∀ e ∈ g.mat, (e.flatMap ratNats).length ≤ 2 * d := by
    intro e he
    rw [X2_ratNats_flat]
    have := hcl g hg e he
    omega
  have h1 := X2_piece_len g (fun l => l.flatMap ratNats) (2 * d) hw
  rw [hmat] at h1
  have hA1 := X2_succ_le_four_pow g.arity
  have hA2 : 4 ^ g.arity ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (hk g hg)
  have hA3 : g.arity + 1 ≤ 4 ^ k := le_trans hA1 hA2
  have h2 : 4 ^ g.arity * (2 * d) ≤ 4 ^ k * (2 * d) := Nat.mul_le_mul_right _ hA2
  have h3 : 4 ^ k ≤ 4 ^ k * d := Nat.le_mul_of_pos_right _ hd
  have e1 : 4 ^ k * (2 * d) = 2 * (4 ^ k * d) := by ring
  have e2 : 3 * 4 ^ k * d = 4 ^ k * d + 2 * (4 ^ k * d) := by ring
  have harity : g.qubits.length = g.arity := rfl
  omega

private theorem X2_exact_G (C : Circ (List ℚ)) (d k : ℕ) (hsh : C.Shape)
    (hcl : CoordsLen d C) (hk : C.ArityLE k) (hd : 1 ≤ d) :
    ((C.gates.map fun g => g.qubits.length :: g.qubits ++
      (g.mat.map fun l => l.flatMap ratNats).flatten).flatten).length ≤
      C.gates.length * (3 * 4 ^ k * d) :=
  X2_flat_len C.gates _ _ (fun g hg => X2_exact_gate C d k hsh hcl hk hd g hg)

/-! ### Part (b) lists -/

/-- The description `approxInput` writes after `s`, `p`, `n` and `m`. -/
private def X2_apR (A : Circ (ℤ × ℤ)) : List ℕ :=
  (A.x.map fun b : Bool => if b then (1 : ℕ) else 0) ++
    (A.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
    (A.gates.map fun g => g.qubits.length :: g.qubits ++
      (g.mat.map fun a : ℤ × ℤ => [zcode a.1, zcode a.2]).flatten).flatten

private theorem X2_apx_elem (A : Circ (ℤ × ℤ)) (p : ℕ) (hsh : A.Shape)
    (hb : ∀ g ∈ A.gates, ∀ a ∈ g.mat, Nat.size a.1.natAbs ≤ p + 2 ∧ Nat.size a.2.natAbs ≤ p + 2)
    {a : ℕ} (ha : a ∈ X2_apR A) : 2 * Nat.size a + 1 ≤ 2 * (A.n + p + 1) + 5 := by
  unfold X2_apR at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · have := X2_bit_elem ha
      omega
    · have := X2_bit_elem ha
      omega
  · obtain ⟨l', hl', ha⟩ := List.mem_flatten.mp ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨hnd, hq, -⟩ := hsh.2.2 g hg
    rcases List.mem_cons.mp ha with rfl | ha
    · have hl := X2_len_le_of_nodup g.qubits A.n hnd hq
      have := X2_size_le (lt_of_le_of_lt hl (X2_lt_two_pow A.n))
      omega
    · rcases List.mem_append.mp ha with ha | ha
      · have := X2_size_le (lt_trans (hq a ha) (X2_lt_two_pow A.n))
        omega
      · obtain ⟨l'', hl'', ha⟩ := List.mem_flatten.mp ha
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl''
        have ha' : a = zcode e.1 ∨ a = zcode e.2 := by simpa using ha
        obtain ⟨h1, h2⟩ := hb g hg e he
        rcases ha' with rfl | rfl
        · have := X2_zcode h1
          omega
        · have := X2_zcode h2
          omega

private theorem X2_apx_gate (A : Circ (ℤ × ℤ)) (k : ℕ) (hsh : A.Shape) (hk : A.ArityLE k)
    (g : Gate (ℤ × ℤ)) (hg : g ∈ A.gates) :
    (g.qubits.length :: g.qubits ++
      (g.mat.map fun a : ℤ × ℤ => [zcode a.1, zcode a.2]).flatten).length ≤ 3 * 4 ^ k := by
  have hmat : g.mat.length = 4 ^ g.arity := (hsh.2.2 g hg).2.2
  have hw : ∀ e ∈ g.mat, ([zcode e.1, zcode e.2]).length ≤ 2 := fun e _ => by simp
  have h1 := X2_piece_len g (fun a : ℤ × ℤ => [zcode a.1, zcode a.2]) 2 hw
  rw [hmat] at h1
  have hA1 := X2_succ_le_four_pow g.arity
  have hA2 : 4 ^ g.arity ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (hk g hg)
  have h2 : 4 ^ g.arity * 2 ≤ 4 ^ k * 2 := Nat.mul_le_mul_right _ hA2
  have hA3 : g.arity + 1 ≤ 4 ^ k := le_trans hA1 hA2
  have e1 : 3 * 4 ^ k = 4 ^ k + 2 * 4 ^ k := by ring
  have e2 : 4 ^ k * 2 = 2 * 4 ^ k := by ring
  have harity : g.qubits.length = g.arity := rfl
  omega

private theorem X2_apx_G (A : Circ (ℤ × ℤ)) (k : ℕ) (hsh : A.Shape) (hk : A.ArityLE k) :
    ((A.gates.map fun g => g.qubits.length :: g.qubits ++
      (g.mat.map fun a : ℤ × ℤ => [zcode a.1, zcode a.2]).flatten).flatten).length ≤
      A.gates.length * (3 * 4 ^ k) :=
  X2_flat_len A.gates _ _ (fun g hg => X2_apx_gate A k hsh hk g hg)

/-! ### Arithmetic -/

private theorem X2_arith_exact (n m b d P ℓ E a1 a2 : ℕ) (hd : 1 ≤ d) (hP : 1 ≤ P)
    (ha1 : a1 ≤ 2 * n + 1) (ha2 : a2 ≤ 2 * m + 1) (hℓ : ℓ ≤ 2 * n + m * (3 * P * d))
    (hE : E ≤ ℓ * (3 * (n + b + 1))) :
    a1 + (a2 + E) ≤ 40 * d * P * (m + 1) * (n + b + 1) ^ 2 := by
  have hE' : E ≤ 6 * n * (n + b + 1) + 9 * m * (P * d) * (n + b + 1) := by
    calc E ≤ ℓ * (3 * (n + b + 1)) := hE
      _ ≤ (2 * n + m * (3 * P * d)) * (3 * (n + b + 1)) := Nat.mul_le_mul_right _ hℓ
      _ = 6 * n * (n + b + 1) + 9 * m * (P * d) * (n + b + 1) := by ring
  have hQ : 1 ≤ P * d := by simpa using Nat.mul_le_mul hP hd
  have hB1 : 1 ≤ n + b + 1 := by omega
  have hnB : n ≤ n + b + 1 := by omega
  obtain ⟨B, hBdef⟩ : ∃ B, B = n + b + 1 := ⟨_, rfl⟩
  rw [← hBdef] at hE' hB1 hnB ⊢
  have f1 : (m + 1) ≤ (m + 1) * B := Nat.le_mul_of_pos_right _ hB1
  have f2 : B ≤ (m + 1) * B := by nlinarith
  have hQB : 0 < (P * d) * B := Nat.mul_pos (by omega) (by omega)
  have g1 : (m + 1) * B ≤ (P * d) * (m + 1) * (B * B) := by
    have e : (P * d) * (m + 1) * (B * B) = ((m + 1) * B) * ((P * d) * B) := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ hQB
  have g2 : B * B ≤ (P * d) * (m + 1) * (B * B) := by
    have e : (P * d) * (m + 1) * (B * B) = (B * B) * ((P * d) * (m + 1)) := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  have g3 : m * ((P * d) * B) ≤ (P * d) * (m + 1) * (B * B) := by
    have hm : m ≤ (m + 1) * B := by nlinarith
    have h := Nat.mul_le_mul hm (le_refl ((P * d) * B))
    calc m * ((P * d) * B) ≤ ((m + 1) * B) * ((P * d) * B) := h
      _ = (P * d) * (m + 1) * (B * B) := by ring
  have g4 : n * B ≤ B * B := Nat.mul_le_mul_right B hnB
  nlinarith [hE', ha1, ha2, f1, f2, g1, g2, g3, g4, Nat.zero_le ((P * d) * (m + 1) * (B * B))]

private theorem X2_arith_apx (n m p P ℓ E a1 a2 a3 a4 : ℕ) (hP : 4 ≤ P)
    (ha1 : a1 ≤ 2 * p + 1) (ha2 : a2 ≤ 2 * p + 1) (ha3 : a3 ≤ 2 * n + 1) (ha4 : a4 ≤ 2 * m + 1)
    (hℓ : ℓ ≤ 2 * n + m * (3 * P))
    (hE : E ≤ ℓ * (2 * (n + p + 1) + 5)) :
    a1 + (a2 + (a3 + (a4 + E))) ≤ 40 * P * (m + 1) * (n + p + 1) ^ 2 := by
  have hE' : E ≤ 14 * n * (n + p + 1) + 21 * m * P * (n + p + 1) := by
    calc E ≤ ℓ * (2 * (n + p + 1) + 5) := hE
      _ ≤ (2 * n + m * (3 * P)) * (7 * (n + p + 1)) :=
          Nat.mul_le_mul hℓ (by omega)
      _ = 14 * n * (n + p + 1) + 21 * m * P * (n + p + 1) := by ring
  obtain ⟨X, hX⟩ : ∃ X, X = n + p + 1 := ⟨_, rfl⟩
  rw [← hX] at hE' ⊢
  have hX1 : 1 ≤ X := by omega
  have hpX : p ≤ X := by omega
  have hnX : n ≤ X := by omega
  have f1 : X ≤ (m + 1) * X := by nlinarith
  have f2 : (m + 1) ≤ (m + 1) * X := Nat.le_mul_of_pos_right _ (by omega)
  have g1 : (m + 1) * X ≤ (m + 1) * (X * X) := by
    have e : (m + 1) * (X * X) = (m + 1) * X * X := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have g2 : X * X ≤ (m + 1) * (X * X) := by
    have e : (m + 1) * (X * X) = (X * X) * (m + 1) := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have g3 : 4 * ((m + 1) * (X * X)) ≤ P * (m + 1) * (X * X) := by
    have e : P * (m + 1) * (X * X) = ((m + 1) * (X * X)) * P := by ring
    rw [e]
    have := Nat.mul_le_mul_left ((m + 1) * (X * X)) hP
    linarith
  have g4 : n * X ≤ X * X := Nat.mul_le_mul_right X hnX
  have g5 : m * (P * X) ≤ (P * X) * ((m + 1) * X) := by
    have hm : m ≤ (m + 1) * X := by nlinarith
    have h := Nat.mul_le_mul hm (le_refl (P * X))
    calc m * (P * X) ≤ ((m + 1) * X) * (P * X) := h
      _ = (P * X) * ((m + 1) * X) := by ring
  have g6 : (P * X) * ((m + 1) * X) = P * (m + 1) * (X * X) := by ring
  nlinarith [hE', ha1, ha2, ha3, ha4, f1, f2, g1, g2, g3, g4, g5, g6,
    Nat.zero_le (P * (m + 1) * (X * X))]

/-! ### Part (a): the length of the input -/

theorem input_len_le (d : ℕ) (hd : 1 ≤ d) (C : Circ (List ℚ)) (k b : ℕ) (hC : C.Shape)
    (hcl : CoordsLen d C) (hk : C.ArityLE k) (h1 : 1 ≤ k) (hb : 1 ≤ b) (hh : HeightLE b C) :
    (exactInput C).length ≤ 40 * d * 4 ^ k * (C.m + 1) * (C.n + b + 1) ^ 2 := by
  have hL : exactInput C = encNats (C.n :: C.gates.length :: X2_exR C) := by
    simp [exactInput, Circ.nats, X2_exR, List.append_assoc]
  have hP : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hR := X2_le (X2_exR C) (3 * (C.n + b + 1)) (fun a ha => X2_exact_elem C b hC hh ha)
  have hlen : (X2_exR C).length ≤ 2 * C.n + C.gates.length * (3 * 4 ^ k * d) := by
    have hG := X2_exact_G C d k hC hcl hk hd
    have hx : C.x.length = C.n := hC.1
    have hy : C.y.length = C.n := hC.2.1
    unfold X2_exR
    simp only [List.length_append, List.length_map]
    omega
  rw [hL, X2_cons, X2_cons]
  show _ ≤ 40 * d * 4 ^ k * (C.gates.length + 1) * (C.n + b + 1) ^ 2
  refine X2_arith_exact C.n C.gates.length b d (4 ^ k)
    (2 * C.n + C.gates.length * (3 * 4 ^ k * d)) _ _ _ hd hP ?_ ?_ ?_ ?_
  · exact X2_size_le (X2_lt_two_pow C.n)
  · exact X2_size_le (X2_lt_two_pow C.gates.length)
  · exact le_refl _
  · exact le_trans hR (Nat.mul_le_mul_right _ hlen)

/-! ### Part (b): the length of the input -/

theorem approx_len_le (s p : ℕ) (A : Circ (ℤ × ℤ)) (k : ℕ) (hA : A.Shape) (hk : A.ArityLE k)
    (h1 : 1 ≤ k) (hs : s ≤ p)
    (hb : ∀ g ∈ A.gates, ∀ a ∈ g.mat, Nat.size a.1.natAbs ≤ p + 2 ∧ Nat.size a.2.natAbs ≤ p + 2) :
    (approxInput s p A).length ≤ 40 * 4 ^ k * (A.m + 1) * (A.n + p + 1) ^ 2 := by
  have hL : approxInput s p A = encNats (s :: p :: A.n :: A.gates.length :: X2_apR A) := by
    simp [approxInput, Circ.nats, X2_apR, List.append_assoc]
  have hP : 4 ≤ 4 ^ k := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  have hR := X2_le (X2_apR A) (2 * (A.n + p + 1) + 5) (fun a ha => X2_apx_elem A p hA hb ha)
  have hlen : (X2_apR A).length ≤ 2 * A.n + A.gates.length * (3 * 4 ^ k) := by
    have hG := X2_apx_G A k hA hk
    have hx : A.x.length = A.n := hA.1
    have hy : A.y.length = A.n := hA.2.1
    unfold X2_apR
    simp only [List.length_append, List.length_map]
    omega
  rw [hL, X2_cons, X2_cons, X2_cons, X2_cons]
  show _ ≤ 40 * 4 ^ k * (A.gates.length + 1) * (A.n + p + 1) ^ 2
  refine X2_arith_apx A.n A.gates.length p (4 ^ k)
    (2 * A.n + A.gates.length * (3 * 4 ^ k)) _ _ _ _ _ hP ?_ ?_ ?_ ?_ (le_refl _) ?_
  · exact X2_size_le (lt_of_le_of_lt hs (X2_lt_two_pow p))
  · exact X2_size_le (X2_lt_two_pow p)
  · exact X2_size_le (X2_lt_two_pow A.n)
  · exact X2_size_le (X2_lt_two_pow A.gates.length)
  · exact le_trans hR (Nat.mul_le_mul_right _ hlen)

/-! ### The absorption of `poly(4^k, m)` -/

theorem absorb_pow (A : ℕ) : ∃ (c₀ : ℝ) (cc : ℕ), 0 < c₀ ∧ ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
    (4 ^ k * m) ^ A ≤ cc * ⌈(2 : ℝ) ^ (c₀ * circExp k m)⌉₊ := by
  refine ⟨16 * (A : ℝ) + 16, 1, by positivity, ?_⟩
  intro k m hk hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  set s : ℝ := Real.sqrt m with hs_def
  have hs2 : s ^ 2 = m := Real.sq_sqrt (by linarith)
  have hmpos : (0 : ℝ) < m := by linarith
  have hs1 : 1 ≤ s := by
    rw [hs_def]
    exact Real.one_le_sqrt.mpr hm'
  have hspos : 0 < s := by linarith
  have hL2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hL2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hlogpos : 0 < Real.logb 2 (2 + m) := Real.logb_pos (by norm_num) (by linarith)
  have hLb : Real.logb 2 (2 + m) ≤ 4 * m := by
    have h1 : Real.log (2 + m) ≤ (2 + m) - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  have hsqrt : Real.sqrt (Real.logb 2 (2 + m)) ≤ 2 * s :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [hs2]⟩
  have hcirc : k * s / 2 ≤ circExp k m := by
    unfold circExp
    have hsp : 0 < Real.sqrt (Real.logb 2 (2 + m)) := Real.sqrt_pos.mpr hlogpos
    rw [le_div_iff₀ hsp]
    have h1 := mul_le_mul_of_nonneg_left hsqrt (div_nonneg (mul_nonneg hk0 hspos.le) (by norm_num : (0 : ℝ) ≤ 2))
    have e : (k : ℝ) * s / 2 * (2 * s) = k * m := by rw [← hs2]; ring
    linarith
  have hLm : Real.log m ≤ 2 * s := by
    have e : Real.log (m : ℝ) = 2 * Real.log s := by
      rw [← hs2, Real.log_pow]
      norm_num
    have h2 := Real.log_le_sub_one_of_pos hspos
    linarith
  have hL4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlhs : Real.log (((4 : ℝ) ^ k * m) ^ A) = A * (2 * k * Real.log 2 + Real.log m) := by
    rw [Real.log_pow, Real.log_mul (by positivity) hmpos.ne', Real.log_pow, hL4]
    push_cast
    ring
  have hrhs : Real.log ((2 : ℝ) ^ ((16 * (A : ℝ) + 16) * circExp k m)) =
      ((16 * (A : ℝ) + 16) * circExp k m) * Real.log 2 :=
    Real.log_rpow (by norm_num) _
  have hE0 : 0 ≤ circExp k m := le_trans (div_nonneg (mul_nonneg hk0 hspos.le) (by norm_num)) hcirc
  have h1 : (k * s / 2) * (1 / 2) ≤ circExp k m * Real.log 2 :=
    mul_le_mul hcirc hL2 (by norm_num) hE0
  have h2 : (16 * (A : ℝ) + 16) * ((k * s / 2) * (1 / 2)) ≤
      (16 * (A : ℝ) + 16) * (circExp k m * Real.log 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (A : ℝ) * (2 * k * Real.log 2 + Real.log m) ≤ A * (2 * k + 2 * s) := by
    apply mul_le_mul_of_nonneg_left _ hA0
    nlinarith
  have h4 : (A : ℝ) * (2 * k + 2 * s) ≤ (16 * (A : ℝ) + 16) * ((k * s / 2) * (1 / 2)) := by
    nlinarith [mul_nonneg (mul_nonneg hA0 hk0) (by linarith : (0 : ℝ) ≤ s - 1),
      mul_nonneg (mul_nonneg hA0 hspos.le) (by linarith : (0 : ℝ) ≤ k - 1),
      mul_nonneg (mul_nonneg hk0 hspos.le) hA0, mul_nonneg (mul_nonneg hk0 hspos.le) hspos.le]
  have key : (A : ℝ) * (2 * k * Real.log 2 + Real.log m) ≤
      ((16 * (A : ℝ) + 16) * circExp k m) * Real.log 2 := by
    rw [mul_assoc]
    linarith
  have hpos1 : (0 : ℝ) < ((4 : ℝ) ^ k * m) ^ A := pow_pos (mul_pos (by positivity) hmpos) _
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((16 * (A : ℝ) + 16) * circExp k m) := by positivity
  have hle : ((4 : ℝ) ^ k * m) ^ A ≤ (2 : ℝ) ^ ((16 * (A : ℝ) + 16) * circExp k m) :=
    (Real.log_le_log_iff hpos1 hpos2).mp (by rw [hlhs, hrhs]; exact key)
  have hR : (((4 ^ k * m) ^ A : ℕ) : ℝ) ≤ (⌈(2 : ℝ) ^ ((16 * (A : ℝ) + 16) * circExp k m)⌉₊ : ℝ) := by
    push_cast
    exact le_trans hle (Nat.le_ceil _)
  rw [one_mul]
  exact_mod_cast hR

end RingCSP.Circ
