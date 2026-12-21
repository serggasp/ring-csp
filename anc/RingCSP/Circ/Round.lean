module

public import RingCSP.Circ.Contr
public import RingCSP.Circ.Pert

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork

/-- Entries divided by a positive `c`: a bound `1` for the scaled matrix gives the bound `c`. -/
private theorem Round_opB_of_div {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {c : ℝ}
    (hc : 0 < c) {M N : Matrix ι κ ℂ} (hN : ∀ y x, N y x = M y x / (c : ℂ)) (h : OpB 1 N) :
    OpB c M := by
  unfold OpB at h ⊢
  intro v
  have hmv : ∀ r, Matrix.mulVec N v r = Matrix.mulVec M v r / (c : ℂ) := by
    intro r
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hN]
    ring
  have hsq : ∀ r, ‖Matrix.mulVec N v r‖ ^ 2 = ‖Matrix.mulVec M v r‖ ^ 2 / c ^ 2 := by
    intro r
    rw [hmv, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, div_pow]
  have h1 := h v
  simp only [hsq, ← Finset.sum_div, one_pow, one_mul] at h1
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

/-- The zero gate has no entries, so its matrix is zero. -/
private theorem Round_gateMat_nil (n : ℕ) : gateMat ℂ n (⟨[], []⟩ : RingCSPSpecCircuits.Gate ℂ) = 0 := by
  ext y x
  simp [gateMat, RingCSPSpecCircuits.Gate.entry]

/-- The zero matrix has every operator bound. -/
private theorem Round_opB_zero {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (c : ℝ) :
    OpB c (0 : Matrix ι κ ℂ) := by
  unfold OpB
  intro v
  have h0 : ∑ r, ‖Matrix.mulVec (0 : Matrix ι κ ℂ) v r‖ ^ 2 = 0 := by simp
  rw [h0]
  positivity

/-- The entry map of part `it:circ-approx`: `(a + i a')/2^p`. -/
private noncomputable def Round_F (p : ℕ) (z : ℤ × ℤ) : ℂ := ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) / 2 ^ p

/-- One entry of an approximation: `(a + i a')/2^p` is within `2 · 2^{-p}` of the true entry `z`. -/
private theorem Round_close_norm (p : ℕ) (z : ℂ) (a : ℤ × ℤ) (h : Close p z a) :
    ‖((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / 2 ^ p - z‖ ≤ 2 * ((2 : ℝ) ^ p)⁻¹ := by
  have hq : (2 : ℂ) ^ p = (((2 : ℝ) ^ p : ℝ) : ℂ) := by push_cast; rfl
  rw [hq]
  obtain ⟨h1, h2⟩ := h
  have hre : (((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / (((2 : ℝ) ^ p : ℝ) : ℂ) - z).re
      = (a.1 : ℝ) / 2 ^ p - z.re := by
    rw [Complex.sub_re, Complex.div_ofReal_re]
    simp
  have him : (((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / (((2 : ℝ) ^ p : ℝ) : ℂ) - z).im
      = (a.2 : ℝ) / 2 ^ p - z.im := by
    rw [Complex.sub_im, Complex.div_ofReal_im]
    simp
  have hb := Complex.norm_le_abs_re_add_abs_im
    (((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / (((2 : ℝ) ^ p : ℝ) : ℂ) - z)
  rw [hre, him] at hb
  rw [abs_sub_comm] at h1 h2
  linarith

/-- The entries of an approximate list are within `2 · 2^{-p}` of the entries of the true list,
index by index (out of range both are `0`). -/
private theorem Round_entry (p : ℕ) (l : List ℂ) (a : List (ℤ × ℤ)) (h : List.Forall₂ (Close p) l a)
    (i : ℕ) :
    ‖(a.map (Round_F p)).getD i 0 - l.getD i 0‖
      ≤ 2 * ((2 : ℝ) ^ p)⁻¹ := by
  by_cases hi : i < l.length
  · have hia : i < a.length := (List.forall₂_iff_get.1 h).1 ▸ hi
    have hc := (List.forall₂_iff_get.1 h).2 i hi hia
    rw [List.getD_eq_getElem _ _ (by simpa using hia), List.getD_eq_getElem _ _ hi]
    simp only [List.getElem_map]
    exact Round_close_norm p _ _ hc
  · have hal : (a.map (Round_F p)).length ≤ i := by
      have := (List.forall₂_iff_get.1 h).1
      simp only [List.length_map]
      omega
    rw [List.getD_eq_default _ _ hal, List.getD_eq_default _ _ (by omega)]
    simp only [sub_self, norm_zero]
    positivity

/-- The bound for the difference of two gates on the same qubits: a Frobenius-type bound
on the gate matrices (each of the at most `4^k` entries of the difference is at most `η`). -/
private theorem Round_opB_diff (n k : ℕ) (g g' : RingCSPSpecCircuits.Gate ℂ) (η : ℝ) (hη : 0 < η)
    (hq : g.qubits.Nodup) (hn : ∀ q ∈ g.qubits, q < n) (hm : g.mat.length = 4 ^ g.arity)
    (hq' : g'.qubits = g.qubits) (hm' : g'.mat.length = 4 ^ g.arity) (hk : g.arity ≤ k)
    (hE : ∀ a b : ℕ, a < g.dim → b < g.dim → ‖g'.entry a b - g.entry a b‖ ≤ η) :
    OpB (2 ^ k * η) (gateMat ℂ n g' - gateMat ℂ n g) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 ^ k * η := ⟨_, rfl⟩
  rw [← hcdef]
  have hc : 0 < c := by rw [hcdef]; positivity
  have hdim' : g'.dim = g.dim := by
    unfold RingCSPSpecCircuits.Gate.dim RingCSPSpecCircuits.Gate.arity
    rw [hq']
  let D : RingCSPSpecCircuits.Gate ℂ := ⟨g.qubits, List.ofFn fun i : Fin (4 ^ g.arity) =>
    (g'.mat.getD i 0 - g.mat.getD i 0) / (c : ℂ)⟩
  have hDmat : D.mat = List.ofFn fun i : Fin (4 ^ g.arity) =>
      (g'.mat.getD i 0 - g.mat.getD i 0) / (c : ℂ) := rfl
  have hD : ∀ a b : ℕ, D.entry a b = (g'.entry a b - g.entry a b) / (c : ℂ) := by
    intro a b
    unfold RingCSPSpecCircuits.Gate.entry
    rw [hdim']
    show D.mat.getD (a * g.dim + b) 0 = (g'.mat.getD (a * g.dim + b) 0 - g.mat.getD (a * g.dim + b) 0) / (c : ℂ)
    by_cases hi : a * g.dim + b < 4 ^ g.arity
    · rw [hDmat, List.getD_eq_getElem _ _ (by simpa using hi)]
      simp [List.getElem_ofFn]
    · have h1 : g'.mat.getD (a * g.dim + b) 0 = 0 :=
        List.getD_eq_default _ _ (by rw [hm']; exact not_lt.1 hi)
      have h2 : g.mat.getD (a * g.dim + b) 0 = 0 :=
        List.getD_eq_default _ _ (by rw [hm]; exact not_lt.1 hi)
      have h3 : D.mat.getD (a * g.dim + b) 0 = 0 :=
        List.getD_eq_default _ _ (by rw [hDmat, List.length_ofFn]; exact not_lt.1 hi)
      rw [h1, h2, h3, sub_zero, zero_div]
  have hgate : ∀ y x, gateMat ℂ n D y x = (gateMat ℂ n g' - gateMat ℂ n g) y x / (c : ℂ) := by
    intro y x
    rw [Matrix.sub_apply]
    unfold gateMat
    simp only [hq']
    split_ifs with h
    · rw [hD]
    · simp
  have hentry : ∀ r x : Fin D.dim, ‖D.smallMat r x‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro r x
    have hr : D.smallMat r x = D.entry r x := rfl
    rw [hr, hD, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, hcdef]
    have h1 := hE r x r.isLt x.isLt
    calc ‖g'.entry r x - g.entry r x‖ / (2 ^ k * η)
        ≤ η / (2 ^ k * η) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = ((2 : ℝ) ^ k)⁻¹ := by field_simp
  have hD0 : 0 ≤ ∑ r : Fin D.dim, ∑ x : Fin D.dim, ‖D.smallMat r x‖ ^ 2 :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hdk : (D.dim : ℝ) ≤ 2 ^ k := by
    have : D.dim ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  have hF1 : ∑ r : Fin D.dim, ∑ x : Fin D.dim, ‖D.smallMat r x‖ ^ 2 ≤ 1 := by
    calc ∑ r : Fin D.dim, ∑ x : Fin D.dim, ‖D.smallMat r x‖ ^ 2
        ≤ ∑ r : Fin D.dim, ∑ x : Fin D.dim, (((2 : ℝ) ^ k)⁻¹) ^ 2 :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun x _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hentry r x) 2
      _ = ((D.dim : ℝ) / 2 ^ k) * ((D.dim : ℝ) / 2 ^ k) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 1 := by
          have h0 : (0 : ℝ) ≤ (D.dim : ℝ) / 2 ^ k := by positivity
          have h1 : (D.dim : ℝ) / 2 ^ k ≤ 1 := (div_le_one (by positivity)).2 hdk
          nlinarith
  have hC : IsContraction D := by
    intro v
    have hfrob : OpB (Real.sqrt (∑ r : Fin D.dim, ∑ x : Fin D.dim, ‖D.smallMat r x‖ ^ 2))
        D.smallMat := opB_frob _
    have h := hfrob v
    rw [Real.sq_sqrt hD0] at h
    have hS : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    calc ∑ r, ‖Matrix.mulVec D.smallMat v r‖ ^ 2
        ≤ (∑ r : Fin D.dim, ∑ x : Fin D.dim, ‖D.smallMat r x‖ ^ 2) * ∑ x, ‖v x‖ ^ 2 := h
      _ ≤ 1 * ∑ x, ‖v x‖ ^ 2 := mul_le_mul_of_nonneg_right hF1 hS
      _ = ∑ r, ‖v r‖ ^ 2 := one_mul _
  have hmD : D.mat.length = 4 ^ D.arity := List.length_ofFn
  have h1 : OpB 1 (gateMat ℂ n D) := opB_gateMat n D hq hn hmD hC
  exact Round_opB_of_div hc hgate h1

/-- The three bounds of one pair of gates (true gate `g`, rounded gate `g'`): `1` for `g`,
`1 + δ` for `g'` and `δ` for the difference, where `δ = 2^k · 2 · 2^{-p}`. -/
private theorem Round_pair (n k p : ℕ) (g g' : RingCSPSpecCircuits.Gate ℂ)
    (hq : g.qubits.Nodup) (hn : ∀ q ∈ g.qubits, q < n) (hm : g.mat.length = 4 ^ g.arity)
    (hC : IsContraction g) (hq' : g'.qubits = g.qubits) (hm' : g'.mat.length = 4 ^ g.arity)
    (hk : g.arity ≤ k)
    (hE : ∀ a b : ℕ, a < g.dim → b < g.dim → ‖g'.entry a b - g.entry a b‖ ≤ 2 * ((2 : ℝ) ^ p)⁻¹) :
    OpB 1 (gateMat ℂ n g) ∧ OpB (1 + 2 ^ k * (2 * ((2 : ℝ) ^ p)⁻¹)) (gateMat ℂ n g') ∧
      OpB (2 ^ k * (2 * ((2 : ℝ) ^ p)⁻¹)) (gateMat ℂ n g' - gateMat ℂ n g) := by
  have hη : 0 < 2 * ((2 : ℝ) ^ p)⁻¹ := by positivity
  have h1 := opB_gateMat n g hq hn hm hC
  have h3 := Round_opB_diff n k g g' _ hη hq hn hm hq' hm' hk hE
  refine ⟨h1, ?_, h3⟩
  have h2 := opB_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity) h1 h3
  have e : gateMat ℂ n g + (gateMat ℂ n g' - gateMat ℂ n g) = gateMat ℂ n g' := by abel
  rw [e] at h2
  exact h2

/-- The real inequality behind the perturbation: `m · 2^k · 2 · 2^{-p} ≤ 2^{-s}/4` when
`m ≤ 2^L` and `p ≥ s + L + k + 3`. -/
private theorem Round_bound (s k p L m : ℕ) (hm : m ≤ 2 ^ L) (hp : s + L + k + 3 ≤ p) :
    (m : ℝ) * ((2 : ℝ) ^ k * (2 * ((2 : ℝ) ^ p)⁻¹)) ≤ ((2 : ℝ) ^ s)⁻¹ / 4 := by
  have hmR : (m : ℝ) ≤ 2 ^ L := by exact_mod_cast hm
  have hpR : (2 : ℝ) ^ (s + L + k + 3) ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have hinv : ((2 : ℝ) ^ p)⁻¹ ≤ ((2 : ℝ) ^ (s + L + k + 3))⁻¹ := inv_anti₀ (by positivity) hpR
  have hpos : (0 : ℝ) ≤ 2 ^ k := by positivity
  have key2 : 2 * ((2 : ℝ) ^ p)⁻¹ ≤ 2 * ((2 : ℝ) ^ (s + L + k + 3))⁻¹ := by linarith
  calc (m : ℝ) * ((2 : ℝ) ^ k * (2 * ((2 : ℝ) ^ p)⁻¹))
      ≤ 2 ^ L * ((2 : ℝ) ^ k * (2 * ((2 : ℝ) ^ (s + L + k + 3))⁻¹)) :=
        mul_le_mul hmR (mul_le_mul_of_nonneg_left key2 hpos) (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ s)⁻¹ / 4 := by
        simp only [pow_add]
        field_simp
        ring

theorem amp_sub_le (T : Circ ℂ) (A : Circ (ℤ × ℤ)) (k s p : ℕ) (hT : T.Shape) (h1 : 1 ≤ k)
    (hk : T.ArityLE k) (hm : 1 ≤ T.m) (hc : ∀ g ∈ T.gates, IsContraction g)
    (hp : s + Nat.clog 2 T.m + k + 3 ≤ p) (hA : Approximates p T A) :
    ‖amp (A.map fun a => ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / 2 ^ p) - amp T‖
      ≤ ((2 : ℝ) ^ s)⁻¹ := by
  obtain ⟨n, x, y, gs⟩ := T
  obtain ⟨n', x', y', as⟩ := A
  obtain ⟨hn, hx, hy, hrel⟩ := hA
  subst hn hx hy
  have hT' : (⟨n, x, y, gs⟩ : Circ ℂ).Shape := hT
  have hp' : s + Nat.clog 2 gs.length + k + 3 ≤ p := hp
  have hlen : gs.length = as.length := hrel.length_eq
  have hj : ∀ j : ℕ,
      OpB 1 (gateMat ℂ n (gs.getD j ⟨[], []⟩)) ∧
      OpB (1 + 2 ^ k * (2 * ((2 : ℝ) ^ p)⁻¹)) (gateMat ℂ n ((as.map fun a => a.map (Round_F p)).getD j ⟨[], []⟩)) ∧
      OpB (2 ^ k * (2 * ((2 : ℝ) ^ p)⁻¹)) (gateMat ℂ n ((as.map fun a => a.map (Round_F p)).getD j ⟨[], []⟩) -
        gateMat ℂ n (gs.getD j ⟨[], []⟩)) := by
    intro j
    by_cases hj : j < gs.length
    · have hjA : j < as.length := hlen ▸ hj
      have hjs : j < (as.map fun a => a.map (Round_F p)).length := by
        rw [List.length_map]; exact hjA
      have hgj : gs.getD j ⟨[], []⟩ = gs[j] := List.getD_eq_getElem _ _ hj
      have hsj : (as.map fun a => a.map (Round_F p)).getD j ⟨[], []⟩ =
          (as[j]).map (Round_F p) := by
        rw [List.getD_eq_getElem _ _ hjs]
        simp
      rw [hgj, hsj]
      have hrj : gs[j].qubits = as[j].qubits ∧ List.Forall₂ (Close p) gs[j].mat as[j].mat :=
        (List.forall₂_iff_get.1 hrel).2 j hj hjA
      obtain ⟨hqj, hmj⟩ := hrj
      have hmem : gs[j] ∈ gs := List.getElem_mem hj
      have hS := hT'.2.2 gs[j] hmem
      have hC := hc gs[j] hmem
      have hk' := hk gs[j] hmem
      have hmA : (as[j]).mat.length = gs[j].mat.length := hmj.length_eq.symm
      have hq' : ((as[j]).map (Round_F p)).qubits
          = gs[j].qubits := hqj.symm
      have hm' : ((as[j]).map (Round_F p)).mat.length
          = 4 ^ gs[j].arity := by
        show ((as[j]).mat.map (Round_F p)).length = _
        rw [List.length_map, hmA]
        exact hS.2.2
      have hdim2 : ((as[j]).map (Round_F p)).dim
          = gs[j].dim := by
        show 2 ^ (as[j]).qubits.length = 2 ^ gs[j].qubits.length
        rw [hqj]
      have hE : ∀ a b : ℕ, a < gs[j].dim → b < gs[j].dim →
          ‖((as[j]).map (Round_F p)).entry a b
            - gs[j].entry a b‖ ≤ 2 * ((2 : ℝ) ^ p)⁻¹ := by
        intro a b _ _
        unfold RingCSPSpecCircuits.Gate.entry
        rw [hdim2]
        exact Round_entry p gs[j].mat (as[j]).mat hmj (a * gs[j].dim + b)
      exact Round_pair n k p gs[j] _ hS.1 (fun q hq => hS.2.1 q hq) hS.2.2 hC hq' hm' hk' hE
    · have h0 : gs.getD j ⟨[], []⟩ = ⟨[], []⟩ := List.getD_eq_default _ _ (by omega)
      have h0' : (as.map fun a => a.map (Round_F p)).getD j ⟨[], []⟩ = ⟨[], []⟩ :=
        List.getD_eq_default _ _ (by rw [List.length_map]; omega)
      rw [h0, h0', Round_gateMat_nil, sub_self]
      exact ⟨Round_opB_zero _, Round_opB_zero _, Round_opB_zero _⟩
  have hs1 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hs0 : (0 : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹ := by positivity
  have hB := Round_bound s k p (Nat.clog 2 gs.length) gs.length
    (Nat.le_pow_clog (by norm_num) _) hp'
  have hδ : (0 : ℝ) ≤ 2 ^ k * (2 * ((2 : ℝ) ^ p)⁻¹) := by positivity
  have hmδ : (gs.length : ℝ) * (2 ^ k * (2 * ((2 : ℝ) ^ p)⁻¹)) ≤ 1 := by linarith
  have key := opB_circMat_sub n gs (as.map fun a => a.map (Round_F p))
    (by rw [List.length_map]; exact hlen) (2 ^ k * (2 * ((2 : ℝ) ^ p)⁻¹))
    hδ hmδ (fun j => (hj j).1) (fun j => (hj j).2.1) (fun j => (hj j).2.2)
  have hbound : 2 * (gs.length : ℝ) * (2 ^ k * (2 * ((2 : ℝ) ^ p)⁻¹)) ≤ ((2 : ℝ) ^ s)⁻¹ := by
    linarith
  have hopB := opB_entry (by positivity) key (basisOf n y) (basisOf n x)
  rw [Matrix.sub_apply] at hopB
  show ‖circMat ℂ n (as.map fun a => a.map (Round_F p)) (basisOf n y) (basisOf n x)
    - circMat ℂ n gs (basisOf n y) (basisOf n x)‖ ≤ _
  exact hopB.trans hbound

end RingCSP.Circ
