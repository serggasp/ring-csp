module

public import RingCSP.OS.Machines
public import RingCSP.OS.TreeSat
public import RingCSP.OS.Count
public import RingCSP.OS.CountArith
public import RingCSP.OS.ParBound
public import RingCSP.OS.Size
public import RingCSP.OS.FinalArith

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify RingCSPSpecSpace2

/-- `a (x + 1)^b ≤ c (x + 1)^e` for `a ≤ c`, `b ≤ e`. -/
private theorem P21_mono {a b c e : ℕ} (ha : a ≤ c) (hb : b ≤ e) (x : ℕ) :
    a * (x + 1) ^ b ≤ c * (x + 1) ^ e :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_right (Nat.succ_pos x) hb)

/-- `oaiOrder p q ≥ 0` for `1 ≤ p ≤ q`. -/
private theorem P21_order_nonneg {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) : 0 ≤ oaiOrder p q := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have h1 : (1 : ℝ) ≤ 2 * (q : ℝ) / p := by rw [le_div_iff₀ hp']; linarith
  unfold oaiOrder
  exact mul_nonneg (div_nonneg (by positivity) hp'.le) (Real.logb_nonneg (by norm_num) h1)

theorem oaiSparsify (k : ℕ) (hk : 2 ≤ k) : OaiSparsify k := by
  obtain ⟨c1, e1, h1⟩ := norm_tm
  obtain ⟨c2, e2, h2⟩ := par_tm k
  obtain ⟨c3, e3, h3⟩ := br_tm k
  obtain ⟨c4, e4, h4⟩ := node_size k
  obtain ⟨c0, h0⟩ := par_bound k hk
  obtain ⟨c5, e5, h5⟩ := final_arith k c0 hk
  refine ⟨normF, par k, br k, c0 + c1 + c2 + c3 + c4 + c5, e1 + e2 + e3 + e4 + e5,
    TMOn.mono h1 fun x => P21_mono (by omega) (by omega) _,
    TMOn.mono h2 fun x => P21_mono (by omega) (by omega) _,
    TMOn.mono h3 fun x => P21_mono (by omega) (by omega) _, ?_⟩
  intro n F hF hK p q hp hpq
  obtain ⟨hM2, hok⟩ := parM_spec hk hp hpq
  have hpar : par k p q = (parM k p q, 2 * geo k (parM k p q)) := rfl
  rw [hpar]
  simp only
  set M := parM k p q with hMdef
  have hok' : q * (Gam k * Nat.size (Cc k M * M) + 2) ≤ p * M := by
    simpa [okT] using hok
  have hx : (0 : ℝ) ≤ n + (q : ℝ) / p := by positivity
  have hD : ((Cc k M * n + 1 : ℕ) : ℝ) ≤ oaiD (c0 + c1 + c2 + c3 + c4 + c5)
      (e1 + e2 + e3 + e4 + e5) n p q :=
    (h5 n p q M hp hpq (h0 p q hp hpq).1).trans
      (polyR_mono (by omega) (by omega) hx)
  have hD0 : (0 : ℝ) ≤ oaiD (c0 + c1 + c2 + c3 + c4 + c5) (e1 + e2 + e3 + e4 + e5) n p q :=
    le_trans (by positivity) hD
  refine ⟨fun w H h => ?_, ?_, fun a => sat_iff_leaf hM2 hF hK a,
    fun a w w' H H' h hl hs h' hl' hs' => leaf_unique _ a h hl hs h' hl' hs',
    fun w H h hl v => leaf_occ hM2 hF hK h hl v, ?_, ?_⟩
  · obtain ⟨hN, hn, hk', hlen, -⟩ := node_props hM2 hF hK h
    refine ⟨hn, hk', ?_, ?_⟩
    · have : ((w.length : ℕ) : ℝ) ≤ ((Cc k M * n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ_of_le hlen
      exact this.trans hD
    · exact (h4 n H hN hn hk').trans (polyR_mono (by omega) (by omega) (Nat.cast_nonneg n))
  · have hC : 1 ≤ Cc k M * M := by
      have : 1 ≤ Cc k M := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have e : j + 2 - 1 = j + 1 := by omega
        simp only [Cc, e, geo]
        have := Nat.one_le_pow j (3 * M) (by omega)
        omega
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hcnt := nodeCount_le (br k M) (normF F)
      ⌊oaiD (c0 + c1 + c2 + c3 + c4 + c5) (e1 + e2 + e3 + e4 + e5) n p q⌋₊
      (Cc k M * n) (Gam k * n / M) (Cc k M * M) hC fun w H h => by
        obtain ⟨-, -, -, hlen, hB⟩ := node_props hM2 hF hK h
        exact ⟨hlen, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hB)⟩
    have ha := count_arith k M n p q hk hM2 hp hpq hok'
    refine hcnt.trans ?_
    rw [mul_assoc]
    have hL : ((Cc k M * n : ℕ) : ℝ) + 1 = ((Cc k M * n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hpos : (0 : ℝ) ≤ ((Cc k M * M : ℕ) : ℝ) ^ (Gam k * n / M) *
        (1 + 1 / ((Cc k M * M : ℕ) : ℝ)) ^ (Cc k M * n) := by positivity
    rw [hL]
    exact mul_le_mul hD ha hpos hD0
  · refine (h0 p q hp hpq).1.trans (mul_le_mul_of_nonneg_right ?_ (P21_order_nonneg hp hpq))
    exact_mod_cast (by omega : c0 ≤ c0 + c1 + c2 + c3 + c4 + c5)
  · refine le_trans (by exact_mod_cast (h0 p q hp hpq).2)
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (P21_order_nonneg hp hpq) _))
    exact_mod_cast (by omega : c0 ≤ c0 + c1 + c2 + c3 + c4 + c5)

theorem oaiSparsifyAll : OaiSparsifyAll := fun k hk => oaiSparsify k hk

end RingCSP.OS
