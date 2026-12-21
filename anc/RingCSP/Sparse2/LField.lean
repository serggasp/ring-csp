module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.S2Basic

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LField_pow2 (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) : pow2P pad k = 2 ^ k := by
  have gen : ∀ (l : List Unit) (n : ℕ), l.foldl (fun a _ => 2 * a) n = 2 ^ l.length * n := by
    intro l
    induction l with
    | nil => intro n; simp
    | cons x l ih => intro n; rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring
  unfold pow2P
  rw [gen, List.length_take, min_eq_left hk, mul_one]

theorem LField_size_const_list {α : Type} [HasSize α] (k : ℕ) (h : ∀ x : α, size x = k)
    (l : List α) : size l = (k + 1) * l.length + 1 := by
  have hs : ∀ m : List α, (m.map fun x => size x + 1).sum = (k + 1) * m.length := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih => rw [List.map_cons, List.sum_cons, List.length_cons, h x, ih]; ring
  rw [size_list, hs]

theorem LField_size_pad (pad : List Unit) : size pad = 2 * pad.length + 1 := by
  have h := LField_size_const_list 1 (fun x => size_unit x) pad
  omega

theorem LField_size_fl (fl : List Bool) : size fl = 2 * fl.length + 1 := by
  have h := LField_size_const_list 1 (fun x => size_bool x) fl
  omega

theorem LField_size_lt (m k : ℕ) (h : m < 2 ^ k) : size m ≤ k + 1 := by
  rw [size_nat]
  have := Nat.size_le.2 h
  omega

theorem LField_foldl_and (v : ℕ → Bool) (n : ℕ) (b : Bool) :
    (List.range n).foldl (fun c y => c && v y) b = (b && (List.range n).all v) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, List.all_append]; simp [Bool.and_assoc]

theorem LField_foldl_first (v : ℕ → Bool) (k : ℕ) :
    (List.range k).foldl (fun c y => firstUpd c y (v y)) none = (List.range k).find? v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.find?_append]
    cases h : (List.range k).find? v with
    | some i => simp [firstUpd]
    | none => by_cases hv : v k <;> simp [firstUpd, hv]

theorem LField_getD_lt (n : ℕ) (p : ℕ → Bool) (hn : 0 < n) :
    ((List.range n).find? p).getD 0 < n := by
  cases h : (List.range n).find? p with
  | none => simpa using hn
  | some i =>
    have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simpa using this

theorem LField_candP_eq (pad : List Unit) (μ t : ℕ) (hμ : μ ≤ pad.length) :
    candP pad μ t = candOf μ t := by
  unfold candP candOf
  rw [LField_pow2 pad μ hμ]

theorem LField_candOf_len (μ t : ℕ) (ht : t < 2 ^ μ) : (candOf μ t).length = μ := by
  unfold candOf
  rw [List.length_dropLast, Nat.size_eq_bits_len]
  have h1 : (2 ^ μ + t).size ≤ μ + 1 := Nat.size_le.2 (by rw [pow_succ]; omega)
  have h2 : μ < (2 ^ μ + t).size := Nat.lt_size.2 (by omega)
  omega

theorem LField_fieldOf_len (μ : ℕ) : (fieldOf μ).length = μ := by
  unfold fieldOf firstIrr
  exact LField_candOf_len μ _ (LField_getD_lt _ _ (by positivity))

theorem LField_irr (pad : List Unit) (fl : List Bool) (L : ℕ) (hL : fl.length = L)
    (h : L / 2 + 1 ≤ pad.length) :
    irrM.Runs (pad, fl) (2 * (2 ^ (L / 2 + 1) - 2)) (8 * pad.length + 8 * L + 16) (irrTest fl) := by
  subst hL
  have hP : pow2P pad (fl.length / 2 + 1) = 2 ^ (fl.length / 2 + 1) := LField_pow2 pad _ h
  have hM : ∀ y < pow2P pad (fl.length / 2 + 1) - 2,
      (Stepped.ofFun fun p : (List Unit × List Bool) × ℕ => !divides (divIdx p.2) p.1.2).Runs
        ((pad, fl), y) 1 (4 * pad.length + 4 * fl.length + 8) (!divides (divIdx y) fl) := by
    intro y hy
    rw [hP] at hy
    have hy' : y < 2 ^ (fl.length / 2 + 1) := by omega
    have hsy := LField_size_lt y (fl.length / 2 + 1) hy'
    refine (Stepped.ofFun_runs (fun p : (List Unit × List Bool) × ℕ => !divides (divIdx p.2) p.1.2)
      ((pad, fl), y)).mono le_rfl ?_
    simp only [size_prod, size_bool]
    rw [LField_size_pad, LField_size_fl]
    omega
  have hsN : size (pow2P pad (fl.length / 2 + 1) - 2) ≤ fl.length / 2 + 1 + 1 := by
    have hpos : 0 < 2 ^ (fl.length / 2 + 1) := by positivity
    rw [hP]
    exact LField_size_lt _ _ (by omega)
  have hv : (List.range (pow2P pad (fl.length / 2 + 1) - 2)).foldl
      (fun c y => c && !divides (divIdx y) fl) true = irrTest fl := by
    rw [LField_foldl_and, hP]
    simp [irrTest]
  unfold irrM
  rw [← hv]
  refine (Stepped.foldRange_runs (N := fun x : List Unit × List Bool => pow2P x.1 (x.2.length / 2 + 1) - 2)
    (M := Stepped.ofFun fun p : (List Unit × List Bool) × ℕ => !divides (divIdx p.2) p.1.2)
    (g := fun acc _ b => acc && b) (c₀ := fun _ => true) (a := (pad, fl))
    (t := fun _ => 1) (v := fun y => !divides (divIdx y) fl) 1
    (4 * pad.length + 4 * fl.length + 8) hM (fun k _ => (size_bool _).le)).mono ?_ ?_
  · simp [Finset.sum_const, Finset.card_range, hP]
    omega
  · dsimp only
    simp only [size_prod]
    rw [LField_size_pad, LField_size_fl]
    omega

theorem LField_out (pad : List Unit) (μ : ℕ) (hμ : μ ≤ pad.length) :
    candP pad μ (((List.range (pow2P pad μ)).foldl
      (fun c y => firstUpd c y (irrTest (candOf μ y))) none).getD 0) = fieldOf μ := by
  rw [LField_pow2 pad μ hμ]
  have e := LField_foldl_first (fun y => irrTest (candOf μ y)) (2 ^ μ)
  rw [e, LField_candP_eq pad μ _ hμ]
  rfl

theorem LField_outer (pad : List Unit) (μ : ℕ) (h : 2 * μ + 2 ≤ pad.length) :
    fieldM.Runs (pad, μ) (2 ^ μ * (2 * (2 ^ (μ / 2 + 1) - 2) + 1) + 2) (40 * pad.length + 40)
      (fieldOf μ) := by
  have hμ : μ ≤ pad.length := by omega
  have hμ2 : μ / 2 + 1 ≤ pad.length := by omega
  have hP := LField_pow2 pad μ hμ
  have hM : ∀ y < pow2P pad μ,
      (Stepped.mapIn (fun p : (List Unit × ℕ) × ℕ => (p.1.1, candP p.1.1 p.1.2 p.2)) irrM).Runs
        ((pad, μ), y) (2 * (2 ^ (μ / 2 + 1) - 2)) (8 * pad.length + 8 * μ + 16)
        (irrTest (candOf μ y)) := by
    intro y hy
    rw [hP] at hy
    have hy' : y < 2 ^ μ := hy
    apply Stepped.mapIn_runs
    show irrM.Runs (pad, candP pad μ y) _ _ _
    rw [LField_candP_eq pad μ y hμ]
    exact LField_irr pad (candOf μ y) μ (LField_candOf_len μ y hy') hμ2
  have hc : ∀ k ≤ pow2P pad μ, size ((List.range k).foldl
      (fun c y => firstUpd c y (irrTest (candOf μ y))) none) ≤ μ + 3 := by
    intro k hk
    rw [hP] at hk
    have e := LField_foldl_first (fun y => irrTest (candOf μ y)) k
    rw [e]
    cases h2 : (List.range k).find? (fun y => irrTest (candOf μ y)) with
    | none => simp only [size_none]; omega
    | some i =>
      have hi : i < k := List.mem_range.1 (List.mem_of_find?_eq_some h2)
      have hsi : size i ≤ μ + 1 := LField_size_lt i μ (by omega)
      rw [size_some]
      omega
  have hA := Stepped.foldRange_runs (N := fun x : List Unit × ℕ => pow2P x.1 x.2)
    (M := Stepped.mapIn (fun p : (List Unit × ℕ) × ℕ => (p.1.1, candP p.1.1 p.1.2 p.2)) irrM)
    (g := firstUpd) (c₀ := fun _ => none) (a := (pad, μ))
    (t := fun _ => 2 * (2 ^ (μ / 2 + 1) - 2)) (v := fun y => irrTest (candOf μ y))
    (μ + 3) (8 * pad.length + 8 * μ + 16) hM hc
  have hB := Stepped.bind_runs hA (Stepped.ofFun_runs
    (fun q : (List Unit × ℕ) × Option ℕ => candP q.1.1 q.1.2 (q.2.getD 0)) _)
  have hout := LField_out pad μ hμ
  have hsR := hc (pow2P pad μ) le_rfl
  have hsA : size (pad, μ) ≤ 2 * pad.length + 1 + (μ + 2) := by
    simp only [size_prod]
    rw [LField_size_pad]
    have := LField_size_lt μ μ (Nat.lt_two_pow_self)
    omega
  have hsN : size (pow2P pad μ) ≤ μ + 2 := by
    rw [hP]
    exact LField_size_lt _ _ (by have : (2:ℕ) ^ μ < 2 ^ (μ + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega); exact this)
  have hfo : size (fieldOf μ) = 2 * μ + 1 := by rw [LField_size_fl, LField_fieldOf_len]
  have hsμ : size μ ≤ μ + 1 := LField_size_lt μ μ Nat.lt_two_pow_self
  unfold fieldM
  dsimp only at hB
  rw [hout] at hB
  refine hB.mono ?_ ?_
  · rw [hP]
    simp [Finset.sum_const, Finset.card_range]
  · simp only [size_prod] at hB ⊢
    rw [LField_size_pad, hfo] at *
    omega

theorem LField_runs : ∃ C : ℕ, ∀ (pad : List Unit) (μ : ℕ), 2 * μ + 2 ≤ pad.length →
    ∃ T S : ℕ, fieldM.Runs (pad, μ) T S (fieldOf μ) ∧ T ≤ C * fieldT μ ∧
      S ≤ C * (pad.length + 2) ^ C := by
  refine ⟨40, fun pad μ h => ?_⟩
  refine ⟨2 ^ μ * (2 * (2 ^ (μ / 2 + 1) - 2) + 1) + 2, 40 * pad.length + 40,
    LField_outer pad μ h, ?_, ?_⟩
  · unfold fieldT
    have h4 : (4 : ℕ) ^ μ = 2 ^ μ * 2 ^ μ := by rw [← mul_pow]; norm_num
    have h2 : 2 ^ (μ / 2 + 1) ≤ 2 * 2 ^ μ := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [h4]
    have hx : 2 * (2 ^ (μ / 2 + 1) - 2) + 1 ≤ 4 * 2 ^ μ + 1 := by omega
    have hm := Nat.mul_le_mul_left (2 ^ μ) hx
    nlinarith
  · have h1 : pad.length + 2 ≤ (pad.length + 2) ^ 40 := Nat.le_self_pow (by norm_num) _
    have h2 := Nat.mul_le_mul_left 40 h1
    omega

end RingCSP.Sparse2
