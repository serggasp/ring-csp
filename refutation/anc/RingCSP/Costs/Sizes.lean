module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.ZBound
public import RingCSP.Costs.NatsLen
public import RingCSP.Costs.KronSem

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private lemma Sizes_encNat_len (k : ℕ) : (encNat k).length = 2 * k.size + 1 := by
  simp [encNat, List.length_flatMap, Nat.size_eq_bits_len]; ring

private lemma Sizes_encNats_le (l : List ℕ) (E : ℕ) (h : ∀ y ∈ l, y < 2 ^ E) :
    (encNats l).length ≤ l.length * (2 * E + 1) := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
    have hx : x.size ≤ E := Nat.size_le.mpr (h x (by simp))
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    rw [Sizes_encNat_len]
    nlinarith

private lemma Sizes_lt_of_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x < 2 ^ (encNats l).length := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · refine lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [Sizes_encNat_len]; omega
    · exact lt_of_lt_of_le (ih hx) (Nat.pow_le_pow_right (by norm_num) (by omega))

private lemma Sizes_natAbs_sum_le {α : Type*} (l : List α) (f : α → ℤ) (B : ℕ)
    (h : ∀ x ∈ l, (f x).natAbs ≤ B) : ((l.map f).sum).natAbs ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    have := Int.natAbs_add_le (f x) (l.map f).sum
    nlinarith

private lemma Sizes_natAbs_prod_le (l : List ℤ) (B : ℕ)
    (h : ∀ x ∈ l, x.natAbs ≤ B) : l.prod.natAbs ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.prod_cons, List.length_cons, Int.natAbs_mul, pow_succ]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    rw [mul_comm]
    exact Nat.mul_le_mul h2 h1

private lemma Sizes_mem_tm (I : PInst) {c : PConstr} (hc : c ∈ I.C) {p : PVal} (hp : p ∈ c.table)
    {tm : List ℕ × ℤ} (htm : tm ∈ p) : tm.2.natAbs ∈ I.nats := by
  simp only [PInst.nats, List.mem_append, List.mem_flatten, List.mem_map, List.mem_cons]
  right
  refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩,
    List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨tm, htm, rfl⟩, by simp⟩)⟩)

private lemma Sizes_mem_plen (I : PInst) {c : PConstr} (hc : c ∈ I.C) {p : PVal} (hp : p ∈ c.table) :
    p.length ∈ I.nats := by
  simp only [PInst.nats, List.mem_append, List.mem_flatten, List.mem_map, List.mem_cons]
  right
  refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩,
    List.mem_cons_self⟩)

private lemma Sizes_kron_mem (s β : ℕ) (I : PInst) (y : ℕ) (hy : y ∈ (kronI s β I).nats) :
    y ∈ I.nats ∨ y ≤ 1 ∨
      ∃ c ∈ I.C, ∃ p ∈ c.table, y = (kronInt s β I.deg I.W p).natAbs := by
  simp only [WInst.nats, kronI, List.mem_append, List.mem_flatten, List.mem_map, List.mem_cons,
    List.length_map] at hy
  simp only [PInst.nats, List.mem_append, List.mem_flatten, List.mem_map, List.mem_cons]
  rcases hy with (((h | h | h | h) | ⟨l, ⟨a, ha, rfl⟩, h⟩) | h | h) |
    ⟨l, ⟨a, ⟨c, hc, rfl⟩, rfl⟩, h⟩
  · exact Or.inr (Or.inl (List.eq_of_mem_replicate h).le)
  · exact Or.inr (Or.inl (by omega))
  · subst h; left; simp
  · simp at h
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ⟨a, ha, rfl⟩, h⟩)))
  · subst h; left; simp
  · simp at h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (Or.inr ⟨_, ⟨c, hc, rfl⟩, List.mem_append_left _ h⟩)
    · obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hyl
      rcases hyl with h | h
      · right; left; split_ifs at h <;> omega
      · exact Or.inr (Or.inr ⟨c, hc, p, hp, h⟩)

private lemma Sizes_flatten_len {α : Type*} (l : List α) (f g : α → List ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ 2 * (g a).length) :
    ((l.map f).flatten).length ≤ 2 * ((l.map g).flatten).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

private lemma Sizes_kron_len (s β : ℕ) (I : PInst) :
    (kronI s β I).nats.length ≤ 2 * I.nats.length := by
  have h1 := Sizes_flatten_len I.C
    (fun c => c.scope.length :: c.scope ++
      ((c.table.map (kronInt s β I.deg I.W)).map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten)
    (fun c => c.scope.length :: c.scope ++ (c.table.map fun p => p.length ::
        (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten)
    (fun c _ => by
      have h2 := Sizes_flatten_len c.table
        (fun p => [if kronInt s β I.deg I.W p < 0 then 1 else 0, (kronInt s β I.deg I.W p).natAbs])
        (fun p => p.length ::
          (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten)
        (fun p _ => by simp)
      simp only [List.map_map, Function.comp_def, List.length_cons, List.length_append] at h2 ⊢
      omega)
  simp only [WInst.nats, PInst.nats, kronI, List.length_append, List.map_map, Function.comp_def,
    List.length_cons, List.length_replicate, List.length_nil] at h1 ⊢
  omega

private lemma Sizes_kidx_le (s D W : ℕ) (l : List ℕ) : kidx s D W l ≤ s * (W * (D + 1) ^ s) := by
  unfold kidx
  have := List.sum_le_length_nsmul ((List.range s).map fun i => min (l.getD i 0) W * (D + 1) ^ i)
    (W * (D + 1) ^ s) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact Nat.mul_le_mul (min_le_right _ _)
        (Nat.pow_le_pow_right (by omega) (List.mem_range.mp hi).le))
  simpa using this

private lemma Sizes_kronInt_lt (s β : ℕ) (I : PInst) {c : PConstr} (hc : c ∈ I.C) {p : PVal}
    (hp : p ∈ c.table) :
    (kronInt s β I.deg I.W p).natAbs <
      2 ^ (2 * (encNats I.nats).length + β * (s * (I.W * (I.deg + 1) ^ s))) := by
  set ℓ := (encNats I.nats).length
  set K := s * (I.W * (I.deg + 1) ^ s)
  have hlen : p.length < 2 ^ ℓ := Sizes_lt_of_mem _ _ (Sizes_mem_plen I hc hp)
  have h := Sizes_natAbs_sum_le p (fun tm => tm.2 * 2 ^ (β * kidx s I.deg I.W tm.1))
    (2 ^ ℓ * 2 ^ (β * K)) (by
      intro tm htm
      rw [Int.natAbs_mul, Int.natAbs_pow]
      have := Sizes_lt_of_mem _ _ (Sizes_mem_tm I hc hp htm)
      exact Nat.mul_le_mul this.le (by
        rw [show (2 : ℤ).natAbs = 2 from rfl]
        exact Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left _ (Sizes_kidx_le s I.deg I.W tm.1))))
  unfold kronInt
  calc _ ≤ p.length * (2 ^ ℓ * 2 ^ (β * K)) := h
    _ < 2 ^ ℓ * (2 ^ ℓ * 2 ^ (β * K)) := Nat.mul_lt_mul_of_pos_right hlen (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add]; ring_nf

/-- `(D+1)^s ≤ 2^s N^{2s}` when `D ≤ N^2`, `N ≥ 1`. -/
private lemma Sizes_box_le (s D N : ℕ) (hN : 1 ≤ N) (hD : D ≤ N * N) :
    (D + 1) ^ s ≤ 2 ^ s * N ^ (2 * s) := by
  have h1 : D + 1 ≤ 2 * N ^ 2 := by nlinarith
  calc (D + 1) ^ s ≤ (2 * N ^ 2) ^ s := Nat.pow_le_pow_left h1 s
    _ = 2 ^ s * N ^ (2 * s) := by rw [mul_pow, ← pow_mul]

private lemma Sizes_B_le (s ℓ W m : ℕ) (hW : W ≤ ℓ) (hm : m ≤ ℓ) :
    2 * ℓ + (s + 2) * (ℓ + 1) ^ 2 * (s * (W * (m * W + 1) ^ s)) + 1 ≤
      (3 + (s + 2) * s * 2 ^ s) * (ℓ + 1) ^ (2 * s + 3) := by
  set N := ℓ + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hD : m * W ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have hbox := Sizes_box_le s (m * W) N hN1 hD
  have hP : N ≤ N ^ (2 * s + 3) := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ (2 * s + 3) := Nat.pow_le_pow_right hN1 (by omega)
  have hK : (s + 2) * N ^ 2 * (s * (W * (m * W + 1) ^ s)) ≤
      (s + 2) * s * 2 ^ s * N ^ (2 * s + 3) := by
    calc (s + 2) * N ^ 2 * (s * (W * (m * W + 1) ^ s))
        ≤ (s + 2) * N ^ 2 * (s * (N * (2 ^ s * N ^ (2 * s)))) := by gcongr; omega
      _ = (s + 2) * s * 2 ^ s * N ^ (2 * s + 3) := by ring
  nlinarith

private lemma Sizes_len_le (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [Sizes_encNat_len]; omega

theorem preC_size (s : ℕ) : ∃ a b : ℕ, ∀ I : PInst, I.WellFormed s →
    (encNats (kronI s (kβ s (encNats I.nats)) I).nats).length ≤
      a * ((encNats I.nats).length + 1) ^ b := by
  refine ⟨2 * (2 * (3 + (s + 2) * s * 2 ^ s) + 1), 2 * s + 4, fun I _ => ?_⟩
  have hge := nats_length_ge I
  have hB := Sizes_B_le s (encNats I.nats).length I.W I.C.length (by omega) (by omega)
  set ℓ := (encNats I.nats).length with hℓ
  set B := 2 * ℓ + kβ s (encNats I.nats) * (s * (I.W * (I.deg + 1) ^ s)) with hBdef
  have hBeq : B + 1 = 2 * ℓ + (s + 2) * (ℓ + 1) ^ 2 * (s * (I.W * (I.C.length * I.W + 1) ^ s)) + 1 := by
    simp [hBdef, kβ, PInst.deg, hℓ]
  have hel : ∀ y ∈ (kronI s (kβ s (encNats I.nats)) I).nats, y < 2 ^ (B + 1) := by
    intro y hy
    rcases Sizes_kron_mem _ _ I y hy with h | h | ⟨c, hc, p, hp, rfl⟩
    · exact lt_of_lt_of_le (Sizes_lt_of_mem _ _ h) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · calc y < 2 := by omega
        _ = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    · exact lt_of_lt_of_le (Sizes_kronInt_lt s _ I hc hp)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 := Sizes_encNats_le _ _ hel
  have h2 := Sizes_kron_len s (kβ s (encNats I.nats)) I
  have h3 := Sizes_len_le I.nats
  rw [← hℓ] at h3
  set c := 3 + (s + 2) * s * 2 ^ s
  set P := (ℓ + 1) ^ (2 * s + 3)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hpow : (ℓ + 1) ^ (2 * s + 4) = (ℓ + 1) * P := by rw [pow_succ]; ring
  rw [hpow]
  have hBP : B + 1 ≤ c * P := hBeq ▸ hB
  calc (encNats (kronI s (kβ s (encNats I.nats)) I).nats).length
      ≤ (kronI s (kβ s (encNats I.nats)) I).nats.length * (2 * (B + 1) + 1) := h1
    _ ≤ (2 * (ℓ + 1)) * (2 * (c * P) + P) := by gcongr; omega
    _ = 2 * (2 * c + 1) * ((ℓ + 1) * P) := by ring

private lemma Sizes_WZ_le (J : WInst) (V : ℕ) (h : ∀ c ∈ J.C, ∀ z ∈ c.table, z.natAbs ≤ V) :
    J.Z.natAbs ≤ 2 ^ J.n * V ^ J.C.length := by
  classical
  have hterm : ∀ φ : Fin J.n → Bool,
      |(if J.Sat (J.asgn φ) then (J.C.map fun c => c.val (J.asgn φ)).prod else 0 : ℤ)| ≤
        ((V ^ J.C.length : ℕ) : ℤ) := by
    intro φ
    split_ifs
    · have := Sizes_natAbs_prod_le (J.C.map fun c => c.val (J.asgn φ)) V (by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        unfold WConstr.val
        rw [List.getD_eq_getElem?_getD]
        cases hx : c.table[Nat.ofDigits 2 (c.scope.map fun x => if J.asgn φ x then 1 else 0)]? with
        | none => simp
        | some z => simpa using h c hc z (List.mem_of_getElem? hx))
      rw [List.length_map] at this
      rw [← Int.natCast_natAbs]
      exact_mod_cast this
    · simp
  zify
  unfold WInst.Z
  calc _ ≤ ∑ φ : Fin J.n → Bool,
        |(if J.Sat (J.asgn φ) then (J.C.map fun c => c.val (J.asgn φ)).prod else 0 : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _φ : Fin J.n → Bool, ((V ^ J.C.length : ℕ) : ℤ) := Finset.sum_le_sum fun φ _ => hterm φ
    _ = _ := by simp

private lemma Sizes_out_mem (s : ℕ) (I : PInst) (y : ℕ) (hy : y ∈ I.outNats s) :
    y ≤ 1 ∨ ∃ e, y = ((I.Z s).coeff e).natAbs := by
  simp only [PInst.outNats, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
  obtain ⟨r, -, h | h⟩ := hy
  · left; split_ifs at h <;> omega
  · exact Or.inr ⟨_, h⟩

private lemma Sizes_out_len (s : ℕ) (I : PInst) :
    (I.outNats s).length = 2 * (I.deg + 1) ^ s := by
  simp [PInst.outNats, List.length_flatMap]
  ring

theorem outC_size (s : ℕ) : ∃ a b : ℕ, ∀ I : PInst, I.WellFormed s →
    (intWord (MvPolynomial.eval (kpt s (kβ s (encNats I.nats)) I.deg) (I.Z s))).length ≤
        a * ((encNats I.nats).length + 1) ^ b ∧
      (encNats (I.outNats s)).length ≤ a * ((encNats I.nats).length + 1) ^ b := by
  refine ⟨(3 + (s + 2) * s * 2 ^ s) + 3 + 2 * 2 ^ s * (2 * s + 7), 2 * s + 4, fun I hI => ?_⟩
  have hge := nats_length_ge I
  have hB := Sizes_B_le s (encNats I.nats).length I.W I.C.length (by omega) (by omega)
  set ℓ := (encNats I.nats).length with hℓ
  set B := 2 * ℓ + kβ s (encNats I.nats) * (s * (I.W * (I.deg + 1) ^ s)) with hBdef
  have hBeq : B + 1 = 2 * ℓ + (s + 2) * (ℓ + 1) ^ 2 * (s * (I.W * (I.C.length * I.W + 1) ^ s)) + 1 := by
    simp [hBdef, kβ, PInst.deg, hℓ]
  set c := 3 + (s + 2) * s * 2 ^ s
  set P := (ℓ + 1) ^ (2 * s + 3)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hpow : (ℓ + 1) ^ (2 * s + 4) = (ℓ + 1) * P := by rw [pow_succ]; ring
  rw [hpow]
  have hBP : B + 1 ≤ c * P := hBeq ▸ hB
  have hX : ℓ + 1 ≤ (ℓ + 1) * P := Nat.le_mul_of_pos_right _ hP1
  constructor
  · rw [← kronI_Z s _ I hI]
    have hZ := Sizes_WZ_le (kronI s (kβ s (encNats I.nats)) I) (2 ^ B) (by
      intro c' hc' z hz
      simp only [kronI, List.mem_map] at hc'
      obtain ⟨c, hc, rfl⟩ := hc'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      exact (Sizes_kronInt_lt s _ I hc hp).le)
    have hlt : ((kronI s (kβ s (encNats I.nats)) I).Z).natAbs < 2 ^ (I.n + B * I.C.length + 1) := by
      calc _ ≤ 2 ^ I.n * (2 ^ B) ^ I.C.length := by simpa [kronI] using hZ
        _ = 2 ^ (I.n + B * I.C.length) := by rw [← pow_mul, ← pow_add]
        _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hsz := Nat.size_le.mpr hlt
    have hBm : B * I.C.length ≤ c * P * (ℓ + 1) := Nat.mul_le_mul (by omega) (by omega)
    simp only [intWord, natWord, List.length_cons, Nat.size_eq_bits_len]
    calc _ ≤ ℓ + c * P * (ℓ + 1) + 2 := by omega
      _ ≤ 3 * ((ℓ + 1) * P) + c * ((ℓ + 1) * P) := by
        have : c * P * (ℓ + 1) = c * ((ℓ + 1) * P) := by ring
        omega
      _ = (c + 3) * ((ℓ + 1) * P) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have hel : ∀ y ∈ I.outNats s, y < 2 ^ (I.n + (I.W * s + I.W) * I.C.length + 1) := by
      intro y hy
      rcases Sizes_out_mem s I y hy with h | ⟨e, rfl⟩
      · calc y < 2 := by omega
          _ = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      · have hc := Z_coeff_le s I hI e
        rw [← Int.natCast_natAbs] at hc
        have hc' : ((I.Z s).coeff e).natAbs ≤ 2 ^ I.n * ((I.W + 1) ^ s * 2 ^ I.W) ^ I.C.length := by
          exact_mod_cast hc
        have hW : I.W + 1 ≤ 2 ^ I.W := Nat.lt_two_pow_self
        calc _ ≤ 2 ^ I.n * ((I.W + 1) ^ s * 2 ^ I.W) ^ I.C.length := hc'
          _ ≤ 2 ^ I.n * ((2 ^ I.W) ^ s * 2 ^ I.W) ^ I.C.length := by gcongr
          _ = 2 ^ (I.n + (I.W * s + I.W) * I.C.length) := by
            rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
          _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h1 := Sizes_encNats_le _ _ hel
    rw [Sizes_out_len] at h1
    set N := ℓ + 1 with hN
    have hN1 : 1 ≤ N := by omega
    have hbox := Sizes_box_le s I.deg N hN1 (Nat.mul_le_mul (by omega) (by omega))
    have hWm : (I.W * s + I.W) * I.C.length ≤ (s + 1) * (N * N) := by
      calc (I.W * s + I.W) * I.C.length = (s + 1) * (I.W * I.C.length) := by ring
        _ ≤ (s + 1) * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    have hNN : N ≤ N * N := Nat.le_mul_of_pos_right _ hN1
    have hE : 2 * (I.n + (I.W * s + I.W) * I.C.length + 1) + 1 ≤ (2 * s + 7) * (N * N) := by
      nlinarith
    have hP2 : N ^ (2 * s) * (N * N) ≤ N * P := by
      calc N ^ (2 * s) * (N * N) = N ^ (2 * s + 2) := by ring
        _ ≤ N ^ (2 * s + 4) := Nat.pow_le_pow_right hN1 (by omega)
        _ = N * P := by rw [pow_succ]; ring
    calc _ ≤ 2 * (I.deg + 1) ^ s * (2 * (I.n + (I.W * s + I.W) * I.C.length + 1) + 1) := h1
      _ ≤ 2 * (2 ^ s * N ^ (2 * s)) * ((2 * s + 7) * (N * N)) := by gcongr
      _ = 2 * 2 ^ s * (2 * s + 7) * (N ^ (2 * s) * (N * N)) := by ring
      _ ≤ 2 * 2 ^ s * (2 * s + 7) * (N * P) := Nat.mul_le_mul_left _ hP2
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end RingCSP.Costs
