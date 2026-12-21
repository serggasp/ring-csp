module

public import RingCSP.Sparse3.HMCore
public import RingCSP.Sparse3.ALit
public import RingCSP.Sparse3.ABounds
public import RingCSP.Sparse3.ANorm
public import RingCSP.Sparse3.HBFrozen

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSPSpecUniform RingCSPSpecOaiSparsify RingCSPSpecSparsify2

/-! ### Helpers on the encoding -/

/-- A list is at least as long as the numbers in its size. -/
private theorem ARuns_len_le_size (h : List (List ℕ)) : h.length ≤ size h := by
  induction h with
  | nil => simp
  | cons E h ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- `pow2P` on a long enough pad (copy of `LEntry_pow2P`, which is not imported here). -/
private theorem ARuns_pow2P (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) :
    RingCSP.Sparse2.pow2P pad k = 2 ^ k := by
  have key : ∀ (l : List Unit) (c : ℕ), l.foldl (fun a _ => 2 * a) c = c * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons a l ih => intro c; simp only [List.foldl_cons, ih, List.length_cons]; ring
  unfold RingCSP.Sparse2.pow2P
  rw [key, one_mul, List.length_take, Nat.min_eq_left hk]

/-- Every number contributes at least one bit. -/
private theorem ARuns_len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h := HMCore_encNat_len x
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- The encoding of a list of numbers `≤ B`. -/
private theorem ARuns_enc_le (B : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ B) →
    (encNats l).length ≤ l.length * (2 * B + 1)
  | [], _ => by simp [encNats]
  | x :: l, h => by
    have h1 := HMCore_encNat_len x
    have h2 : Nat.size x ≤ x := HMCore_size_self x
    have h3 : x ≤ B := h x (by simp)
    have ih := ARuns_enc_le B l (fun y hy => h y (by simp [hy]))
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : (l.length + 1) * (2 * B + 1) = (2 * B + 1) + l.length * (2 * B + 1) := by ring
    omega

/-- The `Groundwork.size` of a list of numbers `≤ B`. -/
private theorem ARuns_sizeL (B : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ B) →
    size l ≤ l.length * (B + 2) + 1
  | [], _ => by simp
  | x :: l, h => by
    have h2 : Nat.size x ≤ x := HMCore_size_self x
    have h3 : x ≤ B := h x (by simp)
    have ih := ARuns_sizeL B l (fun y hy => h y (by simp [hy]))
    simp only [size_list, List.map_cons, List.sum_cons, size_nat, List.length_cons] at ih ⊢
    have : (l.length + 1) * (B + 2) = (B + 2) + l.length * (B + 2) := by ring
    omega

/-- The length of the input word of `LemLemmaAFromHS`. -/
private theorem ARuns_inLen (n t i : ℕ) (F : CNF) :
    (encNats (t :: i :: cnfNats n F)).length =
      (2 * Nat.size t + 1) + (2 * Nat.size i + 1) + (2 * Nat.size n + 1) +
        (2 * Nat.size F.length + 1) +
        (encNats ((F.map fun C => C.length :: C.map litNat).flatten)).length := by
  simp only [encNats, cnfNats, List.flatMap_cons, List.length_append,
    List.cons_append, List.nil_append, HMCore_encNat_len]
  omega

/-- The clause part of the input has at least one number per clause. -/
private theorem ARuns_flat_len (F : CNF) :
    F.length ≤ ((F.map fun C => C.length :: C.map litNat).flatten).length := by
  induction F with
  | nil => simp
  | cons C F ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢
    omega

/-- The size of a clause on `n` variables with at most `k` literals. -/
private theorem ARuns_sizeC (n k : ℕ) (C : Clause) (h : ∀ l ∈ C, l.1 < n) (hk : C.length ≤ k) :
    size C ≤ k * (n + 3) + 1 := by
  have hs : (C.map fun l => size l + 1).sum ≤ C.length * (n + 3) := by
    have := List.sum_le_length_nsmul (C.map fun l => size l + 1) (n + 3) (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      have h1 : Nat.size l.1 ≤ l.1 := HMCore_size_self l.1
      have h2 := h l hl
      simp only [size_prod, size_nat, size_bool]
      omega)
    simpa [smul_eq_mul, List.length_map] using this
  have := Nat.mul_le_mul_right (n + 3) hk
  simp only [size_list]
  omega

/-- The size of a `k`-CNF on `n` variables. -/
private theorem ARuns_sizeF (n k : ℕ) (F : CNF) (hF : OnVars n F) (hK : IsK k F) :
    size F ≤ F.length * (k * (n + 3) + 2) + 1 := by
  have hs : (F.map fun C => size C + 1).sum ≤ F.length * (k * (n + 3) + 2) := by
    have := List.sum_le_length_nsmul (F.map fun C => size C + 1) (k * (n + 3) + 2) (fun y hy => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hy
      have := ARuns_sizeC n k C (fun l hl => hF C hC l hl) (hK C hC)
      omega)
    simpa [smul_eq_mul, List.length_map] using this
  rw [size_list]
  omega

/-- The pair part of the literal hypergraph, as it is encoded. -/
private theorem ARuns_pairs_shape : ∀ m : ℕ,
    ((((List.range m).map fun v => [2 * v, 2 * v + 1]).map fun E => E.length :: E).flatten).length
        = 3 * m ∧
      ∀ x ∈ (((List.range m).map fun v => [2 * v, 2 * v + 1]).map
          fun E => E.length :: E).flatten, x ≤ 2 * m + 1
  | 0 => by simp
  | m + 1 => by
    obtain ⟨h1, h2⟩ := ARuns_pairs_shape m
    rw [List.range_succ]
    simp only [List.map_append, List.flatten_append, List.length_append, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
      List.length_nil, List.mem_append, List.mem_cons, List.not_mem_nil] at h1 h2 ⊢
    refine ⟨by omega, ?_⟩
    rintro x (hx | hx)
    · exact (h2 x hx).trans (by omega)
    · rcases hx with rfl | rfl | (rfl | hx)
      · omega
      · omega
      · omega
      · exact hx.elim

/-- `⌈2^{(2n+k)/2^{t+1}}⌉ ≤ 2^k ⌈2^{n/2^t}⌉`. -/
private theorem ARuns_ceil (n t k : ℕ) :
    ⌈(2 : ℝ) ^ ((2 * n + k : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ))⌉₊ ≤
      2 ^ k * ⌈(2 : ℝ) ^ ((n : ℝ) / 2 ^ t)⌉₊ := by
  have hsplit : ((2 * n + k : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ)) = (n : ℝ) / 2 ^ t + (k : ℝ) / 2 ^ (t + 1) := by
    push_cast
    rw [pow_succ]
    field_simp
  have hle : (2 : ℝ) ^ ((2 * n + k : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) / 2 ^ t) * 2 ^ k := by
    rw [hsplit, Real.rpow_add (by norm_num)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast 2 k]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  refine (Nat.ceil_le_ceil hle).trans ?_
  refine Nat.ceil_le.2 ?_
  push_cast
  have h1 : (2 : ℝ) ^ ((n : ℝ) / 2 ^ t) ≤ (⌈(2 : ℝ) ^ ((n : ℝ) / 2 ^ t)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  calc (2 : ℝ) ^ ((n : ℝ) / 2 ^ t) * 2 ^ k ≤ (⌈(2 : ℝ) ^ ((n : ℝ) / 2 ^ t)⌉₊ : ℝ) * 2 ^ k :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt h2)
    _ = 2 ^ k * (⌈(2 : ℝ) ^ ((n : ℝ) / 2 ^ t)⌉₊ : ℝ) := by ring

/-- Shape of the clause part of `cnfNats`. -/
private theorem ARuns_cnf_shape (n k : ℕ) : ∀ G : CNF, OnVars n G → IsK k G →
    ((G.map fun C => C.length :: C.map litNat).flatten).length ≤ G.length * (k + 1) ∧
      ∀ x ∈ ((G.map fun C => C.length :: C.map litNat).flatten), x ≤ 2 * n + k + 1
  | [], _, _ => by simp
  | C :: G, hG, hK => by
    obtain ⟨ih1, ih2⟩ := ARuns_cnf_shape n k G (fun C' hC' => hG C' (by simp [hC']))
      (fun C' hC' => hK C' (by simp [hC']))
    have hlen : C.length ≤ k := hK C (by simp)
    have hvars : ∀ l ∈ C, l.1 < n := fun l hl => hG C (by simp) l hl
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.length_map, List.mem_append, List.mem_cons, List.length_cons] at ih1 ih2 ⊢
    constructor
    · have : (G.length + 1) * (k + 1) = (k + 1) + G.length * (k + 1) := by ring
      omega
    · rintro x (hx | hx)
      · rcases hx with rfl | hx
        · omega
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
          have := hvars l hl
          unfold litNat
          split <;> omega
      · exact ih2 x hx

/-- The size of the encoding of a `k`-CNF on `n` variables. -/
private theorem ARuns_sizeCnf (n k : ℕ) (G : CNF) (hG : OnVars n G) (hK : IsK k G) :
    size (cnfNats n G) ≤ (2 + G.length * (k + 1)) * (2 * n + k + 3 + G.length) + 1 := by
  obtain ⟨h1, h2⟩ := ARuns_cnf_shape n k G hG hK
  have hB : ∀ x ∈ cnfNats n G, x ≤ 2 * n + k + 1 + G.length := by
    intro x hx
    simp only [cnfNats, List.cons_append, List.nil_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · exact (h2 x hx).trans (by omega)
  have hlen : (cnfNats n G).length ≤ 2 + G.length * (k + 1) := by
    simp only [cnfNats, List.cons_append, List.nil_append, List.length_cons]
    omega
  have := ARuns_sizeL (2 * n + k + 1 + G.length) (cnfNats n G) hB
  have hmul : (cnfNats n G).length * (2 * n + k + 1 + G.length + 2) ≤
      (2 + G.length * (k + 1)) * (2 * n + k + 3 + G.length) :=
    Nat.mul_le_mul hlen (by omega)
  omega

/-- The size of the entry of `hsCoreM` and of the translated output. -/
private theorem ARuns_entry (k n t i : ℕ) (F : CNF) (hk : 2 ≤ k) (hnk : k ≤ n) (hF : OnVars n F)
    (hK : IsK k F) (h0 : F.contains [] = false) (q : AIn × List Unit) (hq : q.1.2.2.1 = n) :
    size ((hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?) ≤
        (2 * n + 2) ^ 2 + 2 * (2 * n + 2) ^ (k + 3) + 1 ∧
      size (aOut k (q, (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?)) ≤
        (2 + (2 * n + 2 * (2 * n + 2) ^ (k + 3)) * (k + 1)) *
          (2 * n + k + 3 + (2 * n + 2 * (2 * n + 2) ^ (k + 3))) + 1 := by
  have hwf : HsWF (2 * n) k (litHG n F) := ABounds_wf k n F hk hF hK h0
  have hs1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
  have hspec := HBFrozen_main (2 * n) k (2 ^ (t + 1)) (litHG n F) hk hs1 hwf
  cases ho : (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]? with
  | none =>
    refine ⟨by simp, ?_⟩
    have : aOut k (q, (none : Option (List ℕ × List (List ℕ)))) = ([] : List ℕ) := rfl
    rw [this]
    simp
  | some x =>
    have hx : x ∈ hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F) := List.mem_of_getElem? ho
    obtain ⟨hp1, hv1, hnd2, he2, -, -⟩ := hspec.2.1 x hx
    have hsize1 : size x.1 ≤ (2 * n + 2) ^ 2 := HMSize_set (2 * n) x.1 hp1 hv1
    have hsize2 : size x.2 ≤ 2 * (2 * n + 2) ^ (k + 3) :=
      HMSize_hyp (2 * n) k x.2 hnd2 (fun E hE => ⟨(he2 E hE).2.1, (he2 E hE).2.2.1,
        (he2 E hE).2.2.2.1⟩)
    have hlen1 : x.1.length ≤ 2 * n := HMCore_len_le (2 * n) x.1 hp1 hv1
    have hlen2 : x.2.length ≤ 2 * (2 * n + 2) ^ (k + 3) :=
      (ARuns_len_le_size x.2).trans hsize2
    obtain ⟨hOn, hIsK, -, -⟩ := ABounds_entry k n t F hk hnk hF hK h0 _ hspec x hx
    have hGlen : (cnfOfPair x).length ≤ 2 * n + 2 * (2 * n + 2) ^ (k + 3) := by
      simp only [cnfOfPair, List.length_append, List.length_map]
      have := List.length_filter_le (fun e => !complL e) x.2
      omega
    refine ⟨?_, ?_⟩
    · simp only [size_some, size_prod]
      omega
    · have hdef : aOut k (q, some x) = cnfNats n (cnfOfPair x) := by
        simp only [aOut, hq]
        rfl
      rw [hdef]
      refine (ARuns_sizeCnf n k (cnfOfPair x) hOn hIsK).trans ?_
      have h1 : (2 + (cnfOfPair x).length * (k + 1)) ≤
          2 + (2 * n + 2 * (2 * n + 2) ^ (k + 3)) * (k + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hGlen) 2
      have h2 : 2 * n + k + 3 + (cnfOfPair x).length ≤
          2 * n + k + 3 + (2 * n + 2 * (2 * n + 2) ^ (k + 3)) := by omega
      have := Nat.mul_le_mul h1 h2
      omega

/-- Monotonicity in the constant and the exponent. -/
private theorem ARuns_pw (A B X p q : ℕ) (hX : 1 ≤ X) (hpq : p ≤ q) (hAB : A ≤ B) :
    A * X ^ p ≤ B * X ^ q :=
  Nat.mul_le_mul hAB (Nat.pow_le_pow_right hX hpq)

/-- The encoding of the hypergraph of the literals. -/
private theorem ARuns_hgEnc (n : ℕ) (F : CNF) :
    (encNats (((litHG n F).map fun E => E.length :: E).flatten)).length =
      (encNats ((F.map fun C => C.length :: C.map litNat).flatten)).length +
      (encNats ((((List.range n).map fun v => [2 * v, 2 * v + 1]).map
        fun E => E.length :: E).flatten)).length := by
  simp only [litHG, List.map_append, List.flatten_append, encNats, List.flatMap_append,
    List.length_append, List.map_map, Function.comp_def, List.length_map]

/-- The length of the literal hypergraph. -/
private theorem ARuns_hgLen (n : ℕ) (F : CNF) : (litHG n F).length = F.length + n := by
  simp [litHG]

/-! ### The three cases of the machine -/

/-- The case `n < k`: one step. -/
private theorem ARuns_run_small (k n t i : ℕ) (F : CNF) (hnk : n < k) :
    (lemAM k).Runs (encNats (t :: i :: cnfNats n F)) 1
      (max (size ((t, i, n, F) : AIn)) (size (aSmall (t, i, n, F))) + 1 + 1)
      (encNats (cnfOptNats n (lemAList k n t F)[i]?)) := by
  have hout : aSmall ((t, i, n, F) : AIn) = cnfOptNats n (lemAList k n t F)[i]? := by
    have h1 : lemAList k n t F = [normF F] := by simp [lemAList, hnk]
    rw [h1]
    cases i with
    | zero => rfl
    | succ j => simp [aSmall]
  have h1 := Stepped.ofFun_runs aSmall ((t, i, n, F) : AIn)
  have hsel : aCase k ((t, i, n, F) : AIn) = .inl (t, i, n, F) := by
    simp [aCase, hnk]
  have h2 := Stepped.branch_runs_inl (M₂ := Stepped.branch id
    (Stepped.ofFun fun _ : AIn => ([] : List ℕ)) (aBigM k)) hsel h1
  have h3 : (Stepped.mapIn aDec (Stepped.branch (aCase k) (Stepped.ofFun aSmall)
      (Stepped.branch id (Stepped.ofFun fun _ : AIn => ([] : List ℕ)) (aBigM k)))).Runs
      (encNats (t :: i :: cnfNats n F)) 1
      (max (size ((t, i, n, F) : AIn)) (size (aSmall (t, i, n, F))) + 1 + 1)
      (aSmall (t, i, n, F)) :=
    Stepped.mapIn_runs (by rw [ALit_aDec]; exact h2)
  have h4 := Stepped.mapOut_runs (f := encNats) h3
  rw [← hout]
  exact h4

/-- The case of the empty clause: one step, no output. -/
private theorem ARuns_run_empty (k n t i : ℕ) (F : CNF) (hnk : ¬ n < k)
    (h0 : F.contains [] = true) :
    (lemAM k).Runs (encNats (t :: i :: cnfNats n F)) 1
      (max (size ((t, i, n, F) : AIn)) (size ([] : List ℕ)) + 1 + 1 + 1)
      (encNats (cnfOptNats n (lemAList k n t F)[i]?)) := by
  have h0' : [] ∈ F := by simpa using h0
  have hout : cnfOptNats n (lemAList k n t F)[i]? = ([] : List ℕ) := by
    have h1 : lemAList k n t F = [] := by simp [lemAList, hnk, h0']
    rw [h1]
    simp [cnfOptNats]
  have h1 := Stepped.ofFun_runs (fun _ : AIn => ([] : List ℕ)) ((t, i, n, F) : AIn)
  have hsel2 : (id : AIn ⊕ AIn → AIn ⊕ AIn) (.inl (t, i, n, F)) = .inl (t, i, n, F) := rfl
  have h2 := Stepped.branch_runs_inl (M₂ := aBigM k) hsel2 h1
  have hsel : aCase k ((t, i, n, F) : AIn) = .inr (.inl (t, i, n, F)) := by
    simp [aCase, hnk, h0']
  have h3 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun aSmall) hsel h2
  have h4 : (Stepped.mapIn aDec (Stepped.branch (aCase k) (Stepped.ofFun aSmall)
      (Stepped.branch id (Stepped.ofFun fun _ : AIn => ([] : List ℕ)) (aBigM k)))).Runs
      (encNats (t :: i :: cnfNats n F)) 1
      (max (size ((t, i, n, F) : AIn)) (size ([] : List ℕ)) + 1 + 1 + 1)
      ([] : List ℕ) :=
    Stepped.mapIn_runs (by rw [ALit_aDec]; exact h3)
  have h5 := Stepped.mapOut_runs (f := encNats) h4
  rw [hout]
  exact h5

/-- The case `n ≥ k` without the empty clause: the pad, `hsCoreM`, the translation. -/
private theorem ARuns_run_big (k n t i : ℕ) (F : CNF) (hnk : ¬ n < k)
    (h0 : F.contains [] = false) (Tc Sc : ℕ)
    (hrun : hsCoreM.Runs (2 * n, k, 2 ^ (t + 1), i, litHG n F) Tc Sc
      (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?) :
    (lemAM k).Runs (encNats (t :: i :: cnfNats n F))
      (2 * (n + t + 2) + 1 + (Tc + 1 + 1))
      (max (size ((t, i, n, F) : AIn) + (2 * size ((t, i, n, F) : AIn) + 4 * (n + t + 2) + 6))
          (max (size (((t, i, n, F) : AIn), List.replicate (n + t + 2) ()) + Sc)
            (max (size ((((t, i, n, F) : AIn), List.replicate (n + t + 2) ()),
                (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?))
              (size (aOut k ((((t, i, n, F) : AIn), List.replicate (n + t + 2) ()),
                (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?))) + 1) + 1) + 1 + 1 + 1)
      (encNats (cnfOptNats n (lemAList k n t F)[i]?)) := by
  have h0' : ¬ ([] ∈ F) := by simpa using h0
  set z : AIn := (t, i, n, F) with hz
  set pad : List Unit := List.replicate (n + t + 2) () with hpad
  have hpadlen : pad.length = n + t + 2 := by simp [hpad]
  have heq : aHsIn k (z, pad) = (2 * n, k, 2 ^ (t + 1), i, litHG n F) := by
    have hp : RingCSP.Sparse2.pow2P pad (t + 1) = 2 ^ (t + 1) :=
      ARuns_pow2P pad (t + 1) (by rw [hpadlen]; omega)
    have hr : litHGP pad n F = litHG n F := by
      unfold litHGP litHG
      rw [HBSet_rangeP pad n (by rw [hpadlen]; omega)]
    simp only [aHsIn, hp, hr, hz]
  have hmid : (Stepped.mapIn (aHsIn k) hsCoreM).Runs (z, pad) Tc Sc
      (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]? :=
    Stepped.mapIn_runs (by rw [heq]; exact hrun)
  have hof := Stepped.ofFun_runs (aOut k)
    ((z, pad), (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?)
  have hb2 := Stepped.bind_runs hmid hof
  have hpr : (RingCSP.Cont.Pack.unaryM fun y : AIn => y.2.2.1 + y.1 + 2).Runs z
      (2 * (n + t + 2)) (2 * size z + 4 * (n + t + 2) + 6) pad := by
    have := RingCSP.Sparse2.S2Basic_unaryM_runs (fun y : AIn => y.2.2.1 + y.1 + 2) z
    simpa [hz, hpad] using this
  have hb1 := Stepped.bind_runs hpr hb2
  have hsel2 : (id : AIn ⊕ AIn → AIn ⊕ AIn) (.inr z) = .inr z := rfl
  have h2 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun fun _ : AIn => ([] : List ℕ)) hsel2 hb1
  have hsel : aCase k z = .inr (.inr z) := by
    simp only [aCase, hz]
    simp [hnk, h0']
  have h3 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun aSmall) hsel h2
  have h4 := Stepped.mapIn_runs (f := aDec) (a := encNats (t :: i :: cnfNats n F))
    (by rw [ALit_aDec]; exact h3)
  have h5 := Stepped.mapOut_runs (f := encNats) h4
  have hout : aOut k ((z, pad), (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?) =
      cnfOptNats n (lemAList k n t F)[i]? := by
    have h1 : lemAList k n t F = (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F)).map cnfOfPair := by
      simp [lemAList, hnk, h0']
    rw [h1, List.getElem?_map]
    rfl
  rw [← hout]
  exact h5

/-- The size of the unary pad. -/
private theorem ARuns_size_replicate (m : ℕ) : size (List.replicate m ()) = 2 * m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ]
    simp only [size_list, List.map_cons, List.sum_cons, size_unit] at ih ⊢
    omega

/-- The constants of the state bounds. -/
private def ARuns_c0 (k C : ℕ) : ℕ :=
  (12 * k + 49) + (4 * k + 18 + C * 49 ^ (8 * k)) + (4 * k + 37 + 2 * 4 ^ (k + 3))
    + ((2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * (8 + 2 * 4 ^ (k + 3)) + 1)
    + (k * k + 2 * k + 9) + ((2 + 3 ^ k * (k + 1)) * (3 * k + 3 + 3 ^ k) + 4)

/-- The constant of `ARuns_main`. -/
private def ARuns_c (k C : ℕ) : ℕ := ARuns_c0 k C + 11 + C * 2 ^ k * 49 ^ (8 * k) + 5

theorem ARuns_main (k : ℕ) (hk : 2 ≤ k) : ∃ c e : ℕ, ∀ (n t : ℕ) (F : CNF) (i : ℕ),
    1 ≤ n → 1 ≤ t → OnVars n F → IsK k F →
    ∃ T S : ℕ, (lemAM k).Runs (encNats (t :: i :: cnfNats n F)) T S
        (encNats (cnfOptNats n (lemAList k n t F)[i]?)) ∧
      T ≤ c * ⌈(2 : ℝ) ^ ((n : ℝ) / 2 ^ t)⌉₊ *
        (2 ^ t * n + (encNats (t :: i :: cnfNats n F)).length + 1) ^ e ∧
      S ≤ c * (2 ^ t * n + (encNats (t :: i :: cnfNats n F)).length + 1) ^ e := by
  obtain ⟨C, hC⟩ := HMCore_main
  refine ⟨ARuns_c k C, 16 * k, fun n t F i hn ht hF hK => ?_⟩
  set Lw := (encNats (t :: i :: cnfNats n F)).length with hLwdef
  set X := 2 ^ t * n + Lw + 1 with hXdef
  set W := X ^ (16 * k) with hWdef
  set R := ⌈(2 : ℝ) ^ ((n : ℝ) / 2 ^ t)⌉₊ with hRdef
  have hX1 : 1 ≤ X := by omega
  have h2t : 0 < 2 ^ t := by positivity
  have hnX : n ≤ X := by
    have := Nat.le_mul_of_pos_left n h2t
    omega
  have htX : t ≤ X := by
    have h1 : t < 2 ^ t := Nat.lt_two_pow_self
    have h2 : 2 ^ t ≤ 2 ^ t * n := Nat.le_mul_of_pos_right _ hn
    omega
  have hLX : Lw ≤ X := by omega
  have hinLen : Lw = (2 * Nat.size t + 1) + (2 * Nat.size i + 1) + (2 * Nat.size n + 1) +
      (2 * Nat.size F.length + 1) +
      (encNats ((F.map fun C => C.length :: C.map litNat).flatten)).length := ARuns_inLen n t i F
  have hFl := ARuns_flat_len F
  have hFe := ARuns_len_le_enc ((F.map fun C => C.length :: C.map litNat).flatten)
  have hFX : F.length ≤ X := by omega
  have hiX : 2 * Nat.size i + 1 ≤ X := by omega
  have hflatX : (encNats ((F.map fun C => C.length :: C.map litNat).flatten)).length ≤ X := by omega
  have hR1 : 1 ≤ R := Nat.ceil_pos.2 (by positivity)
  have hW1 : 1 ≤ W := Nat.one_le_pow _ _ hX1
  have hXW : X ≤ W := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (16 * k) := Nat.pow_le_pow_right hX1 (by omega)
  have hX2W : X ^ 2 ≤ W := Nat.pow_le_pow_right hX1 (by omega)
  have hsq : X ^ 2 = X * X := sq X
  have hzeq : size ((t, i, n, F) : AIn) =
      (Nat.size t + 1) + (Nat.size i + 1) + (Nat.size n + 1) + size F := by
    simp only [size_prod, size_nat]
    ring
  have hst : Nat.size t ≤ X := le_trans (HMCore_size_self t) htX
  have hsn : Nat.size n ≤ X := le_trans (HMCore_size_self n) hnX
  by_cases hnk : n < k
  · -- the case `n < k`
    have hrun := ARuns_run_small k n t i F hnk
    obtain ⟨hOn, hIsK, hlen3, -, -⟩ := ANorm_main k n F hnk hF
    have h3 : (3 : ℕ) ^ n ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hnk.le
    have hz : size ((t, i, n, F) : AIn) ≤ (k * k + 2 * k + 9) * X := by
      have hsF : size F ≤ F.length * (k * (n + 3) + 2) + 1 := ARuns_sizeF n k F hF hK
      have hmul : F.length * (k * (n + 3) + 2) ≤ X * (k * (k + 2) + 2) :=
        Nat.mul_le_mul hFX (by
          have : k * (n + 3) ≤ k * (k + 2) := Nat.mul_le_mul_left k (by omega)
          omega)
      have hid : X * (k * (k + 2) + 2) = (k * k + 2 * k + 2) * X := by ring
      have hc : 3 * X + 4 ≤ 3 * X + 4 * X := by omega
      calc size ((t, i, n, F) : AIn) ≤ X * (k * (k + 2) + 2) + 3 * X + 4 := by omega
        _ = (k * k + 2 * k + 2) * X + 3 * X + 4 := by rw [hid]
        _ ≤ (k * k + 2 * k + 2) * X + 3 * X + 4 * X := by omega
        _ = (k * k + 2 * k + 9) * X := by ring
    have hsmall : size (aSmall ((t, i, n, F) : AIn)) ≤
        (2 + 3 ^ k * (k + 1)) * (3 * k + 3 + 3 ^ k) + 1 := by
      cases i with
      | zero =>
        have he : aSmall ((t, 0, n, F) : AIn) = cnfNats n (normF F) := rfl
        rw [he]
        refine (ARuns_sizeCnf n k (normF F) hOn hIsK).trans ?_
        have h1 : 2 + (normF F).length * (k + 1) ≤ 2 + 3 ^ k * (k + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (hlen3.trans h3)) 2
        have h2 : 2 * n + k + 3 + (normF F).length ≤ 3 * k + 3 + 3 ^ k := by
          have := hlen3.trans h3
          omega
        have := Nat.mul_le_mul h1 h2
        omega
      | succ j =>
        have he : aSmall ((t, j + 1, n, F) : AIn) = ([] : List ℕ) := rfl
        rw [he]
        simp only [size_list, List.map_nil, List.sum_nil]
        omega
    have hQ1 : size ((t, i, n, F) : AIn) ≤ ARuns_c0 k C * W := by
      calc size ((t, i, n, F) : AIn) ≤ (k * k + 2 * k + 9) * X := hz
        _ ≤ (k * k + 2 * k + 9) * W := Nat.mul_le_mul_left _ hXW
        _ ≤ ARuns_c0 k C * W := Nat.mul_le_mul_right _ (by simp only [ARuns_c0]; omega)
    have hQ2 : size (aSmall ((t, i, n, F) : AIn)) ≤ ARuns_c0 k C * W := by
      calc size (aSmall ((t, i, n, F) : AIn))
          ≤ (2 + 3 ^ k * (k + 1)) * (3 * k + 3 + 3 ^ k) + 1 := hsmall
        _ ≤ ((2 + 3 ^ k * (k + 1)) * (3 * k + 3 + 3 ^ k) + 1) * W :=
            Nat.le_mul_of_pos_right _ hW1
        _ ≤ ARuns_c0 k C * W := Nat.mul_le_mul_right _ (by simp only [ARuns_c0]; omega)
    refine ⟨_, _, hrun.mono ?_ ?_, le_rfl, le_rfl⟩
    · calc 1 = 1 * 1 * 1 := by ring
        _ ≤ ARuns_c k C * R * W :=
          Nat.mul_le_mul (Nat.mul_le_mul (by simp only [ARuns_c, ARuns_c0]; omega) hR1) hW1
    · calc max (size ((t, i, n, F) : AIn)) (size (aSmall ((t, i, n, F) : AIn))) + 1 + 1
          ≤ ARuns_c0 k C * W + 5 := by omega
        _ ≤ ARuns_c0 k C * W + 5 * W := by
            have : 5 ≤ 5 * W := Nat.le_mul_of_pos_right 5 hW1
            omega
        _ = (ARuns_c0 k C + 5) * W := by ring
        _ ≤ ARuns_c k C * W := Nat.mul_le_mul_right _ (by simp only [ARuns_c]; omega)
  · -- the case `k ≤ n`
    rw [not_lt] at hnk
    have hkX : k ≤ X := le_trans hnk hnX
    have hXX : X ≤ X * X := Nat.le_mul_of_pos_right X hX1
    have hXX1 : 1 ≤ X * X := le_trans hX1 hXX
    have hzbig : size ((t, i, n, F) : AIn) ≤ (4 * k + 9) * X ^ 2 := by
      have hsF : size F ≤ F.length * (k * (n + 3) + 2) + 1 := ARuns_sizeF n k F hF hK
      have hmul : F.length * (k * (n + 3) + 2) ≤ X * (k * (X + 3) + 2) :=
        Nat.mul_le_mul hFX (by
          have : k * (n + 3) ≤ k * (X + 3) := Nat.mul_le_mul_left k (by omega)
          omega)
      have hid : X * (k * (X + 3) + 2) = k * (X * X) + (3 * k + 2) * X := by ring
      have h1 : (3 * k + 2) * X ≤ (3 * k + 2) * (X * X) := Nat.mul_le_mul_left _ hXX
      calc size ((t, i, n, F) : AIn) ≤ X * (k * (X + 3) + 2) + 3 * X + 4 := by omega
        _ = k * (X * X) + (3 * k + 2) * X + 3 * X + 4 := by rw [hid]
        _ ≤ k * (X * X) + (3 * k + 2) * (X * X) + 3 * (X * X) + 4 * (X * X) := by omega
        _ = (4 * k + 9) * (X * X) := by ring
        _ = (4 * k + 9) * X ^ 2 := by rw [hsq]
    have hzW : size ((t, i, n, F) : AIn) ≤ (4 * k + 9) * W :=
      le_trans hzbig (Nat.mul_le_mul_left _ hX2W)
    have hone : 1 ≤ ARuns_c k C * R * W :=
      calc 1 = 1 * 1 * 1 := by ring
        _ ≤ ARuns_c k C * R * W :=
          Nat.mul_le_mul (Nat.mul_le_mul (by simp only [ARuns_c, ARuns_c0]; omega) hR1) hW1
    by_cases h0 : [] ∈ F
    · -- the formula contains the empty clause
      have h0' : F.contains [] = true := by simpa using h0
      have hrun := ARuns_run_empty k n t i F (by omega) h0'
      refine ⟨_, _, hrun.mono hone ?_, le_rfl, le_rfl⟩
      have hQ1 : size ((t, i, n, F) : AIn) ≤ ARuns_c0 k C * W :=
        le_trans hzW (Nat.mul_le_mul_right _ (by simp only [ARuns_c0]; omega))
      have hnil : size ([] : List ℕ) = 1 := by simp only [size_list, List.map_nil, List.sum_nil]
      calc max (size ((t, i, n, F) : AIn)) (size ([] : List ℕ)) + 1 + 1 + 1
          ≤ ARuns_c0 k C * W + 5 := by omega
        _ ≤ ARuns_c0 k C * W + 5 * W := by
            have : 5 ≤ 5 * W := Nat.le_mul_of_pos_right 5 hW1
            omega
        _ = (ARuns_c0 k C + 5) * W := by ring
        _ ≤ ARuns_c k C * W := Nat.mul_le_mul_right _ (by simp only [ARuns_c]; omega)
    · -- the sparsification case
      have h0' : F.contains [] = false := by simpa using h0
      have hwf := ABounds_wf k n F hk hF hK h0'
      obtain ⟨Tc, Sc, hcore, hTc, hSc⟩ :=
        hC (2 * n) k (2 ^ (t + 1)) i (litHG n F) hk Nat.one_le_two_pow hwf
      have hrun := ARuns_run_big k n t i F (by omega) h0' Tc Sc hcore
      -- the input length of `hsCoreM`
      have hY : 2 * n + hsInLen (2 * n) k (2 ^ (t + 1)) i (litHG n F) + 2 ≤ 49 * X ^ 2 := by
        have heq := HMCore_inLen (2 * n) k (2 ^ (t + 1)) i (litHG n F)
        have e1 : Nat.size (2 * n) ≤ 2 * n := HMCore_size_self _
        have e2 : Nat.size k ≤ k := HMCore_size_self _
        have e3 : Nat.size (2 ^ (t + 1)) = t + 2 := by rw [Nat.size_pow]
        have e4 : Nat.size (litHG n F).length ≤ F.length + n := by
          rw [ARuns_hgLen]; exact HMCore_size_self _
        have e5 := ARuns_hgEnc n F
        have hsh := ARuns_pairs_shape n
        have e6 := ARuns_enc_le (2 * n + 1) _ hsh.2
        rw [hsh.1] at e6
        have e7 : 3 * n * (2 * (2 * n + 1) + 1) = 12 * (n * n) + 9 * n := by ring
        have hn2 : n * n ≤ X * X := Nat.mul_le_mul hnX hnX
        rw [hsq]
        omega
      have hYpow : (2 * n + hsInLen (2 * n) k (2 ^ (t + 1)) i (litHG n F) + 2) ^ (8 * k) ≤
          49 ^ (8 * k) * W := by
        refine le_trans (Nat.pow_le_pow_left hY (8 * k)) ?_
        rw [mul_pow, ← pow_mul, hWdef]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
      -- the number of steps
      have hceil : ⌈(2 : ℝ) ^ ((((2 * n : ℕ) : ℝ) + (k : ℕ)) / ((2 ^ (t + 1) : ℕ) : ℝ))⌉₊ ≤
          2 ^ k * R := by
        have h := ARuns_ceil n t k
        rw [hRdef]
        push_cast at h ⊢
        exact h
      have hTc2 : Tc ≤ (C * 2 ^ k * 49 ^ (8 * k)) * (R * W) := by
        refine le_trans hTc ?_
        calc C * ⌈(2 : ℝ) ^ ((((2 * n : ℕ) : ℝ) + (k : ℕ)) / ((2 ^ (t + 1) : ℕ) : ℝ))⌉₊ *
              (2 * n + hsInLen (2 * n) k (2 ^ (t + 1)) i (litHG n F) + 2) ^ (8 * k)
            ≤ C * (2 ^ k * R) * (49 ^ (8 * k) * W) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left C hceil) hYpow
          _ = (C * 2 ^ k * 49 ^ (8 * k)) * (R * W) := by ring
      -- the sizes
      have hpadsize : size (List.replicate (n + t + 2) ()) = 2 * (n + t + 2) + 1 :=
        ARuns_size_replicate _
      obtain ⟨hent1, hent2⟩ :=
        ARuns_entry k n t i F hk hnk hF hK h0' (((t, i, n, F) : AIn),
          List.replicate (n + t + 2) ()) rfl
      have h4X : 2 * n + 2 ≤ 4 * X := by omega
      have hP : (2 * n + 2) ^ (k + 3) ≤ 4 ^ (k + 3) * W := by
        refine le_trans (Nat.pow_le_pow_left h4X (k + 3)) ?_
        rw [mul_pow, hWdef]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
      have hP2 : (2 * n + 2) ^ 2 ≤ 16 * W := by
        refine le_trans (Nat.pow_le_pow_left h4X 2) ?_
        rw [mul_pow, hWdef]
        have : (4 : ℕ) ^ 2 = 16 := by norm_num
        rw [this]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
      have hentW : size ((hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?) ≤
          (17 + 2 * 4 ^ (k + 3)) * W := by
        have h1 : 2 * (2 * n + 2) ^ (k + 3) ≤ 2 * (4 ^ (k + 3) * W) := Nat.mul_le_mul_left 2 hP
        have h2 : (1 : ℕ) ≤ W := hW1
        have hexp : (17 + 2 * 4 ^ (k + 3)) * W = 16 * W + 2 * (4 ^ (k + 3) * W) + 1 * W := by ring
        omega
      -- the translated output
      have houtW : size (aOut k ((((t, i, n, F) : AIn), List.replicate (n + t + 2) ()),
          (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?)) ≤
          ((2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * (8 + 2 * 4 ^ (k + 3)) + 1) * W := by
        refine le_trans hent2 ?_
        set Y3 : ℕ := X ^ (k + 3) with hY3
        have hY31 : 1 ≤ Y3 := Nat.one_le_pow _ _ hX1
        have hXY3 : X ≤ Y3 := by
          calc X = X ^ 1 := (pow_one X).symm
            _ ≤ X ^ (k + 3) := Nat.pow_le_pow_right hX1 (by omega)
        have hPY : (2 * n + 2) ^ (k + 3) ≤ 4 ^ (k + 3) * Y3 := by
          refine le_trans (Nat.pow_le_pow_left h4X (k + 3)) ?_
          rw [mul_pow, hY3]
        have hu : 2 * n + 2 * (2 * n + 2) ^ (k + 3) ≤ (2 + 2 * 4 ^ (k + 3)) * Y3 := by
          have h1 : 2 * n ≤ 2 * Y3 := by omega
          have h2 : 2 * (2 * n + 2) ^ (k + 3) ≤ 2 * (4 ^ (k + 3) * Y3) :=
            Nat.mul_le_mul_left 2 hPY
          have hexp : (2 + 2 * 4 ^ (k + 3)) * Y3 = 2 * Y3 + 2 * (4 ^ (k + 3) * Y3) := by ring
          omega
        have hf1 : 2 + (2 * n + 2 * (2 * n + 2) ^ (k + 3)) * (k + 1) ≤
            (2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * Y3 := by
          have h1 : (2 * n + 2 * (2 * n + 2) ^ (k + 3)) * (k + 1) ≤
              ((2 + 2 * 4 ^ (k + 3)) * Y3) * (k + 1) := Nat.mul_le_mul_right _ hu
          have hexp : (2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * Y3 =
              2 * Y3 + ((2 + 2 * 4 ^ (k + 3)) * Y3) * (k + 1) := by ring
          omega
        have hf2 : 2 * n + k + 3 + (2 * n + 2 * (2 * n + 2) ^ (k + 3)) ≤
            (8 + 2 * 4 ^ (k + 3)) * Y3 := by
          have h1 : k ≤ Y3 := le_trans hkX hXY3
          have h2 : 2 * n ≤ 2 * Y3 := by omega
          have hexp : (8 + 2 * 4 ^ (k + 3)) * Y3 =
              2 * Y3 + Y3 + 3 * Y3 + ((2 + 2 * 4 ^ (k + 3)) * Y3) := by ring
          omega
        have hprod := Nat.mul_le_mul hf1 hf2
        have hpow : ((2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * Y3) *
            ((8 + 2 * 4 ^ (k + 3)) * Y3) =
            ((2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * (8 + 2 * 4 ^ (k + 3))) * (Y3 * Y3) := by
          ring
        have hY3W : Y3 * Y3 ≤ W := by
          rw [hY3, hWdef, ← pow_add]
          exact Nat.pow_le_pow_right hX1 (by omega)
        have hstep : ((2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * (8 + 2 * 4 ^ (k + 3))) * (Y3 * Y3) ≤
            ((2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * (8 + 2 * 4 ^ (k + 3))) * W :=
          Nat.mul_le_mul_left _ hY3W
        have hexp2 : ((2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * (8 + 2 * 4 ^ (k + 3)) + 1) * W =
            ((2 + (2 + 2 * 4 ^ (k + 3)) * (k + 1)) * (8 + 2 * 4 ^ (k + 3))) * W + 1 * W := by ring
        have h1W : (1 : ℕ) ≤ 1 * W := by omega
        omega
      -- the four atoms against one bound
      have hQa : 3 * size ((t, i, n, F) : AIn) + 4 * (n + t + 2) + 6 ≤ ARuns_c0 k C * W := by
        have h1 : 3 * size ((t, i, n, F) : AIn) ≤ 3 * ((4 * k + 9) * W) :=
          Nat.mul_le_mul_left 3 hzW
        have h2 : X ≤ W := hXW
        have h3 : (12 * k + 49) * W = 3 * ((4 * k + 9) * W) + 8 * W + 14 * W := by ring
        have h4 : (12 * k + 49) * W ≤ ARuns_c0 k C * W :=
          Nat.mul_le_mul_right _ (by simp only [ARuns_c0]; omega)
        omega
      have hQb : size ((((t, i, n, F) : AIn), List.replicate (n + t + 2) ())) + Sc ≤
          ARuns_c0 k C * W := by
        have hsp : size ((((t, i, n, F) : AIn), List.replicate (n + t + 2) ())) =
            size ((t, i, n, F) : AIn) + (2 * (n + t + 2) + 1) := by
          rw [size_prod, hpadsize]
        have h1 : Sc ≤ C * 49 ^ (8 * k) * W := by
          refine le_trans hSc ?_
          calc C * (2 * n + hsInLen (2 * n) k (2 ^ (t + 1)) i (litHG n F) + 2) ^ (8 * k)
              ≤ C * (49 ^ (8 * k) * W) := Nat.mul_le_mul_left C hYpow
            _ = C * 49 ^ (8 * k) * W := by ring
        have h2 : (4 * k + 18 + C * 49 ^ (8 * k)) * W =
            (4 * k + 9) * W + 9 * W + C * 49 ^ (8 * k) * W := by ring
        have h3 : (4 * k + 18 + C * 49 ^ (8 * k)) * W ≤ ARuns_c0 k C * W :=
          Nat.mul_le_mul_right _ (by simp only [ARuns_c0]; omega)
        have h4 : X ≤ W := hXW
        omega
      have hQc : size (((((t, i, n, F) : AIn), List.replicate (n + t + 2) ()),
          (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?)) ≤ ARuns_c0 k C * W := by
        have hsp : size (((((t, i, n, F) : AIn), List.replicate (n + t + 2) ()),
            (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?)) =
            size ((t, i, n, F) : AIn) + (2 * (n + t + 2) + 1) +
              size ((hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?) := by
          rw [size_prod, size_prod, hpadsize]
        have h2 : (4 * k + 37 + 2 * 4 ^ (k + 3)) * W =
            (4 * k + 9) * W + 9 * W + (17 + 2 * 4 ^ (k + 3)) * W + 2 * W := by ring
        have h3 : (4 * k + 37 + 2 * 4 ^ (k + 3)) * W ≤ ARuns_c0 k C * W :=
          Nat.mul_le_mul_right _ (by simp only [ARuns_c0]; omega)
        have h4 : X ≤ W := hXW
        omega
      have hQd : size (aOut k ((((t, i, n, F) : AIn), List.replicate (n + t + 2) ()),
          (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F))[i]?)) ≤ ARuns_c0 k C * W := by
        refine le_trans houtW (Nat.mul_le_mul_right _ ?_)
        simp only [ARuns_c0]
        omega
      refine ⟨_, _, hrun.mono ?_ ?_, le_rfl, le_rfl⟩
      · calc 2 * (n + t + 2) + 1 + (Tc + 1 + 1) ≤ 11 * X + Tc := by omega
          _ ≤ 11 * (R * W) + (C * 2 ^ k * 49 ^ (8 * k)) * (R * W) := by
              have h1 : X ≤ R * W := le_trans hXW (Nat.le_mul_of_pos_left W hR1)
              have h2 : 11 * X ≤ 11 * (R * W) := Nat.mul_le_mul_left 11 h1
              omega
          _ = (11 + C * 2 ^ k * 49 ^ (8 * k)) * (R * W) := by ring
          _ ≤ ARuns_c k C * (R * W) :=
              Nat.mul_le_mul_right _ (by simp only [ARuns_c, ARuns_c0]; omega)
          _ = ARuns_c k C * R * W := by ring
      · have hbd : ARuns_c0 k C * W + 5 ≤ ARuns_c k C * W := by
          have h5 : 5 ≤ 5 * W := Nat.le_mul_of_pos_right 5 hW1
          have hexp : (ARuns_c0 k C + 5) * W = ARuns_c0 k C * W + 5 * W := by ring
          have h6 : (ARuns_c0 k C + 5) * W ≤ ARuns_c k C * W :=
            Nat.mul_le_mul_right _ (by simp only [ARuns_c]; omega)
          omega
        omega

end RingCSP.Sparse3
