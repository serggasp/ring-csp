module

public import RingCSP.Circ.Parse
public import RingCSP.Circ.MapHom
public import RingCSP.Circ.OpB

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Helpers (private, prefixed `N5_`) -/

private theorem N5_size_nat (x : ℕ) : size x ≤ x + 1 := by
  change x.size + 1 ≤ x + 1
  have : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
  omega

private theorem N5_replicate_foldl (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) [] = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; simp [List.replicate_succ]

private theorem N5_size_units (l : List Unit) : size l = 2 * l.length + 1 := by
  have hs : ∀ x : Unit, size x = 1 := fun _ => rfl
  have h : ∀ l : List Unit, (l.map fun x => size x + 1).sum = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, List.sum_cons, ih, hs, List.length_cons]
      omega
  show (l.map fun x => size x + 1).sum + 1 = _
  rw [h]

private theorem N5_flat_len (L : List Bool) : (L.flatMap fun b => [true, b]).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [List.flatMap_cons, ih]; omega

private theorem N5_encNat_len (x : ℕ) : Nat.size x ≤ (encNat x).length := by
  unfold encNat
  rw [List.length_append, N5_flat_len, List.length_singleton, ← Nat.size_eq_bits_len]
  omega

private theorem N5_encNats_ge (u v : List ℕ) (x : ℕ) :
    (encNat x).length ≤ (encNats (u ++ x :: v)).length := by
  simp only [encNats, List.flatMap_append, List.flatMap_cons, List.length_append]
  omega

private theorem N5_zcode_ge (a : ℤ) : a.natAbs ≤ zcode a := by
  unfold zcode
  split_ifs with h
  · omega
  · have : 0 < a.natAbs := Int.natAbs_pos.2 (by omega)
    omega

theorem phiI_facts : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).Monic ∧
    (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 ∧
    redOf (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = [-1, 0] := by
  have hd : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 := by
    compute_degree!
  refine ⟨by monicity!, hd, ?_⟩
  unfold redOf
  rw [hd]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, List.range_succ]

theorem gaussOutput_eq (N₁ N₂ : ℤ) (D : ℕ) :
    gaussOutput N₁ N₂ D = exactOutput [N₁, N₂] D := by
  simp [gaussOutput, exactOutput]

theorem bPadLen_approx (s p : ℕ) (A : Circ (ℤ × ℤ)) : bPadLen (approxInput s p A) = p := by
  unfold bPadLen approxInput
  rw [RingCSP.Group3.decNats_encNats]
  simp

/-- Reading the numerator and denominator of a quotient of coprime integers. -/
private theorem N5_pair (x : ℚ) (a b : ℤ) (hb : 0 < b) (hx : x = (a : ℚ) / (b : ℚ))
    (hc : Nat.Coprime a.natAbs b.natAbs) : x.num = a ∧ (x.den : ℤ) = b := by
  subst hx
  exact ⟨Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc⟩

/-- A reduced fraction `q` with power-of-two denominator: the halving step of `dyStep`. -/
private theorem N5_half (q : ℚ) (k : ℕ) (hk : q.den = 2 ^ k) :
    dyStep (q.num, q.den) = ((q / 2).num, (q / 2).den) ∧ ∃ j : ℕ, (q / 2).den = 2 ^ j := by
  rcases eq_or_ne q.num 0 with h0 | h0
  · have hq : q = 0 := Rat.num_eq_zero.1 h0
    subst hq
    refine ⟨by simp [dyStep], 0, by simp⟩
  have hc : Nat.Coprime q.num.natAbs q.den := q.reduced
  rcases Int.emod_two_eq_zero_or_one q.num with he | ho
  · -- even numerator: the denominator is `1`
    have hden : q.den = 1 := by
      by_contra hne
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · exfalso; apply hne; rw [hk, h]; rfl
        · exact h
      have h2d : 2 ∣ q.den := by rw [hk]; exact dvd_pow_self 2 (by omega)
      have h2z : (2 : ℤ) ∣ q.num := Int.dvd_of_emod_eq_zero he
      have h2n : 2 ∣ q.num.natAbs := by
        have := Int.natAbs_dvd_natAbs.2 h2z
        simpa using this
      have h1 : Nat.gcd q.num.natAbs q.den = 1 := hc
      have := Nat.dvd_gcd h2n h2d
      rw [h1] at this
      omega
    obtain ⟨t, ht⟩ : ∃ t : ℤ, q.num = 2 * t := ⟨q.num / 2, by omega⟩
    have hqt : q = 2 * (t : ℚ) := by
      have := Rat.num_div_den q
      rw [hden, Nat.cast_one, div_one, ht] at this
      push_cast at this
      linarith
    have hx : q / 2 = (t : ℚ) / ((1 : ℤ) : ℚ) := by
      rw [hqt]; push_cast; ring
    obtain ⟨hn, hd⟩ := N5_pair (q / 2) t 1 one_pos hx (by simp)
    have hd1 : dyStep (q.num, q.den) = (t, 1) := by
      have h2 : q.num / 2 = t := by omega
      simp [dyStep, h0, he, h2, hden]
    have hden2 : (q / 2).den = 1 := by exact_mod_cast hd
    refine ⟨?_, 0, ?_⟩
    · rw [hd1, hn, hden2]
    · rw [pow_zero]; exact hden2
  · -- odd numerator: the denominator doubles
    have h2 : ¬ 2 ∣ q.num.natAbs := by
      intro h
      have := Int.ofNat_dvd_left.2 h
      omega
    have hc2 : Nat.Coprime q.num.natAbs 2 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
    have hcop : Nat.Coprime q.num.natAbs (2 * q.den) := Nat.Coprime.mul_right hc2 hc
    have hx : q / 2 = (q.num : ℚ) / ((2 * (q.den : ℤ) : ℤ) : ℚ) := by
      have hqd : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      conv_lhs => rw [hqd]
      push_cast
      rw [div_div]
      ring
    have hpos : (0 : ℤ) < 2 * (q.den : ℤ) := by
      have := q.den_pos
      omega
    obtain ⟨hn, hd⟩ := N5_pair (q / 2) q.num (2 * (q.den : ℤ)) hpos hx
      (by rw [Int.natAbs_mul]; simpa using hcop)
    have hd1 : dyStep (q.num, q.den) = (q.num, 2 * q.den) := by
      have hodd : ¬ q.num % 2 = 0 := by omega
      simp [dyStep, h0, hodd]
    have hden2 : (q / 2).den = 2 * q.den := by exact_mod_cast hd
    refine ⟨?_, k + 1, ?_⟩
    · rw [hd1, hn, hden2]
    · rw [hden2, hk, pow_succ]
      ring

theorem dyNats_eq (a : ℤ) (q : ℕ) :
    dyNats a (List.replicate q ()) = ratNats ((a : ℚ) / 2 ^ q) := by
  have key : ∀ j : ℕ, (List.replicate j ()).foldl (fun s _ => dyStep s) (a, 1) =
      (((a : ℚ) / 2 ^ j).num, ((a : ℚ) / 2 ^ j).den) ∧
        ∃ k : ℕ, ((a : ℚ) / 2 ^ j).den = 2 ^ k := by
    intro j
    induction j with
    | zero => exact ⟨by simp, 0, by simp⟩
    | succ j ih =>
      obtain ⟨hst, k, hk⟩ := ih
      have hq : (a : ℚ) / 2 ^ (j + 1) = ((a : ℚ) / 2 ^ j) / 2 := by
        rw [pow_succ]; ring
      obtain ⟨h1, h2⟩ := N5_half _ k hk
      rw [List.replicate_succ', List.foldl_append, hst, hq]
      simp only [List.foldl_cons, List.foldl_nil]
      exact ⟨h1, h2⟩
  simp only [dyNats, ratNats, (key q).1]

private theorem N5_nats_map {α β : Type} (C : Circ α) (g : α → β) (f : β → List ℕ) :
    (C.map g).nats f = C.nats fun a => f (g a) := by
  simp [Circ.nats, Circ.map, Gate.map, List.map_map, Function.comp_def]

theorem bTransU_eq (s p : ℕ) (A : Circ (ℤ × ℤ)) (hA : A.Shape) :
    bTransU (approxInput s p A, List.replicate p ()) = exactInput (bCirc p A) := by
  have hf : ∀ a : ℤ × ℤ, bEntryU (List.replicate p ()) [(a.1, zcode a.2)] =
      ratNats ((a.1 : ℚ) / 2 ^ p) ++ ratNats ((a.2 : ℚ) / 2 ^ p) := by
    intro a
    simp only [bEntryU, List.getD_cons_zero, zdecC_zcode, dyNats_eq]
  have hg : ∀ a : ℤ × ℤ, [(a.1 : ℚ) / 2 ^ p, (a.2 : ℚ) / 2 ^ p].flatMap ratNats =
      ratNats ((a.1 : ℚ) / 2 ^ p) ++ ratNats ((a.2 : ℚ) / 2 ^ p) := by
    intro a
    simp [List.flatMap_cons]
  show encNats ((cParseL 1 ((RingCSP.Group3.decNats (approxInput s p A)).drop 2)).nats
      (bEntryU (List.replicate p ()))) = encNats ((bCirc p A).nats fun l => l.flatMap ratNats)
  rw [cParseL_approx s p A hA]
  unfold bCirc
  rw [N5_nats_map, N5_nats_map]
  congr 1
  congr 1
  funext a
  simp only [hf, hg]

theorem bPadLoop_runs (w : List Bool) :
    bPadLoop.Runs w (2 * bPadLen w) (4 * (size w + bPadLen w + 2))
      (List.replicate (bPadLen w) ()) := by
  have hM : ∀ y < bPadLen w,
      (Stepped.ofFun fun _ : List Bool × ℕ => ()).Runs (w, y) 1 (size w + bPadLen w + 2) () := by
    intro y hy
    refine Stepped.Runs.mono (Stepped.ofFun_runs (fun _ : List Bool × ℕ => ()) (w, y)) le_rfl ?_
    have hy' := N5_size_nat y
    have e1 : size ((w, y) : List Bool × ℕ) = size w + size y := rfl
    have e2 : size (() : Unit) = 1 := rfl
    simp only [e1, e2]
    omega
  have hc : ∀ k ≤ bPadLen w,
      size ((List.range k).foldl (fun c (_ : ℕ) => (() : Unit) :: c) []) ≤ 2 * bPadLen w + 1 := by
    intro k hk
    rw [N5_replicate_foldl, N5_size_units, List.length_replicate]
    omega
  have hr := Stepped.foldRange_runs (N := bPadLen)
    (M := Stepped.ofFun fun _ : List Bool × ℕ => ()) (g := fun acc _ _ => () :: acc)
    (c₀ := fun _ => []) (a := w) (fun _ => 1) (fun _ => ())
    (2 * bPadLen w + 1) (size w + bPadLen w + 2) hM hc
  rw [N5_replicate_foldl] at hr
  unfold bPadLoop
  refine Stepped.Runs.mono hr ?_ ?_
  · simp [Finset.sum_const, Finset.card_range]
    omega
  · have := N5_size_nat (bPadLen w)
    omega

private theorem N5_mem_forall2 {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) : ∀ b ∈ l2, ∃ a ∈ l1, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a', ha', hR⟩ := ih c hc
      exact ⟨a', List.mem_cons_of_mem _ ha', hR⟩

theorem approx_facts (p : ℕ) (T : Circ ℂ) (A : Circ (ℤ × ℤ)) (hT : T.Shape)
    (h : Approximates p T A) :
    A.Shape ∧ A.n = T.n ∧ A.m = T.m ∧ ∀ k, T.ArityLE k → A.ArityLE k := by
  obtain ⟨hn, hx, hy, hg⟩ := h
  obtain ⟨hTx, hTy, hTg⟩ := hT
  have hgate : ∀ a ∈ A.gates, ∃ g ∈ T.gates, g.qubits = a.qubits ∧
      g.mat.length = a.mat.length := by
    intro a ha
    obtain ⟨g, hg', hR⟩ := N5_mem_forall2 hg a ha
    exact ⟨g, hg', hR.1, List.Forall₂.length_eq hR.2⟩
  have hlen : T.gates.length = A.gates.length := List.Forall₂.length_eq hg
  refine ⟨⟨?_, ?_, ?_⟩, hn.symm, hlen.symm, ?_⟩
  · rw [← hx, ← hn]; exact hTx
  · rw [← hy, ← hn]; exact hTy
  · intro a ha
    obtain ⟨g, hg', hq, hl⟩ := hgate a ha
    obtain ⟨h1, h2, h3⟩ := hTg g hg'
    have har : a.arity = g.arity := by
      show a.qubits.length = g.qubits.length
      rw [hq]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hq]; exact h1
    · intro q hq'
      rw [← hn]
      exact h2 q (by rw [hq]; exact hq')
    · rw [← hl, h3, har]
  · intro k hk a ha
    obtain ⟨g, hg', hq, -⟩ := hgate a ha
    show a.qubits.length ≤ k
    rw [← hq]
    exact hk g hg'

/-- A contraction has entries of modulus at most `1`. -/
private theorem N5_norm_le (g : Gate ℂ) (hc : IsContraction g) (hl : g.mat.length = 4 ^ g.arity)
    (z : ℂ) (hz : z ∈ g.mat) : ‖z‖ ≤ 1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hdd : g.dim * g.dim = g.mat.length := by
    rw [hl]; unfold Gate.dim; rw [← mul_pow]; norm_num
  have hd0 : 0 < g.dim := by unfold Gate.dim; positivity
  have hi' : i < g.dim * g.dim := hdd ▸ hi
  have hr : i / g.dim < g.dim := Nat.div_lt_of_lt_mul hi'
  have hcm : i % g.dim < g.dim := Nat.mod_lt _ hd0
  have hidx : i / g.dim * g.dim + i % g.dim = i := by
    have := Nat.div_add_mod i g.dim
    rw [mul_comm] at this
    exact this
  have hent : g.smallMat ⟨i / g.dim, hr⟩ ⟨i % g.dim, hcm⟩ = g.mat[i] := by
    show g.entry (i / g.dim) (i % g.dim) = g.mat[i]
    unfold Gate.entry
    rw [hidx]
    simp [hi]
  have key := hc (Pi.single ⟨i % g.dim, hcm⟩ 1)
  have hmv : ∀ r' : Fin g.dim,
      Matrix.mulVec g.smallMat (Pi.single ⟨i % g.dim, hcm⟩ 1) r' =
        g.smallMat r' ⟨i % g.dim, hcm⟩ := by
    intro r'
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [hmv] at key
  have hR : ∑ r' : Fin g.dim, ‖(Pi.single (⟨i % g.dim, hcm⟩ : Fin g.dim) (1 : ℂ) : Fin g.dim → ℂ) r'‖ ^ 2 = 1 := by
    simp [Pi.single_apply, apply_ite]
  rw [hR] at key
  have h1 : ‖g.smallMat ⟨i / g.dim, hr⟩ ⟨i % g.dim, hcm⟩‖ ^ 2 ≤
      ∑ r' : Fin g.dim, ‖g.smallMat r' ⟨i % g.dim, hcm⟩‖ ^ 2 :=
    Finset.single_le_sum (f := fun r' : Fin g.dim => ‖g.smallMat r' ⟨i % g.dim, hcm⟩‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  rw [hent] at h1
  have h2 : ‖g.mat[i]‖ ^ 2 ≤ 1 := h1.trans key
  nlinarith [norm_nonneg g.mat[i]]

/-- A dyadic approximation within `2^{-p}` of a number of modulus at most `1` has numerator of
size at most `p + 2`. -/
private theorem N5_coord_bound (p : ℕ) (z : ℝ) (b : ℤ) (hz : |z| ≤ 1)
    (h : |z - (b : ℝ) / 2 ^ p| ≤ ((2 : ℝ) ^ p)⁻¹) : Nat.size b.natAbs ≤ p + 2 := by
  have hP : (1 : ℝ) ≤ 2 ^ p := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ p)
  have hinv : ((2 : ℝ) ^ p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
  have hY : |(b : ℝ) / 2 ^ p| ≤ 2 := by
    rw [abs_le] at hz h ⊢
    constructor <;> linarith [hz.1, hz.2, h.1, h.2]
  have hbY : (b : ℝ) = (b : ℝ) / 2 ^ p * 2 ^ p := by
    field_simp
  have hR : |(b : ℝ)| ≤ 2 ^ (p + 1) := by
    calc |(b : ℝ)| = |(b : ℝ) / 2 ^ p * 2 ^ p| := by rw [← hbY]
      _ = |(b : ℝ) / 2 ^ p| * 2 ^ p := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p)]
      _ ≤ 2 * 2 ^ p := mul_le_mul_of_nonneg_right hY (by positivity)
      _ = 2 ^ (p + 1) := by rw [pow_succ]; ring
  have hZ : |b| ≤ 2 ^ (p + 1) := by
    have h' : ((|b| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ (p + 1) : ℤ) : ℝ) := by
      push_cast
      exact hR
    exact_mod_cast h'
  have hN : b.natAbs ≤ 2 ^ (p + 1) := by
    have : (b.natAbs : ℤ) ≤ 2 ^ (p + 1) := by rw [Int.natCast_natAbs]; exact hZ
    exact_mod_cast this
  exact Nat.size_le.2 (lt_of_le_of_lt hN (Nat.pow_lt_pow_right (by norm_num) (by omega)))

theorem approx_entry_size (p : ℕ) (T : Circ ℂ) (A : Circ (ℤ × ℤ)) (hT : T.Shape)
    (hc : ∀ g ∈ T.gates, IsContraction g) (h : Approximates p T A) :
    ∀ g ∈ A.gates, ∀ a ∈ g.mat, Nat.size a.1.natAbs ≤ p + 2 ∧ Nat.size a.2.natAbs ≤ p + 2 := by
  obtain ⟨hn, hx, hy, hg⟩ := h
  intro g hgA a ha
  obtain ⟨gT, hgT, hR⟩ := N5_mem_forall2 hg g hgA
  obtain ⟨z, hz, hcl⟩ := N5_mem_forall2 hR.2 a ha
  have hlen := (hT.2.2 gT hgT).2.2
  have hzn := N5_norm_le gT (hc gT hgT) hlen z hz
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hzn
  have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hzn
  obtain ⟨hr1, hi1⟩ := hcl
  exact ⟨N5_coord_bound p z.re a.1 hre hr1, N5_coord_bound p z.im a.2 him hi1⟩

theorem bCirc_props (p : ℕ) (A : Circ (ℤ × ℤ)) (k : ℕ) (hA : A.Shape) (hk : A.ArityLE k) :
    (bCirc p A).Shape ∧ CoordsLen 2 (bCirc p A) ∧ (bCirc p A).n = A.n ∧
      (bCirc p A).m = A.m ∧ (bCirc p A).ArityLE k := by
  obtain ⟨hx, hy, hg⟩ := hA
  refine ⟨⟨hx, hy, ?_⟩, ?_, rfl, ?_, ?_⟩
  · intro g hg'
    simp only [bCirc, Circ.map, List.mem_map] at hg'
    obtain ⟨g0, hg0, rfl⟩ := hg'
    obtain ⟨h1, h2, h3⟩ := hg g0 hg0
    exact ⟨h1, h2, by simpa [Gate.map, Gate.arity] using h3⟩
  · intro g hg' l hl
    simp only [bCirc, Circ.map, List.mem_map] at hg'
    obtain ⟨g0, -, rfl⟩ := hg'
    simp only [Gate.map, List.mem_map] at hl
    obtain ⟨a, -, rfl⟩ := hl
    rfl
  · simp [bCirc, Circ.map, Circ.m]
  · intro g hg'
    simp only [bCirc, Circ.map, List.mem_map] at hg'
    obtain ⟨g0, hg0, rfl⟩ := hg'
    exact hk g0 hg0

/-- The height of `b / 2^p` is at most the bit length of `b` plus `p + 1`. -/
private theorem N5_height (b : ℤ) (p : ℕ) :
    heightQ ((b : ℚ) / 2 ^ p) ≤ Nat.size b.natAbs + p + 1 := by
  have hq : (b : ℚ) / 2 ^ p = Rat.divInt b (2 ^ p) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rfl
  have hpow : (2 : ℤ) ^ p ≠ 0 := by positivity
  rw [hq]
  unfold heightQ
  apply max_le
  · by_cases hb : b = 0
    · subst hb
      simp
    · have h1 : (Rat.divInt b (2 ^ p)).num.natAbs ≤ b.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.2 hb) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd b hpow))
      have := Nat.size_le_size h1
      omega
  · have h2 : ((Rat.divInt b (2 ^ p)).den : ℤ) ≤ 2 ^ p :=
      Int.le_of_dvd (by positivity) (Rat.den_dvd b (2 ^ p))
    have h3 : (Rat.divInt b (2 ^ p)).den ≤ 2 ^ p := by exact_mod_cast h2
    have h4 : (Rat.divInt b (2 ^ p)).den < 2 ^ (p + 1) :=
      lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have := Nat.size_le.2 h4
    omega

/-- The number `zcode a` occurs in the number list of `A`. -/
private theorem N5_mem_nats (A : Circ (ℤ × ℤ)) (g : Gate (ℤ × ℤ)) (hg : g ∈ A.gates)
    (a : ℤ × ℤ) (ha : a ∈ g.mat) (x : ℕ) (hx : x = zcode a.1 ∨ x = zcode a.2) :
    x ∈ A.nats (fun a => [zcode a.1, zcode a.2]) := by
  unfold Circ.nats
  refine List.mem_append_right _ ?_
  rw [List.mem_flatten]
  refine ⟨_, List.mem_map_of_mem hg, ?_⟩
  refine List.mem_append_right _ ?_
  refine List.mem_flatten.2 ⟨[zcode a.1, zcode a.2], List.mem_map_of_mem ha, ?_⟩
  rcases hx with rfl | rfl <;> simp

private theorem N5_size_input (s p : ℕ) (A : Circ (ℤ × ℤ)) (x : ℕ)
    (hx : x ∈ A.nats (fun a => [zcode a.1, zcode a.2])) :
    Nat.size x ≤ (approxInput s p A).length := by
  unfold approxInput
  have hm : x ∈ s :: p :: A.nats (fun a => [zcode a.1, zcode a.2]) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  obtain ⟨u, v, huv⟩ := List.mem_iff_append.1 hm
  rw [huv]
  exact (N5_encNat_len x).trans (N5_encNats_ge u v x)

private theorem N5_size_entry (s p : ℕ) (A : Circ (ℤ × ℤ)) (g : Gate (ℤ × ℤ)) (hg : g ∈ A.gates)
    (a : ℤ × ℤ) (ha : a ∈ g.mat) :
    Nat.size a.1.natAbs ≤ (approxInput s p A).length ∧
      Nat.size a.2.natAbs ≤ (approxInput s p A).length :=
  ⟨(Nat.size_le_size (N5_zcode_ge a.1)).trans
      (N5_size_input s p A _ (N5_mem_nats A g hg a ha _ (Or.inl rfl))),
    (Nat.size_le_size (N5_zcode_ge a.2)).trans
      (N5_size_input s p A _ (N5_mem_nats A g hg a ha _ (Or.inr rfl)))⟩

theorem bCirc_height (s p : ℕ) (A : Circ (ℤ × ℤ)) (hA : A.Shape) :
    HeightLE (p + (approxInput s p A).length + 1) (bCirc p A) := by
  intro g hg' l hl q hq
  simp only [bCirc, Circ.map, List.mem_map] at hg'
  obtain ⟨g0, hg0, rfl⟩ := hg'
  simp only [Gate.map, List.mem_map] at hl
  obtain ⟨a, ha, rfl⟩ := hl
  have h1 := N5_size_entry s p A g0 hg0 a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact le_trans (N5_height a.1 p) (by omega)
  · exact le_trans (N5_height a.2 p) (by omega)

theorem bCirc_amp (p : ℕ) (A : Circ (ℤ × ℤ)) (N : List ℤ) (D : ℕ) (hD : 1 ≤ D)
    (hN : N.length = 2)
    (h : ofFrac (Polynomial.X ^ 2 + 1) N D =
      amp ((bCirc p A).map (ofCoords (Polynomial.X ^ 2 + 1)))) :
    gaussVal (N.getD 0 0) (N.getD 1 0) D =
      amp (A.map fun a => ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / 2 ^ p) := by
  obtain ⟨n0, n1, rfl⟩ := List.length_eq_two.1 hN
  show gaussVal n0 n1 D = _
  have hI : Polynomial.eval₂ (algebraMap ℚ ℂ) Complex.I
      ((Polynomial.X ^ 2 + 1 : Polynomial ℤ).map (Int.castRingHom ℚ)) = 0 := by
    simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.eval₂_add, Complex.I_sq]
  let ψ : AdjoinRoot ((Polynomial.X ^ 2 + 1 : Polynomial ℤ).map (Int.castRingHom ℚ)) →+* ℂ :=
    AdjoinRoot.lift (algebraMap ℚ ℂ) Complex.I hI
  have hpsi : ∀ u v : ℚ, ψ (ofCoords (Polynomial.X ^ 2 + 1) [u, v]) =
      (u : ℂ) + (v : ℂ) * Complex.I := by
    intro u v
    simp [ofCoords, ψ, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, AdjoinRoot.lift_root]
  have hfrac : ψ (ofFrac (Polynomial.X ^ 2 + 1) [n0, n1] D) = gaussVal n0 n1 D := by
    show ψ (ofCoords (Polynomial.X ^ 2 + 1) [(n0 : ℚ) / D, (n1 : ℚ) / D]) = gaussVal n0 n1 D
    rw [hpsi]
    unfold gaussVal
    push_cast
    ring
  have hfun : ∀ a : ℤ × ℤ, ψ (ofCoords (Polynomial.X ^ 2 + 1)
      [(a.1 : ℚ) / 2 ^ p, (a.2 : ℚ) / 2 ^ p]) =
        ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / 2 ^ p := by
    intro a
    rw [hpsi]
    push_cast
    ring
  have hmap : ((bCirc p A).map (ofCoords (Polynomial.X ^ 2 + 1))).map ψ =
      A.map fun a => ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / 2 ^ p := by
    simp only [bCirc, Circ.map, Gate.map, List.map_map, Function.comp_def, hfun]
  calc gaussVal n0 n1 D = ψ (ofFrac (Polynomial.X ^ 2 + 1) [n0, n1] D) := hfrac.symm
    _ = ψ (amp ((bCirc p A).map (ofCoords (Polynomial.X ^ 2 + 1)))) := by rw [h]
    _ = amp (((bCirc p A).map (ofCoords (Polynomial.X ^ 2 + 1))).map ψ) := ampMap _ _ ψ _
    _ = amp (A.map fun a => ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / 2 ^ p) := by rw [hmap]

end RingCSP.Circ
