/-
Paper II, Appendix A, Part G, `enc:def-blocks`: the parts of a sort have sizes differing by at
most one, and the counts of cells and blocks (`PaperII.Batch8.G.BlocksM`).
-/
import PaperII.Spec.Batch8e
import PaperII.Proofs.Enc8Numbers
import PaperII.Proofs.Enc8Locality
import PaperII.Proofs.Enc7Blocks
import PaperII.Proofs.Enc7Arith

namespace PaperII.Batch8

namespace G

namespace Enc8Blocks

open Finset

/-- A part has at least `⌊s/J⌋` elements. -/
lemma part_count_ge (J s : ℕ) (hJ : 0 < J) (g : Fin J) :
    s / J ≤ (univ.filter fun i : Fin s => Batch7.PF.part J s i hJ i.2 = g).card := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp
  set L := ((g : ℕ) * s + J - 1) / J with hLdef
  have hL1 : (g : ℕ) * s ≤ L * J := by
    have := Nat.lt_div_mul_add (a := (g : ℕ) * s + J - 1) hJ
    rw [← hLdef] at this
    omega
  have hL2 : L * J ≤ (g : ℕ) * s + J - 1 := Nat.div_mul_le_self _ _
  have hg : (g : ℕ) + 1 ≤ J := g.2
  have hsJ : s / J * J ≤ s := Nat.div_mul_le_self _ _
  have hsub : (range (s / J)).map ⟨fun t => L + t, fun a b h => by simpa using h⟩ ⊆
      ((univ.filter fun i : Fin s => Batch7.PF.part J s i hJ i.2 = g).map Fin.valEmbedding) := by
    intro i hi
    simp only [mem_map, mem_range] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    have htJ : t * J + J ≤ s := by
      have : (t + 1) * J ≤ s / J * J := Nat.mul_le_mul_right _ (by omega)
      have e : (t + 1) * J = t * J + J := by ring
      omega
    have e1 : (L + t) * J = L * J + t * J := by ring
    have e2 : ((g : ℕ) + 1) * s = (g : ℕ) * s + s := by ring
    have h1 : (L + t) * J < ((g : ℕ) + 1) * s := by omega
    have hlt : L + t < s := by
      by_contra hc; push Not at hc
      have h3 : s * J ≤ (L + t) * J := Nat.mul_le_mul_right _ hc
      have h4 : ((g : ℕ) + 1) * s ≤ J * s := Nat.mul_le_mul_right _ hg
      have e3 : s * J = J * s := Nat.mul_comm _ _
      omega
    refine mem_map.2 ⟨⟨L + t, hlt⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    apply Fin.ext
    simp only [Batch7.PF.part]
    apply le_antisymm
    · have := (Nat.div_lt_iff_lt_mul hs).2 h1
      omega
    · rw [Nat.le_div_iff_mul_le hs]; omega
  have := card_le_card hsub
  simpa using this

/-- Part (a) of `BlocksM`. -/
theorem parts_balanced (J s : ℕ) (hJ : 0 < J) (g g' : Fin J) :
    (univ.filter fun i : Fin s => Batch7.PF.part J s i hJ i.2 = g).card ≤
      (univ.filter fun i : Fin s => Batch7.PF.part J s i hJ i.2 = g').card + 1 :=
  (Batch7.Proofs.part_count J s hJ g).trans (Nat.add_le_add_right (part_count_ge J s hJ g') 1)

/-! ### Counts of cells and blocks -/

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

lemma card_filter_sum {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ] (f : α ⊕ β → γ) (g : γ) :
    (univ.filter fun z => f z = g).card =
      (univ.filter fun a => f (.inl a) = g).card + (univ.filter fun b => f (.inr b) = g).card := by
  simp only [card_filter, Fintype.sum_sum_type]

lemma M0_le {K : KeyData} {P : GParams} {b : ExtBranch K} (hb : b ∈ extBranches K P) :
    M0 P b ≤ K.n * P.Δs := by
  obtain ⟨st, h1, h2⟩ := Enc8Locality.G0_of_ext hb
  unfold M0; rw [h2]
  exact Enc8Strip.card_E_le st P.Δs fun v => (Enc8Locality.final_deg h1 v).1

lemma nrw_le {K : KeyData} {P : GParams} (b : ExtBranch K) :
    nrw (P := P) b ≤ 3 * (Hrec K P + P.kstar * Nat.clog 2 (M0 P b + 1) + 2) := by
  unfold nrw Hb; split_ifs <;> omega

lemma clog_lt_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]; exact (Nat.lt_two_pow_self).le

set_option maxHeartbeats 2000000 in
/-- Part (b) of `BlocksM`. -/
theorem blocks_counts : ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, x.Hyp B C →
    NF.Defined x → 1 ≤ x.Ngen → ∀ b ∈ extBranches (keyData x C) (params x),
      ∀ nrows ≤ nrw (P := params x) b,
      (Fintype.card (GCell x C b nrows) : ℝ) ≤
        c * (x.Ngen * ell x.Ngen ^ 2 + x.Ngen * lam x.Ngen) ∧
      ∀ g : Fin (JG x), ((univ.filter fun δ => blkG x C b nrows δ = g).card : ℝ) ≤
        c * (x.Ngen : ℝ) ^ ((3 : ℝ) / 4) * ell x.Ngen ^ 2 := by
  intro B C _ hC
  set β : ℕ := (max B 2) ^ 2
  have hβ : 4 ≤ β := Nat.pow_le_pow_left (le_max_right B 2) 2
  obtain ⟨c1, hc1, hnum⟩ := Enc8Numbers.numbers_core (3 * β + C + 2 : ℝ)
  set c2 : ℝ := 10 + 6 * β + 3 * c1 + 54 with hc2
  have hc2p : 0 < c2 := by positivity
  refine ⟨2 * c2 + 6, by positivity, ?_⟩
  intro x hx _ hN b hb nrows hnr
  set N := x.Ngen with hNdef
  set ℓ := ell N
  set L := lam N
  -- sizes
  have hn : (keyData x C).n = 2 * x.I0.n0 + 1 := rfl
  have hNn : x.I0.n0 ≤ N := by simp [N, RedInput.Ngen]
  have hNr : x.I0.r ≤ N := by simp [N, RedInput.Ngen]
  have hNsum : N = x.I0.n0 + x.I0.r := rfl
  have hnc : (NF.I1 x).further.length ≤ x.I0.r + 2 * x.I0.n0 := Batch7.Proofs.nc_le x
  have hk : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
  have hr' : (keyData x C).r' ≤ ((NF.I1 x).further.length) * β + x.U.card := by
    have := Batch7.Proofs.r'_le x hx
    have e : (keyData x C).r' = Batch7.PF.r' x := List.length_map _
    rw [e]; exact this
  have hr'N : (keyData x C).r' ≤ 3 * β * N := by
    have h1 : (NF.I1 x).further.length * β ≤ 2 * N * β := Nat.mul_le_mul_right _ (by omega)
    have h2 : x.U.card ≤ N * β := (hk.trans hNn).trans (Nat.le_mul_of_pos_right _ (by omega))
    have e : 3 * β * N = 2 * N * β + N * β := by ring
    omega
  have hD : (keyData x C).D ≤ (C + 2) * ℓ := Batch7.Proofs.D_le x hC
  have hℓ2 : 2 ≤ ℓ := Enc8Numbers.ell_ge hN
  have hL2 : 2 ≤ L := Enc8Numbers.lam_ge hN
  have hLℓ : L ≤ ℓ := by
    show Nat.clog 2 (2 * ell N) ≤ ell N
    rw [Nat.clog_le_iff_le_pow (by norm_num)]; exact Enc8Numbers.two_mul_le_two_pow _
  have hℓN : ℓ ≤ N + 2 := clog_lt_self _
  -- `H_rec`
  have hNn' : (x.I0.n0 : ℝ) ≤ N := by exact_mod_cast hNn
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hnR : ((keyData x C).n : ℝ) ≤ 2 * N + 1 := by rw [hn]; push_cast; linarith
  have hr'R : ((keyData x C).r' : ℝ) ≤ (3 * β + C + 2 : ℝ) * N := by
    have : ((keyData x C).r' : ℝ) ≤ 3 * β * N := by exact_mod_cast hr'N
    have : (0 : ℝ) ≤ (C + 2) * N := by positivity
    nlinarith
  have hDR : ((keyData x C).D : ℝ) ≤ (3 * β + C + 2 : ℝ) * ℓ := by
    have : ((keyData x C).D : ℝ) ≤ (C + 2) * ℓ := by exact_mod_cast hD
    have : (0 : ℝ) ≤ 3 * β * ℓ := by positivity
    nlinarith
  have hHrec : (Hrec (keyData x C) (params x) : ℝ) ≤ c1 * N * L :=
    (hnum (keyData x C) N hN hnR hr'R hDR).2.2.2.2.2.2.2.2.2.2
  -- `M_0` and the rows
  have hM0 : M0 (params x) b ≤ (2 * x.I0.n0 + 1) * ℓ ^ 2 := M0_le hb
  have hclog : Nat.clog 2 (M0 (params x) b + 1) ≤ 4 * ℓ := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have h1 : 2 * x.I0.n0 + 1 < 2 ^ (ℓ + 1) := by
      have : N + 2 ≤ 2 ^ ℓ := Enc8Numbers.N_le_ell; rw [pow_succ]; omega
    have h2 : ℓ ^ 2 ≤ 2 ^ (2 * ℓ) := by
      have := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := ℓ)).le 2
      rwa [← pow_mul, mul_comm] at this
    have h3 : (2 * x.I0.n0 + 1) * ℓ ^ 2 + 1 ≤ 2 ^ (ℓ + 1) * 2 ^ (2 * ℓ) := by
      have : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ (by omega)
      have := Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h1)) h2
      nlinarith
    calc M0 (params x) b + 1 ≤ 2 ^ (ℓ + 1) * 2 ^ (2 * ℓ) := by omega
      _ = 2 ^ (3 * ℓ + 1) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (4 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hks : (params x).kstar * Nat.clog 2 (M0 (params x) b + 1) ≤ 16 * N := by
    have hk1 : (params x).kstar * ℓ ≤ N + ℓ - 1 := Nat.div_mul_le_self _ _
    calc (params x).kstar * Nat.clog 2 (M0 (params x) b + 1) ≤ (params x).kstar * (4 * ℓ) :=
          Nat.mul_le_mul_left _ hclog
      _ = 4 * ((params x).kstar * ℓ) := by ring
      _ ≤ 16 * N := by
          have : ℓ ≤ N + 2 := hℓN
          have : 1 ≤ N := hN
          omega
  have hrows : (nrows : ℝ) ≤ (3 * c1 + 54) * N * L := by
    have h1 := hnr.trans (nrw_le b)
    have h1' : (nrows : ℝ) ≤ 3 * ((Hrec (keyData x C) (params x) : ℝ) + 16 * N + 2) := by
      have : nrows ≤ 3 * (Hrec (keyData x C) (params x) + 16 * N + 2) := by omega
      exact_mod_cast this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hL2' : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    have hNL' : (N : ℝ) ≤ N * L := by nlinarith only [hN1, hL2']
    have hNL : (1 : ℝ) ≤ N * L := by linarith
    linarith
  -- the cells
  have hcard : (Fintype.card (GCell x C b nrows) : ℝ) ≤ c2 * (N * ℓ ^ 2 + N * L) := by
    simp only [GCell, Fintype.card_sum, Fintype.card_fin]
    push_cast
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hℓ2R : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
    have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith only [hℓ2R]
    have hNℓ : (N : ℝ) ≤ N * ℓ ^ 2 := by nlinarith only [hNR, hℓR]
    have e1 : ((keyData x C).n : ℝ) ≤ 3 * N := by
      rw [hn]; push_cast; have : (x.I0.n0 : ℝ) ≤ N := by exact_mod_cast hNn
      linarith
    have e2 : ((keyData x C).r' : ℝ) ≤ 3 * β * N := by exact_mod_cast hr'N
    have e3 : ((NF.I1 x).further.length : ℝ) ≤ 3 * N := by
      have : (NF.I1 x).further.length ≤ 3 * N := by omega
      exact_mod_cast this
    have e4 : (x.U.card : ℝ) ≤ N := by exact_mod_cast hk.trans hNn
    have e5 : (M0 (params x) b : ℝ) ≤ 3 * N * ℓ ^ 2 := by
      have : (M0 (params x) b : ℝ) ≤ (2 * x.I0.n0 + 1 : ℕ) * (ℓ ^ 2 : ℕ) := by exact_mod_cast hM0
      push_cast at this
      have h3 : (2 * (x.I0.n0 : ℝ) + 1) ≤ 3 * N := by linarith
      have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ 2)
      linarith
    have hβR : (0 : ℝ) ≤ β := by positivity
    have hβN : 3 * (β : ℝ) * N ≤ 3 * β * (N * ℓ ^ 2) := mul_le_mul_of_nonneg_left hNℓ (by positivity)
    rw [hc2]
    have p1 : (0 : ℝ) ≤ c1 * (N * ℓ ^ 2) := by positivity
    have p2 : (0 : ℝ) ≤ (10 + 6 * β) * (N * L) := by positivity
    have p3 : (0 : ℝ) ≤ 3 * c1 * (N * ℓ ^ 2) := by positivity
    have p4 : (0 : ℝ) ≤ 54 * (N * ℓ ^ 2) := by positivity
    have p5 : (0 : ℝ) ≤ c1 * (N * L) := by positivity
    have hr2 : (2 * ((keyData x C).r' : ℝ)) ≤ 6 * β * (N * ℓ ^ 2) := by linarith
    linarith
  have hpos : (0 : ℝ) ≤ N * ℓ ^ 2 + N * L := by positivity
  refine ⟨hcard.trans (by
    have := mul_le_mul_of_nonneg_right (show c2 ≤ 2 * c2 + 6 by linarith) hpos
    linarith), ?_⟩
  intro g
  -- the blocks
  have hJ := JG_pos x
  let pc : ℕ → ℕ := fun s => (univ.filter fun i : Fin s => Batch7.PF.part (JG x) s i hJ i.2 = g).card
  have hsplit : (univ.filter fun δ => blkG x C b nrows δ = g).card =
      pc (keyData x C).n + (pc (2 * (keyData x C).r') + (pc (NF.I1 x).further.length +
        (pc x.U.card + (pc nrows + pc (M0 (params x) b))))) := by
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum]
    rfl
  have hcardeq : (Fintype.card (GCell x C b nrows) : ℝ) = ((keyData x C).n : ℝ) +
      ((2 * (keyData x C).r' : ℕ) : ℝ) + ((NF.I1 x).further.length : ℝ) + (x.U.card : ℝ) +
      (nrows : ℝ) + (M0 (params x) b : ℝ) := by
    simp only [GCell, Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have hJR : (0 : ℝ) < JG x := by exact_mod_cast hJ
  have hpc : ∀ s : ℕ, (pc s : ℝ) ≤ (s : ℝ) / JG x + 1 := by
    intro s
    have a := Batch7.Proofs.part_count (JG x) s hJ g
    have q : ((s / JG x : ℕ) : ℝ) ≤ (s : ℝ) / JG x := Nat.cast_div_le
    have : (pc s : ℝ) ≤ ((s / JG x : ℕ) : ℝ) + 1 := by exact_mod_cast a
    linarith
  have hsum : ((univ.filter fun δ => blkG x C b nrows δ = g).card : ℝ) ≤
      (Fintype.card (GCell x C b nrows) : ℝ) / JG x + 6 := by
    rw [hsplit, hcardeq]
    simp only [Nat.cast_add]
    have a1 := hpc (keyData x C).n
    have a2 := hpc (2 * (keyData x C).r')
    have a3 := hpc (NF.I1 x).further.length
    have a4 := hpc x.U.card
    have a5 := hpc nrows
    have a6 := hpc (M0 (params x) b)
    rw [add_div, add_div, add_div, add_div, add_div]
    linarith only [a1, a2, a3, a4, a5, a6]
  set J := JG x
  refine hsum.trans ?_
  -- `J ≥ N^{1/4}`
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN4 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ J := by
    show (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (max 1 ⌈(x.Ngen : ℝ) ^ ((1 : ℝ) / 4)⌉₊ : ℕ)
    push_cast
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  have hN4p : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hNN : (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = N := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have h34 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hNR (by norm_num)
  have hℓ2R : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by nlinarith
  have hLℓR : (L : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
    have : (L : ℝ) ≤ ℓ := by exact_mod_cast hLℓ
    nlinarith only [this, hℓ2R]
  have hcellJ : (Fintype.card (GCell x C b nrows) : ℝ) / J ≤ 2 * c2 * (N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le hN4p hN4)]
    refine hcard.trans ?_
    have h1 : (N : ℝ) * ℓ ^ 2 + N * L ≤ 2 * N * ℓ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hLℓR (by positivity : (0 : ℝ) ≤ N)
      linarith
    have h2 : 2 * c2 * (N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) ≤
        2 * c2 * (N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2 * J :=
      mul_le_mul_of_nonneg_left hN4 (by positivity)
    have h3 : 2 * c2 * (N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 4) = 2 * c2 * N * ℓ ^ 2 := by
      calc 2 * c2 * (N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 4)
          = 2 * c2 * ℓ ^ 2 * ((N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 2 * c2 * N * ℓ ^ 2 := by rw [hNN]; ring
    have h4 := mul_le_mul_of_nonneg_left h1 hc2p.le
    have e : c2 * (2 * N * ℓ ^ 2) = 2 * c2 * N * ℓ ^ 2 := by ring
    linarith
  have h6 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2 := one_le_mul_of_one_le_of_one_le h34 hℓR
  have e : (2 * c2 + 6) * (N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2 =
      2 * c2 * (N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2 + 6 * ((N : ℝ) ^ ((3 : ℝ) / 4) * ℓ ^ 2) := by ring
  linarith

end Enc8Blocks

open Enc8Blocks in
/-- **`enc:def-blocks`** (`BlocksM`). -/
theorem blocksM : BlocksM := ⟨parts_balanced, blocks_counts⟩

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.blocksM
