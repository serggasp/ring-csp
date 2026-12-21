module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LGfIp
public import RingCSP.Sparse2.LExists
public import RingCSP.Sparse2.LCand
public import RingCSP.Sparse2.LIdx
public import RingCSP.Sparse2.LEntry
public import RingCSP.Sparse.LopCover

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LLop_pow2P (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) : pow2P pad k = 2 ^ k := by
  have gen : ∀ (l : List Unit) (m : ℕ), l.foldl (fun a _ => 2 * a) m = 2 ^ l.length * m := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons x l ih => intro m; simp only [List.foldl_cons, ih, List.length_cons]; ring
  unfold pow2P
  rw [gen, List.length_take, Nat.min_eq_left hk, mul_one]

theorem LLop_hash_idx (N : ℕ) (hN : 1 ≤ N) (h : ℕ × ℕ) (hh : h ∈ hashList N) :
    ∃ hi, hi < (leastPrimeAbove N - 1) * leastPrimeAbove N ∧ (hashList N)[hi]? = some h := by
  unfold hashList at hh
  rw [List.mem_flatMap] at hh
  obtain ⟨θ, hθ, hh2⟩ := hh
  rw [List.mem_map] at hh2
  obtain ⟨θ', hθ', rfl⟩ := hh2
  rw [List.mem_range'_1] at hθ
  rw [List.mem_range] at hθ'
  have hP0 : 0 < leastPrimeAbove N := by omega
  have hθ1 : θ - 1 + 1 ≤ leastPrimeAbove N - 1 := by omega
  have hb : (θ - 1) * leastPrimeAbove N + θ' < (leastPrimeAbove N - 1) * leastPrimeAbove N := by
    calc (θ - 1) * leastPrimeAbove N + θ' < (θ - 1) * leastPrimeAbove N + leastPrimeAbove N :=
          Nat.add_lt_add_left hθ' _
      _ = (θ - 1 + 1) * leastPrimeAbove N := by ring
      _ ≤ (leastPrimeAbove N - 1) * leastPrimeAbove N := Nat.mul_le_mul_right _ hθ1
  refine ⟨(θ - 1) * leastPrimeAbove N + θ', hb, ?_⟩
  rw [LIdx_hash N _ hN hb]
  have hdiv : ((θ - 1) * leastPrimeAbove N + θ') / leastPrimeAbove N = θ - 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP0, Nat.div_eq_of_lt hθ']
    simp
  have hmod : ((θ - 1) * leastPrimeAbove N + θ') % leastPrimeAbove N = θ' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hθ']
  have h1 : 1 + (θ - 1) = θ := by omega
  rw [hdiv, hmod, h1]

theorem LLop_lopsided (lc : LCtx) (hok : LCtxOK lc) :
    IsLopsided (lcN lc) (lcA lc) (lcC lc) ((lopListC lc).map List.toFinset) := by
  classical
  obtain ⟨hN, ha, hac, hpad, hP, hfl⟩ := hok
  have hμ : 1 ≤ lMu (lcN lc) (lcA lc) := by unfold lMu; omega
  have hfl_len : (lcFl lc).length = lMu (lcN lc) (lcA lc) := by rw [hfl]; exact (LExists_field _ hμ).1
  have hirr : Irreducible (polyOf (lcFl lc)) := by rw [hfl]; exact (LExists_field _ hμ).2.2
  have hpadN : lPadLen (lcN lc) (lcA lc) ≤ (lcPad lc).length := hpad
  unfold lPadLen at hpadN
  have : Fact (Irreducible (polyOf (lcFl lc))) := ⟨hirr⟩
  obtain ⟨b, hb⟩ := LGfPoly_basis (lcFl lc)
  letI : Fintype (AdjoinRoot (polyOf (lcFl lc))) := Module.fintypeOfFintype b
  have hcard : Fintype.card (AdjoinRoot (polyOf (lcFl lc))) = 2 ^ (lcFl lc).length := by
    rw [Module.card_fintype b]
    simp
  have hF : 4 ^ lcA lc * lcN lc ≤ Fintype.card (AdjoinRoot (polyOf (lcFl lc))) := by
    rw [hcard, hfl_len]
    unfold lMu
    have e : (2 : ℕ) ^ (Nat.clog 2 (lcN lc) + 2 * lcA lc) = 4 ^ lcA lc * 2 ^ Nat.clog 2 (lcN lc) := by
      rw [pow_add, pow_mul, mul_comm]
      norm_num
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) _)
  intro X Y hX hY hXY hXa hYc
  obtain ⟨g, hg, hXg, hgY⟩ :=
    RingCSP.Sparse.LopCover_lopsided b (lcN lc) (lcA lc) (lcC lc) hN ha hac hF X Y hX hY hXY hXa hYc
  rw [Finset.mem_toList] at hg
  unfold RingCSP.Sparse.lopFam at hg
  rw [Finset.mem_image] at hg
  obtain ⟨⟨⟨h, C⟩, ⟨ξF, ηF⟩⟩, hmem, hgdef⟩ := hg
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, List.mem_toFinset,
    Finset.mem_univ, and_true] at hmem
  obtain ⟨hh, hCsub, hCcard⟩ := hmem
  obtain ⟨hi, hhi, hhash⟩ := LLop_hash_idx (lcN lc) hN h hh
  have hhP : (1 + hi / leastPrimeAbove (lcN lc), hi % leastPrimeAbove (lcN lc)) = h := by
    have e := LIdx_hash (lcN lc) hi hN hhi
    rw [e] at hhash
    exact Option.some.inj hhash
  have hPc : lcP lc = leastPrimeAbove (lcN lc) := hP
  have hhi' : hi < lHL lc := by unfold lHL; rw [hPc]; exact hhi
  have hpos1 : 1 ≤ (lcFl lc).length := by rw [hfl_len]; exact hμ
  obtain ⟨xi, hxi_len, hxi⟩ := LGfIp_surj (lcFl lc) b hb ξF
  obtain ⟨eta, heta_len, heta⟩ := LGfIp_surj (lcFl lc) b hb ηF
  obtain ⟨t1, ht1, ht1e⟩ := LCand_surj (lcFl lc).length xi hxi_len
  obtain ⟨t2, ht2, ht2e⟩ := LCand_surj (lcFl lc).length eta heta_len
  have hpos : 0 < 2 ^ (lcFl lc).length := by positivity
  have hdiv : (t2 + 2 ^ (lcFl lc).length * t1) / 2 ^ (lcFl lc).length = t1 := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ht2, zero_add]
  have hmod : (t2 + 2 ^ (lcFl lc).length * t1) % 2 ^ (lcFl lc).length = t2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht2]
  have h2mu : 2 * (lcFl lc).length ≤ (lcPad lc).length := by rw [hfl_len]; omega
  have hQ : lQ lc = 2 ^ (2 * (lcFl lc).length) := by
    unfold lQ
    exact LLop_pow2P (lcPad lc) (2 * (lcFl lc).length) h2mu
  have hp : t2 + 2 ^ (lcFl lc).length * t1 < lQ lc := by
    rw [hQ, two_mul, pow_add]
    have hm := Nat.mul_le_mul_left (2 ^ (lcFl lc).length) (Nat.succ_le_of_lt ht1)
    rw [Nat.mul_succ] at hm
    linarith
  have hR : C.sort (· ≥ ·) ∈ combList (lcC lc) (lcA lc) := by
    rw [LComb_mem _ _ ha hac]
    refine ⟨?_, (Finset.sortedGT_sort C).pairwise, ?_⟩
    · rw [Finset.length_sort]; exact hCcard
    · intro x hx
      rw [Finset.mem_sort] at hx
      have := hCsub hx
      rw [Finset.mem_Icc] at this
      exact this
  have hxmem : (hi, C.sort (· ≥ ·), t2 + 2 ^ (lcFl lc).length * t1) ∈ lopIdxList lc := by
    rw [LIdx_mem lc ha hac]
    exact ⟨hhi', hR, hp⟩
  have hkey : ∀ v : ℕ, gfIp (gfPow (lcFl lc) xi v) eta = true ↔
      RingCSP.Sparse.ip b (ξF ^ v) ηF = 1 := by
    intro v
    have hl := (LGfIp_pow (lcFl lc) xi hpos1 hxi_len v).1
    rw [LGfIp_ip (lcFl lc) b hb _ eta hl heta_len]
    have hpw := (LGfIp_pow (lcFl lc) xi hpos1 hxi_len v).2
    rw [hpw, hxi, heta]
    rfl
  have hlop : (lopEntry lc (hi, C.sort (· ≥ ·), t2 + 2 ^ (lcFl lc).length * t1)).toFinset = g := by
    rw [← hgdef]
    ext v
    rw [List.mem_toFinset, LEntry_mem lc (by omega) (by omega)]
    dsimp only
    rw [hPc, LIdx_hashP, hhP, hdiv, hmod, ht1e, ht2e, Finset.mem_sort, hkey v]
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc, RingCSP.Sparse.lopG]
    tauto
  have hmemL : lopEntry lc (hi, C.sort (· ≥ ·), t2 + 2 ^ (lcFl lc).length * t1) ∈ lopListC lc := by
    unfold lopListC
    exact List.mem_map_of_mem hxmem
  exact ⟨g, List.mem_map.2 ⟨_, hmemL, hlop⟩, hXg, hgY⟩

end RingCSP.Sparse2
