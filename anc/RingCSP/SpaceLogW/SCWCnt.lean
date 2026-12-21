module

public import RingCSP.SpaceLogW.SCWPy
public import RingCSP.Cont.SCIE
public import RingCSP.WFree.Fourier

@[expose] public section

namespace RingCSP.SpaceLogW

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp RingCSP.WFree RingCSP.Unif

private theorem SCWCnt_foldl_add (v : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun c y => c + v y) 0 = ∑ y ∈ Finset.range k, v y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih, Finset.sum_range_succ]

private theorem SCWCnt_len_lt_size {α : Type} [HasSize α] (l : List α) : l.length + 1 ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons x l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem SCWCnt_size_lt (q N n x : ℕ) (h : x < 2 ^ N * q ^ n) :
    size x ≤ N + n * Nat.size q + 1 := by
  rw [size_nat]
  have h1 : q ^ n ≤ (2 ^ Nat.size q) ^ n := Nat.pow_le_pow_left (Nat.lt_size_self q).le n
  rw [← pow_mul, mul_comm] at h1
  have h2 : x < 2 ^ (N + n * Nat.size q) := by
    rw [pow_add]; exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ h1)
  have := Nat.size_le.2 h2
  omega

private theorem SCWCnt_count (Q : CntQ) (hq : 2 ≤ Q.q) (i : ℕ) :
    0 ≤ ieCountZ (toSC Q.t) Q.J.toFinset Q.Y.toFinset Q.r i ∧
    (ieCountZ (toSC Q.t) Q.J.toFinset Q.Y.toFinset Q.r i).toNat < Q.q ^ Q.K ∧
    (setWt (toSC Q.t).wtOf Q.J.toFinset < i →
      ieCountZ (toSC Q.t) Q.J.toFinset Q.Y.toFinset Q.r i = 0) := by
  rw [ieCountZ_eq]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [Int.toNat_natCast]
    calc _ ≤ Q.J.toFinset.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ Q.J.toFinset.card := Finset.card_powerset _
      _ ≤ 2 ^ Q.J.length := Nat.pow_le_pow_right (by norm_num) (List.toFinset_card_le _)
      _ ≤ Q.q ^ Q.J.length := Nat.pow_le_pow_left hq _
      _ < Q.q ^ Q.K := Nat.pow_lt_pow_right hq (by simp [CntQ.K])
  · intro hi
    norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro J' hJ' ⟨-, hw, -⟩
    have : setWt (toSC Q.t).wtOf J' ≤ setWt (toSC Q.t).wtOf Q.J.toFinset := by
      unfold setWt; exact Finset.sum_le_sum_of_subset (Finset.mem_powerset.1 hJ')
    omega

private theorem SCWCnt_cntTerm_lt (z : (CntQ × ℕ) × ℕ) (h : 0 < z.1.1.M) : cntTerm z < z.1.1.M := by
  unfold cntTerm
  dsimp only
  split_ifs <;> exact Nat.mod_lt _ h

/-- **C2.** One count, by `lem:space-w` with `β = 1` (the prime `q` above the degree and `a`). -/
theorem cntM_runs : ∃ c : ℕ, ∀ Q : CntQ, Q.q.Prime → Q.J.Nodup → Q.Y.Nodup →
    setWt (toSC Q.t).wtOf Q.J.toFinset + 2 ≤ Q.q → Q.a + 2 ≤ Q.q →
    ∃ T S : ℕ, cntM.Runs Q T S (ieCountZ (toSC Q.t) Q.J.toFinset Q.Y.toFinset Q.r Q.a).toNat ∧
      T ≤ c * (Q.q + 1) * (2 ^ Q.Y.length + 1) ∧ S ≤ c * (size Q + 2) ^ c := by
  refine ⟨13, ?_⟩
  intro Q hqp hJ hY hwt ha
  have hq2 : 2 ≤ Q.q := hqp.two_le
  have hMd : Q.M = Q.q ^ Q.K := rfl
  have hK1 : 1 ≤ Q.K := by simp [CntQ.K]
  have hM0 : 0 < Q.M := by rw [hMd]; positivity
  have hqK : Q.q ^ Q.K < Q.q ^ (Q.K + 1) := Nat.pow_lt_pow_right hq2 (by omega)
  have hqq : Q.q < Q.q ^ (Q.K + 1) := by
    calc Q.q = Q.q ^ 1 := (pow_one _).symm
      _ < Q.q ^ (Q.K + 1) := Nat.pow_lt_pow_right hq2 (by omega)
  obtain ⟨N, hNd⟩ : ∃ N, N = Q.Y.length := ⟨_, rfl⟩
  have hP1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  obtain ⟨G, hGd⟩ : ∃ G, G = N + (Q.K + 1) * Nat.size Q.q + 1 := ⟨_, rfl⟩
  have hnum : ∀ x, x < 2 ^ N * Q.q ^ (Q.K + 1) → size x ≤ G := by
    intro x hx; rw [hGd]; exact SCWCnt_size_lt _ _ _ x hx
  have hlt1 : ∀ x, x < Q.q ^ (Q.K + 1) → size x ≤ G := fun x hx =>
    hnum x (lt_of_lt_of_le hx (Nat.le_mul_of_pos_left _ (by omega)))
  have hlt2 : ∀ x, x < 2 ^ N → size x ≤ G := fun x hx =>
    hnum x (lt_of_lt_of_le hx (Nat.le_mul_of_pos_right _ (by positivity)))
  obtain ⟨s, hsd⟩ : ∃ s, s = size Q := ⟨_, rfl⟩
  -- the values
  obtain ⟨inner, hin⟩ : ∃ inner : ℕ → ℕ,
      inner = fun j => ∑ z ∈ Finset.range (2 ^ N), cntTerm ((Q, j), z) := ⟨_, rfl⟩
  obtain ⟨vt, hvt⟩ : ∃ vt : ℕ → ℕ, vt = fun j => cntOuter ((Q, j), inner j) := ⟨_, rfl⟩
  have hvtlt : ∀ j, vt j < Q.M := by
    intro j; rw [hvt]; exact Nat.mod_lt _ hM0
  have hinlt : ∀ j, ∀ k ≤ 2 ^ N, ∑ z ∈ Finset.range k, cntTerm ((Q, j), z) < 2 ^ N * Q.q ^ (Q.K + 1) := by
    intro j k hk
    calc ∑ z ∈ Finset.range k, cntTerm ((Q, j), z) ≤ ∑ _z ∈ Finset.range k, Q.M :=
          Finset.sum_le_sum fun z _ => (SCWCnt_cntTerm_lt ((Q, j), z) hM0).le
      _ = k * Q.M := by simp
      _ ≤ 2 ^ N * Q.M := Nat.mul_le_mul_right _ hk
      _ < 2 ^ N * Q.q ^ (Q.K + 1) := Nat.mul_lt_mul_of_pos_left (hMd ▸ hqK) (by positivity)
  have hsumlt : ∀ k ≤ Q.q - 1, ∑ y ∈ Finset.range k, vt y < Q.q ^ (Q.K + 1) := by
    intro k hk
    calc ∑ y ∈ Finset.range k, vt y ≤ ∑ _y ∈ Finset.range k, Q.q ^ Q.K :=
          Finset.sum_le_sum fun y _ => (hvtlt y).le
      _ = k * Q.q ^ Q.K := by simp
      _ < Q.q ^ (Q.K + 1) := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  -- layer 1 and 2: the inner sum
  have hinner : ∀ j, j < Q.q - 1 → cntInner.Runs (Q, j) (∑ _z ∈ Finset.range (2 ^ N), (1 + 1))
      (s + G + G + (G + (s + 2 * G + 1)) + 1) (inner j) := by
    intro j hj
    have hsj := hlt1 j ((show j < Q.q by omega).trans hqq)
    have hr := Stepped.foldRange_runs (N := fun p : CntQ × ℕ => 2 ^ p.1.Y.length)
      (M := Stepped.ofFun cntTerm) (g := fun (acc : ℕ) (_ : ℕ) (v : ℕ) => acc + v)
      (c₀ := fun _ : CntQ × ℕ => (0 : ℕ)) (a := (Q, j)) (fun _ => 1)
      (fun z => cntTerm ((Q, j), z)) G (s + 2 * G + 1) ?_ ?_
    · have e1 : (List.range (2 ^ Q.Y.length)).foldl (fun c y => c + cntTerm ((Q, j), y)) 0 = inner j := by
        rw [SCWCnt_foldl_add, hin, hNd]
      have e2 : size (Q, j) = s + size j := by rw [hsd]; rfl
      have hs2 := hnum (2 ^ N) (by
        have : 1 < Q.q ^ (Q.K + 1) := by omega
        nlinarith)
      rw [← hNd] at e1
      have hr' : cntInner.Runs (Q, j) (∑ _z ∈ Finset.range (2 ^ N), (1 + 1))
          (size (Q, j) + size (2 ^ N) + (G + (s + 2 * G + 1)) + 1)
          ((List.range (2 ^ N)).foldl (fun c y => c + cntTerm ((Q, j), y)) 0) := by
        rw [hNd]; exact hr
      rw [e1] at hr'
      refine hr'.mono le_rfl ?_
      rw [e2]; omega
    · intro z hz
      have hz' : z < 2 ^ N := by rw [hNd]; exact hz
      refine (Stepped.ofFun_runs cntTerm ((Q, j), z)).mono le_rfl ?_
      have h1 := hlt2 z hz'
      have h2 := hlt1 _ ((SCWCnt_cntTerm_lt ((Q, j), z) hM0).trans (hMd ▸ hqK))
      have e2 : size ((Q, j), z) = s + size j + size z := by rw [hsd]; rfl
      rw [e2]; omega
    · intro k hk
      show size ((List.range k).foldl (fun c y => c + cntTerm ((Q, j), y)) 0) ≤ G
      rw [SCWCnt_foldl_add]
      exact hnum _ (hinlt j k (by rw [hNd]; exact hk))
  -- layer 3: one point
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = (∑ _z ∈ Finset.range (2 ^ N), (1 + 1)) + 1 + 1 := ⟨_, rfl⟩
  have hbody : ∀ j, j < Q.q - 1 → (Stepped.bind cntInner (Stepped.ofFun cntOuter)).Runs (Q, j) t3
      (3 * s + 6 * G + 3) (vt j) := by
    intro j hj
    have hb := Stepped.bind_runs (hinner j hj) (Stepped.ofFun_runs cntOuter ((Q, j), inner j))
    rw [ht3, hvt]
    refine hb.mono le_rfl ?_
    have hsj := hlt1 j ((show j < Q.q by omega).trans hqq)
    have hsi := hnum (inner j) (by rw [hin]; exact hinlt j _ le_rfl)
    have hso := hlt1 (cntOuter ((Q, j), inner j))
      ((show cntOuter ((Q, j), inner j) < Q.M from Nat.mod_lt _ hM0).trans (hMd ▸ hqK))
    have e2 : size (Q, j) = s + size j := by rw [hsd]; rfl
    have e3 : size ((Q, j), inner j) = s + size j + size (inner j) := by rw [hsd]; rfl
    rw [e2, e3]
    omega
  -- layer 4: the sum over the points
  have hsum := Stepped.foldRange_runs (N := fun Q : CntQ => Q.q - 1)
    (M := Stepped.bind cntInner (Stepped.ofFun cntOuter)) (g := fun (acc : ℕ) (_ : ℕ) (v : ℕ) => acc + v)
    (c₀ := fun _ : CntQ => (0 : ℕ)) (a := Q) (fun _ => t3) vt G (3 * s + 6 * G + 3)
    (fun y hy => hbody y hy) (by
      intro k hk
      show size ((List.range k).foldl (fun c y => c + vt y) 0) ≤ G
      rw [SCWCnt_foldl_add]
      exact hlt1 _ (hsumlt k hk))
  have hfin := Stepped.bind_runs (M := cntSum) (N := Stepped.ofFun cntFin) hsum
    (Stepped.ofFun_runs cntFin _)
  -- the value
  set c : ℕ → ℕ := fun i => (ieCountZ (toSC Q.t) Q.J.toFinset Q.Y.toFinset Q.r i).toNat with hc
  have hinmod : ∀ j, inner j % Q.M =
      (∑ i ∈ Finset.range (Q.q - 1), c i * teich Q.q Q.K (j + 1) ^ i) % Q.q ^ Q.K := by
    intro j
    have h1 := cntTerm_sum Q j hq2 hJ hY
    have hcast : ((∑ i ∈ Finset.range (Q.q - 1), c i * teich Q.q Q.K (j + 1) ^ i : ℕ) : ℤ) =
        ∑ a ∈ Finset.range (setWt (toSC Q.t).wtOf Q.J.toFinset + 1),
          ieCountZ (toSC Q.t) Q.J.toFinset Q.Y.toFinset Q.r a * ((teich Q.q Q.K (j + 1) : ℕ) : ℤ) ^ a := by
      have hcx : ∀ x, ((c x : ℕ) : ℤ) = ieCountZ (toSC Q.t) Q.J.toFinset Q.Y.toFinset Q.r x :=
        fun x => Int.toNat_of_nonneg (SCWCnt_count Q hq2 x).1
      push_cast
      simp only [hcx]
      symm
      apply Finset.sum_subset
      · intro x hx
        simp only [Finset.mem_range] at hx ⊢
        omega
      · intro x _ hx
        simp only [Finset.mem_range, not_lt] at hx
        rw [(SCWCnt_count Q hq2 x).2.2 (by omega)]
        simp
    have hij : inner j = ∑ z ∈ Finset.range (2 ^ Q.Y.length), cntTerm ((Q, j), z) := by
      rw [hin, hNd]
    rw [← hcast, ← hij] at h1
    have h2 : ((inner j % Q.M : ℕ) : ℤ) =
        (((∑ i ∈ Finset.range (Q.q - 1), c i * teich Q.q Q.K (j + 1) ^ i) % Q.M : ℕ) : ℤ) := by
      rw [Int.natCast_mod, Int.natCast_mod]
      exact h1
    have h3 := Int.ofNat_inj.1 h2
    rw [h3, hMd]
  have hval : cntFin (Q, (List.range (Q.q - 1)).foldl (fun c y => c + vt y) 0) = c Q.a := by
    rw [SCWCnt_foldl_add]
    have hF := fourier_coef Q.q Q.K (Q.q - 1) Q.a c hqp hK1 le_rfl (by omega)
      ((SCWCnt_count Q hq2 Q.a).2.1)
    rw [← hF]
    unfold cntFin
    dsimp only
    rw [hMd]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvt]
    unfold cntOuter
    dsimp only
    rw [hinmod j, hMd, max_eq_right (Nat.one_le_pow _ _ (by omega))]
  rw [hval] at hfin
  refine ⟨_, _, hfin, ?_, ?_⟩
  · -- time
    rw [ht3, ← hNd]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    obtain ⟨q', hq'⟩ : ∃ q', Q.q = q' + 1 := ⟨Q.q - 1, by omega⟩
    rw [hq', Nat.add_sub_cancel]
    have := hP1
    nlinarith
  · -- space
    have hsq1 := hlt1 (Q.q - 1) (by omega)
    have hsf := hlt1 ((List.range (Q.q - 1)).foldl (fun c y => c + vt y) 0)
      (by rw [SCWCnt_foldl_add]; exact hsumlt _ le_rfl)
    have hso := hlt1 (c Q.a) (((SCWCnt_count Q hq2 Q.a).2.1).trans hqK)
    have e3 : size (Q, (List.range (Q.q - 1)).foldl (fun c y => c + vt y) 0) =
        s + size ((List.range (Q.q - 1)).foldl (fun c y => c + vt y) 0) := by rw [hsd]; rfl
    rw [e3, ← hsd]
    have hSG : 5 * s + 8 * G + 5 ≤ 13 * (s + 2) ^ 2 := by
      have hQs : s = size Q.t + (size Q.J + (size Q.Y + (size Q.r + (size Q.a + size Q.q)))) := by
        rw [hsd]; rfl
      have h1 := SCWCnt_len_lt_size Q.J
      have h2 := SCWCnt_len_lt_size Q.Y
      have h3 : size Q.q = Nat.size Q.q + 1 := size_nat _
      have hK : Q.K = Q.J.length + 1 := rfl
      have hN : N ≤ s := by omega
      have hKs : Q.K + 1 ≤ s + 1 := by omega
      have hns : Nat.size Q.q ≤ s := by omega
      have : (Q.K + 1) * Nat.size Q.q ≤ (s + 1) * s := Nat.mul_le_mul hKs hns
      nlinarith
    have hpow : (s + 2) ^ 2 ≤ (s + 2) ^ 13 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have : max (s + (s + size (Q.q - 1) + (G + (3 * s + 6 * G + 3)) + 1))
        (max (s + size ((List.range (Q.q - 1)).foldl (fun c y => c + vt y) 0)) (size (c Q.a)) + 1) + 1
        ≤ 5 * s + 8 * G + 5 := by omega
    omega

end RingCSP.SpaceLogW
