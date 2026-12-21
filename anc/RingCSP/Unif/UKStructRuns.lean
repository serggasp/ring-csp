module

public import RingCSP.Unif.UKMpsParse
public import RingCSP.Unif.UKPlusData
public import RingCSP.Unif.UKParse
public import RingCSP.Unif.UKTransl
public import RingCSP.Unif.UPMain
public import RingCSP.Unif.UNCorrect
public import RingCSP.Group3.Decode
public import RingCSP.Group2.MpsReduced

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

private theorem UKStructRuns_len_encNat (k : ℕ) : (encNat k).length = 2 * k.size + 1 := by
  unfold encNat
  rw [List.length_append, List.length_flatMap, ← Nat.size_eq_bits_len]
  simp
  omega

private theorem UKStructRuns_len_encNats (l : List ℕ) :
    (encNats l).length = (l.map fun k => 2 * k.size + 1).sum := by
  unfold encNats
  rw [List.length_flatMap]
  simp [UKStructRuns_len_encNat]

private theorem UKStructRuns_encNats_append (a b : List ℕ) :
    (encNats (a ++ b)).length = (encNats a).length + (encNats b).length := by
  simp [encNats, List.flatMap_append]

private theorem UKStructRuns_size_le (k : ℕ) : k.size ≤ k := by
  exact Nat.size_le.mpr (Nat.lt_two_pow_self)

private theorem UKStructRuns_mem_le {x : ℕ} {l : List ℕ} (h : x ∈ l) :
    (encNat x).length ≤ (encNats l).length := by
  unfold encNats
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map_of_mem h)

private theorem UKStructRuns_len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  rw [UKStructRuns_len_encNats]
  induction l with
  | nil => simp
  | cons a l ih => simp; omega

private theorem UKStructRuns_reaches_halt {α β : Type} {M : Stepped α β} {S t : ℕ} {b : β} {s : M.σ}
    (h : M.Reaches S b s t) : ∃ s' : M.σ, M.out s' = some b ∧ size s' ≤ S := by
  induction h with
  | halt ho hs => exact ⟨_, ho, hs⟩
  | step _ _ _ ih => exact ih

private theorem UKStructRuns_enc_le_mul (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, (encNat x).length ≤ B) :
    (encNats l).length ≤ l.length * B := by
  induction l with
  | nil => simp [encNats]
  | cons a l ih =>
    have h1 : (encNats (a :: l)).length = (encNat a).length + (encNats l).length := by
      simp [encNats]
    rw [h1, List.length_cons]
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    nlinarith

private theorem UKStructRuns_scopeList_len (S : Shape) (c : Fin S.m) : (scopeList S c).length ≤ S.n := by
  unfold scopeList
  rw [Finset.length_sort]
  exact (Finset.card_le_univ _).trans (by simp)

private theorem UKStructRuns_shapeNats_len (S : Shape) :
    (shapeNats S).length ≤ 2 + S.n + S.m * (S.n + 1) := by
  unfold shapeNats
  simp [List.length_flatten, List.sum_ofFn]
  have : ∑ x : Fin S.m, ((scopeList S x).length + 1) ≤ ∑ _x : Fin S.m, (S.n + 1) :=
    Finset.sum_le_sum fun c _ => by have := UKStructRuns_scopeList_len S c; omega
  simp at this
  omega

private theorem UKStructRuns_descLen_le (S : Shape) (Dl : ℕ)
    (hD : ∀ x, (encNat (S.dom x)).length ≤ Dl) :
    descLen S ≤ (2 + S.n + S.m * (S.n + 1)) * (2 * (S.n + S.m) + 1 + Dl) := by
  unfold descLen
  refine (UKStructRuns_enc_le_mul _ (2 * (S.n + S.m) + 1 + Dl) ?_).trans
    (Nat.mul_le_mul_right _ (UKStructRuns_shapeNats_len S))
  intro x hx
  have hsm : ∀ y, y ≤ S.n + S.m → (encNat y).length ≤ 2 * (S.n + S.m) + 1 + Dl := by
    intro y hy
    rw [UKStructRuns_len_encNat]
    have := UKStructRuns_size_le y
    omega
  unfold shapeNats at hx
  simp [List.mem_ofFn, List.mem_flatten] at hx
  rcases hx with rfl | rfl | ⟨i, rfl⟩ | ⟨a, rfl | ⟨b, -, rfl⟩⟩
  · exact hsm _ (by omega)
  · exact hsm _ (by omega)
  · have := hD i; omega
  · exact hsm _ (by have := UKStructRuns_scopeList_len S a; omega)
  · exact hsm _ (by have := b.2; omega)

private theorem UKStructRuns_mps_len (M : MPSShape) :
    M.S.n + M.S.m + RingCSP.Group2.Mps.pm M + 3 ≤ (encNats (mpsNats M)).length := by
  refine le_trans ?_ (UKStructRuns_len_le_enc _)
  unfold mpsNats shapeNats RingCSP.Group2.Mps.pm
  simp [List.length_flatten, List.sum_ofFn, MPSShape.arity]
  have : ∑ _x : Fin M.S.m, 1 ≤ ∑ x : Fin M.S.m, ((scopeList M.S x).length + 1) :=
    Finset.sum_le_sum fun _ _ => by omega
  simp at this
  omega

private theorem UKStructRuns_descLen_plus (M : MPSShape) (hp : 0 < M.p) :
    descLen (RingCSP.Group2.Mps.plusShape M hp) + 1 ≤ ((encNats (mpsNats M)).length + 1) ^ 9 := by
  set N := (encNats (mpsNats M)).length with hN
  have hL := UKStructRuns_mps_len M
  have hn : (RingCSP.Group2.Mps.plusShape M hp).n ≤ M.S.n + RingCSP.Group2.Mps.pm M := by
    show RingCSP.Group2.Mps.pn M ≤ _
    unfold RingCSP.Group2.Mps.pn RingCSP.Group2.Mps.pm
    have : ∑ c, (M.arity c - 1) ≤ ∑ c, M.arity c := Finset.sum_le_sum fun c _ => Nat.sub_le _ _
    omega
  have hm : (RingCSP.Group2.Mps.plusShape M hp).m = RingCSP.Group2.Mps.pm M := rfl
  have hD : ∀ x, (encNat ((RingCSP.Group2.Mps.plusShape M hp).dom x)).length ≤ N := by
    intro x
    show (encNat (RingCSP.Group2.Mps.pdom M ((RingCSP.Group2.Mps.varEquiv M).symm x))).length ≤ N
    rcases (RingCSP.Group2.Mps.varEquiv M).symm x with y | y
    · apply UKStructRuns_mem_le
      unfold mpsNats shapeNats
      simp [List.mem_ofFn, RingCSP.Group2.Mps.pdom]
    · apply UKStructRuns_mem_le
      unfold mpsNats
      simp [RingCSP.Group2.Mps.pdom]
  have h := UKStructRuns_descLen_le _ N hD
  rw [hm] at h
  have h1 : (2 + (RingCSP.Group2.Mps.plusShape M hp).n + RingCSP.Group2.Mps.pm M *
      ((RingCSP.Group2.Mps.plusShape M hp).n + 1)) ≤ 5 * (N + 1) ^ 2 := by nlinarith
  have h2 : 2 * ((RingCSP.Group2.Mps.plusShape M hp).n + RingCSP.Group2.Mps.pm M) + 1 + N ≤ 7 * (N + 1) := by
    omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : 2 ^ 6 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  calc _ ≤ 5 * (N + 1) ^ 2 * (7 * (N + 1)) + 1 := by omega
    _ ≤ 2 ^ 6 * (N + 1) ^ 3 := by nlinarith
    _ ≤ (N + 1) ^ 6 * (N + 1) ^ 3 := Nat.mul_le_mul_right _ h4
    _ = (N + 1) ^ 9 := by ring

private theorem UKStructRuns_enc_size (l : List ℕ) : (encNats l).length ≤ 2 * size l := by
  induction l with
  | nil => simp [encNats]
  | cons a l ih =>
    have h1 : (encNats (a :: l)).length = (encNat a).length + (encNats l).length := by
      simp [encNats]
    have h2 : size (a :: l) = (a.size + 1 + 1) + size l := by
      change ((a :: l).map fun x => size x + 1).sum + 1 = _
      change _ = _ + (((l.map fun x => size x + 1).sum + 1))
      simp only [List.map_cons, List.sum_cons]
      change a.size + 1 + 1 + _ + 1 = _
      omega
    rw [h1, h2, UKStructRuns_len_encNat]
    omega

private theorem UKStructRuns_emit_out {c1 cp : ℕ} {a : UNode} {t Sz : ℕ} {b : List Bool}
    (h : ((uTree c1).emitM (needU cp) onats).Runs a t Sz b) : b.length ≤ 2 * Sz := by
  obtain ⟨s, hs, hsz⟩ := UKStructRuns_reaches_halt h
  obtain ⟨st, nums, k, pad, hb⟩ := s
  change (if hb = true then some (encNats nums) else none) = some b at hs
  split_ifs at hs
  cases hs
  change size st + (size nums + (size k + (size pad + size hb))) ≤ Sz at hsz
  have := UKStructRuns_enc_size nums
  omega

private theorem UKStructRuns_enc_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [UKStructRuns_len_encNat, UKStructRuns_len_encNat]
  have := Nat.size_le_size h
  omega

private theorem UKStructRuns_getD_le (ys : List ℕ) (j : ℕ) :
    (encNat (ys.getD j 0)).length ≤ (encNats ys).length + 1 := by
  by_cases hj : j < ys.length
  · rw [List.getD_eq_getElem _ _ hj]
    have := UKStructRuns_mem_le (List.getElem_mem hj)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [UKStructRuns_len_encNat]

private theorem UKStructRuns_ite_le (P : Prop) [Decidable P] (ys : List ℕ) (j : ℕ) :
    (encNat (if P then ys.getD j 0 else 0)).length ≤ (encNats ys).length + 1 := by
  split_ifs
  · exact UKStructRuns_getD_le ys j
  · simp [UKStructRuns_len_encNat]

private theorem UKStructRuns_conOf_le (ords : List (List ℕ)) (k : ℕ) :
    (conOf ords k).1 ≤ ords.length := by
  unfold conOf
  simp only
  have := List.length_filter_le (fun c => decide (conBase ords c ≤ k)) (List.range ords.length)
  simp at this
  omega

private theorem UKStructRuns_transl_le (ords : List (List ℕ)) (i : RingCSP.Rcsp.OInstr UO) :
    (encNats (translWr ords i)).length ≤ (2 * ords.length + 7) * (encNats (onats i)).length := by
  cases i with
  | eval q =>
    obtain ⟨k, ys⟩ := q
    have hc : (encNat (conOf ords k).1).length ≤ 2 * ords.length + 1 := by
      rw [UKStructRuns_len_encNat]
      have := UKStructRuns_size_le (conOf ords k).1
      have := UKStructRuns_conOf_le ords k
      omega
    have hi : (encNat (conOf ords k).2).length ≤ (encNat k).length :=
      UKStructRuns_enc_mono (by unfold conOf; exact Nat.sub_le _ _)
    unfold translWr translQ
    simp only [encNats, List.flatMap_cons, List.flatMap_nil, List.length_append, onats,
      List.length_nil]
    have h1 := UKStructRuns_ite_le (1 ≤ (conOf ords k).2 ∧ (conOf ords k).2 < arOf ords (conOf ords k).1)
      ys 1
    have h2 := UKStructRuns_getD_le ys 0
    have h3 := UKStructRuns_ite_le ((conOf ords k).2 + 1 < arOf ords (conOf ords k).1) ys
      (if decide (1 ≤ (conOf ords k).2 ∧ (conOf ords k).2 < arOf ords (conOf ords k).1) = true then 2
        else 1)
    simp only [decide_eq_true_eq] at h1 h3 ⊢
    have h5 : 1 ≤ (encNat 5).length := by rw [UKStructRuns_len_encNat]; omega
    change _ ≤ (2 * ords.length + 7) * ((encNat 5).length + ((encNat k).length + (encNats ys).length))
    nlinarith
  | _ =>
    unfold translWr
    simp only
    nlinarith

private theorem UKStructRuns_size_bools (l : List Bool) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((a :: l).map fun x => size x + 1).sum + 1 = _
    change ((l.map fun x => size x + 1).sum + 1) = _ at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    change 1 + 1 + _ + 1 = _
    omega

private theorem UKStructRuns_transl_sum (ords : List (List ℕ)) (P : List (RingCSP.Rcsp.OInstr UO)) :
    (encNats (P.flatMap (translWr ords))).length ≤
      (2 * ords.length + 7) * (encNats (P.flatMap onats)).length := by
  induction P with
  | nil => simp [encNats]
  | cons a P ih =>
    rw [List.flatMap_cons, List.flatMap_cons, UKStructRuns_encNats_append,
      UKStructRuns_encNats_append]
    have := UKStructRuns_transl_le ords a
    nlinarith

private theorem UKStructRuns_arith (T1 N D t Sz o r m e' : ℕ) (hT1 : 1 ≤ T1) (hN : m + 3 ≤ N)
    (hD : D + 1 ≤ (N + 1) ^ 9) (ht : t ≤ (T1 * (D + 1)) ^ e') (hSz : Sz ≤ (T1 * (D + 1)) ^ e')
    (ho : o ≤ 2 * Sz) (hr : r ≤ (2 * m + 7) * o) :
    t + 1 + 1 ≤ (T1 * (N + 1)) ^ (9 * e' + 8) ∧
      max ((2 * N + 1) + Sz) (max ((2 * N + 1) + (2 * o + 1)) (2 * r + 1) + 1) + 1 ≤
        (T1 * (N + 1)) ^ (9 * e' + 8) := by
  set B := T1 * (N + 1) with hB
  have hB2 : 2 ≤ B := le_trans (by omega) (Nat.mul_le_mul hT1 (show 2 ≤ N + 1 by omega))
  have hB9 : T1 * (D + 1) ≤ B ^ 9 := by
    calc T1 * (D + 1) ≤ T1 ^ 9 * (N + 1) ^ 9 :=
          Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _) hD
      _ = B ^ 9 := by rw [hB, mul_pow]
  set X := B ^ (9 * e') with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have htX : t ≤ X := ht.trans (by rw [hX, pow_mul]; exact Nat.pow_le_pow_left hB9 _)
  have hSzX : Sz ≤ X := hSz.trans (by rw [hX, pow_mul]; exact Nat.pow_le_pow_left hB9 _)
  have hpow : B ^ (9 * e' + 8) = X * B ^ 8 := by rw [hX, pow_add]
  have hB6 : 64 ≤ B ^ 6 := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ B ^ 6 := Nat.pow_le_pow_left hB2 6
  have hB8 : B ^ 8 = B ^ 6 * B * B := by ring
  have hNB : N + 1 ≤ B := by
    calc N + 1 = 1 * (N + 1) := by ring
      _ ≤ B := Nat.mul_le_mul_right _ hT1
  rw [hpow, hB8]
  have hP1 : 64 * X ≤ X * B ^ 6 := by rw [mul_comm 64]; exact Nat.mul_le_mul_left _ hB6
  have hQ : (N + 1) * X ≤ X * B := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hNB
  have hP2 : 64 * (X * B) ≤ X * B ^ 6 * B := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hP1
  have hP2' : 2 * (X * B ^ 6) ≤ X * B ^ 6 * B := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hB2
  have hP3 : 2 * (X * B ^ 6 * B) ≤ X * (B ^ 6 * B * B) := by
    rw [show X * (B ^ 6 * B * B) = X * B ^ 6 * B * B by ring, mul_comm 2]
    exact Nat.mul_le_mul_left _ hB2
  have hXQ : X ≤ (N + 1) * X := Nat.le_mul_of_pos_left _ (by omega)
  have hNQ : N + 1 ≤ (N + 1) * X := Nat.le_mul_of_pos_right _ hX1
  have hr2 : r ≤ 14 * ((N + 1) * X) := by
    have h1 : (2 * m + 7) * o ≤ (2 * N + 7) * (2 * X) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * N + 7) * (2 * X) ≤ 14 * ((N + 1) * X) := by
      have : (2 * N + 7) * (2 * X) = 4 * ((N + 1) * X) + 10 * X := by ring
      omega
    omega
  generalize X * B ^ 6 = P1 at *
  generalize X * B ^ 6 * B = P2 at *
  generalize X * (B ^ 6 * B * B) = P3 at *
  generalize (N + 1) * X = Q at *
  generalize X * B = R at *
  constructor <;> omega

/-- **K13.** -/
theorem UMs_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ, ∀ (M : MPSShape) (hp : 0 < M.p), 2 ≤ M.p → M.S.Reduced →
      ((progU c1 x0 (sdata (RingCSP.Group2.Mps.plusShape M hp))).length : ℝ) ≤
        TsqU c (RingCSP.Group2.Mps.plusShape M hp) ∧
      ∃ t Sz : ℕ,
        t ≤ (⌈TsqU c (RingCSP.Group2.Mps.plusShape M hp)⌉₊ * ((encNats (mpsNats M)).length + 1)) ^ e' ∧
        Sz ≤ (⌈TsqU c (RingCSP.Group2.Mps.plusShape M hp)⌉₊ * ((encNats (mpsNats M)).length + 1)) ^ e' ∧
        (UMs c1 cp x0).Runs (encNats (mpsNats M)) t Sz
          (encNats ((algS c1 x0 M).flatMap (oinstrNats M))) := by
  obtain ⟨x0, c, hc, e', hmain⟩ := emitter_main c1 hc1 cp
  refine ⟨x0, c, hc, 9 * e' + 8, fun M hp hp2 hS => ?_⟩
  have hS' := RingCSP.Group2.Mps.plusShape_reduced M hp hp2 hS
  obtain ⟨hlen, t, Sz, ht, hSz, hrun⟩ := hmain _ hS'
  refine ⟨hlen, ?_⟩
  set Sp := RingCSP.Group2.Mps.plusShape M hp with hSp
  set w := encNats (mpsNats M) with hw
  set P := progU c1 x0 (sdata Sp) with hPdef
  set out := encNats (P.flatMap onats) with hout
  have hP := (progU_correct c1 hc1 x0 Sp hS').2
  have hpw : plusOfWord w = (sdata Sp, ordsOf M) := by
    unfold plusOfWord
    rw [hw, RingCSP.Group3.decNats_encNats, mpsParse_mpsNats]
    simp only
    rw [plusSData_eq M hp]
  have hres0 : translOut (w, out) = encNats (P.flatMap (translWr (ordsOf M))) := by
    unfold translOut
    simp only
    rw [hpw, hout, RingCSP.Group3.decNats_encNats]
    simp only
    rw [parseInstrs_onats Sp P hP]
  have hres : translOut (w, out) = encNats ((algS c1 x0 M).flatMap (oinstrNats M)) := by
    rw [hres0, translWr_eq M hp hS P hP]
    unfold algS
    simp only [hp, ↓reduceDIte]
    rfl
  have h1 : (Stepped.mapIn (fun w => top x0 (plusOfWord w).1) ((uTree c1).emitM (needU cp) onats)).Runs
      w t Sz out := Stepped.mapIn_runs (by rw [hpw]; exact hrun)
  have h2 := Stepped.bind_runs h1 (Stepped.ofFun_runs translOut (w, out))
  -- bounds
  have hout_le : out.length ≤ 2 * Sz := UKStructRuns_emit_out hrun
  have hres_len : (translOut (w, out)).length ≤ (2 * M.S.m + 7) * out.length := by
    rw [hres0]
    simpa [ordsOf] using UKStructRuns_transl_sum (ordsOf M) P
  rw [← hres]
  have hsw := UKStructRuns_size_bools w
  have hso := UKStructRuns_size_bools out
  have hsr := UKStructRuns_size_bools (translOut (w, out))
  have hspair : size (w, out) = size w + size out := rfl
  have hL := UKStructRuns_mps_len M
  have hDp := UKStructRuns_descLen_plus M hp
  rw [← hw, ← hSp] at hDp
  rw [← hw] at hL
  have hT1 : 1 ≤ ⌈TsqU c Sp⌉₊ := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    have : 0 < TsqU c Sp := by unfold TsqU; positivity
    linarith
  obtain ⟨hA1, hA2⟩ := UKStructRuns_arith _ _ _ _ _ _ _ M.S.m e' hT1 (by omega) hDp ht hSz hout_le hres_len
  refine ⟨t + 1 + 1, max (size w + Sz) (max (size (w, out)) (size (translOut (w, out))) + 1) + 1,
    hA1, ?_, h2⟩
  rw [hspair, hsw, hso, hsr]
  exact hA2

end RingCSP.Unif
