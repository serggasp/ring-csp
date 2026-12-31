module

public import RingCSP.ContSp.VSegValue
public import RingCSP.ContSp.ESegRuns
public import RingCSP.Value.Runs

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg RingCSP.Value Groundwork

private theorem VS2_pad_fold (N : ℕ) :
    (List.range N).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit) = List.replicate N () := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [List.replicate_succ]

private theorem VS2_size_rep (k : ℕ) : size (List.replicate k ()) = 2 * k + 1 := by
  show ((List.replicate k ()).map fun x => size x + 1).sum + 1 = _
  simp [List.map_replicate, List.sum_replicate]
  show k * (1 + 1) = 2 * k
  ring

private theorem VS2_size_list_ge {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  show l.length ≤ (l.map fun x => size x + 1).sum + 1
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem VS2_KV_le (sd : SData) : KV sd ≤ size sd := by
  have h1 : KV sd ≤ size sd.dom := by
    show (sd.dom.map Nat.size).sum + 1 ≤ (sd.dom.map fun x => size x + 1).sum + 1
    have := List.sum_le_sum (l := sd.dom) (f := Nat.size) (g := fun x => size x + 1)
      (fun i _ => by show Nat.size i ≤ Nat.size i + 1 + 1; omega)
    omega
  have h2 : size sd.dom ≤ size sd := by
    show _ ≤ size sd.rep
    show _ ≤ size sd.n + (size sd.m + (size sd.dom + size sd.sc))
    omega
  omega

private theorem VS2_size_nat_le (n : ℕ) : size n ≤ n + 1 := by
  show Nat.size n + 1 ≤ n + 1
  have : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem VS2_time (T N L t : ℕ) (hT : 1 ≤ T) (hL : 1 ≤ L) (ht : t ≤ 2 * T) :
    ∑ _y ∈ Finset.range N, (1 + 1) + 1 + (t + 1 + 1) ≤ (T * (N + 1) * (L + 1)) ^ 4 := by
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hTX : T ≤ T * (N + 1) * (L + 1) := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hNX : N + 1 ≤ T * (N + 1) * (L + 1) := by
    rw [mul_comm T, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hLX : L + 1 ≤ T * (N + 1) * (L + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  generalize T * (N + 1) * (L + 1) = X at hTX hNX hLX ⊢
  have hX2 : 2 ≤ X := by omega
  have : 8 * X ≤ X ^ 4 := by
    have : 8 ≤ X * X * X := by nlinarith
    calc 8 * X ≤ (X * X * X) * X := Nat.mul_le_mul_right _ this
      _ = X ^ 4 := by ring
  omega

private theorem VS2_space (a d a' : ℕ) : ∃ C : ℕ, 4 ≤ C ∧ ∀ L h s N sN se smd D Sz2 sv : ℕ,
    1 ≤ L → s ≤ a' * (L + 1) ^ 2 → N ≤ s * (s * h + 1) → sN ≤ N + 1 → se = s + (2 * N + 1) →
    smd = N + 2 → D ≤ a' * (L + 1) ^ 2 → Sz2 ≤ a * (se + smd + D + 1) ^ d → sv ≤ N + 1 →
    max (s + (s + sN + (2 * N + 1 + (s + sN + 2)) + 1)) (max (se + Sz2) (max (se + sv) 1 + 1) + 1)
      + 1 + 1 ≤ (L + h + 1) ^ (C + 5 * d + 5) := by
  set B := a' * a' + a' + 1 with hB
  set C := 40 * B + a * (9 * B) ^ d with hC
  refine ⟨C, by omega, ?_⟩
  intro L h s N sN se smd D Sz2 sv hL hs hN hsN hse hsmd hD hSz2 hsv
  set Y := L + h + 1 with hY
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  set Z := Y ^ 5 with hZ
  have hZ1 : 1 ≤ Z := Nat.one_le_pow _ _ hY1
  have hL2 : (L + 1) ^ 2 ≤ Z := (Nat.pow_le_pow_left (by omega : L + 1 ≤ Y) 2).trans
    (Nat.pow_le_pow_right hY1 (by omega))
  have hhZ : h ≤ Y := by omega
  have hY2Z : Y * Y ^ 2 ≤ Z := by
    rw [hZ]; calc Y * Y ^ 2 = Y ^ 3 := by ring
      _ ≤ Y ^ 5 := Nat.pow_le_pow_right hY1 (by omega)
  have hsZ : s ≤ a' * Y ^ 2 := hs.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega : L + 1 ≤ Y) 2))
  have hs' : s ≤ B * Z := by
    have : a' * (L + 1) ^ 2 ≤ a' * Z := Nat.mul_le_mul_left _ hL2
    have : a' * Z ≤ B * Z := Nat.mul_le_mul_right _ (by omega)
    omega
  have hN' : N + 2 ≤ 2 * (B * Z) := by
    have h1 : s * (s * h + 1) = s * s * h + s := by ring
    have h2 : s * s * h ≤ (a' * Y ^ 2) * (a' * Y ^ 2) * Y :=
      Nat.mul_le_mul (Nat.mul_le_mul hsZ hsZ) hhZ
    have h3 : (a' * Y ^ 2) * (a' * Y ^ 2) * Y = (a' * a') * Z := by rw [hZ]; ring
    have h4 : B * Z = a' * a' * Z + a' * Z + Z := by rw [hB]; ring
    have h5 : s ≤ a' * Z := hs.trans (Nat.mul_le_mul_left _ hL2)
    omega
  have hD' : D ≤ B * Z := by
    have : a' * (L + 1) ^ 2 ≤ a' * Z := Nat.mul_le_mul_left _ hL2
    have : a' * Z ≤ B * Z := Nat.mul_le_mul_right _ (by omega)
    omega
  set W := B * Z with hW
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hinner : se + smd + D + 1 ≤ 9 * W := by omega
  have hSz2' : Sz2 ≤ a * (9 * B) ^ d * Z ^ d := by
    calc Sz2 ≤ a * (se + smd + D + 1) ^ d := hSz2
      _ ≤ a * (9 * W) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinner d)
      _ = a * (9 * B) ^ d * Z ^ d := by
          rw [hW, ← mul_assoc 9, mul_pow (9 * B), mul_assoc]
  have hZd : Z ^ d ≤ Z ^ (d + 1) := Nat.pow_le_pow_right hZ1 (by omega)
  have hZd1 : Z ≤ Z ^ (d + 1) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (d + 1) := Nat.pow_le_pow_right hZ1 (by omega)
  have hsum : max (s + (s + sN + (2 * N + 1 + (s + sN + 2)) + 1))
      (max (se + Sz2) (max (se + sv) 1 + 1) + 1) + 1 + 1 ≤ 35 * W + Sz2 := by
    have : max (se + sv) 1 ≤ se + sv + 1 := by omega
    omega
  have hfin : 35 * W + Sz2 ≤ C * Z ^ (d + 1) := by
    have e1 : C * Z ^ (d + 1) = 35 * B * Z ^ (d + 1) + 5 * B * Z ^ (d + 1) +
        a * (9 * B) ^ d * Z ^ (d + 1) := by rw [hC]; ring
    have e2 : 35 * W ≤ 35 * B * Z ^ (d + 1) := by
      rw [hW, ← mul_assoc]; exact Nat.mul_le_mul_left _ hZd1
    have e3 : a * (9 * B) ^ d * Z ^ d ≤ a * (9 * B) ^ d * Z ^ (d + 1) :=
      Nat.mul_le_mul_left _ hZd
    omega
  have hCY : C ≤ Y ^ C := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY2 C)
  calc _ ≤ 35 * W + Sz2 := hsum
    _ ≤ C * Z ^ (d + 1) := hfin
    _ ≤ Y ^ C * Z ^ (d + 1) := Nat.mul_le_mul_right _ hCY
    _ = Y ^ (C + 5 * d + 5) := by rw [hZ, ← pow_mul, ← pow_add]; ring_nf

/-- **V-S2.** `vM_runs` for `vSegM`: same time measure, space polynomial in `|input| + h`. -/
theorem vSegM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ, ∀ (h : ℕ) (I : VInst), 1 ≤ h → I.WellFormed →
      ∃ t Sz : ℕ, t ≤ (vLam c h I * ((vInput h I).length + 1)) ^ e' ∧
        Sz ≤ ((vInput h I).length + h + 1) ^ e' ∧
        (RingCSP.ContSp.vSegM c1 cp x0).Runs (vInput h I) t Sz [vAns h I] := by
  obtain ⟨x0, hx0, c, hc, hE⟩ := segEvalM_runs c1 hc1
  obtain ⟨a, d, hseg⟩ := hE cp
  obtain ⟨a', hsz⟩ := RingCSP.Value.prep_size
  obtain ⟨C, hC4, hS⟩ := VS2_space a d a'
  refine ⟨x0, hx0, c, hc, C + 5 * d + 5, fun h I hh hI => ?_⟩
  have hL : 1 ≤ (vInput h I).length := by
    simp [vInput, encNats, encNat]
    omega
  have hsel : vSel (vInput h I) = vPrepT (h, toVT I) := vSel_vInput h I hI
  unfold vSegM
  cases hp : vPrepT (h, toVT I) with
  | inl b =>
    have hb : b = vAns h I := vPrepT_inl h I hh hI b hp
    have hlam : vLam c h I = 1 := vLam_inl (c := c) hp
    have hs : vSel (vInput h I) = .inl b := by rw [hsel, hp]
    have hrun : (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vSegCore c1 cp x0)).Runs
        (vInput h I) 1 3 b := by
      have := Stepped.branch_runs_inl (M₂ := vSegCore c1 cp x0) hs
        (Stepped.ofFun_runs (id : Bool → Bool) b)
      exact Stepped.Runs.mono this le_rfl (by simp)
    have hfin := Stepped.mapOut_runs (f := fun b : Bool => [b]) hrun
    subst hb
    rw [hlam, one_mul]
    have h1 : 1 ≤ ((vInput h I).length + 1) ^ (C + 5 * d + 5) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ 2 ≤ ((vInput h I).length + h + 1) ^ (C + 5 * d + 5) :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ (vInput h I).length + h + 1) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    exact ⟨1, 3, h1, by norm_num at h2; omega, hfin⟩
  | inr p =>
    obtain ⟨-, hR, -, hpe⟩ := vPrepT_inr hp
    have hval : p.sd.Valid := by
      rw [hpe]; exact sdV_valid _ _ _ (toVT_wf I hI) hR
    have hsd : sdata (shapeOfSD p.sd) = p.sd := sdata_shapeOfSD _ hval
    have hred : (shapeOfSD p.sd).Reduced := shapeOfSD_reduced _ hval
    have hword : vWord p = encNats (shapeNats (shapeOfSD p.sd)) := by
      rw [vWord, shapeNats_sdNats, hsd]
    have hdesc : descLen (shapeOfSD p.sd) = (vWord p).length := by rw [hword]; rfl
    set e : VPE := (p, List.replicate p.N ()) with he
    have hmodE : vModE e = p.N := by simp [he, vModE]
    have hdec : decodeShape ((fun e : VPE => vWord e.1) e) = sdata (shapeOfSD p.sd) := by
      show decodeShape (vWord p) = _
      rw [hword, decodeShape_enc]
    obtain ⟨t2, Sz2, hrun2, ht2, hSz2⟩ := hseg (fun e : VPE => vWord e.1)
      (fun e => 2 ^ vModE e) vLf e (shapeOfSD p.sd) hred hdec (by positivity)
    set v := (((toTS (uTreeS c1 cp) vLf).valF
        ((toTS (uTreeS c1 cp) vLf).height (e, segRoot x0 cp (vWord p)))
        (e, segRoot x0 cp (vWord p)) : ZMod (2 ^ vModE e)).val) with hv
    have hvans : vDec (e, v) = vAns h I := vSegCore_value c1 hc1 cp x0 h I hh hI p hp
    -- the pad
    have hpad : vPadM.Runs p (∑ y ∈ Finset.range p.N, (1 + 1))
        (size p + size p.N + ((2 * p.N + 1) + (size p + size p.N + 2)) + 1)
        (List.replicate p.N ()) := by
      have := Stepped.foldRange_runs (N := fun p : VPrep => p.N)
        (M := Stepped.ofFun fun _ : VPrep × ℕ => ()) (g := fun acc _ _ => () :: acc)
        (c₀ := fun _ => ([] : List Unit)) (a := p) (fun _ => 1) (fun _ => ())
        (2 * p.N + 1) (size p + size p.N + 2)
        (fun y hy => by
          refine Stepped.Runs.mono (Stepped.ofFun_runs _ _) le_rfl ?_
          have : size y ≤ size p.N := by
            show Nat.size y + 1 ≤ Nat.size p.N + 1
            have := Nat.size_le_size hy.le
            omega
          show max (size p + size y) 1 + 1 ≤ _
          omega)
        (fun k hk => by
          show size ((List.range k).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit)) ≤ _
          rw [VS2_pad_fold, VS2_size_rep]; omega)
      rw [show (List.range p.N).foldl (fun c y => (fun (acc : List Unit) (_ : ℕ) (_ : Unit) =>
        () :: acc) c y ((fun _ => ()) y)) ([] : List Unit) = List.replicate p.N () from
        VS2_pad_fold p.N] at this
      exact this
    have hin := Stepped.bind_runs hrun2 (Stepped.ofFun_runs vDec (e, v))
    have hcore := Stepped.bind_runs hpad hin
    rw [hvans] at hcore
    have hs : vSel (vInput h I) = .inr p := by rw [hsel, hp]
    have hb := Stepped.mapOut_runs (f := fun b : Bool => [b])
      (Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : Bool → Bool)) hs hcore)
    refine ⟨_, _, ?_, ?_, hb⟩
    · have hTpos : 0 < TsqU c (shapeOfSD p.sd) := by unfold TsqU; positivity
      have hT1 : 1 ≤ ⌈TsqU c (shapeOfSD p.sd)⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
      have ht2' : t2 ≤ 2 * ⌈TsqU c (shapeOfSD p.sd)⌉₊ := by
        have : (t2 : ℝ) ≤ ((2 * ⌈TsqU c (shapeOfSD p.sd)⌉₊ : ℕ) : ℝ) := by
          push_cast
          linarith [Nat.le_ceil (TsqU c (shapeOfSD p.sd))]
        exact_mod_cast this
      rw [vLam_inr hp]
      refine (VS2_time _ p.N _ t2 hT1 hL ht2').trans ?_
      exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by positivity)) (by omega)
    · obtain ⟨hsp, hwl⟩ := hsz h I hI p hp
      have hNle : p.N ≤ size p * (size p * h + 1) := by
        have hNe : p.N = KV p.sd * (p.R.length * p.h' + 1) := by
          rw [hpe]; rfl
        have hh' : p.h' ≤ h := by rw [hpe]; exact Nat.sub_le _ _
        have hK : KV p.sd ≤ size p := by
          have := VS2_KV_le p.sd
          have : size p.sd ≤ size p := by
            show size p.1 ≤ size p.1 + size p.2
            omega
          omega
        have hRl : p.R.length ≤ size p := by
          have := VS2_size_list_ge p.R
          have : size p.R ≤ size p := by
            show size p.2.1 ≤ size p.1 + (size p.2.1 + size p.2.2)
            omega
          omega
        rw [hNe]
        exact Nat.mul_le_mul hK (Nat.add_le_add_right (Nat.mul_le_mul hRl hh') 1)
      have hse : size e = size p + (2 * p.N + 1) := by
        show size p + size (List.replicate p.N ()) = _
        rw [VS2_size_rep]
      have hsmd : size ((fun e : VPE => 2 ^ vModE e) e) = p.N + 2 := by
        show Nat.size (2 ^ vModE e) + 1 = _
        rw [hmodE, Nat.size_pow]
      have hsv : size v ≤ p.N + 1 := by
        have : NeZero (2 ^ vModE e) := ⟨by positivity⟩
        have hlt : v < 2 ^ p.N := by rw [← hmodE, hv]; exact ZMod.val_lt _
        show Nat.size v + 1 ≤ _
        have := Nat.size_le.mpr hlt
        omega
      have hfin := hS _ h _ _ _ _ _ _ Sz2 _ hL hsp hNle (VS2_size_nat_le p.N) hse hsmd
        (hdesc ▸ hwl) (hdesc ▸ hSz2) hsv
      have e1 : size (e, v) = size e + size v := rfl
      have e2 : size (vAns h I) = 1 := rfl
      rw [e1, e2]
      exact hfin

end RingCSP.ContSp
