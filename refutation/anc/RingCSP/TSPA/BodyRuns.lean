module

public import RingCSP.TSPA.MaskProps
public import RingCSP.HSM.RunsCore
public import RingCSP.HSM.Arith
public import RingCSP.HSM.TopRuns
public import RingCSP.WFree.WMin

@[expose] public section

namespace RingCSP.TSPA

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecHamSparse RingCSP.Unif RingCSP.Cont
  RingCSP.Cont.TM RingCSP.WFree RingCSP.HSM

theorem BodyRuns_size_cons {α : Type} [HasSize α] (a : α) (l : List α) :
    size (a :: l) = size a + 1 + size l := by
  simp only [size_list, List.map_cons, List.sum_cons]
  omega

theorem BodyRuns_size_sublist {α : Type} [HasSize α] {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    size l₁ ≤ size l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [BodyRuns_size_cons]; omega
  | cons_cons a _ ih => rw [BodyRuns_size_cons, BodyRuns_size_cons]; omega

theorem BodyRuns_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih => rw [BodyRuns_size_cons]; simp; omega

theorem BodyRuns_zip_sub {α : Type} : ∀ (l : List α) (m : List Bool),
    (((l.zip m).filter fun p => p.2).map Prod.fst).Sublist l
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: m => by
    have ih := BodyRuns_zip_sub l m
    cases b
    · simp only [List.zip_cons_cons, List.filter_cons]
      simpa using ih.cons a
    · simp only [List.zip_cons_cons, List.filter_cons]
      simpa using ih.cons_cons a

theorem BodyRuns_size_subDig (t : DigT) (mask : List Bool) :
    size (ofDig (subDig (toDig t) mask)) ≤ size t := by
  have h := BodyRuns_size_sublist (BodyRuns_zip_sub t.2.2 mask)
  show size t.1 + (size t.2.1 + size (((t.2.2.zip mask).filter fun p => p.2).map Prod.fst)) ≤
    size t.1 + (size t.2.1 + size t.2.2)
  omega

theorem BodyRuns_size_arcsZ (l : List (ℕ × ℕ × ℕ)) :
    size (l.map fun a => (a.1, a.2.1, (a.2.2 : ℤ))) = size l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, BodyRuns_size_cons, BodyRuns_size_cons, ih]
    simp

theorem BodyRuns_hsPrep {x : HI × ℕ} {p : HI × List ℕ} (h : hsPrep x = some p) :
    p.1 = x.1 ∧ decZ x.1 x.2 = some p.2 := by
  unfold hsPrep at h
  split_ifs at h
  rcases hd : decZ x.1 x.2 with _ | Zl
  · rw [hd] at h; simp at h
  · rw [hd] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

theorem BodyRuns_size_IZ (t : DigT) {i : ℕ} (Z : List ℕ) (h : decZ (hsIA t) i = some Z) :
    size (hsIA t, Z) + 1 ≤ (size t + t.1 + 2) ^ 2 := by
  obtain ⟨hZ, hZl⟩ := B17_decZ _ _ _ h
  have hm : hM (hsIA t) = t.2.2.length := by simp [hM, hsIA]
  have hrc : hRc (hsIA t) ≤ t.1 := le_trans (Nat.min_le_left _ _) (rA_le t.1)
  have hml : t.2.2.length ≤ size t.2.2 := BodyRuns_length_le_size _
  have hst : size t = size t.1 + (size t.2.1 + size t.2.2) := rfl
  have hZs : size Z ≤ t.1 * (t.2.2.length + 1) + 1 := by
    refine size_list_le' Z t.1 _ (le_trans hZl hrc) ?_
    intro x hx
    have h1 := hZ x hx
    rw [hm] at h1
    have h2 : Nat.size x ≤ x := Nat.size_le.mpr (Nat.lt_two_pow_self)
    simp only [size_nat]
    omega
  have hr : size (rA t.1) ≤ size t.1 := by
    simp only [size_nat]
    have := Nat.size_le_size (rA_le t.1)
    omega
  have hI : size (hsIA t, Z) = size (rA t.1) + (size t.1 + size (t.2.2.map fun a =>
      (a.1, a.2.1, (a.2.2 : ℤ)))) + size Z := rfl
  rw [hI, BodyRuns_size_arcsZ]
  have h1 : t.1 * (t.2.2.length + 1) ≤ (size t + t.1 + 2) * (size t + t.1 + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem BodyRuns_arT (B a X E c Tc Tf cf ef : ℕ) (hX : 2 ≤ X) (hE : ef + 1 ≤ E)
    (hc : cf + 3 ≤ c) (hTc : Tc ≤ B) (hTf : Tf ≤ cf * (a * X) ^ ef + 1) :
    Tc + 1 + Tf ≤ c * ((B + a + 1) * X) ^ E := by
  set P := (B + a + 1) * X with hP
  have hP1 : 2 * (B + a + 1) ≤ P := by rw [hP, mul_comm]; exact Nat.mul_le_mul_left _ hX
  have hPE : P ≤ P ^ E := Nat.le_self_pow (by omega) _
  have haX : a * X ≤ P := Nat.mul_le_mul_right _ (by omega)
  have hef : (a * X) ^ ef ≤ P ^ E :=
    le_trans (Nat.pow_le_pow_left haX _) (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : cf * (a * X) ^ ef ≤ cf * P ^ E := Nat.mul_le_mul_left _ hef
  have h2 : (cf + 3) * P ^ E ≤ c * P ^ E := Nat.mul_le_mul_right _ hc
  have h3 : (cf + 3) * P ^ E = cf * P ^ E + 3 * P ^ E := by ring
  omega

theorem BodyRuns_arS (V sa Sc S' cc cf c : ℕ) (_hV : 1 ≤ V) (hsa : sa + 1 ≤ 7 * V)
    (hSc : Sc ≤ cc * V) (hS' : S' ≤ cf * V + 4) (hc : cf + cc + 20 ≤ c) :
    max (sa + Sc) S' + 1 + 1 ≤ c * V := by
  have h2 : (cf + cc + 20) * V ≤ c * V := Nat.mul_le_mul_right _ hc
  have h3 : (cf + cc + 20) * V = cf * V + cc * V + 20 * V := by ring
  omega

theorem bodyA_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∀ i : ℕ, ∃ T S : ℕ,
        (bodyA c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), i) T S (aVal (toDig t) i) ∧
        T ≤ c * ((16 * (t.1 + 1) ^ (8 * rA t.1) + aCnt c' (toDig t) i + 1) *
          (size t + t.1 * t.2.1 + 2)) ^ e ∧
        S ≤ c * (size t + size i + t.1 + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', cf, ef, hf⟩ := firstNZW_runs c1 hc1 cp
  obtain ⟨cc, ec, hcore⟩ := coreM_runs
  refine ⟨x0, hx0, c', hc', cf + cc + 20, 2 * ec + ef + 2, ?_⟩
  intro t hwf h2 i
  set n := t.1 with hn
  set E := 2 * ec + ef + 2 with hE
  set G := toDig t with hG
  set pad := List.replicate (wPadLen t) () with hpad
  set Y := size t + size i + n + 2 with hY
  set X := size t + n * t.2.1 + 2 with hX
  have hY2 : 2 ≤ Y := by omega
  have hX2 : 2 ≤ X := by omega
  have hYpow : ∀ a, a ≤ E → Y ^ a ≤ Y ^ E := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have hY1E : 1 ≤ Y ^ E := Nat.one_le_pow _ _ (by omega)
  have hsp : size pad = 2 * (2 * n + 2) + 1 := by
    simp [hpad, wPadLen, size_list]
    omega
  rcases hp : aPrep ((t, pad), i) with _ | ⟨I, Z⟩
  · -- no ALSX entry
    have hsel : aSel ((t, pad), i) = .inr () := by simp [aSel, hp]
    have hb := Stepped.branch_runs_inr (M₁ := (Stepped.bind (Stepped.mapIn
      (fun z : TC × (HI × List ℕ) => z.2) coreM)
      (Stepped.branch aMSel (firstNZW c1 cp x0) (Stepped.const (none : Option ℕ)))))
      hsel (Stepped.const_runs (none : Option ℕ) ())
    have hval : aVal G i = none := by
      have : alsxMask G i = none := by
        change (match aPrep ((t, pad), i) with | some p => maskOf p.1 p.2 | none => none) = _
        rw [hp]
      simp [aVal, this]
    refine ⟨1, _, by rw [hval]; exact hb, ?_, ?_⟩
    · have : 1 ≤ ((16 * (n + 1) ^ (8 * rA n) + aCnt c' G i + 1) * X) ^ E :=
        Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
      have h2 : 1 * _ ≤ (cf + cc + 20) * _ := Nat.mul_le_mul_right
        (((16 * (n + 1) ^ (8 * rA n) + aCnt c' G i + 1) * X) ^ E) (show 1 ≤ cf + cc + 20 by omega)
      omega
    · have h2 : 20 * Y ^ E ≤ (cf + cc + 20) * Y ^ E := Nat.mul_le_mul_right _ (by omega)
      simp only [size_unit, size_none]
      omega
  · -- an ALSX entry: run the core
    obtain ⟨hI, hdec⟩ := BodyRuns_hsPrep (x := (hsIA t, i)) hp
    simp only at hI hdec
    subst hI
    have hsIZ := BodyRuns_size_IZ t Z hdec
    have hal : alsxMask G i = maskOf (hsIA t) Z := by
      change (match aPrep ((t, pad), i) with | some p => maskOf p.1 p.2 | none => none) = _
      rw [hp]
    have hsel : aSel ((t, pad), i) = .inl ((t, pad), (hsIA t, Z)) := by simp [aSel, hp]
    obtain ⟨Tc, Sc, hrc, hTc, hSc⟩ := hcore (hsIA t) Z
    have hrc' := Stepped.mapIn_runs (f := fun z : TC × (HI × List ℕ) => z.2)
      (a := ((t, pad), (hsIA t, Z))) hrc
    have hTB : tB (hsIA t) ≤ 16 * (n + 1) ^ (8 * rA n) := by
      rw [hsIA_eq]
      exact tB_le (toZ G) (toZ_wf hwf) h2 (rA_pos (by omega)) (rA_le _)
    -- space of the core
    have hScY : Sc ≤ cc * Y ^ E := by
      have h1 : size (hsIA t, Z) + 1 ≤ Y ^ 2 := le_trans hsIZ (Nat.pow_le_pow_left (by omega) 2)
      have h2' : (size (hsIA t, Z) + 1) ^ ec ≤ Y ^ E := by
        calc (size (hsIA t, Z) + 1) ^ ec ≤ (Y ^ 2) ^ ec := Nat.pow_le_pow_left h1 ec
          _ = Y ^ (2 * ec) := by rw [← pow_mul]
          _ ≤ Y ^ E := hYpow _ (by omega)
      calc Sc ≤ cc * (size (hsIA t, Z) + 1) ^ ec := hSc
        _ ≤ cc * Y ^ E := Nat.mul_le_mul_left _ h2'
    have hsa : size (((t, pad), (hsIA t, Z)) : TC × (HI × List ℕ)) + 1 ≤ 7 * Y ^ E := by
      have h1 : size (((t, pad), (hsIA t, Z)) : TC × (HI × List ℕ)) =
          size t + size pad + size (hsIA t, Z) := rfl
      have h3 : Y ^ 2 ≤ Y ^ E := hYpow _ (by omega)
      have h4 : Y ≤ Y ^ 2 := by nlinarith
      rw [h1, hsp]
      nlinarith
    rcases hm : maskOf (hsIA t) Z with _ | mask
    · -- no mask
      have hms : aMSel (((t, pad), (hsIA t, Z)), (none : Option (List Bool))) = .inr () := rfl
      have hin := Stepped.branch_runs_inl (sel := aSel) (a := ((t, pad), i)) (M₂ :=
        Stepped.const (none : Option ℕ)) hsel
        (Stepped.bind_runs (hm ▸ hrc') (Stepped.branch_runs_inr (M₁ := firstNZW c1 cp x0)
          hms (Stepped.const_runs (none : Option ℕ) ())))
      have hval : aVal G i = none := by simp [aVal, hal, hm]
      refine ⟨_, _, by rw [hval]; exact hin, ?_, ?_⟩
      · exact BodyRuns_arT _ _ X E _ Tc 1 cf ef hX2 (by omega) (by omega)
          (le_trans hTc hTB) (by omega)
      · exact BodyRuns_arS (Y ^ E) _ Sc _ cc cf _ hY1E hsa hScY (by simp) le_rfl
    · -- a mask: count on the subgraph
      set H := subDig G mask with hH
      have hwfH : (toDig (ofDig H)).WellFormed := subDig_wf hwf mask
      have hpadH : pad = List.replicate (wPadLen (ofDig H)) () := rfl
      obtain ⟨Tf, Sf, hrf, hTf, hSf⟩ := hf (ofDig H) hwfH h2
      have hms : aMSel (((t, pad), (hsIA t, Z)), some mask) = .inl (ofDig H, pad) := rfl
      have hin := Stepped.branch_runs_inl (sel := aSel) (a := ((t, pad), i)) (M₂ :=
        Stepped.const (none : Option ℕ)) hsel
        (Stepped.bind_runs (hm ▸ hrc') (Stepped.branch_runs_inl
          (M₂ := Stepped.const (none : Option ℕ)) hms (hpadH ▸ hrf)))
      have hval : aVal G i = firstNZ (toDig (ofDig H)).hamCounts := by
        simp [aVal, hal, hm, hH]; rfl
      have hcnt : aCnt c' G i = tCountLam c' (padG (toDig (ofDig H))) := by
        simp [aCnt, hal, hm, hH]; rfl
      have hsH : size (ofDig H) ≤ size t := BodyRuns_size_subDig t mask
      refine ⟨_, _, by rw [hval]; exact hin, ?_, ?_⟩
      · have hXH : size (ofDig H) + (ofDig H).1 * (ofDig H).2.1 + 2 ≤ X := by
          show size (ofDig H) + n * t.2.1 + 2 ≤ X
          omega
        have hTf' : Tf ≤ cf * (aCnt c' G i * X) ^ ef := by
          refine le_trans hTf (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
          rw [← hcnt]
          exact Nat.mul_le_mul le_rfl hXH
        exact BodyRuns_arT _ _ X E _ Tc Tf cf ef hX2 (by omega) (by omega)
          (le_trans hTc hTB) (by omega)
      · have hSf' : Sf ≤ cf * Y ^ E := by
          refine le_trans hSf (Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left ?_ _)
            (hYpow ef (by omega))))
          show size (ofDig H) + n + 2 ≤ Y
          omega
        exact BodyRuns_arS (Y ^ E) _ Sc _ cc cf _ hY1E hsa hScY (by omega) le_rfl

end RingCSP.TSPA
