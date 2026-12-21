module

public import RingCSP.HSM.RunsCore
public import RingCSP.HSM.Arith
public import RingCSP.HSM.IO
public import RingCSP.HSM.ZDec

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem B17_decZ (I : HI) (i : ℕ) (Zl : List ℕ) (h : decZ I i = some Zl) :
    (∀ j ∈ Zl, j < hM I) ∧ Zl.length ≤ hRc I := by
  simp only [decZ] at h
  split_ifs at h with hc
  · obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨-, hall⟩, hlen⟩, -⟩ := hc
    exact ⟨fun j hj => by simpa using hall j hj, by omega⟩

theorem B17_prep_alsx (G : ZDigraph) (r i : ℕ) (p : HI × List ℕ)
    (h : hsPrep (hsDec (alsxInput G r i)) = some p) :
    G.n ≤ G.m ∧ ∃ Zl, decZ (hsI G r) i = some Zl ∧ p = (hsI G r, Zl) := by
  rw [hsDec_alsxInput] at h
  have key : hsPrep (hsI G r, i) =
      if G.n ≤ G.m then (decZ (hsI G r) i).map (fun Zl => (hsI G r, Zl)) else none := by
    unfold hsPrep
    rw [hM_hsI]
    rfl
  rw [key] at h
  split_ifs at h with hnm
  · refine ⟨hnm, ?_⟩
    rcases hd : decZ (hsI G r) i with _ | Zl
    · rw [hd] at h
      simp at h
    · rw [hd] at h
      simp only [Option.map_some] at h
      exact ⟨Zl, rfl, (Option.some.inj h).symm⟩

theorem hsTopM_runs_gen : ∃ c e : ℕ, ∀ w : List Bool, ∃ T S,
    hsTopM.Runs w T S (entryWord (hsRef w)) ∧
      (∀ p, hsPrep (hsDec w) = some p → T ≤ tB p.1 ∧ S ≤ c * (size p + 1) ^ e) ∧
      (hsPrep (hsDec w) = none → T ≤ 1 ∧ S ≤ c) := by
  obtain ⟨c, e, hc⟩ := coreM_runs
  refine ⟨c + 1 + (size (() : Unit) + size (none : Option (List Bool)) + 2), e, fun w => ?_⟩
  rcases hp : hsPrep (hsDec w) with _ | ⟨I, Z⟩
  · have hb : (Stepped.branch hsSel coreM (Stepped.const (none : Option (List Bool)))).Runs
        (hsPrep (hsDec w)) 1 (max (size (() : Unit)) (size (none : Option (List Bool))) + 1 + 1)
        (none : Option (List Bool)) := by
      rw [hp]
      exact Stepped.branch_runs_inr (M₁ := coreM) (sel := hsSel) (y := ()) rfl
        (Stepped.const_runs (none : Option (List Bool)) ())
    have href : hsRef w = none := by simp [hsRef, hp]
    refine ⟨1, max (size (() : Unit)) (size (none : Option (List Bool))) + 1 + 1, ?_, ?_, ?_⟩
    · rw [href]
      exact Stepped.mapOut_runs (Stepped.mapIn_runs hb)
    · intro q hq
      cases hq
    · intro _
      constructor
      · exact le_rfl
      · omega
  · obtain ⟨T, S, hR, hT, hS⟩ := hc I Z
    have hb : (Stepped.branch hsSel coreM (Stepped.const (none : Option (List Bool)))).Runs
        (hsPrep (hsDec w)) T (S + 1) (maskOf I Z) := by
      rw [hp]
      exact Stepped.branch_runs_inl (M₂ := Stepped.const (none : Option (List Bool)))
        (sel := hsSel) (x := (I, Z)) rfl hR
    have href : hsRef w = maskOf I Z := by simp [hsRef, hp]
    refine ⟨T, S + 1, ?_, ?_, ?_⟩
    · rw [href]
      exact Stepped.mapOut_runs (Stepped.mapIn_runs hb)
    · intro q hq
      obtain rfl := Option.some.inj hq
      refine ⟨hT, ?_⟩
      have hX : 1 ≤ (size (I, Z) + 1) ^ e := Nat.one_le_pow _ _ (by omega)
      nlinarith [hS, hX]
    · intro hn
      cases hn

theorem hsTopM_runs : ∃ c e : ℕ, ∀ G : ZDigraph, G.WellFormed → 2 ≤ G.n →
    ∀ r : ℕ, 1 ≤ r → r ≤ G.n → ∀ i : ℕ, ∃ T S,
      hsTopM.Runs (alsxInput G r i) T S (entryWord (hsRef (alsxInput G r i))) ∧
        T ≤ c * (G.n + 1) ^ (c * r) ∧
        S ≤ c * (G.n + (alsxInput G r i).length + 1) ^ e := by
  obtain ⟨c0, e0, hg⟩ := hsTopM_runs_gen
  have h9 : 1 ≤ 9 ^ e0 := Nat.one_le_pow _ _ (by norm_num)
  have hC1a : 16 ≤ (c0 + 16) * 9 ^ e0 + 16 := by nlinarith
  have hC1b : c0 ≤ (c0 + 16) * 9 ^ e0 + 16 := by nlinarith
  have hC1c : c0 * 9 ^ e0 ≤ (c0 + 16) * 9 ^ e0 + 16 := by nlinarith
  refine ⟨(c0 + 16) * 9 ^ e0 + 16, 2 * e0, ?_⟩
  intro G hG h2 r hr1 hrn i
  obtain ⟨T, S, hR, hpre, hnone⟩ := hg (alsxInput G r i)
  rcases hp : hsPrep (hsDec (alsxInput G r i)) with _ | p
  · obtain ⟨h1, h2'⟩ := hnone hp
    have hP : 1 ≤ (G.n + 1) ^ (((c0 + 16) * 9 ^ e0 + 16) * r) :=
      Nat.one_le_pow _ _ (by omega)
    have hQ : 1 ≤ (G.n + (alsxInput G r i).length + 1) ^ (2 * e0) :=
      Nat.one_le_pow _ _ (by omega)
    refine ⟨T, S, hR, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · obtain ⟨hnm, Zl, hd, rfl⟩ := B17_prep_alsx G r i p hp
    obtain ⟨hZ, hZl⟩ := B17_decZ _ _ _ hd
    obtain ⟨hT, hS⟩ := hpre _ hp
    have hT2 : T ≤ tB (hsI G r) := hT
    have hT' : tB (hsI G r) ≤ 16 * (G.n + 1) ^ (8 * r) := tB_le G hG h2 hr1 hrn
    have hZl' : Zl.length ≤ r := le_trans hZl (Nat.min_le_left _ _)
    have hsz := size_hsI_le G hrn hnm i hZ hZl'
    have hp1 : (G.n + 1) ^ (8 * r) ≤ (G.n + 1) ^ (((c0 + 16) * 9 ^ e0 + 16) * r) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r (by omega))
    refine ⟨T, S, hR, ?_, ?_⟩
    · nlinarith
    · have hLX : (alsxInput G r i).length + 1 ≤ G.n + (alsxInput G r i).length + 1 := by omega
      have hsq : ((alsxInput G r i).length + 1) ^ 2 ≤ (G.n + (alsxInput G r i).length + 1) ^ 2 :=
        Nat.pow_le_pow_left hLX 2
      have h1L : 1 ≤ ((alsxInput G r i).length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hY : size (hsI G r, Zl) + 1 ≤ 9 * (G.n + (alsxInput G r i).length + 1) ^ 2 := by
        nlinarith
      have hYe : (size (hsI G r, Zl) + 1) ^ e0 ≤ (9 * (G.n + (alsxInput G r i).length + 1) ^ 2) ^ e0 :=
        Nat.pow_le_pow_left hY e0
      have hYe2 : (9 * (G.n + (alsxInput G r i).length + 1) ^ 2) ^ e0 =
          9 ^ e0 * (G.n + (alsxInput G r i).length + 1) ^ (2 * e0) := by
        rw [mul_pow, ← pow_mul]
      calc S ≤ c0 * (size (hsI G r, Zl) + 1) ^ e0 := hS
        _ ≤ c0 * (9 ^ e0 * (G.n + (alsxInput G r i).length + 1) ^ (2 * e0)) :=
          Nat.mul_le_mul (le_refl _) (hYe2 ▸ hYe)
        _ = (c0 * 9 ^ e0) * (G.n + (alsxInput G r i).length + 1) ^ (2 * e0) := by ring
        _ ≤ ((c0 + 16) * 9 ^ e0 + 16) * (G.n + (alsxInput G r i).length + 1) ^ (2 * e0) :=
          Nat.mul_le_mul_right _ hC1c

end RingCSP.HSM
