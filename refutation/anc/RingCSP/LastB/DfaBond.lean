module

public import RingCSP.SpecLastB
public import RingCSP.LastB.Defs

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

/-- The state read from a bond value at position `i`. -/
def DfaBond_st {χ : ℕ} (q0 : Fin χ) (i a : ℕ) : Option (Fin χ) :=
  if i = 0 then some q0 else if h : a < χ then some ⟨a, h⟩ else none

/-- The factor at position `i` (bond values as natural numbers). -/
def DfaBond_fac {R : Type} [CommRing R] {χ : ℕ} (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ))
    (q0 : Fin χ) (out : Fin χ → R) (r i a : ℕ) (y : Fin 2) (b : ℕ) : R :=
  match (DfaBond_st q0 i a).bind (fun q => δ i q y) with
  | none => 0
  | some q => if i + 1 = r then out q else if b = q.val then 1 else 0

theorem DfaBond_fac_ne_zero {R : Type} [CommRing R] {χ : ℕ}
    (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ) (out : Fin χ → R) (r i a : ℕ)
    (y : Fin 2) (b : ℕ) (h : DfaBond_fac δ q0 out r i a y b ≠ 0) :
    ∃ q, (DfaBond_st q0 i a).bind (fun q => δ i q y) = some q ∧ (i + 1 ≠ r → b = q.val) := by
  unfold DfaBond_fac at h
  revert h
  rcases (DfaBond_st q0 i a).bind (fun q => δ i q y) with _ | q
  · simp
  · intro h
    refine ⟨q, rfl, fun hi => ?_⟩
    simp only [if_neg hi] at h
    by_contra hb
    exact h (if_neg hb)

theorem DfaBond_dead {χ : ℕ} (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ)
    (Y : ℕ → Fin 2) (k m : ℕ) (h : dfaRun δ q0 Y k = none) : dfaRun δ q0 Y (k + m) = none := by
  induction m with
  | zero => exact h
  | succ m ih => rw [← Nat.add_assoc, dfaRun_succ, ih]; rfl

theorem dfa_hasBondDim (R : Type) [CommRing R] {r χ : ℕ} (hr : 1 ≤ r)
    (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ) (out : Fin χ → R) :
    HasBondDim R r χ (dfaVal δ q0 out) := by
  classical
  refine ⟨fun i a y b => DfaBond_fac δ q0 out r i.val a.val y b.val, fun y => ?_⟩
  unfold mpsEval
  set Y := extendY y with hY
  have hYi : ∀ i : Fin r, y i = Y i.val := fun i => (extendY_lt y i).symm
  have hχ : 0 < χ := lt_of_le_of_lt (Nat.zero_le _) q0.isLt
  -- the candidate bond sequence
  let v : ℕ → ℕ := fun k => ((dfaRun δ q0 Y k).map Fin.val).getD 0
  have hv : ∀ k, v k < χ := by
    intro k
    simp only [v]
    rcases dfaRun δ q0 Y k with _ | p
    · simpa using hχ
    · simpa using p.isLt
  let ls : (j : Fin (r + 1)) → Fin (bnd r χ j) := fun j =>
    if h : j.val = 0 ∨ j.val = r then ⟨0, by show 0 < bnd r χ j.val; unfold bnd; rw [if_pos h]; omega⟩
    else ⟨v j, by simp only [bnd, if_neg h]; exact hv _⟩
  -- bond values of size `1` are `0`
  have hone : ∀ (j : Fin (r + 1)) (a : Fin (bnd r χ j)), (j.val = 0 ∨ j.val = r) → a.val = 0 := by
    intro j a hj
    have := a.isLt
    simp only [bnd, if_pos hj] at this
    omega
  have hinner : ∀ (j : Fin (r + 1)) (a : Fin (bnd r χ j)), ¬(j.val = 0 ∨ j.val = r) →
      a.val < χ := by
    intro j a hj
    have := a.isLt
    simpa only [bnd, if_neg hj] using this
  -- key: a nonzero product follows the run
  have key : ∀ ℓ : (j : Fin (r + 1)) → Fin (bnd r χ j),
      (∏ i : Fin r, DfaBond_fac δ q0 out r i.val (ℓ ⟨i, by omega⟩).val (y i)
        (ℓ ⟨i + 1, by omega⟩).val) ≠ 0 →
      (∀ k (hk : k < r), DfaBond_st q0 k (ℓ ⟨k, by omega⟩).val = dfaRun δ q0 Y k) ∧
      dfaRun δ q0 Y r ≠ none ∧ ℓ = ls := by
    intro ℓ hne
    have hf : ∀ i : Fin r, DfaBond_fac δ q0 out r i.val (ℓ ⟨i, by omega⟩).val (y i)
        (ℓ ⟨i + 1, by omega⟩).val ≠ 0 :=
      fun i h0 => hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hA : ∀ k (hk : k < r), DfaBond_st q0 k (ℓ ⟨k, by omega⟩).val = dfaRun δ q0 Y k := by
      intro k
      induction k with
      | zero => intro _; simp [DfaBond_st, dfaRun_zero]
      | succ k ih =>
        intro hk
        obtain ⟨q, hq, hb⟩ := DfaBond_fac_ne_zero δ q0 out r k _ _ _ (hf ⟨k, by omega⟩)
        rw [ih (by omega), hYi ⟨k, by omega⟩] at hq
        have hrun : dfaRun δ q0 Y (k + 1) = some q := by
          rw [dfaRun_succ]; exact hq
        have hb' := hb (by omega)
        rw [hrun]
        simp only [DfaBond_st, if_neg (Nat.succ_ne_zero k)]
        rw [dif_pos (by rw [hb']; exact q.isLt)]
        congr 1
        exact Fin.ext hb'
    have hlast : dfaRun δ q0 Y r ≠ none := by
      obtain ⟨q, hq, _⟩ := DfaBond_fac_ne_zero δ q0 out r (r - 1) _ _ _ (hf ⟨r - 1, by omega⟩)
      rw [hA (r - 1) (by omega), hYi ⟨r - 1, by omega⟩] at hq
      have : dfaRun δ q0 Y (r - 1 + 1) = some q := by rw [dfaRun_succ]; exact hq
      rw [show r - 1 + 1 = r by omega] at this
      simp [this]
    refine ⟨hA, hlast, ?_⟩
    funext j
    apply Fin.ext
    by_cases hj : j.val = 0 ∨ j.val = r
    · rw [hone j _ hj, hone j _ hj]
    · have hjr : j.val < r := by omega
      have h1 := hA j.val hjr
      have hl := hinner j (ℓ j) hj
      simp only [DfaBond_st, if_neg (show j.val ≠ 0 by omega)] at h1
      have h2 : (ℓ ⟨j.val, by omega⟩ : Fin (bnd r χ j)) = ℓ j := rfl
      rw [h2, dif_pos hl] at h1
      simp only [ls, dif_neg hj, v]
      rw [← h1]
      rfl
  by_cases hdead : dfaRun δ q0 Y r = none
  · have h0 : dfaVal δ q0 out y = 0 := by
      unfold dfaVal; rw [← hY, hdead]; rfl
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro ℓ _
    by_contra hne
    exact (key ℓ hne).2.1 hdead
  · obtain ⟨qr, hqr⟩ := Option.ne_none_iff_exists'.mp hdead
    have hval : dfaVal δ q0 out y = out qr := by
      unfold dfaVal; rw [← hY, hqr]; rfl
    have halive : ∀ k, k ≤ r → ∃ p, dfaRun δ q0 Y k = some p := by
      intro k hk
      by_contra hc
      have hn : dfaRun δ q0 Y k = none := by
        rcases h : dfaRun δ q0 Y k with _ | p
        · rfl
        · exact absurd ⟨p, h⟩ hc
      have := DfaBond_dead δ q0 Y k (r - k) hn
      rw [show k + (r - k) = r by omega] at this
      exact hdead this
    -- the candidate follows the run
    have hls : ∀ k (hk : k < r), DfaBond_st q0 k (ls ⟨k, by omega⟩).val = dfaRun δ q0 Y k := by
      intro k hk
      by_cases h0 : k = 0
      · subst h0; simp [DfaBond_st, dfaRun_zero]
      · obtain ⟨p, hp⟩ := halive k (by omega)
        have hnot : ¬((⟨k, by omega⟩ : Fin (r + 1)).val = 0 ∨
            (⟨k, by omega⟩ : Fin (r + 1)).val = r) := by simp; omega
        simp only [ls, dif_neg hnot, v, hp, DfaBond_st, if_neg h0]
        simp
    rw [hval, Finset.sum_eq_single ls]
    · rw [Finset.prod_eq_single (⟨r - 1, by omega⟩ : Fin r)]
      · obtain ⟨q, hq, -⟩ : ∃ q, dfaRun δ q0 Y r = some q ∧ True := ⟨qr, hqr, trivial⟩
        dsimp only [Fin.val_mk]
        unfold DfaBond_fac
        rw [hls (r - 1) (by omega), hYi ⟨r - 1, by omega⟩]
        have : (dfaRun δ q0 Y (r - 1)).bind (fun q => δ (r - 1) q (Y (r - 1))) = some qr := by
          rw [← dfaRun_succ, show r - 1 + 1 = r by omega, hqr]
        simp only [this, if_pos (show r - 1 + 1 = r by omega)]
      · intro i _ hi
        have hi' : i.val + 1 ≠ r := by
          intro h; apply hi; ext; simp; omega
        dsimp only [Fin.val_mk]
        unfold DfaBond_fac
        rw [hls i.val i.isLt, hYi i]
        obtain ⟨p, hp⟩ := halive (i.val + 1) (by omega)
        have hb : (dfaRun δ q0 Y i.val).bind (fun q => δ i.val q (Y i.val)) = some p := by
          rw [← dfaRun_succ, hp]
        have hnot : ¬((⟨i.val + 1, by omega⟩ : Fin (r + 1)).val = 0 ∨
            (⟨i.val + 1, by omega⟩ : Fin (r + 1)).val = r) := by simp; omega
        simp only [hb, if_neg hi', ls, dif_neg hnot, v, hp]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ℓ _ hne
      by_contra hf0
      exact hne (key ℓ hf0).2.2
    · intro h; exact absurd (Finset.mem_univ _) h

end RingCSP.LastB
