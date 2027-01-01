/-
Paper II, Appendix A, Part G: facts on exterior branches used by the record identity: the strip
only shrinks intervals and keeps an allowed key at every task, the final intervals `I^𝔟_v` as
sets of allowed keys, and the scan depends only on the strip branch.
-/
import PaperII.Proofs.Enc8Strip

namespace PaperII.Batch8

namespace G

namespace Enc8RecId

open Finset StripState Enc8Strip

open Classical

variable {K : KeyData}

lemma runB_I {Δs : ℕ} : ∀ (cs : List (Choice K)) (st st' : StripState K),
    runB Δs st cs = some st' →
      (∀ v κ, InI (st'.I v) κ → InI (st.I v) κ) ∧ (st.AllHaveAllowed → st'.AllHaveAllowed)
  | [], st, st', h => by
    simp only [runB] at h; split_ifs at h
    simp only [Option.some.injEq] at h; subst h
    exact ⟨fun _ _ h => h, id⟩
  | c :: cs, st, st', h => by
    simp only [runB] at h; split_ifs at h with hc
    obtain ⟨h1, h2⟩ := runB_I cs _ _ h
    exact ⟨fun v κ hk => bwd_I_sub hc.2.1 v κ (h1 v κ hk), fun _ => h2 hc.2.2⟩

lemma runF_I {Δs : ℕ} : ∀ (cs : List (Choice K)) (st st' : StripState K),
    runF Δs st cs = some st' →
      (∀ v κ, InI (st'.I v) κ → InI (st.I v) κ) ∧ (st.AllHaveAllowed → st'.AllHaveAllowed)
  | [], st, st', h => by
    simp only [runF] at h; split_ifs at h
    exact runB_I [] st st' h
  | c :: cs, st, st', h => by
    simp only [runF] at h
    split_ifs at h with h0 hc
    · obtain ⟨h1, h2⟩ := runF_I cs _ _ h
      exact ⟨fun v κ hk => fwd_I_sub hc.2.1 v κ (h1 v κ hk), fun _ => h2 hc.2.2⟩
    · exact runB_I (c :: cs) st st' h

lemma strip_I {Δs : ℕ} {cs : List (Choice K)} {st : StripState K}
    (h : stripRun K Δs cs = some st) :
    (∀ v κ, InI (st.I v) κ → K.α v ≤ κ ∧ κ ≤ K.ω v) ∧ st.AllHaveAllowed := by
  unfold stripRun at h
  split_ifs at h with h0
  obtain ⟨h1, h2⟩ := runF_I cs _ _ h
  exact ⟨fun v κ hk => h1 v κ hk, h2 h0⟩

/-- The final state of an exterior branch. -/
def endSt (st : StripState K) (b : ExtBranch K) : StripState K :=
  ⟨fun v => match b.2 v with
    | some κ => ((κ : ℕ), (κ : ℕ))
    | none => st.I v, st.E⟩

lemma endState_eq {Δs : ℕ} {b : ExtBranch K} {st : StripState K}
    (h : stripRun K Δs b.1 = some st) : endState Δs b = some (endSt st b) := by
  unfold endState; rw [h]; rfl

variable {P : GParams}

lemma ext_data {b : ExtBranch K} (hb : b ∈ extBranches K P) :
    ∃ st, stripRun K P.Δs b.1 = some st ∧ (Vh b).card * P.Pp P.h ≤ K.n ∧
      ∀ v κ, b.2 v = some κ → st.Allowed v (κ : ℕ) := by
  unfold extBranches at hb
  exact (mem_filter.1 hb).2

lemma mem_endAllowed {b : ExtBranch K} {st : StripState K}
    (h : stripRun K P.Δs b.1 = some st) (v : Fin K.n) (κ : ℤ) :
    κ ∈ endAllowed P b v ↔ (0 ≤ κ ∧ κ < 2 ^ K.D) ∧ (endSt st b).Allowed v κ := by
  unfold endAllowed
  rw [endState_eq h]
  simp only [mem_filter, mem_image, mem_range]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, ha⟩
    exact ⟨⟨by positivity, by exact_mod_cast hk⟩, ha⟩
  · rintro ⟨⟨h0, h1⟩, ha⟩
    refine ⟨⟨κ.toNat, ?_, Int.toNat_of_nonneg h0⟩, ha⟩
    have : ((κ.toNat : ℕ) : ℤ) < 2 ^ K.D := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this

lemma endSt_allowed {b : ExtBranch K} {st : StripState K}
    (hκb : ∀ v κ, b.2 v = some κ → st.Allowed v (κ : ℕ)) {v : Fin K.n} {κ : ℤ}
    (h : (endSt st b).Allowed v κ) : st.Allowed v κ := by
  unfold endSt Allowed at h
  simp only at h
  cases hb : b.2 v with
  | none => rw [hb] at h; exact h
  | some k =>
    rw [hb] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : κ = (k : ℕ) := by simp only at h1 h2; omega
    subst this
    exact hκb v k hb

lemma endAllowed_init {b : ExtBranch K} (hb : b ∈ extBranches K P) {v : Fin K.n} {κ : ℤ}
    (h : κ ∈ endAllowed P b v) : (K.α v ≤ κ ∧ κ ≤ K.ω v) ∧ κ % 2 ^ K.Dι = K.ι v := by
  obtain ⟨st, hs, -, hκb⟩ := ext_data hb
  have ha := endSt_allowed hκb ((mem_endAllowed hs v κ).1 h).2
  exact ⟨(strip_I hs).1 v κ ⟨ha.1, ha.2.1⟩, ha.2.2⟩

lemma endAllowed_nonempty {b : ExtBranch K} (hb : b ∈ extBranches K P) (v : Fin K.n) :
    (endAllowed P b v).Nonempty := by
  obtain ⟨st, hs, -, hκb⟩ := ext_data hb
  cases hbv : b.2 v with
  | some k =>
    refine ⟨(k : ℕ), (mem_endAllowed hs v _).2 ⟨⟨by positivity, by exact_mod_cast k.2⟩, ?_⟩⟩
    unfold endSt Allowed; simp only [hbv]
    exact ⟨le_rfl, le_rfl, (hκb v k hbv).2.2⟩
  | none =>
    obtain ⟨k, hk⟩ := (strip_I hs).2 v
    refine ⟨(k : ℕ), (mem_endAllowed hs v _).2 ⟨⟨by positivity, by exact_mod_cast k.2⟩, ?_⟩⟩
    unfold endSt Allowed; simp only [hbv]
    exact hk

lemma αb_mem {b : ExtBranch K} (hb : b ∈ extBranches K P) (v : Fin K.n) :
    αb P b v ∈ endAllowed P b v := by
  unfold αb; rw [dif_pos (endAllowed_nonempty hb v)]; exact min'_mem _ _

lemma ωb_mem {b : ExtBranch K} (hb : b ∈ extBranches K P) (v : Fin K.n) :
    ωb P b v ∈ endAllowed P b v := by
  unfold ωb; rw [dif_pos (endAllowed_nonempty hb v)]; exact max'_mem _ _

lemma endAllowed_range {b : ExtBranch K} {v : Fin K.n} {κ : ℤ} (h : κ ∈ endAllowed P b v) :
    0 ≤ κ ∧ κ < 2 ^ K.D := by
  unfold endAllowed at h
  split at h
  · simp only [mem_filter, mem_image, mem_range] at h
    obtain ⟨⟨k, hk, rfl⟩, -⟩ := h
    exact ⟨by positivity, by exact_mod_cast hk⟩
  · simp at h

/-- The final interval `[α^𝔟_v, ω^𝔟_v]` with the tie digits is the set of allowed keys. -/
lemma inFinal_iff {b : ExtBranch K} (hb : b ∈ extBranches K P) (v : Fin K.n) (κ : ℤ)
    (h0 : 0 ≤ κ) (h1 : κ < 2 ^ K.D) (ht : κ % 2 ^ K.Dι = K.ι v) :
    (αb P b v ≤ κ ∧ κ ≤ ωb P b v) ↔ κ ∈ endAllowed P b v := by
  obtain ⟨st, hs, -, -⟩ := ext_data hb
  constructor
  · rintro ⟨ha, hw⟩
    have hα := (mem_endAllowed hs v _).1 (αb_mem hb v)
    have hω := (mem_endAllowed hs v _).1 (ωb_mem hb v)
    exact (mem_endAllowed hs v κ).2 ⟨⟨h0, h1⟩, le_trans hα.2.1 ha, le_trans hw hω.2.2.1, ht⟩
  · intro h
    have hne := endAllowed_nonempty hb v
    unfold αb ωb
    rw [dif_pos hne, dif_pos hne]
    exact ⟨min'_le _ _ h, le_max' _ _ h⟩

/-! ### The scan depends only on the strip branch -/

lemma G0_congr {b b' : ExtBranch K} (h : b.1 = b'.1) : G0 P b = G0 P b' := by
  unfold G0 endState; rw [h]
  cases stripRun K P.Δs b'.1 <;> rfl

lemma scanVG_congr {b b' : ExtBranch K} (h : G0 P b = G0 P b') (κ : Fin K.n → ℤ) :
    ∀ i, scanVG P b κ i = scanVG P b' κ i := by
  have hcol : col P b = col P b' := by funext i v; unfold col; rw [h]
  have hord : ordT P b = ordT P b' := by funext i v; unfold ordT; rw [hcol]
  have hlev : scanLevel P b = scanLevel P b' := by funext i κ V G; unfold scanLevel; rw [hord]
  intro i
  induction i with
  | zero => simp only [scanVG, h]
  | succ i ih => simp only [scanVG, ih, hlev]

end Enc8RecId

end G

end PaperII.Batch8
