/-
Paper II, Appendix A, Part G: proof of `enc:record-identity` (`PaperII.Batch8.G.RecordIdentityM`).

`Z_A(𝓘_0)` is the sum of `wt_A(a)` over the assignments of `𝓘_1` satisfying every arc (Part F,
`encRecordFixedM`); these are partitioned by the exterior branches (`enc:strip`, the scan), each
part by the zero-error records (`enc:scan-exact`), and each record contributes the field sum of
its copy graph (the record identity of a general copy graph, `Enc8RecIdFields`). Does not depend
on `TandonHyp`.
-/
import PaperII.Proofs.Enc8RecIdFields
import PaperII.Proofs.Enc8RecIdBranch
import PaperII.Proofs.Enc8ScanII
import PaperII.Proofs.Enc8Naming
import PaperII.Proofs.Enc8Retained
import PaperII.Proofs.Enc7Record

namespace PaperII.Batch8

namespace G

namespace Enc8RecId

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

/-! ### Keys of `𝓘_1` -/

section Keys

variable {K : KeyData}

lemma tie_of_mod {q : ℕ} {v : Fin K.n} (hq : q % 2 ^ K.Dι = K.ι v) :
    ∀ i, K.Dval + 1 ≤ i → i ≤ K.D → NF.digit K.D q i = NF.digit K.D (K.ι v) i := by
  intro i h1 h2
  unfold NF.digit
  have hD : K.D = K.Dval + K.Dι := rfl
  have hlt : K.D - i < K.Dι := by omega
  rw [← hq, Nat.testBit_mod_two_pow]
  simp [hlt]

lemma mod_of_tie' {q : ℕ} {v : Fin K.n} (hι : K.ι v < 2 ^ K.Dι)
    (h : ∀ i, K.Dval + 1 ≤ i → i ≤ K.D → NF.digit K.D q i = NF.digit K.D (K.ι v) i) :
    q % 2 ^ K.Dι = K.ι v := by
  have hD : K.D = K.Dval + K.Dι := rfl
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_mod_two_pow]
  by_cases hp : p < K.Dι
  · have := h (K.D - p) (by omega) (by omega)
    unfold NF.digit at this
    rw [show K.D - (K.D - p) = p by omega] at this
    simp [hp, this]
  · simp only [hp, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hι
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

end Keys

variable {x : RedInput} {B C : ℕ}

lemma one_le_ell' (S : ℕ) : 1 ≤ ell S := by
  unfold ell
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))

lemma params_Δs (x : RedInput) : 1 ≤ (params x).Δs := by
  show 1 ≤ (ell x.Ngen) ^ 2
  have := one_le_ell' x.Ngen
  nlinarith

lemma params_t (x : RedInput) : ∀ i, 1 ≤ (params x).t i := fun i => Enc8Retained.tStd_pos i

lemma keyData_good (hH : x.Hyp B C) : (keyData x C).Good := by
  refine ⟨fun v w h => (Batch7.Proofs.tieRank_spec x).1 h, fun v => Batch7.Proofs.Count.ι_lt_Di v,
    fun v => ?_, Enc8PotEmbed.keyData_noloop x C⟩
  have h1 := Batch7.Proofs.Count.hi1_le (C := C) hH v
  have h2 := Batch7.Proofs.Count.pow_lt_Dval (x := x) (C := C)
  exact lt_of_le_of_lt h1 h2

/-- The assignments of `𝓘_1`, typed on the tasks of `keyData`. -/
def asgK (x : RedInput) (C : ℕ) : Finset (Fin (keyData x C).n → ℤ) := Batch7.Proofs.Count.asg x

lemma isAssign_iff {a : Fin (keyData x C).n → ℤ} :
    a ∈ asgK x C ↔ (keyData x C).IsAssign a :=
  Batch7.Proofs.Count.mem_asg

lemma key_eq {a : Fin (keyData x C).n → ℤ} (ha : a ∈ asgK x C) (v : Fin (keyData x C).n) :
    (keyData x C).key a v = (Batch7.PF.κ x a v : ℤ) := by
  have h0 := Batch7.Proofs.Count.assign_nonneg' (x := x) ha v
  unfold KeyData.key Batch7.PF.κ NF.key
  push_cast
  rw [Int.toNat_of_nonneg h0]
  rfl

/-- The weight `wt_A(a) = A(a|_U) Π_c f_c(a|_{S_c})`. -/
def wt (x : RedInput) (C : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (a : Fin (keyData x C).n → ℤ) : ℚ :=
  (((A (Batch7.PF.restrU x a) : ℤ)) : ℚ) * Batch7.PF.wcons x a

/-! ### Step A: Part F -/

lemma stepA (hH : x.Hyp B C) (hD : NF.Defined x) (A : (Fin x.U.card → Bool) → ℕ) :
    x.ZA A = ∑ a ∈ (asgK x C).filter
      (fun a => ∀ e ∈ (keyData x C).arcs, (keyData x C).SatArc a e), wt x C A a := by
  have h := Batch7.Proofs.Count.encRecordFixedM B C x ⟨hH, hD⟩
  rw [← h.2 A, ← h.1 (fun b => (A b : ℤ))]
  rw [Finset.sum_filter]; erw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha' : a ∈ asgK x C := ha
  have hiff : (∀ p ∈ Batch7.PF.arcs x, Batch7.PF.κ x a p.1 < Batch7.PF.κ x a p.2) ↔
      ∀ e ∈ (keyData x C).arcs, (keyData x C).SatArc a e := by
    constructor
    · intro hk e he
      have he' : e ∈ Batch7.PF.arcs x := by
        have : e ∈ ((NF.cmp1 x).map fun c => (c.x, c.x')).toFinset := he
        rw [List.mem_toFinset] at this; exact this
      unfold KeyData.SatArc
      rw [key_eq ha', key_eq ha']
      exact_mod_cast hk e he'
    · intro hk p hp
      have hp' : p ∈ (keyData x C).arcs := by
        show p ∈ ((NF.cmp1 x).map fun c => (c.x, c.x')).toFinset
        rw [List.mem_toFinset]; exact hp
      have := hk p hp'
      unfold KeyData.SatArc at this
      rw [key_eq ha', key_eq ha'] at this
      exact_mod_cast this
  by_cases hq : ∀ e ∈ (keyData x C).arcs, (keyData x C).SatArc a e
  · rw [if_pos (hiff.2 hq), if_pos hq]; rfl
  · rw [if_neg (fun h => hq (hiff.1 h)), if_neg hq]

/-! ### Step B: exterior branches -/

/-- The assignments of the part of `𝔟`. -/
def AB {K : KeyData} (P : GParams) (b : ExtBranch K) (a : Fin K.n → ℤ) : Prop :=
  InFinal P b a ∧ (∀ e ∈ G0 P b, K.SatArc a e) ∧ (scanVG P b (K.key a) P.h).1 = Vh b

lemma isExt_mem' {K : KeyData} {P : GParams} (hΔ : 1 ≤ P.Δs) {b : ExtBranch K}
    (h : IsExtBranch P b) : b ∈ extBranches K P := by
  unfold extBranches
  obtain ⟨st, h1, -, -⟩ := id h
  exact mem_filter.2 ⟨mem_product.2 ⟨Enc8Strip.mem_listsUpTo (Enc8Strip.strip_len hΔ h1).2,
    mem_univ _⟩, h⟩

lemma inFinal_of_end {K : KeyData} {P : GParams} (hK : K.Good) {a : Fin K.n → ℤ}
    (ha : K.IsAssign a) {b : ExtBranch K} (hb : b ∈ extBranches K P) {st : StripState K}
    (hs : stripRun K P.Δs b.1 = some st) (h : ∀ v, (endSt st b).Allowed v (K.key a v)) :
    InFinal P b a := by
  intro v
  have hr := Enc8Strip.key_range hK ha v
  refine (inFinal_iff hb v _ hr.1 (by omega) (Enc8Strip.key_mod hK v)).2 ?_
  exact (mem_endAllowed hs v _).2 ⟨⟨hr.1, by omega⟩, h v⟩

lemma end_of_inFinal {K : KeyData} {P : GParams} (hK : K.Good) {a : Fin K.n → ℤ}
    (ha : K.IsAssign a) {b : ExtBranch K} (hb : b ∈ extBranches K P) {st : StripState K}
    (hs : stripRun K P.Δs b.1 = some st) (h : InFinal P b a) (v : Fin K.n) :
    (endSt st b).Allowed v (K.key a v) := by
  have hr := Enc8Strip.key_range hK ha v
  have := (inFinal_iff hb v _ hr.1 (by omega) (Enc8Strip.key_mod hK v)).1 (h v)
  exact ((mem_endAllowed hs v _).1 this).2

/-- Existence and uniqueness of the exterior branch of an assignment satisfying every arc. -/
lemma branch_unique {K : KeyData} {P : GParams} (hK : K.Good) (hΔ : 1 ≤ P.Δs)
    (ht : ∀ i, 1 ≤ P.t i) {a : Fin K.n → ℤ} (ha' : K.IsAssign a)
    (harc : ∀ e ∈ K.arcs, K.SatArc a e) :
    ∃ b0 ∈ extBranches K P, AB P b0 a ∧ ∀ b ∈ extBranches K P, AB P b a → b = b0 := by
  have hstrip := Enc8Strip.strip_i_iii K P.Δs hK hΔ
  obtain ⟨cs, ⟨st, hs, hin⟩, huniq⟩ := hstrip.1 a ha' harc
  let f0 : Fin K.n → Option (Fin (2 ^ K.D)) := fun _ => none
  let Vs := (scanVG P (cs, f0) (K.key a) P.h).1
  have hkr := Enc8Strip.key_range hK ha'
  have hlt : ∀ v, (K.key a v).toNat < 2 ^ K.D := by
    intro v
    have h1 := (hkr v).1; have h2 := (hkr v).2
    have : ((K.key a v).toNat : ℤ) < 2 ^ K.D := by rw [Int.toNat_of_nonneg h1]; omega
    exact_mod_cast this
  let f : Fin K.n → Option (Fin (2 ^ K.D)) := fun v =>
    if v ∈ Vs then some ⟨(K.key a v).toNat, hlt v⟩ else none
  let b0 : ExtBranch K := (cs, f)
  have hVh : Vh b0 = Vs := by
    ext v; simp only [Vh, mem_filter, mem_univ, true_and, b0, f]
    split_ifs with h <;> simp [h]
  -- the branch with empty `V_h`
  have hbe : (cs, f0) ∈ extBranches K P := by
    refine isExt_mem' hΔ ⟨st, hs, ?_, fun v κ h => by simp [f0] at h⟩
    have : Vh ((cs, f0) : ExtBranch K) = ∅ := by
      ext v; simp [Vh, f0]
    rw [this]; simp
  have hcard : Vs.card * P.Pp P.h ≤ K.n := by
    have h1 := Enc8Retained.card_Vr_mul
      (Enc8ScanI.direct (a := a) hK hbe) ht P.h
    rwa [(Enc8ScanI.VG_r (a := a) (b := (cs, f0)) hK P.h le_rfl).1] at h1
  have hb0 : b0 ∈ extBranches K P := by
    refine isExt_mem' hΔ ⟨st, hs, by rw [hVh]; exact hcard, fun v κ h => ?_⟩
    simp only [b0, f] at h
    split_ifs at h with hv
    simp only [Option.some.injEq] at h
    subst h
    simp only
    rw [Int.toNat_of_nonneg (hkr v).1]
    exact Enc8Strip.allowed_of_In hK hin v
  have hG0 : G0 P b0 = st.E := by unfold G0; rw [endState_eq (b := b0) hs]; rfl
  have hscan : ∀ b : ExtBranch K, b.1 = cs →
      scanVG P b (K.key a) P.h = scanVG P (cs, f0) (K.key a) P.h := fun b hb1 =>
    scanVG_congr (G0_congr (by simpa using hb1)) _ _
  refine ⟨b0, hb0, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine inFinal_of_end hK ha' hb0 hs fun v => ?_
    unfold endSt StripState.Allowed
    simp only [b0, f]
    split_ifs with hv
    · simp only
      rw [Int.toNat_of_nonneg (hkr v).1]
      exact ⟨le_rfl, le_rfl, Enc8Strip.key_mod hK v⟩
    · exact Enc8Strip.allowed_of_In hK hin v
  · rw [hG0]; exact hstrip.2.1 a cs st hs hin harc
  · rw [hscan b0 rfl, hVh]
  · intro b hb hAB
    obtain ⟨hF, -, hV⟩ := hAB
    obtain ⟨st', hs', -, hκb⟩ := ext_data hb
    have hin' : ∀ v, (st'.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st'.I v).2 := by
      intro v
      have := endSt_allowed hκb (end_of_inFinal hK ha' hb hs' hF v)
      exact ⟨this.1, this.2.1⟩
    have h1 : b.1 = cs := huniq b.1 ⟨st', hs', hin'⟩
    have hVb : Vh b = Vs := by rw [← hV, hscan b h1]
    have h2 : b.2 = f := by
      funext v
      cases hbv : b.2 v with
      | some κ =>
        have hv : v ∈ Vs := by rw [← hVb]; simp [Vh, hbv]
        simp only [f, hv, if_true, Option.some.injEq]
        have := end_of_inFinal hK ha' hb hs' hF v
        unfold endSt StripState.Allowed at this
        simp only [hbv] at this
        apply Fin.ext
        simp only
        have e : K.key a v = ((κ : ℕ) : ℤ) := by omega
        rw [e, Int.toNat_natCast]
      | none =>
        have hv : v ∉ Vs := by rw [← hVb]; simp [Vh, hbv]
        simp only [f, hv, if_false]
    exact Prod.ext h1 h2

lemma arcs_of_AB {K : KeyData} {P : GParams} (hK : K.Good) (hΔ : 1 ≤ P.Δs) {a : Fin K.n → ℤ}
    (ha' : K.IsAssign a) {b : ExtBranch K} (hb : b ∈ extBranches K P) (h : AB P b a) :
    ∀ e ∈ K.arcs, K.SatArc a e := by
  obtain ⟨st, hs, -, hκb⟩ := ext_data hb
  have hin : ∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2 := by
    intro v
    have := endSt_allowed hκb (end_of_inFinal hK ha' hb hs h.1 v)
    exact ⟨this.1, this.2.1⟩
  have hG0 : G0 P b = st.E := by unfold G0; rw [endState_eq hs]; rfl
  have hstrip := Enc8Strip.strip_i_iii K P.Δs hK hΔ
  exact hstrip.2.2.1 a b.1 st hs hin (by rw [← hG0]; exact h.2.1)

lemma stepB (hH : x.Hyp B C) (A : (Fin x.U.card → Bool) → ℕ) :
    ∑ a ∈ (asgK x C).filter
      (fun a => ∀ e ∈ (keyData x C).arcs, (keyData x C).SatArc a e), wt x C A a =
    ∑ b ∈ extBranches (keyData x C) (params x),
      ∑ a ∈ (asgK x C).filter (AB (params x) b), wt x C A a := by
  symm
  rw [Finset.sum_comm' (t' := (asgK x C).filter
      (fun a => ∀ e ∈ (keyData x C).arcs, (keyData x C).SatArc a e))
    (s' := fun a => (extBranches (keyData x C) (params x)).filter (fun b => AB (params x) b a))]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨b0, hb0, hAB0, huq⟩ := branch_unique (keyData_good hH) (params_Δs x) (params_t x)
      (isAssign_iff.1 ha.1) ha.2
    have : (extBranches (keyData x C) (params x)).filter (fun b => AB (params x) b a) = {b0} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hb, h⟩; exact huq b hb h
      · rintro rfl; exact ⟨hb0, hAB0⟩
    rw [this, Finset.sum_singleton]
  · intro b a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hb, ha, h⟩
      exact ⟨⟨hb, h⟩, ha, arcs_of_AB (keyData_good hH) (params_Δs x) (isAssign_iff.1 ha) hb h⟩
    · rintro ⟨⟨hb, h⟩, ha, -⟩
      exact ⟨hb, ha, h⟩

/-! ### Step C: records -/

lemma stepC (hH : x.Hyp B C) (A : (Fin x.U.card → Bool) → ℕ) {b : ExtBranch (keyData x C)}
    (hb : b ∈ extBranches (keyData x C) (params x)) :
    ∑ a ∈ (asgK x C).filter (AB (params x) b), wt x C A a =
    ∑ r ∈ (recs (P := params x) b).filter (fun r => zcount b r = 0),
      ∑ a ∈ (asgK x C).filter
        (fun a => InFinal (params x) b a ∧ SatRetained b r a), wt x C A a := by
  have hK := keyData_good hH
  symm
  rw [Finset.sum_comm' (t' := (asgK x C).filter (AB (params x) b))
    (s' := fun a => ((recs (P := params x) b).filter (fun r => zcount b r = 0)).filter
      (fun r => SatRetained b r a))]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨hF, hG, hV⟩ := ha.2
    have hi := Enc8ScanI.scan_i hK hb hF hG hV
    have : ((recs (P := params x) b).filter (fun r => zcount b r = 0)).filter
        (fun r => SatRetained b r a) = {scanRec (P := params x) b a} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hr, hz⟩, hs⟩
        exact (Enc8ScanII.scan_ii hK hb r hr hz a hF hs).2.2
      · rintro rfl; exact ⟨⟨hi.1, hi.2.1⟩, hi.2.2⟩
    rw [this, Finset.sum_singleton]
  · intro r a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hr, hz⟩, ha, hF, hs⟩
      obtain ⟨h1, h2, -⟩ := Enc8ScanII.scan_ii hK hb r hr hz a hF hs
      exact ⟨⟨⟨hr, hz⟩, hs⟩, ha, hF, h1, h2⟩
    · rintro ⟨⟨⟨hr, hz⟩, hs⟩, ha, hF, -⟩
      exact ⟨⟨hr, hz⟩, ha, hF, hs⟩

end

end Enc8RecId

end G

end PaperII.Batch8
