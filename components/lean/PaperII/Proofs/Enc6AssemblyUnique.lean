/-
`enc:assembly-fixed` (Paper II, Appendix A), uniqueness: assembly data satisfying (A1)-(A4) for a
tree and an agreeing candidate are `canon`.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6AssemblyForward

namespace PaperII.Batch6.AsmUnique

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase AsmTree AsmKept AsmCanon AsmConds AsmForward

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {ℓ0 Be : ℕ} {X : Cand n}

lemma asm_ext {A B : AsmData n} (h1 : A.act = B.act) (h2 : A.S = B.S) (h3 : A.ptr = B.ptr) :
    A = B := by
  cases A; cases B; simp only at h1 h2 h3; subst h1 h2 h3; rfl

/-- Assembly data satisfying the conditions are determined by the sets `out_v`. -/
lemma act_iff {A : AsmData n} (hC : Conds F T ℓ0 Be X A) (v : Fin n) :
    A.act v = true ↔ 2 ≤ (A.out v).card := by
  constructor
  · intro h; rw [out_of_act h]; exact (hC.1 v).2.1 h
  · intro h; by_contra hn
    have hf : A.act v = false := by simpa using hn
    rw [out_of_nact hf] at h; simp at h

lemma S_eq {A : AsmData n} (hC : Conds F T ℓ0 Be X A) (v : Fin n) :
    A.S v = if A.act v then A.out v else {v} := by
  cases h : A.act v
  · exact (hC.2.2.1 v h).1
  · rw [out_of_act h]; rfl

section
variable (hh : H0 F T) (h0 : 1 ≤ ℓ0) (hag : X.AgreeCore (extData F T Be 0)) {A : AsmData n}
  (hC : Conds F T ℓ0 Be X A)
include hh h0 hag hC

lemma frontier_step {w v : Fin n} {k : ℕ} (hk : A.ptr w = some (v, k))
    (hv : A.out v = (canon F T ℓ0 Be).out v) :
    ∃ w' ∈ (canon F T ℓ0 Be).R v, (canon F T ℓ0 Be).S w' = A.out w := by
  have hCc := canon_conds hh h0 hag
  have hact := act_of_ptr hC ⟨k, hk⟩
  have hactc : (canon F T ℓ0 Be).act v = true := by
    rw [act_iff hCc, ← hv]; exact (act_iff hC v).mp hact
  obtain ⟨Y, hY⟩ := canon_act_iff.mp hactc
  have hSY : A.S v = Y := by
    rw [← out_of_act hact, hv, canon_out, canon_S_of_some hY]
  obtain ⟨-, hvn, -, -, -, hfr, -⟩ := hC.2.2.2.1 v hact
  have hwR : w ∈ A.R v := mem_R.mpr ⟨k, hk⟩
  have hmem : A.out w ∈ Fr F T ℓ0 Y := by
    rw [← hSY, hfr]; simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe]
    exact Or.inr ⟨w, hwR, rfl⟩
  rcases (fr_iff hh h0 hY).mp hmem with he | h
  · exfalso; exact hvn w hwR (by rw [he]; exact Finset.mem_singleton_self v)
  · exact h

/-- **Uniqueness.** -/
theorem unique (hout : ∀ h ∈ X.hosts, A.out h = pieceOf F T Be h) : A = canon F T ℓ0 Be := by
  have hCc := canon_conds hh h0 hag
  have hH : ∀ v, v ∈ X.hosts ↔ ∃ P, IsHost F T Be P v := fun v => by
    rw [hag.1]; exact mem_extHosts
  -- the sets `out_w` agree
  have hO : ∀ w, A.out w = (canon F T ℓ0 Be).out w := by
    suffices H : ∀ N, ∀ w, n - (A.out w).card ≤ N → A.out w = (canon F T ℓ0 Be).out w by
      exact fun w => H _ w le_rfl
    intro N
    induction N with
    | zero => ?_
    | succ N ih => ?_
    all_goals
      intro w hw
      by_cases hwh : w ∈ X.hosts
      · rw [hout w hwh, canon_out, S_host hh ((hH w).mp hwh)]
      obtain ⟨⟨v, k⟩, hk⟩ := Option.ne_none_iff_exists'.mp ((hC.2.1 w).2 hwh)
      have h1 := Finset.card_lt_card (out_ssub hC ⟨k, hk⟩)
      have h2 : (A.out v).card ≤ n := by simpa using Finset.card_le_univ (A.out v)
    · omega
    obtain ⟨w', -, hw'⟩ := frontier_step hh h0 hag hC hk (ih v (by omega))
    rw [canon_out, ← hw']
    congr 1
    by_cases h2w : 2 ≤ (A.out w).card
    · have hactw := (act_iff hC w).mpr h2w
      have hlw : IsLC F T (A.out w) w := by
        rw [out_of_act hactw]; exact (hC.2.2.2.1 w hactw).2.2.2.2.1
      cases hc : hosted F T ℓ0 Be w' with
      | none =>
        rw [canon_S_of_none hc] at hw'; rw [← hw'] at h2w; simp at h2w
      | some Y =>
        rw [canon_S_of_some hc] at hw'
        have := ((hosted_some hh).mp hc).2
        rw [hw'] at this
        exact lc_unique F T this hlw
    · have : A.out w = {w} := by
        have hm := self_mem_out hC w
        exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hm, fun x hx =>
          Finset.card_le_one.mp (by omega) x hx w hm⟩
      have hm := self_mem_S hh w' (ℓ0 := ℓ0) (Be := Be)
      rw [hw', this] at hm
      exact Finset.mem_singleton.mp hm
  have hact : ∀ v, A.act v = (canon F T ℓ0 Be).act v := by
    intro v
    rw [Bool.eq_iff_iff, act_iff hC, act_iff hCc, hO]
  refine asm_ext (funext hact) (funext fun v => ?_) (funext fun w => ?_)
  · rw [S_eq hC, S_eq hCc, hact, hO]
  · by_cases hwh : w ∈ X.hosts
    · rw [((hC.2.1 w).1 hwh).1, ptr_host ((hH w).mp hwh)]
    obtain ⟨⟨v, k⟩, hk⟩ := Option.ne_none_iff_exists'.mp ((hC.2.1 w).2 hwh)
    obtain ⟨w', hw'R, hw'⟩ := frontier_step hh h0 hag hC hk (hO v)
    rw [hO, canon_out] at hw'
    have := S_inj hh hw'; subst this
    obtain ⟨k', hk'⟩ : ∃ k', (canon F T ℓ0 Be).ptr w' = some (v, k') := by
      have := mem_R.mp hw'R; exact this
    rw [hk, hk']
    have hact' := act_of_ptr hC ⟨k, hk⟩
    have hactc := act_of_ptr hCc ⟨k', hk'⟩
    have m1 := (hC.2.2.2.1 v hact').2.2.2.2.2.2 w' k hk
    have m2 := (hCc.2.2.2.1 v hactc).2.2.2.2.2.2 w' k' hk'
    have hSS : A.S v = (canon F T ℓ0 Be).S v := by
      rw [← out_of_act hact', ← out_of_act hactc, hO]
    rw [hSS] at m1
    have e1 := Nat.log_eq_of_pow_le_of_lt_pow m1.1 m1.2
    have e2 := Nat.log_eq_of_pow_le_of_lt_pow m2.1 m2.2
    rw [← e1, ← e2]

end

end PaperII.Batch6.AsmUnique
