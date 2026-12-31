/-
Paper II, Appendix A, Part G, `enc:strip` (i)-(iii) and the count of (iv), as lemmas.

The earlier `StripM` (now `Enc8StripConst.StripSameConst`) was false: one constant `c` served the
hypothesis `D ≤ c ℓ` and the conclusion `H_ext ≤ c n / ℓ` (`not_stripSameConst`). `StripM` was
restated as `StripFixed` below (`∀ cD, ∃ c`), and `stripM` proves it; the degree bound of the final
arc set is used by `enc:locality` and `enc:def-blocks`.
-/
import PaperII.Spec.Batch8a

namespace PaperII.Batch8

namespace G

namespace Enc8Strip

open Finset StripState

variable {K : KeyData}

/-- Membership of a key in an interval. -/
def InI (J : ℤ × ℤ) (κ : ℤ) : Prop := J.1 ≤ κ ∧ κ ≤ J.2

lemma cut_mem {J : ℤ × ℤ} {lo hi κ : ℤ} : InI (cut J lo hi) κ ↔ InI J κ ∧ lo ≤ κ ∧ κ ≤ hi := by
  simp only [InI, cut, max_le_iff, le_min_iff]; tauto

/-- The keys of `a` lie in the intervals of `st`. -/
def InSt (a : Fin K.n → ℤ) (st : StripState K) : Prop := ∀ v, InI (st.I v) (K.key a v)

lemma fwd_I_sub {st : StripState K} {Δs : ℕ} {c : Choice K} (hc : st.Allowed c.1 (c.2 : ℕ))
    (v : Fin K.n) (κ : ℤ) (h : InI ((st.fwd Δs c).I v) κ) : InI (st.I v) κ := by
  simp only [fwd] at h
  split_ifs at h with h1 h2 h3 h3
  · subst h1; obtain ⟨h4, h5⟩ := h; simp only at h4 h5
    exact ⟨by have := hc.1; omega, by have := hc.2.1; omega⟩
  · exact (cut_mem.1 (cut_mem.1 h).1).1
  · exact (cut_mem.1 h).1
  · exact (cut_mem.1 h).1
  · exact h

lemma bwd_I_sub {st : StripState K} {Δs : ℕ} {c : Choice K} (hc : st.Allowed c.1 (c.2 : ℕ))
    (v : Fin K.n) (κ : ℤ) (h : InI ((st.bwd Δs c).I v) κ) : InI (st.I v) κ := by
  simp only [bwd] at h
  split_ifs at h with h1 h2 h3 h3
  · subst h1; obtain ⟨h4, h5⟩ := h; simp only at h4 h5
    exact ⟨by have := hc.1; omega, by have := hc.2.1; omega⟩
  · exact (cut_mem.1 (cut_mem.1 h).1).1
  · exact (cut_mem.1 h).1
  · exact (cut_mem.1 h).1
  · exact h

lemma fwd_E_sub (st : StripState K) (Δs : ℕ) (c : Choice K) : (st.fwd Δs c).E ⊆ st.E :=
  filter_subset _ _

lemma bwd_E_sub (st : StripState K) (Δs : ℕ) (c : Choice K) : (st.bwd Δs c).E ⊆ st.E :=
  filter_subset _ _

lemma mem_outN {st : StripState K} {v t : Fin K.n} : t ∈ st.outN v ↔ (v, t) ∈ st.E := by
  simp only [outN, mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩; exact he
  · intro h; exact ⟨(v, t), ⟨h, rfl⟩, rfl⟩

lemma mem_inN {st : StripState K} {v t : Fin K.n} : t ∈ st.inN v ↔ (t, v) ∈ st.E := by
  simp only [inN, mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩; exact he
  · intro h; exact ⟨(t, v), ⟨h, rfl⟩, rfl⟩

/-- What `InSt a` after a forward round says about the choice. -/
lemma fwd_det {st : StripState K} {Δs : ℕ} {c : Choice K} {a : Fin K.n → ℤ}
    (h : InSt a (st.fwd Δs c)) :
    K.key a c.1 = (c.2 : ℕ) ∧ ∀ u ∈ st.hiF Δs, u ≠ c.1 → K.key a u ≤ (c.2 : ℕ) - 1 := by
  refine ⟨?_, ?_⟩
  · have := h c.1; simp only [fwd, ↓reduceIte, InI] at this; omega
  · intro u hu hne
    have := h u; simp only [fwd, hne, hu, ↓reduceIte] at this
    split_ifs at this
    · exact (cut_mem.1 (cut_mem.1 this).1).2.2
    · exact (cut_mem.1 this).2.2

lemma bwd_det {st : StripState K} {Δs : ℕ} {c : Choice K} {a : Fin K.n → ℤ}
    (h : InSt a (st.bwd Δs c)) :
    K.key a c.1 = (c.2 : ℕ) ∧ ∀ u ∈ st.hiB Δs, u ≠ c.1 → (c.2 : ℕ) + 1 ≤ K.key a u := by
  refine ⟨?_, ?_⟩
  · have := h c.1; simp only [bwd, ↓reduceIte, InI] at this; omega
  · intro u hu hne
    have := h u; simp only [bwd, hne, hu, ↓reduceIte] at this
    split_ifs at this
    · exact (cut_mem.1 (cut_mem.1 this).1).2.1
    · exact (cut_mem.1 this).2.1

/-- Arcs deleted by a forward round are satisfied by every `a` whose keys lie in the new
intervals. -/
lemma fwd_deleted {st : StripState K} {Δs : ℕ} {c : Choice K} {a : Fin K.n → ℤ}
    (hloop : ∀ e ∈ st.E, e.1 ≠ e.2) (h : InSt a (st.fwd Δs c)) {e : Fin K.n × Fin K.n}
    (he : e ∈ st.E) (he' : e ∉ (st.fwd Δs c).E) : K.SatArc a e := by
  have hd : e.1 ∈ st.hiF Δs ∧ e.2 ∈ st.outN c.1 := by
    by_contra hc; exact he' (mem_filter.2 ⟨he, hc⟩)
  have hne2 : e.2 ≠ c.1 := fun h2 => hloop _ (mem_outN.1 hd.2) (by rw [h2])
  have h2 := h e.2
  simp only [fwd, hne2, hd.2, ↓reduceIte] at h2
  have k2 : (c.2 : ℤ) + 1 ≤ K.key a e.2 := by
    split_ifs at h2
    · exact (cut_mem.1 h2).2.1
    · exact (cut_mem.1 h2).2.1
  have k1 : K.key a e.1 ≤ (c.2 : ℕ) := by
    by_cases h1 : e.1 = c.1
    · rw [h1, (fwd_det h).1]
    · have := (fwd_det h).2 e.1 hd.1 h1; omega
  unfold KeyData.SatArc; omega

lemma bwd_deleted {st : StripState K} {Δs : ℕ} {c : Choice K} {a : Fin K.n → ℤ}
    (hloop : ∀ e ∈ st.E, e.1 ≠ e.2) (h : InSt a (st.bwd Δs c)) {e : Fin K.n × Fin K.n}
    (he : e ∈ st.E) (he' : e ∉ (st.bwd Δs c).E) : K.SatArc a e := by
  have hd : e.1 ∈ st.inN c.1 ∧ e.2 ∈ st.hiB Δs := by
    by_contra hc; exact he' (mem_filter.2 ⟨he, hc⟩)
  have hne1 : e.1 ≠ c.1 := fun h1 => hloop _ (mem_inN.1 hd.1) (by rw [h1])
  have h1 := h e.1
  simp only [bwd, hne1, hd.1, ↓reduceIte] at h1
  have k1 : K.key a e.1 ≤ (c.2 : ℤ) - 1 := by
    split_ifs at h1
    · exact (cut_mem.1 h1).2.2
    · exact (cut_mem.1 h1).2.2
  have k2 : ((c.2 : ℕ) : ℤ) ≤ K.key a e.2 := by
    by_cases h2 : e.2 = c.1
    · rw [h2, (bwd_det h).1]
    · have := (bwd_det h).2 e.2 hd.2 h2; omega
  unfold KeyData.SatArc; omega

lemma outN_mono {st st' : StripState K} (hE : st'.E ⊆ st.E) (v : Fin K.n) : st'.outN v ⊆ st.outN v :=
  fun _ ht => mem_outN.2 (hE (mem_outN.1 ht))

lemma inN_mono {st st' : StripState K} (hE : st'.E ⊆ st.E) (v : Fin K.n) : st'.inN v ⊆ st.inN v :=
  fun _ ht => mem_inN.2 (hE (mem_inN.1 ht))

lemma hiF_mono {st st' : StripState K} (hE : st'.E ⊆ st.E) (Δs : ℕ) : st'.hiF Δs ⊆ st.hiF Δs := by
  intro v hv; simp only [hiF, mem_filter, mem_univ, true_and] at hv ⊢
  exact lt_of_lt_of_le hv (card_le_card (outN_mono hE v))

lemma hiB_mono {st st' : StripState K} (hE : st'.E ⊆ st.E) (Δs : ℕ) : st'.hiB Δs ⊆ st.hiB Δs := by
  intro v hv; simp only [hiB, mem_filter, mem_univ, true_and] at hv ⊢
  exact lt_of_lt_of_le hv (card_le_card (inN_mono hE v))

/-- Out-neighbours of tasks of high out-degree. -/
def WF (st : StripState K) (Δs : ℕ) : Finset (Fin K.n) :=
  univ.filter fun t => ∃ v ∈ st.hiF Δs, (v, t) ∈ st.E

/-- In-neighbours of tasks of high in-degree. -/
def WB (st : StripState K) (Δs : ℕ) : Finset (Fin K.n) :=
  univ.filter fun t => ∃ v ∈ st.hiB Δs, (t, v) ∈ st.E

lemma WF_step (st : StripState K) (Δs : ℕ) (c : Choice K) (hc : c.1 ∈ st.hiF Δs) :
    (WF (st.fwd Δs c) Δs).card + (Δs + 1) ≤ (WF st Δs).card := by
  have hO : Δs < (st.outN c.1).card := (mem_filter.1 hc).2
  have hsub : WF (st.fwd Δs c) Δs ⊆ WF st Δs \ st.outN c.1 := by
    intro t ht
    simp only [WF, mem_filter, mem_univ, true_and] at ht
    obtain ⟨v, hv, hvt⟩ := ht
    have hv' := hiF_mono (fwd_E_sub st Δs c) Δs hv
    have hvt' := (mem_filter.1 hvt)
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, v, hv', hvt'.1⟩, fun hto => hvt'.2 ⟨hv', hto⟩⟩
  have hO' : st.outN c.1 ⊆ WF st Δs := fun t ht =>
    mem_filter.2 ⟨mem_univ _, c.1, hc, mem_outN.1 ht⟩
  have := card_le_card hsub
  rw [card_sdiff_of_subset hO'] at this
  have := card_le_card hO'
  omega

lemma WB_step (st : StripState K) (Δs : ℕ) (c : Choice K) (hc : c.1 ∈ st.hiB Δs) :
    (WB (st.bwd Δs c) Δs).card + (Δs + 1) ≤ (WB st Δs).card := by
  have hO : Δs < (st.inN c.1).card := (mem_filter.1 hc).2
  have hsub : WB (st.bwd Δs c) Δs ⊆ WB st Δs \ st.inN c.1 := by
    intro t ht
    simp only [WB, mem_filter, mem_univ, true_and] at ht
    obtain ⟨v, hv, hvt⟩ := ht
    have hv' := hiB_mono (bwd_E_sub st Δs c) Δs hv
    have hvt' := (mem_filter.1 hvt)
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, v, hv', hvt'.1⟩, fun hto => hvt'.2 ⟨hto, hv'⟩⟩
  have hO' : st.inN c.1 ⊆ WB st Δs := fun t ht =>
    mem_filter.2 ⟨mem_univ _, c.1, hc, mem_inN.1 ht⟩
  have := card_le_card hsub
  rw [card_sdiff_of_subset hO'] at this
  have := card_le_card hO'
  omega

/-- What a successful run of backward rounds gives. -/
lemma runB_spec {Δs : ℕ} : ∀ (cs : List (Choice K)) (st st' : StripState K),
    runB Δs st cs = some st' →
      st'.E ⊆ st.E ∧ (∀ a, InSt a st' → InSt a st) ∧ ¬ (st'.hiB Δs).Nonempty ∧
      (∀ a, (∀ e ∈ st.E, e.1 ≠ e.2) → InSt a st' → (∀ e ∈ st'.E, K.SatArc a e) →
        ∀ e ∈ st.E, K.SatArc a e) ∧
      cs.length * (Δs + 1) ≤ (WB st Δs).card
  | [], st, st', h => by
    simp only [runB] at h; split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    exact ⟨subset_rfl, fun _ h => h, h0, fun _ _ _ h => h, by simp⟩
  | c :: cs, st, st', h => by
    simp only [runB] at h; split_ifs at h with hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := runB_spec cs _ _ h
    refine ⟨h1.trans (bwd_E_sub _ _ _), fun a ha v => bwd_I_sub hc.2.1 v _ (h2 a ha v), h3, ?_, ?_⟩
    · intro a hloop ha hs e he
      have ha' := h2 a ha
      by_cases he' : e ∈ (st.bwd Δs c).E
      · exact h4 a (fun e' he'' => hloop e' (bwd_E_sub _ _ _ he'')) ha hs e he'
      · exact bwd_deleted hloop ha' he he'
    · have := WB_step st Δs c hc.1
      simp only [List.length_cons]; nlinarith

lemma runB_hiF {Δs : ℕ} : ∀ (cs : List (Choice K)) (st st' : StripState K),
    runB Δs st cs = some st' → ¬ (st.hiF Δs).Nonempty → ¬ (st'.hiF Δs).Nonempty := by
  intro cs st st' h h0 h1
  exact h0 (h1.mono (hiF_mono (runB_spec cs st st' h).1 Δs))

/-- What a successful run (forward, then backward rounds) gives. -/
lemma runF_spec {Δs : ℕ} : ∀ (cs : List (Choice K)) (st st' : StripState K),
    runF Δs st cs = some st' →
      st'.E ⊆ st.E ∧ (∀ a, InSt a st' → InSt a st) ∧ ¬ (st'.hiB Δs).Nonempty ∧
      ¬ (st'.hiF Δs).Nonempty ∧
      (∀ a, (∀ e ∈ st.E, e.1 ≠ e.2) → InSt a st' → (∀ e ∈ st'.E, K.SatArc a e) →
        ∀ e ∈ st.E, K.SatArc a e) ∧
      fwdRounds Δs st cs * (Δs + 1) ≤ (WF st Δs).card ∧
      (cs.length - fwdRounds Δs st cs) * (Δs + 1) ≤ K.n
  | [], st, st', h => by
    simp only [runF] at h; split_ifs at h with h0
    obtain ⟨h1, h2, h3, h4, h5⟩ := runB_spec [] st st' h
    exact ⟨h1, h2, h3, runB_hiF [] st st' h h0, h4, by simp [fwdRounds], by simp⟩
  | c :: cs, st, st', h => by
    simp only [runF] at h
    split_ifs at h with h0 hc
    · obtain ⟨h1, h2, h3, h3', h4, h5, h6⟩ := runF_spec cs _ _ h
      refine ⟨h1.trans (fwd_E_sub _ _ _), fun a ha v => fwd_I_sub hc.2.1 v _ (h2 a ha v), h3, h3',
        ?_, ?_, ?_⟩
      · intro a hloop ha hs e he
        have ha' := h2 a ha
        by_cases he' : e ∈ (st.fwd Δs c).E
        · exact h4 a (fun e' he'' => hloop e' (fwd_E_sub _ _ _ he'')) ha hs e he'
        · exact fwd_deleted hloop ha' he he'
      · have := WF_step st Δs c hc.1
        simp only [fwdRounds, h0, ↓reduceIte]; nlinarith
      · simp only [fwdRounds, h0, ↓reduceIte, List.length_cons]
        have : cs.length + 1 - (fwdRounds Δs (st.fwd Δs c) cs + 1) =
          cs.length - fwdRounds Δs (st.fwd Δs c) cs := by omega
        rw [this]; exact h6
    · obtain ⟨h1, h2, h3, h4, h5⟩ := runB_spec (c :: cs) st st' h
      refine ⟨h1, h2, h3, runB_hiF _ st st' h h0, h4, by simp [fwdRounds, h0], ?_⟩
      simp only [fwdRounds, h0, ↓reduceIte, Nat.sub_zero]
      exact h5.trans ((card_le_univ _).trans (by simp))

/-! ### Existence and uniqueness of the strip branch of an assignment -/

section Assign

variable {a : Fin K.n → ℤ}

lemma two_pow_D : (2 : ℤ) ^ K.D = 2 ^ K.Dval * 2 ^ K.Dι := by
  unfold KeyData.D; rw [pow_add]

lemma key_range (hK : K.Good) (ha : K.IsAssign a) (v : Fin K.n) :
    0 ≤ K.key a v ∧ K.key a v ≤ 2 ^ K.D - 1 := by
  have h1 := (ha v).1
  have h2 := (ha v).2
  have h3 : (K.hi v : ℤ) + 1 ≤ 2 ^ K.Dval := by exact_mod_cast hK.2.2.1 v
  have h4 : (K.ι v : ℤ) + 1 ≤ 2 ^ K.Dι := by exact_mod_cast hK.2.1 v
  have h5 : (0 : ℤ) < 2 ^ K.Dι := by positivity
  have hlo : (0 : ℤ) ≤ K.lo v := by positivity
  unfold KeyData.key; rw [two_pow_D]
  constructor
  · have : 0 ≤ a v := by omega
    positivity
  · have : a v * 2 ^ K.Dι ≤ (2 ^ K.Dval - 1) * 2 ^ K.Dι :=
      mul_le_mul_of_nonneg_right (by omega) h5.le
    nlinarith

lemma key_mod (hK : K.Good) (v : Fin K.n) : K.key a v % 2 ^ K.Dι = K.ι v := by
  unfold KeyData.key
  have h4 : (K.ι v : ℤ) < 2 ^ K.Dι := by exact_mod_cast hK.2.1 v
  rw [Int.add_comm, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by positivity) h4

lemma key_inj (hK : K.Good) {v w : Fin K.n} (h : K.key a v = K.key a w) : v = w := by
  have := congrArg (· % (2 : ℤ) ^ K.Dι) h
  simp only [key_mod hK] at this
  exact hK.1 (by exact_mod_cast this)

/-- The choice `(v, κ_v(a))`. -/
def chv (hK : K.Good) (ha : K.IsAssign a) (v : Fin K.n) : Choice K :=
  (v, ⟨(K.key a v).toNat, by
    have := key_range hK ha v
    have h2 : ((2 ^ K.D : ℕ) : ℤ) = 2 ^ K.D := by push_cast; rfl
    omega⟩)

lemma chv_val (hK : K.Good) (ha : K.IsAssign a) (v : Fin K.n) :
    (((chv hK ha v).2 : ℕ) : ℤ) = K.key a v := by
  simp only [chv]; exact Int.toNat_of_nonneg (key_range hK ha v).1

lemma allowed_of_In (hK : K.Good) {st : StripState K} (h : InSt a st) (v : Fin K.n) :
    st.Allowed v (K.key a v) := ⟨(h v).1, (h v).2, key_mod hK v⟩

lemma allHave_of_In (hK : K.Good) (ha : K.IsAssign a) {st : StripState K} (h : InSt a st) :
    st.AllHaveAllowed := fun v => ⟨(chv hK ha v).2, by rw [chv_val]; exact allowed_of_In hK h v⟩

lemma fwd_In (hK : K.Good) (ha : K.IsAssign a) {st : StripState K} {Δs : ℕ} {c : Choice K}
    (hst : InSt a st) (h1 : K.key a c.1 = (c.2 : ℕ))
    (h2 : ∀ u ∈ st.hiF Δs, u ≠ c.1 → K.key a u ≤ (c.2 : ℕ) - 1)
    (h3 : ∀ t ∈ st.outN c.1, (c.2 : ℕ) + 1 ≤ K.key a t) : InSt a (st.fwd Δs c) := by
  intro v
  have hr := key_range hK ha v
  simp only [fwd]
  split_ifs with hv hO hV hV
  · subst hv; simp only [InI]; omega
  · exact cut_mem.2 ⟨cut_mem.2 ⟨hst v, by omega, h2 v hV hv⟩, h3 v hO, hr.2⟩
  · exact cut_mem.2 ⟨hst v, h3 v hO, hr.2⟩
  · exact cut_mem.2 ⟨hst v, by omega, h2 v hV hv⟩
  · exact hst v

lemma bwd_In (hK : K.Good) (ha : K.IsAssign a) {st : StripState K} {Δs : ℕ} {c : Choice K}
    (hst : InSt a st) (h1 : K.key a c.1 = (c.2 : ℕ))
    (h2 : ∀ u ∈ st.hiB Δs, u ≠ c.1 → (c.2 : ℕ) + 1 ≤ K.key a u)
    (h3 : ∀ t ∈ st.inN c.1, K.key a t ≤ (c.2 : ℕ) - 1) : InSt a (st.bwd Δs c) := by
  intro v
  have hr := key_range hK ha v
  simp only [bwd]
  split_ifs with hv hO hV hV
  · subst hv; simp only [InI]; omega
  · exact cut_mem.2 ⟨cut_mem.2 ⟨hst v, h2 v hV hv, hr.2⟩, hr.1, h3 v hO⟩
  · exact cut_mem.2 ⟨hst v, hr.1, h3 v hO⟩
  · exact cut_mem.2 ⟨hst v, h2 v hV hv, hr.2⟩
  · exact hst v

lemma runB_exists (hK : K.Good) (ha : K.IsAssign a) (hsat : ∀ e ∈ K.arcs, K.SatArc a e) {Δs : ℕ} :
    ∀ m (st : StripState K), st.E.card ≤ m → InSt a st → st.E ⊆ K.arcs →
      ∃ cs st', runB Δs st cs = some st' ∧ InSt a st' := by
  intro m
  induction m with
  | zero =>
    intro st hm hst _
    refine ⟨[], st, ?_, hst⟩
    have hE0 : st.E = ∅ := card_eq_zero.1 (by omega)
    have hB : ¬ (st.hiB Δs).Nonempty := by
      rintro ⟨v, hv⟩
      have := (mem_filter.1 hv).2
      have h0 : st.inN v = ∅ := by
        ext t; simp [mem_inN, hE0]
      rw [h0] at this; simp at this
    simp only [runB, hB, ↓reduceIte]
  | succ m ih =>
    intro st hm hst hsub
    by_cases hB : (st.hiB Δs).Nonempty
    · obtain ⟨v, hv, hmin⟩ := (st.hiB Δs).exists_min_image (fun u => K.key a u) hB
      set c := chv hK ha v with hc
      have hcv : K.key a v = ((c.2 : ℕ) : ℤ) := (chv_val hK ha v).symm
      have hIn : InSt a (st.bwd Δs c) := by
        refine bwd_In hK ha hst (c := c) hcv ?_ ?_
        · intro u hu hne
          have := hmin u hu
          have : K.key a u ≠ K.key a v := fun h => hne (key_inj hK h)
          change _ ≤ _ at *
          rw [← hcv]; omega
        · intro t ht
          have := hsat _ (hsub (mem_inN.1 ht))
          unfold KeyData.SatArc at this
          change K.key a t < K.key a v at this
          rw [← hcv]; omega
      have hlt : (st.bwd Δs c).E.card < st.E.card := by
        apply card_lt_card
        refine ⟨bwd_E_sub _ _ _, fun hss => ?_⟩
        have hdeg := (mem_filter.1 hv).2
        obtain ⟨o, ho⟩ : (st.inN v).Nonempty := card_pos.1 (by omega)
        have := hss (mem_inN.1 ho)
        exact (mem_filter.1 this).2 ⟨ho, hv⟩
      obtain ⟨cs, st', h1, h2⟩ := ih _ (by omega) hIn ((bwd_E_sub _ _ _).trans hsub)
      refine ⟨c :: cs, st', ?_, h2⟩
      have hal : st.Allowed c.1 (c.2 : ℕ) := by rw [← hcv]; exact allowed_of_In hK hst _
      have hv' : c.1 ∈ st.hiB Δs := hv
      simp only [runB, hv',  hal, allHave_of_In hK ha hIn, and_self, ↓reduceIte, h1]
    · exact ⟨[], st, by simp only [runB, hB, ↓reduceIte], hst⟩

lemma runF_of_noF {Δs : ℕ} {st : StripState K} (h : ¬ (st.hiF Δs).Nonempty)
    (cs : List (Choice K)) : runF Δs st cs = runB Δs st cs := by
  cases cs with
  | nil => simp only [runF, h, ↓reduceIte]
  | cons c cs => simp only [runF, h, ↓reduceIte]

lemma runF_exists (hK : K.Good) (ha : K.IsAssign a) (hsat : ∀ e ∈ K.arcs, K.SatArc a e) {Δs : ℕ} :
    ∀ m (st : StripState K), st.E.card ≤ m → InSt a st → st.E ⊆ K.arcs →
      ∃ cs st', runF Δs st cs = some st' ∧ InSt a st' := by
  intro m
  induction m with
  | zero =>
    intro st hm hst hsub
    have hE0 : st.E = ∅ := card_eq_zero.1 (by omega)
    have hF : ¬ (st.hiF Δs).Nonempty := by
      rintro ⟨v, hv⟩
      have := (mem_filter.1 hv).2
      have h0 : st.outN v = ∅ := by
        ext t; simp [mem_outN, hE0]
      rw [h0] at this; simp at this
    obtain ⟨cs, st', h1, h2⟩ := runB_exists hK ha hsat _ st le_rfl hst hsub
    exact ⟨cs, st', by rw [runF_of_noF hF]; exact h1, h2⟩
  | succ m ih =>
    intro st hm hst hsub
    by_cases hF : (st.hiF Δs).Nonempty
    · obtain ⟨v, hv, hmax⟩ := (st.hiF Δs).exists_max_image (fun u => K.key a u) hF
      set c := chv hK ha v with hc
      have hcv : K.key a v = ((c.2 : ℕ) : ℤ) := (chv_val hK ha v).symm
      have hIn : InSt a (st.fwd Δs c) := by
        refine fwd_In hK ha hst (c := c) hcv ?_ ?_
        · intro u hu hne
          have := hmax u hu
          have : K.key a u ≠ K.key a v := fun h => hne (key_inj hK h)
          change _ ≤ _ at *
          rw [← hcv]; omega
        · intro t ht
          have := hsat _ (hsub (mem_outN.1 ht))
          unfold KeyData.SatArc at this
          change K.key a v < K.key a t at this
          rw [← hcv]; omega
      have hlt : (st.fwd Δs c).E.card < st.E.card := by
        apply card_lt_card
        refine ⟨fwd_E_sub _ _ _, fun hss => ?_⟩
        have hdeg := (mem_filter.1 hv).2
        obtain ⟨o, ho⟩ : (st.outN v).Nonempty := card_pos.1 (by omega)
        have := hss (mem_outN.1 ho)
        exact (mem_filter.1 this).2 ⟨hv, ho⟩
      obtain ⟨cs, st', h1, h2⟩ := ih _ (by omega) hIn ((fwd_E_sub _ _ _).trans hsub)
      refine ⟨c :: cs, st', ?_, h2⟩
      have hal : st.Allowed c.1 (c.2 : ℕ) := by rw [← hcv]; exact allowed_of_In hK hst _
      have hv' : c.1 ∈ st.hiF Δs := hv
      simp only [runF, hF, hv', hal, allHave_of_In hK ha hIn, and_self, ↓reduceIte, h1]
    · obtain ⟨cs, st', h1, h2⟩ := runB_exists hK ha hsat _ st le_rfl hst hsub
      exact ⟨cs, st', by rw [runF_of_noF hF]; exact h1, h2⟩

lemma choice_eq_B {st : StripState K} {Δs : ℕ} {c d : Choice K}
    (hc : c.1 ∈ st.hiB Δs) (hd : d.1 ∈ st.hiB Δs)
    (h1 : InSt a (st.bwd Δs c)) (h2 : InSt a (st.bwd Δs d)) : c = d := by
  obtain ⟨c1, c2⟩ := bwd_det h1
  obtain ⟨d1, d2⟩ := bwd_det h2
  have he : c.1 = d.1 := by
    by_contra hne
    have := c2 d.1 hd (Ne.symm hne)
    have := d2 c.1 hc hne
    omega
  have : ((c.2 : ℕ) : ℤ) = ((d.2 : ℕ) : ℤ) := by rw [← c1, ← d1, he]
  exact Prod.ext he (Fin.ext (by exact_mod_cast this))

lemma choice_eq_F {st : StripState K} {Δs : ℕ} {c d : Choice K}
    (hc : c.1 ∈ st.hiF Δs) (hd : d.1 ∈ st.hiF Δs)
    (h1 : InSt a (st.fwd Δs c)) (h2 : InSt a (st.fwd Δs d)) : c = d := by
  obtain ⟨c1, c2⟩ := fwd_det h1
  obtain ⟨d1, d2⟩ := fwd_det h2
  have he : c.1 = d.1 := by
    by_contra hne
    have := c2 d.1 hd (Ne.symm hne)
    have := d2 c.1 hc hne
    omega
  have : ((c.2 : ℕ) : ℤ) = ((d.2 : ℕ) : ℤ) := by rw [← c1, ← d1, he]
  exact Prod.ext he (Fin.ext (by exact_mod_cast this))

lemma runB_unique (hK : K.Good) {Δs : ℕ} : ∀ (cs cs' : List (Choice K)) (st s1 s2 : StripState K),
    runB Δs st cs = some s1 → runB Δs st cs' = some s2 → InSt a s1 → InSt a s2 → cs = cs'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], d :: cs', st, s1, s2, h1, h2, _, _ => by
    simp only [runB] at h1 h2; split_ifs at h1 h2 with h0 hd; exact absurd ⟨_, hd.1⟩ h0
  | c :: cs, [], st, s1, s2, h1, h2, _, _ => by
    simp only [runB] at h1 h2; split_ifs at h1 h2 with hc h0; exact absurd ⟨_, hc.1⟩ h0
  | c :: cs, d :: cs', st, s1, s2, h1, h2, i1, i2 => by
    simp only [runB] at h1 h2; split_ifs at h1 h2 with hc hd
    have e := choice_eq_B hc.1 hd.1 ((runB_spec _ _ _ h1).2.1 a i1) ((runB_spec _ _ _ h2).2.1 a i2)
    subst e
    rw [runB_unique hK cs cs' _ s1 s2 h1 h2 i1 i2]

lemma runF_unique (hK : K.Good) {Δs : ℕ} : ∀ (cs cs' : List (Choice K)) (st s1 s2 : StripState K),
    runF Δs st cs = some s1 → runF Δs st cs' = some s2 → InSt a s1 → InSt a s2 → cs = cs' := by
  intro cs
  induction cs with
  | nil =>
    intro cs' st s1 s2 h1 h2 i1 i2
    by_cases hF : (st.hiF Δs).Nonempty
    · simp only [runF, hF, ↓reduceIte] at h1; cases h1
    · rw [runF_of_noF hF] at h1 h2; exact runB_unique hK _ _ _ _ _ h1 h2 i1 i2
  | cons c cs ih =>
    intro cs' st s1 s2 h1 h2 i1 i2
    by_cases hF : (st.hiF Δs).Nonempty
    · cases cs' with
      | nil => simp only [runF, hF, ↓reduceIte] at h2; cases h2
      | cons d cs' =>
        simp only [runF, hF, ↓reduceIte] at h1 h2
        split_ifs at h1 h2 with hc hd
        have e := choice_eq_F hc.1 hd.1 ((runF_spec _ _ _ h1).2.1 a i1)
          ((runF_spec _ _ _ h2).2.1 a i2)
        subst e
        rw [ih cs' _ s1 s2 h1 h2 i1 i2]
    · rw [runF_of_noF hF] at h1 h2; exact runB_unique hK _ _ _ _ _ h1 h2 i1 i2

end Assign

lemma fwdRounds_le {Δs : ℕ} : ∀ (cs : List (Choice K)) (st : StripState K),
    fwdRounds Δs st cs ≤ cs.length
  | [], _ => by simp [fwdRounds]
  | c :: cs, st => by
    simp only [fwdRounds, List.length_cons]
    split_ifs
    · have := fwdRounds_le (Δs := Δs) cs (st.fwd Δs c); omega
    · omega

lemma card_E_le (st : StripState K) (Δs : ℕ) (h : ∀ v, (st.outN v).card ≤ Δs) :
    st.E.card ≤ K.n * Δs := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  have : ∀ v ∈ (univ : Finset (Fin K.n)), (st.E.filter fun e => e.1 = v).card ≤ Δs := by
    intro v _
    have hinj : Set.InjOn Prod.snd (↑(st.E.filter fun e => e.1 = v) : Set (Fin K.n × Fin K.n)) := by
      intro e he e' he' hee
      have h1 := (mem_filter.1 he).2; have h2 := (mem_filter.1 he').2
      exact Prod.ext (by rw [h1, h2]) hee
    rw [← card_image_of_injOn hinj]; exact h v
  calc ∑ v, (st.E.filter fun e => e.1 = v).card ≤ ∑ _v : Fin K.n, Δs := sum_le_sum this
    _ = K.n * Δs := by simp

lemma init_In (a : Fin K.n → ℤ) (ha : K.IsAssign a) : InSt a (StripState.init K) := by
  intro v
  have h1 := (ha v).1; have h2 := (ha v).2
  have h5 : (0 : ℤ) ≤ 2 ^ K.Dι := by positivity
  refine ⟨?_, ?_⟩ <;> simp only [StripState.init, KeyData.α, KeyData.ω, KeyData.key]
  · nlinarith
  · nlinarith

/-- `enc:strip` (i)-(iii): the first conjunct of `StripM`. -/
theorem strip_i_iii : ∀ (K : KeyData) (Δs : ℕ), K.Good → 1 ≤ Δs →
    -- (i)
    (∀ a : Fin K.n → ℤ, K.IsAssign a → (∀ e ∈ K.arcs, K.SatArc a e) →
      ∃! cs : List (Choice K), ∃ st, stripRun K Δs cs = some st ∧
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2)) ∧
    (∀ a : Fin K.n → ℤ, ∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2) →
        (∀ e ∈ K.arcs, K.SatArc a e) → ∀ e ∈ st.E, K.SatArc a e) ∧
    -- (ii)
    (∀ a : Fin K.n → ℤ, ∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2) →
        (∀ e ∈ st.E, K.SatArc a e) → ∀ e ∈ K.arcs, K.SatArc a e) ∧
    -- (iii)
    (∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.outN v).card ≤ Δs ∧ (st.inN v).card ≤ Δs) ∧ st.E.card ≤ K.n * Δs ∧
        (let k := fwdRounds Δs (StripState.init K) cs
         ((k : ℝ) < K.n / Δs ∨ k = 0) ∧ (((cs.length - k : ℕ) : ℝ) < K.n / Δs ∨ cs.length = k))) := by
  intro K Δs hK hΔ
  have hrun : ∀ cs st, stripRun K Δs cs = some st → runF Δs (StripState.init K) cs = some st := by
    intro cs st h; unfold stripRun at h; split_ifs at h; exact h
  have hloop : ∀ e ∈ (StripState.init K).E, e.1 ≠ e.2 := hK.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha hsat
    have hi := init_In a ha
    obtain ⟨cs, st, h1, h2⟩ := runF_exists hK ha hsat _ (StripState.init K) le_rfl hi subset_rfl
    have hall : (StripState.init K).AllHaveAllowed := allHave_of_In hK ha hi
    refine ⟨cs, ⟨st, by unfold stripRun; simp only [hall, ↓reduceIte]; exact h1, h2⟩, ?_⟩
    rintro cs' ⟨st', h1', h2'⟩
    exact runF_unique hK _ _ _ _ _ (hrun _ _ h1') h1 h2' h2
  · intro a cs st h _ hsat e he
    exact hsat e ((runF_spec cs _ _ (hrun _ _ h)).1 he)
  · intro a cs st h hin hs
    exact (runF_spec cs _ _ (hrun _ _ h)).2.2.2.2.1 a hloop hin hs
  · intro cs st h
    obtain ⟨-, -, hB, hF, -, hk, hb⟩ := runF_spec cs _ _ (hrun _ _ h)
    have hdeg : ∀ v, (st.outN v).card ≤ Δs ∧ (st.inN v).card ≤ Δs := by
      intro v
      constructor
      · by_contra hc; exact hF ⟨v, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
      · by_contra hc; exact hB ⟨v, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
    refine ⟨hdeg, card_E_le st Δs (fun v => (hdeg v).1), ?_⟩
    have hW : (WF (StripState.init K) Δs).card ≤ K.n := (card_le_univ _).trans (by simp)
    have hΔR : (0 : ℝ) < Δs := by exact_mod_cast hΔ
    have key : ∀ k : ℕ, k * (Δs + 1) ≤ K.n → ((k : ℝ) < K.n / Δs ∨ k = 0) := by
      intro k hk'
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact Or.inr h0
      · left; rw [lt_div_iff₀ hΔR]
        have : k * Δs < K.n := by nlinarith
        exact_mod_cast this
    refine ⟨key _ (hk.trans hW), ?_⟩
    rcases key _ hb with h' | h'
    · exact Or.inl h'
    · right; have := fwdRounds_le (Δs := Δs) cs (StripState.init K); omega

/-! ### The exterior branches: membership and count (`enc:strip` (iv)) -/

lemma mem_listsUpTo {α : Type} [Fintype α] [DecidableEq α] {L : ℕ} {l : List α}
    (h : l.length ≤ L) : l ∈ listsUpTo α L := by
  unfold listsUpTo
  refine mem_biUnion.2 ⟨l.length, mem_range.2 (by omega), mem_image.2 ⟨fun i => l[i.val], mem_univ _,
    List.ofFn_getElem⟩⟩

lemma card_listsUpTo_le {α : Type} [Fintype α] [DecidableEq α] (L m : ℕ) (hm : 1 ≤ m)
    (hα : Fintype.card α ≤ m) : (listsUpTo α L).card ≤ (L + 1) * m ^ L := by
  unfold listsUpTo
  refine (card_biUnion_le).trans ?_
  calc ∑ l ∈ range (L + 1), ((univ : Finset (Fin l → α)).image List.ofFn).card
      ≤ ∑ _l ∈ range (L + 1), m ^ L := by
        apply sum_le_sum; intro l hl
        refine card_image_le.trans ?_
        rw [card_univ, Fintype.card_fun, Fintype.card_fin]
        exact (Nat.pow_le_pow_left hα l).trans (Nat.pow_le_pow_right hm (by simpa [Nat.lt_succ_iff] using hl))
    _ = (L + 1) * m ^ L := by simp

lemma strip_len {Δs : ℕ} (hΔ : 1 ≤ Δs) {cs : List (Choice K)} {st : StripState K}
    (h : stripRun K Δs cs = some st) : cs.length * Δs ≤ 2 * K.n ∧ cs.length ≤ 2 * K.n := by
  unfold stripRun at h; split_ifs at h
  obtain ⟨-, -, -, -, -, hk, hb⟩ := runF_spec cs _ _ h
  have hW : (WF (StripState.init K) Δs).card ≤ K.n := (card_le_univ _).trans (by simp)
  have := fwdRounds_le (Δs := Δs) cs (StripState.init K)
  set k := fwdRounds Δs (StripState.init K) cs
  have e : cs.length = k + (cs.length - k) := by omega
  constructor
  · rw [e, add_mul]; nlinarith
  · rw [e]; nlinarith

lemma isExt_mem {P : GParams} (hP : P.Pos) {b : ExtBranch K} (h : IsExtBranch P b) :
    b ∈ extBranches K P := by
  classical
  unfold extBranches
  obtain ⟨st, h1, -, -⟩ := id h
  exact mem_filter.2 ⟨mem_product.2 ⟨mem_listsUpTo (strip_len hP.1 h1).2, mem_univ _⟩, h⟩

/-- The map of a list of pairs: the second entry of an entry with first entry `v`. -/
noncomputable def toMap {n M : ℕ} (l : List (Fin n × Fin M)) (v : Fin n) : Option (Fin M) := by
  classical
  exact if h : ∃ p ∈ l, p.1 = v then some h.choose.2 else none

lemma toMap_list {n M : ℕ} (hM : 0 < M) (f : Fin n → Option (Fin M)) :
    toMap (((univ.filter fun v => (f v).isSome).toList).map fun v => (v, (f v).getD ⟨0, hM⟩)) = f := by
  funext v
  unfold toMap
  split_ifs with h
  · obtain ⟨hp, hv⟩ := h.choose_spec
    obtain ⟨w, hw, he⟩ := List.mem_map.1 hp
    rw [← he] at hv ⊢
    simp only at hv ⊢
    subst hv
    have := (mem_filter.1 (mem_toList.1 hw)).2
    obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 this
    rw [hκ]; rfl
  · push Not at h
    by_contra hne
    obtain ⟨κ, hκ⟩ := Option.ne_none_iff_exists'.1 (Ne.symm hne)
    refine h (v, (f v).getD ⟨0, hM⟩) (List.mem_map.2 ⟨v, mem_toList.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), rfl⟩) rfl
    rw [hκ]; rfl

lemma card_ext_le (P : GParams) (hP : P.Pos) :
    (extBranches K P).card ≤ ((2 * K.n / P.Δs) + 1) * (max 1 (K.n * 2 ^ K.D)) ^ (2 * K.n / P.Δs) *
      ((K.n / P.Pp P.h + 1) * (max 1 (K.n * 2 ^ K.D)) ^ (K.n / P.Pp P.h)) := by
  classical
  set L1 := 2 * K.n / P.Δs
  set L2 := K.n / P.Pp P.h
  have hM : 0 < 2 ^ K.D := by positivity
  have hsub : extBranches K P ⊆ ((listsUpTo (Choice K) L1) ×ˢ
      (listsUpTo (Fin K.n × Fin (2 ^ K.D)) L2)).image (fun q => (q.1, toMap q.2)) := by
    intro b hb
    unfold extBranches at hb
    obtain ⟨-, st, h1, h2, -⟩ := mem_filter.1 hb
    refine mem_image.2 ⟨(b.1, ((univ.filter fun v => (b.2 v).isSome).toList).map
      fun v => (v, (b.2 v).getD ⟨0, hM⟩)), mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · apply mem_listsUpTo
      exact (Nat.le_div_iff_mul_le hP.1).2 (strip_len hP.1 h1).1
    · apply mem_listsUpTo
      rw [List.length_map, length_toList]
      have hPp : 0 < P.Pp P.h := by
        unfold GParams.Pp; exact prod_pos fun j _ => hP.2.1 j
      exact (Nat.le_div_iff_mul_le hPp).2 h2
    · simp only; rw [toMap_list hM]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product]
  apply Nat.mul_le_mul
  · exact card_listsUpTo_le _ _ (le_max_left _ _) (by simp [Fintype.card_prod])
  · exact card_listsUpTo_le _ _ (le_max_left _ _) (by simp [Fintype.card_prod])

lemma Pp_pos {P : GParams} (hP : P.Pos) : 0 < P.Pp P.h := by
  unfold GParams.Pp; exact prod_pos fun j _ => hP.2.1 j

/-- `enc:strip` (iv), the count. -/
theorem card_ext_le_Hext (K : KeyData) (P : GParams) (hP : P.Pos) :
    ((extBranches K P).card : ℝ) ≤ 2 ^ Hext K P := by
  have hc := card_ext_le (K := K) P hP
  set L1 := 2 * K.n / P.Δs
  set L2 := K.n / P.Pp P.h
  have hΔ : 0 < P.Δs := hP.1
  have hPp := Pp_pos hP
  rcases Nat.eq_zero_or_pos K.n with hn | hn
  · have h1 : L1 = 0 := by simp [L1, hn]
    have h2 : L2 = 0 := by simp [L2, hn]
    rw [h1, h2] at hc; simp at hc
    unfold Hext; rw [hn]; simp
    exact_mod_cast hc
  · set m := K.n * 2 ^ K.D with hm
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [max_eq_right hm1] at hc
    have hL1 : (L1 : ℝ) ≤ 2 * K.n / P.Δs := by
      have := Nat.cast_div_le (α := ℝ) (m := 2 * K.n) (n := P.Δs); push_cast at this; exact this
    have hL2 : (L2 : ℝ) ≤ K.n / P.Pp P.h := Nat.cast_div_le
    have hL1n : L1 ≤ 2 * K.n := Nat.div_le_self _ _
    have hL2n : L2 ≤ K.n := Nat.div_le_self _ _
    have hnR : (1 : ℝ) ≤ K.n := by exact_mod_cast hn
    -- logarithms
    set A := Real.logb 2 (K.n + 1)
    set B := Real.logb 2 K.n + K.D
    set X : ℝ := 2 * K.n / P.Δs + K.n / P.Pp P.h
    have h2A : (2 : ℝ) ^ A = K.n + 1 := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have h2B : (2 : ℝ) ^ B = (m : ℝ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_natCast, hm]; push_cast; ring
    have hH : (2 : ℝ) ^ Hext K P = (K.n + 1) ^ 3 * (m : ℝ) ^ X := by
      unfold Hext
      rw [Real.rpow_add (by norm_num), show 3 * A = A * (3 : ℕ) by push_cast; ring,
        Real.rpow_mul (by norm_num), h2A, Real.rpow_natCast, mul_comm X B,
        Real.rpow_mul (by norm_num), h2B]
    rw [hH]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hpow : (m : ℝ) ^ (L1 + L2) ≤ (m : ℝ) ^ X := by
      rw [← Real.rpow_natCast]
      have hXd : X = 2 * K.n / P.Δs + K.n / P.Pp P.h := rfl
      exact Real.rpow_le_rpow_of_exponent_le hmR (by push_cast; linarith)
    have hcR : ((extBranches K P).card : ℝ) ≤ ((L1 + 1) * (L2 + 1) : ℕ) * (m : ℝ) ^ (L1 + L2) := by
      have : (extBranches K P).card ≤ (L1 + 1) * (L2 + 1) * m ^ (L1 + L2) := by
        calc _ ≤ _ := hc
          _ = (L1 + 1) * (L2 + 1) * m ^ (L1 + L2) := by rw [pow_add]; ring
      exact_mod_cast this
    have hcoef : (((L1 + 1) * (L2 + 1) : ℕ) : ℝ) ≤ ((K.n : ℝ) + 1) ^ 3 := by
      have : (L1 + 1) * (L2 + 1) ≤ (K.n + 1) ^ 3 := by
        calc (L1 + 1) * (L2 + 1) ≤ (2 * K.n + 1) * (K.n + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (K.n + 1) ^ 3 := by
            have : 2 * K.n + 1 ≤ (K.n + 1) ^ 2 := by nlinarith
            calc (2 * K.n + 1) * (K.n + 1) ≤ (K.n + 1) ^ 2 * (K.n + 1) := Nat.mul_le_mul_right _ this
              _ = (K.n + 1) ^ 3 := by ring
      exact_mod_cast this
    have hmX : (0 : ℝ) ≤ (m : ℝ) ^ (L1 + L2) := by positivity
    calc _ ≤ _ := hcR
      _ ≤ ((K.n : ℝ) + 1) ^ 3 * (m : ℝ) ^ X := mul_le_mul hcoef hpow hmX (by positivity)

/-- `enc:strip` (iv): the second conjunct of `StripM`. -/
theorem strip_iv_count : ∀ (K : KeyData) (P : GParams), K.Good → P.Pos →
    (((extBranches K P).card : ℝ) ≤ 2 ^ Hext K P) ∧
    ∀ b : ExtBranch K, IsExtBranch P b → b ∈ extBranches K P :=
  fun K P _ hP => ⟨card_ext_le_Hext K P hP, fun _ hb => isExt_mem hP hb⟩

/-- An injective binary code of all exterior-branch candidates, of length at most `H_ext + 2` on
exterior branches. -/
theorem ext_code (K : KeyData) (P : GParams) (hP : P.Pos) :
    ∃ code : ExtBranch K → List Bool, Function.Injective code ∧
      ∀ b, IsExtBranch P b → ((code b).length : ℝ) ≤ Hext K P + 2 := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (ExtBranch K)
  set E := extBranches K P
  set W := Nat.clog 2 E.card
  let idx : ExtBranch K → ℕ := fun b => if hb : b ∈ E then (E.equivFin ⟨b, hb⟩ : ℕ) else 0
  let code : ExtBranch K → List Bool := fun b =>
    if b ∈ E then false :: List.ofFn (fun j : Fin W => Nat.testBit (idx b) j)
    else true :: List.replicate (f b) true
  have hidx : ∀ b ∈ E, idx b < 2 ^ W := by
    intro b hb
    have := (E.equivFin ⟨b, hb⟩).2
    simp only [idx, hb, ↓reduceDIte]
    exact lt_of_lt_of_le this (Nat.le_pow_clog (by norm_num) _)
  refine ⟨code, ?_, ?_⟩
  · intro b b' h
    by_cases hb : b ∈ E <;> by_cases hb' : b' ∈ E <;> simp only [code, hb, hb', ↓reduceIte,
      List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at h
    · have hi : idx b = idx b' := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < W
        · have := congrArg (fun l => l[j]?) h
          simpa [List.getElem?_ofFn, hj] using this
        · push Not at hj
          rw [Nat.testBit_eq_false_of_lt ((hidx b hb).trans_le (Nat.pow_le_pow_right (by norm_num) hj)),
            Nat.testBit_eq_false_of_lt ((hidx b' hb').trans_le (Nat.pow_le_pow_right (by norm_num) hj))]
      simp only [idx, hb, hb', ↓reduceDIte] at hi
      have := E.equivFin.injective (Fin.ext hi)
      exact congrArg Subtype.val this
    · exact hf (by simpa using congrArg List.length h)
  · intro b hb
    have hbE : b ∈ E := isExt_mem hP hb
    simp only [code, hbE, ↓reduceIte, List.length_cons, List.length_ofFn]
    have hc := card_ext_le_Hext K P hP
    have hW : (W : ℝ) ≤ Hext K P + 1 := by
      by_cases h1 : 1 < E.card
      · have h2 := Nat.pow_pred_clog_lt_self 2 h1
        have h3 : ((2 : ℝ) ^ ((W - 1 : ℕ) : ℝ)) < 2 ^ Hext K P := by
          rw [Real.rpow_natCast]; exact lt_of_lt_of_le (by exact_mod_cast h2) hc
        have h4 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h3
        have : (W : ℝ) ≤ ((W - 1 : ℕ) : ℝ) + 1 := by
          have : W ≤ (W - 1) + 1 := by omega
          exact_mod_cast this
        linarith
      · push Not at h1
        have : W = 0 := Nat.clog_of_right_le_one h1 2
        rw [this]; simp
        have : 0 ≤ Hext K P := by
          have h0 : (1 : ℝ) ≤ 2 ^ Hext K P := by
            have := card_pos.2 ⟨b, hbE⟩
            exact le_trans (by exact_mod_cast this) hc
          by_contra hneg; push Not at hneg
          have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg
          linarith
        linarith
    push_cast; linarith

lemma PStd_ge_two_pow : ∀ i, 2 ^ i ≤ PStd i
  | 0 => by simp [PStd]
  | i + 1 => by
    unfold PStd; rw [prod_range_succ, pow_succ]
    have h1 := PStd_ge_two_pow i
    unfold PStd at h1
    have h2 : 2 ≤ tStd i := by
      unfold tStd
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ i + i + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 _)
    exact Nat.mul_le_mul h1 h2

lemma PStd_hStd (ℓ : ℕ) : ℓ ^ 2 ≤ PStd (hStd ℓ) := by
  unfold hStd
  cases hf : (List.range (ℓ ^ 2 + 1)).find? (fun i => decide (ℓ ^ 2 ≤ PStd i)) with
  | some i =>
    have := List.find?_some hf
    simpa using this
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf (ℓ ^ 2) (List.mem_range.2 (by omega))
    simp only [decide_eq_true_eq] at this
    exact this ((Nat.lt_two_pow_self).le.trans (PStd_ge_two_pow _))

/-- `H_ext + 2 = O(n/ℓ)` for the standard parameters, the constant depending on the constant of
`D = O(ℓ)` and `log₂ n = O(ℓ)`. -/
theorem Hext_std_le (cD : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (ℓ N : ℕ), 1 ≤ ℓ → ℓ ^ 2 ≤ K.n →
    (K.D : ℝ) ≤ cD * ℓ → (K.n : ℝ) ≤ 2 ^ (cD * ℓ) → Hext K (GParams.std ℓ N) + 2 ≤ c * K.n / ℓ := by
  refine ⟨9 * max cD 0 + 5, by positivity, ?_⟩
  intro K ℓ N hℓ hn hD hn2
  set c0 := max cD 0
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hnR : ((ℓ : ℝ)) ^ 2 ≤ K.n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ K.n := by nlinarith
  have hPh : ((ℓ : ℝ)) ^ 2 ≤ ((GParams.std ℓ N).Pp (GParams.std ℓ N).h : ℕ) := by
    have := PStd_hStd ℓ
    exact_mod_cast this
  have hℓ2 : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
  -- `n/P_h ≤ n/ℓ²`
  have hX : (2 * K.n / ((GParams.std ℓ N).Δs : ℝ) + K.n / ((GParams.std ℓ N).Pp (GParams.std ℓ N).h : ℝ))
      ≤ 3 * K.n / (ℓ : ℝ) ^ 2 := by
    have e1 : ((GParams.std ℓ N).Δs : ℝ) = (ℓ : ℝ) ^ 2 := by simp [GParams.std]
    rw [e1]
    have : (K.n : ℝ) / ((GParams.std ℓ N).Pp (GParams.std ℓ N).h : ℝ) ≤ K.n / (ℓ : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hℓ2 hPh
    have e2 : 3 * (K.n : ℝ) / (ℓ : ℝ) ^ 2 = 2 * K.n / (ℓ : ℝ) ^ 2 + K.n / (ℓ : ℝ) ^ 2 := by ring
    linarith
  -- logarithms
  have hlog : Real.logb 2 K.n ≤ c0 * ℓ := by
    have : Real.logb 2 K.n ≤ cD * ℓ := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]; exact hn2
    have : cD * ℓ ≤ c0 * ℓ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have hlog0 : 0 ≤ Real.logb 2 K.n := Real.logb_nonneg (by norm_num) hn1
  have hlog1 : Real.logb 2 (K.n + 1) ≤ Real.logb 2 K.n + 1 := by
    have : Real.logb 2 (K.n + 1) ≤ Real.logb 2 (2 * K.n) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hD' : (K.D : ℝ) ≤ c0 * ℓ := hD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hc0 : 0 ≤ c0 := le_max_right _ _
  -- `ℓ ≤ n/ℓ`
  have hq : (ℓ : ℝ) ≤ K.n / ℓ := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hS : 0 ≤ Real.logb 2 K.n + K.D := by positivity
  unfold Hext
  have hmain : (2 * K.n / ((GParams.std ℓ N).Δs : ℝ) + K.n / ((GParams.std ℓ N).Pp (GParams.std ℓ N).h : ℝ)) *
      (Real.logb 2 K.n + K.D) ≤ 6 * c0 * (K.n / ℓ) := by
    calc _ ≤ 3 * K.n / (ℓ : ℝ) ^ 2 * (2 * c0 * ℓ) :=
          mul_le_mul hX (by linarith) hS (by positivity)
      _ = 6 * c0 * (K.n / ℓ) := by field_simp; ring
  have : 3 * Real.logb 2 (K.n + 1) + 2 ≤ (3 * c0 + 5) * (K.n / ℓ) := by
    have h1 : 3 * Real.logb 2 (K.n + 1) + 2 ≤ 3 * c0 * ℓ + 5 := by nlinarith
    have h2 : 3 * c0 * ℓ ≤ 3 * c0 * (K.n / ℓ) := mul_le_mul_of_nonneg_left hq (by positivity)
    have h3 : (1 : ℝ) ≤ K.n / ℓ := hℓR.trans hq
    nlinarith
  rw [show (9 * c0 + 5) * (K.n : ℝ) / ℓ = (9 * c0 + 5) * (K.n / ℓ) by ring]
  nlinarith

/-- The restatement of `StripM` (identical to `StripM` since 2026-12-29): with the
constant of the conclusion depending on the constant `cD` of the hypotheses `D ≤ cD ℓ`,
`n ≤ 2^{cD ℓ}` (as in `CheckProgM`, `RowsM`, `LocalityM`). -/
def StripFixed : Prop :=
  (∀ (K : KeyData) (Δs : ℕ), K.Good → 1 ≤ Δs →
    (∀ a : Fin K.n → ℤ, K.IsAssign a → (∀ e ∈ K.arcs, K.SatArc a e) →
      ∃! cs : List (Choice K), ∃ st, stripRun K Δs cs = some st ∧
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2)) ∧
    (∀ a : Fin K.n → ℤ, ∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2) →
        (∀ e ∈ K.arcs, K.SatArc a e) → ∀ e ∈ st.E, K.SatArc a e) ∧
    (∀ a : Fin K.n → ℤ, ∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2) →
        (∀ e ∈ st.E, K.SatArc a e) → ∀ e ∈ K.arcs, K.SatArc a e) ∧
    (∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.outN v).card ≤ Δs ∧ (st.inN v).card ≤ Δs) ∧ st.E.card ≤ K.n * Δs ∧
        (let k := fwdRounds Δs (StripState.init K) cs
         ((k : ℝ) < K.n / Δs ∨ k = 0) ∧ (((cs.length - k : ℕ) : ℝ) < K.n / Δs ∨ cs.length = k)))) ∧
  (∀ (K : KeyData) (P : GParams), K.Good → P.Pos →
    (((extBranches K P).card : ℝ) ≤ 2 ^ Hext K P) ∧
    ∀ b : ExtBranch K, IsExtBranch P b → b ∈ extBranches K P) ∧
  ∀ cD : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (ℓ N : ℕ), K.Good → 1 ≤ ℓ → ℓ ^ 2 ≤ K.n →
    (K.D : ℝ) ≤ cD * ℓ → (K.n : ℝ) ≤ 2 ^ (cD * ℓ) →
    Hext K (GParams.std ℓ N) ≤ c * K.n / ℓ ∧
    ∃ code : ExtBranch K → List Bool, Function.Injective code ∧
      ∀ b, IsExtBranch (GParams.std ℓ N) b → ((code b).length : ℝ) ≤ c * K.n / ℓ

theorem stripFixed : StripFixed := by
  refine ⟨strip_i_iii, strip_iv_count, fun cD => ?_⟩
  obtain ⟨c, hc, h⟩ := Hext_std_le cD
  refine ⟨c, hc, fun K ℓ N _ hℓ hn hD hn2 => ?_⟩
  have hb := h K ℓ N hℓ hn hD hn2
  -- `k_* ≥ 1` needs `N ≥ 1`; the code does not read `k_*`, so use `k_* := 1`.
  set P' : GParams := { GParams.std ℓ N with kstar := 1 }
  have hPos : P'.Pos := by
    refine ⟨by simp only [P', GParams.std]; exact Nat.one_le_pow _ _ (by omega), fun i => ?_,
      le_rfl, by simp only [P', GParams.std]; exact Nat.one_le_pow _ _ (by omega)⟩
    simp only [P', GParams.std, tStd]; exact Nat.one_le_two_pow
  obtain ⟨code, hinj, hlen⟩ := ext_code K P' hPos
  exact ⟨by linarith, code, hinj, fun b hb' => (hlen b hb').trans hb⟩

end Enc8Strip

/-- **`enc:strip`** (`StripM`, restated 2026-12-29 as `Enc8Strip.StripFixed`). -/
theorem stripM : StripM := Enc8Strip.stripFixed

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8Strip.strip_i_iii
#print axioms PaperII.Batch8.G.Enc8Strip.strip_iv_count
#print axioms PaperII.Batch8.G.Enc8Strip.ext_code
#print axioms PaperII.Batch8.G.Enc8Strip.Hext_std_le
#print axioms PaperII.Batch8.G.Enc8Strip.stripFixed
#print axioms PaperII.Batch8.G.stripM
