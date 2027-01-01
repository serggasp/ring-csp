/-
Paper II, Appendix A, Part G, `enc:scan-exact` (ii): a record of `𝓡_𝔟` with error word `0` whose
retained arcs an assignment satisfies is the scan record of that assignment.
-/
import PaperII.Proofs.Enc8ScanI

namespace PaperII.Batch8

namespace G

namespace Enc8ScanII

open Finset Enc8Scan Enc8ScanRec Enc8ScanCommon Enc8ScanI

open Classical

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {r : ORec K P} {a : Fin K.n → ℤ}

/-! ### Retained arcs of each rule -/

lemma own_ret {i : Fin P.h} {v w : Fin K.n} (h : (r i v).own = some w) :
    (⟨i, .own, v, 1, w, v⟩ : RArc K.n) ∈ retained b r := by
  unfold retained retainedAt
  simp only [mem_biUnion, mem_univ, true_and, mem_union]
  exact ⟨i, Or.inl (Or.inl (Or.inl ⟨v, by simp [h]⟩))⟩

lemma list_ret {i : Fin P.h} {u v : Fin K.n} (h : v ∈ (r i u).lst) :
    (⟨i, .list, u, entryPos (P := P) b i (r i u).lst v, u, v⟩ : RArc K.n) ∈ retained b r := by
  unfold retained retainedAt
  simp only [mem_biUnion, mem_univ, true_and, mem_union, mem_image]
  exact ⟨i, Or.inl (Or.inl (Or.inr ⟨u, v, h, rfl⟩))⟩

lemma guard_ret {i : Fin P.h} {u v w : Fin K.n} (h : v ∈ (r i u).lst) (hw : (r i v).own = some w) :
    (⟨i, .guard, u, entryPos (P := P) b i (r i u).lst v, w, u⟩ : RArc K.n) ∈ retained b r := by
  unfold retained retainedAt
  simp only [mem_biUnion, mem_univ, true_and, mem_union]
  exact ⟨i, Or.inl (Or.inr ⟨u, v, h, by simp [hw]⟩)⟩

lemma thr_ret {i : Fin P.h} {u x : Fin K.n} (h : (r i u).thr = some x) :
    (⟨i, .thr, u, 1, u, x⟩ : RArc K.n) ∈ retained b r := by
  unfold retained retainedAt
  simp only [mem_biUnion, mem_univ, true_and, mem_union]
  exact ⟨i, Or.inr ⟨u, by simp [h]⟩⟩

/-! ### The setting of (ii) -/

/-- The hypotheses of (ii). -/
structure Hyp (b : ExtBranch K) (r : ORec K P) (a : Fin K.n → ℤ) : Prop where
  good : K.Good
  hb : b ∈ extBranches K P
  dom : InDom b r
  dir : Direct b r
  vh : Vr r P.h = Vh b
  z : ∀ p ∈ G0 P b, ¬ ZFail b r p
  fin : InFinal P b a
  sat : SatRetained b r a

variable (H : Hyp b r a)
include H

lemma zok {p : Fin K.n × Fin K.n} (hp : p ∈ G0 P b) {i : Fin P.h} {q : Fin K.n × Fin K.n}
    (hq : (genPath r p)[(i : ℕ)]? = some q) : ZOK b r p i q := by
  by_contra hn
  exact H.z p hp (Or.inl ⟨i, q, hq, hn⟩)

lemma zok' {i : Fin P.h} {q : Fin K.n × Fin K.n} (hq : q ∈ Gr r b i) :
    ∃ p ∈ G0 P b, (genPath r p)[(i : ℕ)]? = some q ∧ ZOK b r p i q := by
  obtain ⟨p, hp, hpq⟩ := mem_Gr.1 hq
  exact ⟨p, hp, hpq, zok H hp hpq⟩

lemma a_own {i : Fin P.h} {v w : Fin K.n} (h : (r i v).own = some w) : K.key a w < K.key a v :=
  H.sat _ (own_ret h)

lemma a_list {i : Fin P.h} {u v : Fin K.n} (h : v ∈ (r i u).lst) : K.key a u < K.key a v :=
  H.sat _ (list_ret (b := b) h)

lemma a_guard {i : Fin P.h} {u v w : Fin K.n} (h : v ∈ (r i u).lst) (hw : (r i v).own = some w) :
    K.key a w < K.key a u :=
  H.sat _ (guard_ret (b := b) h hw)

lemma a_thr {i : Fin P.h} {u x : Fin K.n} (h : (r i u).thr = some x) : K.key a u < K.key a x :=
  H.sat _ (thr_ret h)

/-- Step 1 (downward induction): every pair of every `G_i(𝔯)` holds on keys. -/
lemma Gr_keys : ∀ k i, i + k = P.h → ∀ q ∈ Gr r b i, K.key a q.1 < K.key a q.2
  | 0, i, hik, q, hq => by
    simp only [Nat.add_zero] at hik
    subst hik
    obtain ⟨p, hp, hpq⟩ := mem_Gr.1 hq
    obtain ⟨-, h1, h2⟩ := visited_spec H.hb H.good.2.2.2 H.dir hp _ q hpq
    rw [H.vh] at h1 h2
    rw [key_eq_κb H.hb H.fin h1, key_eq_κb H.hb H.fin h2]
    by_contra hn
    exact H.z p hp (Or.inr ⟨q, hpq, hn⟩)
  | k + 1, i, hik, ⟨u, v⟩, hq => by
    have hi : i < P.h := by omega
    have ih := Gr_keys k (i + 1) (by omega)
    obtain ⟨p, hp, hpq, hz⟩ := zok' H (i := ⟨i, hi⟩) hq
    have hnext : ∀ q', genStep r i (u, v) = some q' → K.key a q'.1 < K.key a q'.2 :=
      fun q' h => ih q' ((Gr_succ i q').2 ⟨_, hq, h⟩)
    obtain ⟨z1, z2, -⟩ := hz
    dsimp only at z1 z2 ⊢
    cases hs : (r ⟨i, hi⟩ u).sel
    · by_cases hl : v ∈ (r ⟨i, hi⟩ u).lst
      · exact a_list H hl
      · obtain ⟨ht, ho, -⟩ := z2 hs hl
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ht
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 ho
        have h1 := a_thr H hx
        have h2 := a_own H hw
        by_cases hxw : x = w
        · subst hxw; exact h1.trans h2
        · have := hnext (x, w) ((genStep_iff r hi u v _).2 (Or.inr ⟨hs, hl, x, w, hx, hw,
            Ne.symm hxw, rfl⟩))
          exact h1.trans (this.trans h2)
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (z1 hs)
      have h2 := a_own H hw
      by_cases hwu : w = u
      · subst hwu; exact h2
      · have := hnext (u, w) ((genStep_iff r hi u v _).2 (Or.inl ⟨hs, w, hw, hwu, rfl⟩))
        exact this.trans h2

lemma Gr_keys' {i : ℕ} (hi : i ≤ P.h) {q : Fin K.n × Fin K.n} (hq : q ∈ Gr r b i) :
    K.key a q.1 < K.key a q.2 :=
  Gr_keys H (P.h - i) i (by omega) q hq

/-! ### Facts on `𝔯` at one level -/

lemma sel_mem {i : Fin P.h} {x : Fin K.n} (h : (r i x).sel = true) : x ∈ Vr r i := by
  by_contra hx
  rw [Enc8Retained.slot_fixed H.dir i x hx] at h
  simp [Slot.fixed] at h

lemma own_mem_r {i : Fin P.h} {v x : Fin K.n} (h : (r i v).own = some x) :
    x ∈ Vr r i ∧ (r i x).sel = true :=
  ⟨sel_mem H (owner_sel H.dir i h), owner_sel H.dir i h⟩

/-- (Q1)/(Q2): the claimed pair of a positive claim is a pair of `G_i(𝔯)`. -/
lemma claim_Gr {i : Fin P.h} {c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)} (hc : c ∈ claims r i) :
    c.2.2 ∈ Gr r b i := by
  obtain ⟨ce, -, hok, hp⟩ := claim_mem_Gr H.dir i hc
  exact mem_Gr.2 ⟨_, hok.2.1, hp⟩

lemma q_own {i : Fin P.h} {v x : Fin K.n} (h : (r i v).own = some x) : (x, v) ∈ Gr r b i :=
  claim_Gr H (c := (.own, v, (x, v))) (by rw [mem_claims]; left; exact ⟨rfl, h, rfl⟩)

lemma q_lst {i : Fin P.h} {u v : Fin K.n} (h : v ∈ (r i u).lst) : (u, v) ∈ Gr r b i :=
  claim_Gr H (c := (.list, u, (u, v))) (by rw [mem_claims]; right; left; exact ⟨rfl, rfl, h⟩)

lemma q_wit {i : Fin P.h} {u y : Fin K.n} (h : (r i u).wit = some y) : (u, y) ∈ Gr r b i :=
  claim_Gr H (c := (.wit, u, (u, y))) (by rw [mem_claims]; right; right; exact ⟨rfl, rfl, h⟩)

/-- For a pair `(u,v)` of `G_i(𝔯)` with `sel_i(u) = 0` and `v ∉ list_i(u)`: the threshold `x` and
the owner `w` of `v` exist and `κ_u < κ_x ≤ κ_w`. -/
lemma skip_fact {i : Fin P.h} {u v : Fin K.n} (hq : (u, v) ∈ Gr r b i) (hs : (r i u).sel = false)
    (hl : v ∉ (r i u).lst) :
    ∃ x w, (r i u).thr = some x ∧ (r i v).own = some w ∧ K.key a u < K.key a x ∧
      K.key a x ≤ K.key a w ∧ (w = x → ∃ y, (r i u).wit = some y ∧ ordT P b i y ≤ ordT P b i v) := by
  obtain ⟨p, hp, hpq, hz⟩ := zok' H hq
  obtain ⟨-, z2, -⟩ := hz
  obtain ⟨ht, ho, hwit⟩ := z2 hs hl
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ht
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨x, w, hx, hw, a_thr H hx, ?_, fun e => hwit (by rw [hw, hx, e])⟩
  by_cases hxw : x = w
  · rw [hxw]
  · have hg : genStep r i (u, v) = some (x, w) :=
      (genStep_iff r i.2 u v _).2 (Or.inr ⟨hs, hl, x, w, hx, hw, Ne.symm hxw, rfl⟩)
    exact (Gr_keys' H (i := (i : ℕ) + 1) (by have := i.2; omega) ((Gr_succ i _).2 ⟨_, hq, hg⟩)).le

/-- For a pair `(u,v)` of `G_i(𝔯)` with `sel_i(u) = 1`: the owner `w` of `v` exists and
`κ_u ≤ κ_w`. -/
lemma sel_fact {i : Fin P.h} {u v : Fin K.n} (hq : (u, v) ∈ Gr r b i) (hs : (r i u).sel = true) :
    ∃ w, (r i v).own = some w ∧ K.key a u ≤ K.key a w := by
  obtain ⟨p, hp, hpq, hz⟩ := zok' H hq
  obtain ⟨z1, -, -⟩ := hz
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (z1 hs)
  refine ⟨w, hw, ?_⟩
  by_cases hwu : w = u
  · rw [hwu]
  · have hg : genStep r i (u, v) = some (u, w) :=
      (genStep_iff r i.2 u v _).2 (Or.inl ⟨hs, w, hw, hwu, rfl⟩)
    exact (Gr_keys' H (i := (i : ℕ) + 1) (by have := i.2; omega) ((Gr_succ i _).2 ⟨_, hq, hg⟩)).le

/-! ### Step 2: one level -/

section Level

variable {i : ℕ} (hi : i < P.h) (hG : Gr r b i = (scanVG P b (K.key a) i).2)
include hi hG

lemma lst_eq_new {u : Fin K.n}
    (hCl : ClK (K.key a) (fun v => (r ⟨i, hi⟩ v).own) u = ClK (K.key a) (scanOut P b (K.key a) i).own u)
    (hs : (r ⟨i, hi⟩ u).sel = false) :
    (r ⟨i, hi⟩ u).lst = outOf (scanVG P b (K.key a) i).2 u \ ClK (K.key a) (scanOut P b (K.key a) i).own u := by
  ext v
  have e1 : v ∈ outOf (scanVG P b (K.key a) i).2 u ↔ (u, v) ∈ Gr r b i := by
    rw [mem_outOf]; exact ⟨fun h => hG ▸ h, fun h => hG ▸ h⟩
  rw [mem_sdiff, e1, ← hCl, mem_ClK]
  constructor
  · intro hv
    refine ⟨q_lst H (i := ⟨i, hi⟩) hv, ?_⟩
    rintro ⟨x, hx, hlt⟩
    exact lt_asymm hlt (a_guard H (i := ⟨i, hi⟩) hv hx)
  · rintro ⟨hq, hn⟩
    by_contra hl
    obtain ⟨x, w, -, hw, h1, h2, -⟩ := skip_fact H (i := ⟨i, hi⟩) hq hs hl
    exact hn ⟨w, hw, h1.trans_le h2⟩

lemma own_iff_new {u : Fin K.n}
    (hCl : ClK (K.key a) (fun v => (r ⟨i, hi⟩ v).own) u = ClK (K.key a) (scanOut P b (K.key a) i).own u)
    (hs : (r ⟨i, hi⟩ u).sel = true) (v : Fin K.n) :
    (r ⟨i, hi⟩ v).own = some u ↔
      v ∈ outOf (scanVG P b (K.key a) i).2 u \ ClK (K.key a) (scanOut P b (K.key a) i).own u := by
  have hκ := key_inj H.good a
  have e1 : v ∈ outOf (scanVG P b (K.key a) i).2 u ↔ (u, v) ∈ Gr r b i := by
    rw [mem_outOf]; exact ⟨fun h => hG ▸ h, fun h => hG ▸ h⟩
  rw [mem_sdiff, e1, ← hCl, mem_ClK]
  constructor
  · intro hv
    refine ⟨q_own H (i := ⟨i, hi⟩) hv, ?_⟩
    rintro ⟨x, hx, hlt⟩
    rw [hv] at hx; cases hx; exact lt_irrefl _ hlt
  · rintro ⟨hq, hn⟩
    obtain ⟨w, hw, hle⟩ := sel_fact H (i := ⟨i, hi⟩) hq hs
    by_cases hwu : w = u
    · rw [hw, hwu]
    · exact absurd ⟨w, hw, lt_of_le_of_ne hle fun e => hwu (hκ e).symm⟩ hn

/-- The induction in key order: selection bits and owned sets agree. -/
lemma sel_own_agree (hV : Vr r i = (scanVG P b (K.key a) i).1) :
    ∀ u ∈ (scanVG P b (K.key a) i).1, (r ⟨i, hi⟩ u).sel = (scanOut P b (K.key a) i).sel u ∧
      ∀ v, ((r ⟨i, hi⟩ v).own = some u ↔ (scanOut P b (K.key a) i).own v = some u) := by
  have hκ := key_inj H.good a
  set V := (scanVG P b (K.key a) i).1
  set o := scanOut P b (K.key a) i
  have hI := scanOut_inv (P := P) (b := b) hκ i
  have key : ∀ m, ∀ u ∈ V, (V.filter fun x => K.key a u < K.key a x).card = m →
      (r ⟨i, hi⟩ u).sel = o.sel u ∧ ∀ v, ((r ⟨i, hi⟩ v).own = some u ↔ o.own v = some u) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro u hu hm
    have IH : ∀ x ∈ V, K.key a u < K.key a x →
        (r ⟨i, hi⟩ x).sel = o.sel x ∧ ∀ v, ((r ⟨i, hi⟩ v).own = some x ↔ o.own v = some x) := by
      intro x hx hlt
      refine ih _ ?_ x hx rfl
      rw [← hm]
      apply card_lt_card
      refine ⟨fun y hy => ?_, fun hs => ?_⟩
      · simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hlt.trans hy.2⟩
      · have := hs (mem_filter.2 ⟨hx, hlt⟩)
        simp at this
    have hCl : ClK (K.key a) (fun v => (r ⟨i, hi⟩ v).own) u = ClK (K.key a) o.own u := by
      ext v
      simp only [mem_ClK]
      constructor
      · rintro ⟨x, hx, hlt⟩
        have hxV : x ∈ V := by rw [← hV]; exact (own_mem_r H hx).1
        exact ⟨x, ((IH x hxV hlt).2 v).1 hx, hlt⟩
      · rintro ⟨x, hx, hlt⟩
        have hxV : x ∈ V := (hI.own v x hx).1
        exact ⟨x, ((IH x hxV hlt).2 v).2 hx, hlt⟩
    have hS := hI.spec u hu
    cases hs : (r ⟨i, hi⟩ u).sel
    · have hl := lst_eq_new H hi hG hCl hs
      have hcard := (H.dom ⟨i, hi⟩ u).2.2.1
      rw [hl] at hcard
      have hos : o.sel u = false := by rw [hS.sel]; simp; omega
      refine ⟨hos.symm, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have := (own_mem_r H h).2; rw [hs] at this; cases this
      · have := (hI.own v u h).2.1; rw [hos] at this; cases this
    · have hown := own_iff_new H hi hG hCl hs
      have hD1 := (H.dir ⟨i, hi⟩ u).1 hs
      have hfil : (univ.filter fun v => (r ⟨i, hi⟩ v).own = some u) =
          outOf (scanVG P b (K.key a) i).2 u \ ClK (K.key a) o.own u := by
        ext v; simp only [mem_filter, mem_univ, true_and]; exact hown v
      rw [hfil] at hD1
      have hos : o.sel u = true := by rw [hS.sel]; simpa using hD1
      refine ⟨hos.symm, fun v => ?_⟩
      rw [hown v]
      constructor
      · intro hv; exact hS.own hD1 v hv
      · intro hv
        obtain ⟨-, -, h3, h4⟩ := hI.own v u hv
        exact mem_sdiff.2 ⟨h3, h4⟩
  exact fun u hu => key _ u hu rfl

end Level

omit H in
lemma argmin_eq_of_min {α β : Type*} [LinearOrder β] {f : α → β} {l : List α}
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) {m : α} (hm : m ∈ l) (hmin : ∀ x ∈ l, f m ≤ f x) :
    l.argmin f = some m := by
  cases h : l.argmin f with
  | none => rw [List.argmin_eq_none] at h; rw [h] at hm; simp at hm
  | some m' =>
    have h1 := List.argmin_mem (f := f) h
    have h2 := List.le_of_mem_argmin hm h
    have h3 := hmin m' h1
    rw [hf m' h1 m hm (le_antisymm h2 h3)]

lemma level_agree {i : ℕ} (hi : i < P.h) (hV : Vr r i = (scanVG P b (K.key a) i).1)
    (hG : Gr r b i = (scanVG P b (K.key a) i).2) :
    Agree r ⟨i, hi⟩ (scanOut P b (K.key a) i) := by
  have hκ := key_inj H.good a
  set V := (scanVG P b (K.key a) i).1
  set o := scanOut P b (K.key a) i
  have hI := scanOut_inv (P := P) (b := b) hκ i
  have hC := sel_own_agree H hi hG hV
  have hfix : ∀ u, u ∉ V → r ⟨i, hi⟩ u = Slot.fixed K.n i := fun u hu =>
    Enc8Retained.slot_fixed H.dir ⟨i, hi⟩ u (by rw [hV]; exact hu)
  have ownEq : ∀ v, (r ⟨i, hi⟩ v).own = o.own v := by
    intro v
    cases h : (r ⟨i, hi⟩ v).own with
    | some x =>
      have hx : x ∈ V := by rw [← hV]; exact (own_mem_r H h).1
      exact (((hC x hx).2 v).1 h).symm
    | none =>
      cases h' : o.own v with
      | none => rfl
      | some x =>
        have hx : x ∈ V := (hI.own v x h').1
        rw [((hC x hx).2 v).2 h'] at h; cases h
  have selEq : ∀ u, (r ⟨i, hi⟩ u).sel = o.sel u := by
    intro u
    by_cases hu : u ∈ V
    · exact (hC u hu).1
    · rw [hfix u hu, (out_of_V hκ hu).1]; rfl
  have hown : (fun v => (r ⟨i, hi⟩ v).own) = o.own := funext ownEq
  have hCl : ∀ u, ClK (K.key a) (fun v => (r ⟨i, hi⟩ v).own) u = ClK (K.key a) o.own u := fun u => by
    rw [hown]
  have hOut : ∀ u v, v ∈ outOf (scanVG P b (K.key a) i).2 u ↔ (u, v) ∈ Gr r b i := by
    intro u v; rw [mem_outOf]; exact ⟨fun h => hG ▸ h, fun h => hG ▸ h⟩
  intro u
  refine ⟨selEq u, ownEq u, ?_, ?_⟩
  · -- lists
    by_cases hu : u ∈ V
    · cases hs : (r ⟨i, hi⟩ u).sel
      · rw [lst_eq_new H hi hG (hCl u) hs]
        have hS := hI.spec u hu
        have hos : o.sel u = false := by rw [← selEq]; exact hs
        rw [hS.lst, if_neg (by have := hS.sel; rw [hos] at this; simpa using this.symm)]
      · rw [(H.dir ⟨i, hi⟩ u).2.2.1 hs]
        exact ((lst_spec (P := P) (b := b) hκ i u).2.2 (by rw [← selEq]; exact hs)).symm
    · rw [hfix u hu, (out_of_V hκ hu).2.2.1]; rfl
  · -- thresholds and witnesses
    by_cases hu : u ∈ V
    swap
    · rw [hfix u hu, (out_of_V hκ hu).2.2.2.1, (out_of_V hκ hu).2.2.2.2]; exact ⟨rfl, rfl⟩
    have hS := hI.spec u hu
    obtain ⟨_, _, _, hD3a, hD3b, hD3c, hD3d, _, hD4b, _⟩ := H.dir ⟨i, hi⟩ u
    cases hs : (r ⟨i, hi⟩ u).sel
    swap
    · have hn : P.t i < (outOf (scanVG P b (K.key a) i).2 u \ ClK (K.key a) o.own u).card := by
        have := hS.sel; rw [← selEq, hs] at this; simpa using this.symm
      have h1 : (r ⟨i, hi⟩ u).thr = none := hD3b hs
      have h2 : (r ⟨i, hi⟩ u).wit = none := by
        cases hw : (r ⟨i, hi⟩ u).wit with
        | none => rfl
        | some y => have := hD3a; rw [h1, hw] at this; simp at this
      rw [h1, h2, hS.thr, hS.wit, if_pos hn, if_pos hn]; exact ⟨rfl, rfl⟩
    have hos : o.sel u = false := by rw [← selEq]; exact hs
    have hn : ¬ P.t i < (outOf (scanVG P b (K.key a) i).2 u \ ClK (K.key a) o.own u).card := by
      have := hS.sel; rw [hos] at this; simpa using this.symm
    have hlst := lst_eq_new H hi hG (hCl u) hs
    set S := outOf (scanVG P b (K.key a) i).2 u ∩ ClK (K.key a) o.own u with hSdef
    -- the witness of `𝔯` lies in `skip(u)`
    have hwS : ∀ y, (r ⟨i, hi⟩ u).wit = some y → y ∈ S := by
      intro y hy
      have h1 := (hOut u y).2 (q_wit H (i := ⟨i, hi⟩) hy)
      have h2 := hD3c y hy
      rw [hlst, mem_sdiff] at h2
      exact mem_inter.2 ⟨h1, by by_contra hc; exact h2 ⟨h1, hc⟩⟩
    have hthr := hS.thr
    have hwit := hS.wit
    rw [if_neg hn] at hthr hwit
    rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, hv0⟩
    · have h2 : (r ⟨i, hi⟩ u).wit = none := by
        cases hw : (r ⟨i, hi⟩ u).wit with
        | none => rfl
        | some y => have := hwS y hw; rw [hS0] at this; simp at this
      have h1 : (r ⟨i, hi⟩ u).thr = none := by
        cases ht : (r ⟨i, hi⟩ u).thr with
        | none => rfl
        | some x => have := hD3a; rw [ht, h2] at this; simp at this
      have hon : (ownersOf o.own S).toList.argmin (K.key a) = none := by
        rw [hS0]; simp [ownersOf]
      rw [h1, h2, hthr, hwit, hon]
      exact ⟨rfl, rfl⟩
    · -- a threshold and a witness exist
      have hv0l : v0 ∉ (r ⟨i, hi⟩ u).lst := by
        rw [hlst, mem_sdiff]; exact fun h => h.2 (mem_inter.1 hv0).2
      obtain ⟨x, w0, hx, -, -, -, -⟩ := skip_fact H (i := ⟨i, hi⟩)
        ((hOut u v0).1 (mem_inter.1 hv0).1) hs hv0l
      obtain ⟨y, hy⟩ : ∃ y, (r ⟨i, hi⟩ u).wit = some y := by
        apply Option.isSome_iff_exists.1
        rw [← hD3a, hx]; rfl
      have hyx : o.own y = some x := by
        have h1 := hD3d (by rw [hy]; rfl)
        rw [hD4b, hy, Option.bind_some, hx] at h1
        rw [← ownEq]; exact h1
      have hyS := hwS y hy
      -- the facts of (Z2) at every element of `skip(u)`
      have hZ : ∀ v ∈ S, ∀ w, o.own v = some w → K.key a x ≤ K.key a w ∧
          (w = x → ordT P b i y ≤ ordT P b i v) := by
        intro v hv w hw
        have hvl : v ∉ (r ⟨i, hi⟩ u).lst := by rw [hlst, mem_sdiff]; exact fun h => h.2 (mem_inter.1 hv).2
        obtain ⟨x', w', hx', hw', -, hle, hwit'⟩ := skip_fact H (i := ⟨i, hi⟩)
          ((hOut u v).1 (mem_inter.1 hv).1) hs hvl
        rw [hx] at hx'; cases hx'
        rw [ownEq, hw] at hw'; cases hw'
        refine ⟨hle, fun e => ?_⟩
        obtain ⟨y', hy', hle'⟩ := hwit' e
        rw [hy] at hy'; cases hy'
        exact hle'
      have hxo : (ownersOf o.own S).toList.argmin (K.key a) = some x := by
        apply argmin_eq_of_min (fun _ _ _ _ h => hκ h)
        · rw [mem_toList]; unfold ownersOf
          simp only [mem_biUnion, Option.mem_toFinset, Option.mem_def]
          exact ⟨y, hyS, hyx⟩
        · intro w hw
          rw [mem_toList] at hw; unfold ownersOf at hw
          simp only [mem_biUnion, Option.mem_toFinset, Option.mem_def] at hw
          obtain ⟨v, hv, hvw⟩ := hw
          exact (hZ v hv w hvw).1
      rw [hthr, hxo, hwit, hxo, hx, hy]
      refine ⟨rfl, ?_⟩
      simp only
      symm
      apply argmin_eq_of_min (fun _ _ _ _ h => Enc8PotEmbed.ordT_inj b i h)
      · rw [mem_toList, mem_filter]; exact ⟨hyS, hyx⟩
      · intro v hv
        rw [mem_toList, mem_filter] at hv
        exact (hZ v hv.1 x hv.2).2 rfl

/-! ### Step 2: all levels -/

lemma VG_all : ∀ i ≤ P.h, Vr r i = (scanVG P b (K.key a) i).1 ∧ Gr r b i = (scanVG P b (K.key a) i).2
  | 0, _ => by
    refine ⟨by simp [Vr, scanVG], ?_⟩
    ext q
    simp only [mem_Gr, genPath_zero, Option.some.injEq, scanVG]
    exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun h => ⟨q, h, rfl⟩⟩
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := VG_all i (by omega)
    exact VG_step (key_inj H.good a) (by omega) (level_agree H (by omega) h1 h2) h1 h2

lemma agree_all (i : Fin P.h) : Agree r i (scanOut P b (K.key a) i) :=
  level_agree H i.2 (VG_all H i i.2.le).1 (VG_all H i i.2.le).2

/-! ### Step 3: certificates -/

/-- The certificate in the slot of a claim names the least origin of the claimed pair, and is its
generation path. -/
lemma cert_eq {i : Fin P.h} {c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)} (hc : c ∈ claims r i)
    {ce : Cert K.n i} (hce : certSlot r i c = some ce) (hok : CertOK b r i ce c.2.2) :
    leastOrigin b r i c.2.2 = some (namedOrigin ce c.2.2) ∧
      ce = certOf r i (namedOrigin ce c.2.2) := by
  set p1 := namedOrigin ce c.2.2
  have hpath := cert_path hok
  have hp1 : (genPath r p1)[(i : ℕ)]? = some c.2.2 := by rw [hpath i le_rfl]; simp [certAt]
  have hq : c.2.2 ∈ Gr r b i := mem_Gr.2 ⟨p1, hok.2.1, hp1⟩
  obtain ⟨p0, h0, hp0, hp0q, hmin⟩ := leastOrigin_spec hq
  have hz := zok H hp0 hp0q
  have h1 := hz.2.2 c hc rfl p1 (by unfold claimOrigin; rw [hce]; rfl)
  have h2 := hmin p1 hok.2.1 hp1
  have he : p0 = p1 := ordP_inj b i (le_antisymm h2 h1)
  refine ⟨by rw [h0, he], ?_⟩
  funext j
  unfold certOf
  have := hpath j j.2.le
  rw [this]
  simp [certAt]

omit H in
lemma leastOrigin_congr {r r' : ORec K P} (h : genPath r = genPath r') (i : ℕ)
    (q : Fin K.n × Fin K.n) : leastOrigin b r i q = leastOrigin b r' i q := by
  unfold leastOrigin; rw [h]

omit H in
lemma certOf_congr {r r' : ORec K P} (h : genPath r = genPath r') (i : ℕ) (p : Fin K.n × Fin K.n) :
    certOf r i p = certOf r' i p := by
  unfold certOf; rw [h]

omit H in
lemma slot_ext {n i : ℕ} {s t : Slot n i} (h1 : s.sel = t.sel) (h2 : s.own = t.own)
    (h3 : s.lst = t.lst) (h4 : s.thr = t.thr) (h5 : s.wit = t.wit) (h6 : s.cpL = t.cpL)
    (h7 : s.cpW = t.cpW) (h8 : s.ctO = t.ctO) (h9 : s.ctL = t.ctL) (h10 : s.ctW = t.ctW) :
    s = t := by
  cases s; cases t; simp_all

lemma genPath_r_sc : genPath r = genPath (scanRec0 (P := P) b a) := by
  funext p
  apply pathAux_congr
  apply genStep_congr
  intro i u
  have h1 := agree_all H i u
  have h2 := agree0 (P := P) (b := b) (a := a) H.good i u
  exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans h2.2.2.1.symm,
    h1.2.2.2.1.trans h2.2.2.2.1.symm⟩

lemma certSlot_eq {i : Fin P.h} {c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)}
    (hc : c ∈ claims r i) : certSlot r i c = certQ (P := P) b a i c.2.2 := by
  obtain ⟨ce, hce, hok⟩ := (H.dir i c.2.1).2.2.2.2.2.2.2.2.2.1 c hc rfl
  obtain ⟨h1, h2⟩ := cert_eq H hc hce hok
  rw [hce, h2]
  unfold certQ
  rw [← leastOrigin_congr (genPath_r_sc H), h1, Option.map_some, certOf_congr (genPath_r_sc H)]

/-- **Step 3**: `𝔯 = sc(a)`. -/
lemma eq_scanRec : r = scanRec (P := P) b a := by
  funext i u
  have hA := agree_all H i
  obtain ⟨_, _, _, hD3a, _, _, _, hD4a, hD4b, _, hD5o, hD5l, hD5w, _⟩ := H.dir i u
  rw [r_eq H.good i u]
  obtain ⟨e1, e2, e3, e4, e5⟩ := hA u
  apply slot_ext e1 e2 e3 e4 e5
  · funext v; rw [hD4a v, e3, (hA v).2.1]
  · rw [hD4b, e5]; congr 1; funext y; exact (hA y).2.1
  · simp only
    cases hw : (r i u).own with
    | none =>
      rw [e2] at hw; rw [hw]
      cases hc : (r i u).ctO with
      | none => rfl
      | some ce =>
        obtain ⟨c, hcm, hc1, hc2⟩ := hD5o (by rw [hc]; rfl)
        rw [mem_claims] at hcm
        rcases hcm with ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [hc2, e2, hw] at h2; cases h2
        · rw [hc1] at h1; cases h1
        · rw [hc1] at h1; cases h1
    | some w =>
      have hcm : ((.own, u, (w, u)) : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)) ∈ claims r i := by
        rw [mem_claims]; left; exact ⟨rfl, hw, rfl⟩
      have : (r i u).ctO = certQ (P := P) b a i (w, u) := certSlot_eq H hcm
      rw [this, ← e2, hw]; rfl
  · simp only
    funext v
    by_cases hv : v ∈ (r i u).lst
    · have hcm : ((.list, u, (u, v)) : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)) ∈ claims r i := by
        rw [mem_claims]; right; left; exact ⟨rfl, rfl, hv⟩
      have : (r i u).ctL v = certQ (P := P) b a i (u, v) := certSlot_eq H hcm
      rw [this, ← e3, if_pos hv]
    · rw [← e3, if_neg hv]
      cases hc : (r i u).ctL v with
      | none => rfl
      | some _ => exact absurd (hD5l v (by rw [hc]; rfl)) hv
  · simp only
    cases hw : (r i u).wit with
    | none =>
      rw [e5] at hw; rw [hw]
      cases hc : (r i u).ctW with
      | none => rfl
      | some _ =>
        have := hD5w (by rw [hc]; rfl)
        rw [e5, hw] at this; cases this
    | some y =>
      have hcm : ((.wit, u, (u, y)) : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)) ∈ claims r i := by
        rw [mem_claims]; right; right; exact ⟨rfl, rfl, hw⟩
      have : (r i u).ctW = certQ (P := P) b a i (u, y) := certSlot_eq H hcm
      rw [this, ← e5, hw]; rfl

end Enc8ScanII

namespace Enc8ScanII

open Finset Enc8ScanRec Enc8ScanCommon Enc8ScanI

open Classical

variable {K : KeyData} {P : GParams} {b : ExtBranch K}

/-- **`enc:scan-exact` (ii).** -/
theorem scan_ii (hK : K.Good) (hb : b ∈ extBranches K P) (r : ORec K P) (hr : r ∈ recs (P := P) b)
    (hz : zcount b r = 0) (a : Fin K.n → ℤ) (ha : InFinal P b a) (hs : SatRetained b r a) :
    (∀ e ∈ G0 P b, K.SatArc a e) ∧ (scanVG P b (K.key a) P.h).1 = Vh b ∧ r = scanRec b a := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, hVh⟩ := hr'
  have hz' : ∀ p ∈ G0 P b, ¬ ZFail b r p := by
    intro p hp hf
    unfold zcount at hz
    rw [card_eq_zero, filter_eq_empty_iff] at hz
    exact hz hp hf
  have H : Hyp b r a := ⟨hK, hb, hI, hD, hVh, hz', ha, hs⟩
  refine ⟨fun e he => ?_, ?_, eq_scanRec H⟩
  · have h0 : Gr r b 0 = G0 P b := by
      have := (VG_all H 0 (Nat.zero_le _)).2
      rw [this]; rfl
    exact Gr_keys' H (Nat.zero_le _) (h0 ▸ he)
  · rw [← (VG_all H P.h le_rfl).1, hVh]

end Enc8ScanII

end G

end PaperII.Batch8
