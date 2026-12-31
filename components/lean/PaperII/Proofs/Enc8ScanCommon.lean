/-
Paper II, Appendix A, Part G, `enc:scan-exact`: the levels `(V_i, G_i)` of the scan of an
assignment, their spans and keys, and records whose selection bits, owners, lists, thresholds and
witnesses are those of the scan.
-/
import PaperII.Proofs.Enc8ScanLevel
import PaperII.Proofs.Enc8ScanRec

namespace PaperII.Batch8

namespace G

namespace Enc8ScanCommon

open Finset Enc8Scan Enc8ScanRec

open Classical

variable {K : KeyData} {P : GParams}

lemma key_inj (hK : K.Good) (a : Fin K.n → ℤ) : Function.Injective (K.key a) := by
  intro v w h
  unfold KeyData.key at h
  have hv := hK.2.1 v
  have hw := hK.2.1 w
  have h1 : (a v * 2 ^ K.Dι + (K.ι v : ℤ)) % 2 ^ K.Dι = (a w * 2 ^ K.Dι + (K.ι w : ℤ)) % 2 ^ K.Dι :=
    by rw [h]
  have hpos : (0 : ℤ) < 2 ^ K.Dι := by positivity
  rw [Int.add_comm, Int.add_mul_emod_self_right, Int.add_comm, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hw)] at h1
  exact hK.1 (by exact_mod_cast h1)

section Scan

variable (P) (b : ExtBranch K) (κ : Fin K.n → ℤ)

/-- `(V_i, G_i)` of the scan. -/
noncomputable abbrev VG (i : ℕ) := scanVG P b κ i

variable {P b κ}

lemma VG_succ (i : ℕ) : scanVG P b κ (i + 1) =
    scanNext (scanVG P b κ i).1 (scanVG P b κ i).2 (scanOut P b κ i) := rfl

lemma scanOut_inv (hκ : Function.Injective κ) (i : ℕ) :
    Inv κ (scanVG P b κ i).2 (P.t i) (ordT P b i) (scanOut P b κ i) (scanVG P b κ i).1 :=
  scanLevel_inv P b i hκ _ _

lemma mem_outOf {G : Finset (Fin K.n × Fin K.n)} {u v : Fin K.n} : v ∈ outOf G u ↔ (u, v) ∈ G := by
  unfold outOf; simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩; exact he
  · intro h; exact ⟨(u, v), ⟨h, rfl⟩, rfl⟩

/-- Membership in the scan's `G_{i+1}`. -/
lemma mem_scanNext {V : Finset (Fin K.n)} {G : Finset (Fin K.n × Fin K.n)} {o : ScanSt K.n}
    {q : Fin K.n × Fin K.n} :
    q ∈ (scanNext V G o).2 ↔ ∃ u ∈ V, ∃ v, (u, v) ∈ G ∧
      ((o.sel u = true ∧ ∃ w, o.own v = some w ∧ w ≠ u ∧ q = (u, w)) ∨
       (o.sel u = false ∧ v ∉ o.lst u ∧ ∃ x w, o.thr u = some x ∧ o.own v = some w ∧ w ≠ x ∧
          q = (x, w))) := by
  unfold scanNext
  simp only [mem_biUnion, mem_outOf]
  constructor
  · rintro ⟨u, hu, v, hv, hq⟩
    refine ⟨u, hu, v, hv, ?_⟩
    split_ifs at hq with hs hl
    · left; refine ⟨hs, ?_⟩
      revert hq; cases o.own v with
      | none => simp
      | some w => simp only; split_ifs with hw <;> simp [hw]
    · simp at hq
    · right; refine ⟨by simpa using hs, hl, ?_⟩
      revert hq; cases o.thr u <;> cases o.own v <;> simp only [notMem_empty, imp_false,
        not_false_eq_true, IsEmpty.forall_iff]
      rename_i x w
      split_ifs with hw <;> simp [hw]
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨u, hu, v, hv, ?_⟩
    rcases h with ⟨hs, w, hw, hwu, rfl⟩ | ⟨hs, hl, x, w, hx, hw, hwx, rfl⟩
    · simp [hs, hw, hwu]
    · simp [hs, hl, hx, hw, hwx]

/-- The scan's `G_i` joins tasks of `V_i`. -/
lemma VG_sub (hκ : Function.Injective κ) :
    ∀ (i : ℕ) (q : Fin K.n × Fin K.n), q ∈ (scanVG P b κ i).2 →
      q.1 ∈ (scanVG P b κ i).1 ∧ q.2 ∈ (scanVG P b κ i).1
  | 0, q, _ => by simp [scanVG]
  | i + 1, q, hq => by
    rw [VG_succ, mem_scanNext] at hq
    have hI := scanOut_inv (P := P) (b := b) hκ i
    obtain ⟨u, hu, v, hv, h⟩ := hq
    rw [VG_succ]
    simp only [scanNext, mem_filter]
    rcases h with ⟨hs, w, hw, -, rfl⟩ | ⟨hs, -, x, w, hx, hw, -, rfl⟩
    · obtain ⟨h1, h2, -⟩ := hI.own v w hw
      exact ⟨⟨hu, hs⟩, h1, h2⟩
    · have hS := hI.spec u hu
      have hsel := hS.sel
      rw [hs] at hsel
      have hn : ¬ P.t i < (outOf (scanVG P b κ i).2 u \
          ClK κ (scanOut P b κ i).own u).card := by simpa using hsel.symm
      have ht := hS.thr
      rw [if_neg hn, hx] at ht
      have hxm := List.argmin_mem (f := κ) ht.symm
      rw [mem_toList] at hxm
      unfold ownersOf at hxm
      simp only [mem_biUnion, Option.mem_toFinset, Option.mem_def] at hxm
      obtain ⟨y, -, hy⟩ := hxm
      obtain ⟨h1, h2, -⟩ := hI.own y x hy
      obtain ⟨h3, h4, -⟩ := hI.own v w hw
      exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The owner of a task `v` (in the scan of level `i`) is an in-neighbour of `v` in `G_i`. -/
lemma own_mem (hκ : Function.Injective κ) {i : ℕ} {v x : Fin K.n}
    (h : (scanOut P b κ i).own v = some x) : (x, v) ∈ (scanVG P b κ i).2 := by
  have := ((scanOut_inv (P := P) (b := b) hκ i).own v x h).2.2.1
  exact mem_outOf.1 this

/-- Outside `V_i` the scan writes nothing (and owns nothing). -/
lemma out_of_V (hκ : Function.Injective κ) {i : ℕ} {u : Fin K.n} (hu : u ∉ (scanVG P b κ i).1) :
    (scanOut P b κ i).sel u = false ∧ (scanOut P b κ i).own u = none ∧
      (scanOut P b κ i).lst u = ∅ ∧ (scanOut P b κ i).thr u = none ∧
      (scanOut P b κ i).wit u = none := by
  obtain ⟨h1, h2, h3, h4⟩ := (scanOut_inv (P := P) (b := b) hκ i).out u hu
  refine ⟨h1, ?_, h2, h3, h4⟩
  cases ho : (scanOut P b κ i).own u with
  | none => rfl
  | some x => exact absurd (VG_sub hκ i _ (own_mem hκ ho)).2 hu

/-- A threshold of the scan owns an element of `skip(u)`. -/
lemma thr_spec (hκ : Function.Injective κ) {i : ℕ} {u x : Fin K.n}
    (hx : (scanOut P b κ i).thr u = some x) :
    u ∈ (scanVG P b κ i).1 ∧ (scanOut P b κ i).sel u = false ∧
    ∃ y, (scanOut P b κ i).wit u = some y ∧ (scanOut P b κ i).own y = some x ∧
      y ∈ outOf (scanVG P b κ i).2 u ∩ ClK κ (scanOut P b κ i).own u ∧
      ∀ v ∈ outOf (scanVG P b κ i).2 u ∩ ClK κ (scanOut P b κ i).own u, ∀ w,
        (scanOut P b κ i).own v = some w → κ x ≤ κ w ∧
          (w = x → ordT P b i y ≤ ordT P b i v) := by
  have hI := scanOut_inv (P := P) (b := b) hκ i
  have hu : u ∈ (scanVG P b κ i).1 := by
    by_contra hu
    rw [(hI.out u hu).2.2.1] at hx; cases hx
  have hS := hI.spec u hu
  set Out := outOf (scanVG P b κ i).2 u
  set Cl := ClK κ (scanOut P b κ i).own u
  by_cases hn : P.t i < (Out \ Cl).card
  · have ht := hS.thr; rw [if_pos hn, hx] at ht; cases ht
  have ht := hS.thr
  rw [if_neg hn, hx] at ht
  have hsel : (scanOut P b κ i).sel u = false := by rw [hS.sel]; simpa using hn
  have hw := hS.wit
  rw [if_neg hn, ← ht] at hw
  simp only at hw
  have hxm := List.argmin_mem (f := κ) ht.symm
  rw [mem_toList] at hxm
  have hne : ((Out ∩ Cl).filter fun v => (scanOut P b κ i).own v = some x).Nonempty := by
    unfold ownersOf at hxm
    simp only [mem_biUnion, Option.mem_toFinset, Option.mem_def] at hxm
    obtain ⟨y, hy, hyx⟩ := hxm
    exact ⟨y, mem_filter.2 ⟨hy, hyx⟩⟩
  obtain ⟨y, hy⟩ : ∃ y, (((Out ∩ Cl).filter fun v => (scanOut P b κ i).own v = some x).toList.argmin
      (ordT P b i)) = some y := by
    cases h : (((Out ∩ Cl).filter fun v => (scanOut P b κ i).own v = some x).toList.argmin
      (ordT P b i)) with
    | none =>
      rw [List.argmin_eq_none, Finset.toList_eq_nil] at h
      rw [h] at hne; simp at hne
    | some y => exact ⟨y, rfl⟩
  have hym := List.argmin_mem (f := ordT P b i) hy
  rw [mem_toList, mem_filter] at hym
  refine ⟨hu, hsel, y, hw.trans hy, hym.2, hym.1, ?_⟩
  intro v hv w hvw
  refine ⟨?_, ?_⟩
  · have hwm : w ∈ (ownersOf (scanOut P b κ i).own (Out ∩ Cl)).toList := by
      rw [mem_toList]; unfold ownersOf
      simp only [mem_biUnion, Option.mem_toFinset, Option.mem_def]
      exact ⟨v, hv, hvw⟩
    exact List.le_of_mem_argmin hwm ht.symm
  · rintro rfl
    have hvm : v ∈ ((Out ∩ Cl).filter fun v => (scanOut P b κ i).own v = some w).toList := by
      rw [mem_toList, mem_filter]; exact ⟨hv, hvw⟩
    exact List.le_of_mem_argmin hvm hy

lemma mem_ClK {own : Fin K.n → Option (Fin K.n)} {u v : Fin K.n} :
    v ∈ ClK κ own u ↔ ∃ x, own v = some x ∧ κ u < κ x := by
  simp [ClK]

/-- The scan's spans: a pair of `G_i` spans at most `4^i`. -/
lemma VG_span (hb : b ∈ extBranches K P) (hK0 : ∀ e ∈ K.arcs, e.1 ≠ e.2)
    (hκ : Function.Injective κ) :
    ∀ (i : ℕ) (q : Fin K.n × Fin K.n), q ∈ (scanVG P b κ i).2 →
      (undir (G0 P b)).edist q.1 q.2 ≤ 4 ^ i
  | 0, q, hq => by
    simp only [scanVG] at hq
    simpa using adj_edist_le_one hq (hK0 _ (Enc8PotEmbed.G0_sub hb hq))
  | i + 1, q, hq => by
    have ih := VG_span hb hK0 hκ i
    have hd : ∀ {x y : Fin K.n}, (x, y) ∈ (scanVG P b κ i).2 →
        (undir (G0 P b)).edist y x ≤ 4 ^ i := fun h => by
      rw [SimpleGraph.edist_comm]; exact ih _ h
    rw [VG_succ, mem_scanNext] at hq
    obtain ⟨u, hu, v, hv, h⟩ := hq
    rcases h with ⟨-, w, hw, -, rfl⟩ | ⟨-, -, x, w, hx, hw, -, rfl⟩
    · have h1 := ih _ hv
      have h2 := hd (own_mem hκ hw)
      calc (undir (G0 P b)).edist u w ≤ (undir (G0 P b)).edist u v + (undir (G0 P b)).edist v w :=
            SimpleGraph.edist_triangle
        _ ≤ 4 ^ i + 4 ^ i := add_le_add h1 h2
        _ ≤ 4 ^ (i + 1) := by
            rw [← two_mul, pow_succ, mul_comm]; gcongr; norm_num
    · obtain ⟨-, -, y, -, hyx, hy, -⟩ := thr_spec hκ hx
      have h1 := hd (own_mem hκ hyx)
      have h2 := hd (mem_outOf.1 (mem_inter.1 hy).1)
      have h3 := ih _ hv
      have h4 := hd (own_mem hκ hw)
      calc (undir (G0 P b)).edist x w
          ≤ (undir (G0 P b)).edist x y + (undir (G0 P b)).edist y u +
            (undir (G0 P b)).edist u v + (undir (G0 P b)).edist v w := by
            refine SimpleGraph.edist_triangle.trans (add_le_add_left ?_ _)
            refine SimpleGraph.edist_triangle.trans (add_le_add_left ?_ _)
            exact SimpleGraph.edist_triangle
        _ ≤ 4 ^ i + 4 ^ i + 4 ^ i + 4 ^ i := by
            gcongr
            · rw [SimpleGraph.edist_comm]; exact h1
        _ = 4 ^ (i + 1) := by rw [pow_succ]; ring

/-- The scan's `G_{i+1}` holds on keys (S4). -/
lemma VG_keys_succ (hκ : Function.Injective κ) (i : ℕ) :
    ∀ q ∈ (scanVG P b κ (i + 1)).2, κ q.1 < κ q.2 := by
  intro q hq
  have hI := scanOut_inv (P := P) (b := b) hκ i
  rw [VG_succ, mem_scanNext] at hq
  obtain ⟨u, hu, v, hv, h⟩ := hq
  rcases h with ⟨hs, w, hw, hwu, rfl⟩ | ⟨-, hvl, x, w, hx, hw, hwx, rfl⟩
  · show κ u < κ w
    have hS := hI.spec u hu
    have hsel := hS.sel
    rw [hs] at hsel
    have hn := of_decide_eq_true hsel.symm
    by_cases hc : v ∈ ClK κ (scanOut P b κ i).own u
    · obtain ⟨x, hx, hlt⟩ := mem_ClK.1 hc
      rw [hw] at hx; cases hx; exact hlt
    · have := hS.own hn v (mem_sdiff.2 ⟨mem_outOf.2 hv, hc⟩)
      rw [hw] at this; cases this; exact absurd rfl hwu
  · show κ x < κ w
    obtain ⟨-, -, y, -, -, -, hmin⟩ := thr_spec hκ hx
    -- `v ∈ skip(u)`
    have hS := hI.spec u hu
    obtain ⟨hu', hsel, -⟩ := thr_spec hκ hx
    have hn : ¬ P.t i < (outOf (scanVG P b κ i).2 u \ ClK κ (scanOut P b κ i).own u).card := by
      have := hS.sel; rw [hsel] at this; simpa using this.symm
    have hvC : v ∈ ClK κ (scanOut P b κ i).own u := by
      by_contra hc
      apply hvl
      rw [hS.lst, if_neg hn]
      exact mem_sdiff.2 ⟨mem_outOf.2 hv, hc⟩
    have := (hmin v (mem_inter.2 ⟨mem_outOf.2 hv, hvC⟩) w hw).1
    exact lt_of_le_of_ne this fun e => hwx (hκ e).symm

end Scan

/-! ### Records that agree with the scan -/

section Agree

/-- The selection bits, owners, lists, thresholds and witnesses of level `i` of `r` are those of
the scan state `o`. -/
def Agree (r : ORec K P) (i : Fin P.h) (o : ScanSt K.n) : Prop :=
  ∀ u, (r i u).sel = o.sel u ∧ (r i u).own = o.own u ∧ (r i u).lst = o.lst u ∧
    (r i u).thr = o.thr u ∧ (r i u).wit = o.wit u

lemma genStep_iff (r : ORec K P) {i : ℕ} (hi : i < P.h) (u v : Fin K.n) (q' : Fin K.n × Fin K.n) :
    genStep r i (u, v) = some q' ↔
      ((r ⟨i, hi⟩ u).sel = true ∧ ∃ w, (r ⟨i, hi⟩ v).own = some w ∧ w ≠ u ∧ q' = (u, w)) ∨
      ((r ⟨i, hi⟩ u).sel = false ∧ v ∉ (r ⟨i, hi⟩ u).lst ∧ ∃ x w, (r ⟨i, hi⟩ u).thr = some x ∧
        (r ⟨i, hi⟩ v).own = some w ∧ w ≠ x ∧ q' = (x, w)) := by
  unfold genStep
  rw [dif_pos hi]
  simp only
  split_ifs with hs hl
  · cases ho : (r ⟨i, hi⟩ v).own with
    | none => simp [hs]
    | some w =>
      simp only
      split_ifs with hw
      · simp only [hs, hw, Option.some.injEq, true_and, reduceCtorEq, false_and, or_false]
        constructor
        · rintro rfl; exact ⟨w, rfl, hw, rfl⟩
        · rintro ⟨w', h1, -, rfl⟩; cases h1; rfl
      · simp [hs, hw]
  · simp [hs, hl]
  · simp only [Bool.not_eq_true] at hs
    cases ht : (r ⟨i, hi⟩ u).thr <;> cases ho : (r ⟨i, hi⟩ v).own <;> simp [hs, hl]
    rename_i x w
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨fun e => h1 e.symm, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨fun e => h1 e.symm, rfl⟩

lemma Gr_succ {r : ORec K P} {b : ExtBranch K} (i : ℕ) (q' : Fin K.n × Fin K.n) :
    q' ∈ Gr r b (i + 1) ↔ ∃ q ∈ Gr r b i, genStep r i q = some q' := by
  simp only [mem_Gr, genPath_succ]
  constructor
  · rintro ⟨p, hp, h⟩
    cases hq : (genPath r p)[i]? with
    | none => rw [hq] at h; cases h
    | some q => rw [hq, Option.bind_some] at h; exact ⟨q, ⟨p, hp, hq⟩, h⟩
  · rintro ⟨q, ⟨p, hp, hq⟩, h⟩
    exact ⟨p, hp, by rw [hq, Option.bind_some]; exact h⟩

variable {b : ExtBranch K} {κ : Fin K.n → ℤ}

/-- If level `i` of `r` agrees with the scan, and `V_i`, `G_i` agree, so do `V_{i+1}`, `G_{i+1}`. -/
lemma VG_step (hκ : Function.Injective κ) {r : ORec K P} {i : ℕ} (hi : i < P.h)
    (hA : Agree r ⟨i, hi⟩ (scanOut P b κ i)) (hV : Vr r i = (scanVG P b κ i).1)
    (hG : Gr r b i = (scanVG P b κ i).2) :
    Vr r (i + 1) = (scanVG P b κ (i + 1)).1 ∧ Gr r b (i + 1) = (scanVG P b κ (i + 1)).2 := by
  constructor
  · rw [Enc8Retained.Vr_succ_eq i hi, hV, VG_succ]
    simp only [scanNext]
    exact filter_congr fun u _ => by rw [(hA u).1]
  · ext q'
    rw [Gr_succ, VG_succ, mem_scanNext, hG]
    constructor
    · rintro ⟨⟨u, v⟩, hq, h⟩
      rw [genStep_iff r hi] at h
      obtain ⟨hu, -⟩ := VG_sub hκ i _ hq
      refine ⟨u, hu, v, hq, ?_⟩
      simp only [(hA u).1, (hA v).2.1, (hA u).2.2.1, (hA u).2.2.2.1] at h
      exact h
    · rintro ⟨u, hu, v, hq, h⟩
      refine ⟨(u, v), hq, ?_⟩
      rw [genStep_iff r hi]
      simp only [(hA u).1, (hA v).2.1, (hA u).2.2.1, (hA u).2.2.2.1]
      exact h

end Agree

end Enc8ScanCommon

end G

end PaperII.Batch8
