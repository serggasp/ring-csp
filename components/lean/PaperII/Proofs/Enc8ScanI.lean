/-
Paper II, Appendix A, Part G, `enc:scan-exact` (i): the scan record of an assignment.
-/
import PaperII.Proofs.Enc8ScanCommon

namespace PaperII.Batch8

namespace G

namespace Enc8ScanI

open Finset Enc8Scan Enc8ScanRec Enc8ScanCommon

open Classical

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {a : Fin K.n → ℤ}

/-- The scan record without certificates, slot by slot. -/
lemma r0_eq (hK : K.Good) (i : Fin P.h) (u : Fin K.n) :
    scanRec0 (P := P) b a i u =
      let o := scanOut P b (K.key a) i
      ⟨o.sel u, o.own u, o.lst u, o.thr u, o.wit u,
        fun v => if v ∈ o.lst u then o.own v else none, (o.wit u).bind o.own, none,
        fun _ => none, none⟩ := by
  unfold scanRec0
  simp only
  split_ifs with hu
  · rfl
  · obtain ⟨h1, h2, h3, h4, h5⟩ := out_of_V (key_inj hK a) hu
    simp [Slot.fixed, h1, h2, h3, h4, h5]

/-- The certificate written for a claimed pair. -/
noncomputable def certQ (b : ExtBranch K) (a : Fin K.n → ℤ) (i : ℕ) (q : Fin K.n × Fin K.n) :
    Option (Cert K.n i) :=
  (leastOrigin b (scanRec0 (P := P) b a) i q).map fun p => certOf (scanRec0 (P := P) b a) i p

/-- The scan record, slot by slot. -/
lemma r_eq (hK : K.Good) (i : Fin P.h) (u : Fin K.n) :
    scanRec (P := P) b a i u =
      let o := scanOut P b (K.key a) i
      ⟨o.sel u, o.own u, o.lst u, o.thr u, o.wit u,
        fun v => if v ∈ o.lst u then o.own v else none, (o.wit u).bind o.own,
        (o.own u).bind fun w => certQ (P := P) b a i (w, u),
        fun v => if v ∈ o.lst u then certQ (P := P) b a i (u, v) else none,
        (o.wit u).bind fun y => certQ (P := P) b a i (u, y)⟩ := by
  unfold scanRec
  simp only
  rw [r0_eq hK i u]
  rfl

lemma agree0 (hK : K.Good) (i : Fin P.h) :
    Agree (scanRec0 (P := P) b a) i (scanOut P b (K.key a) i) := by
  intro u; rw [r0_eq hK i u]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma agreeR (hK : K.Good) (i : Fin P.h) :
    Agree (scanRec (P := P) b a) i (scanOut P b (K.key a) i) := by
  intro u; rw [r_eq hK i u]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Records with the same selection bits, owners, lists and thresholds have the same generation
steps. -/
lemma genStep_congr {r r' : ORec K P}
    (h : ∀ i u, (r i u).sel = (r' i u).sel ∧ (r i u).own = (r' i u).own ∧ (r i u).lst = (r' i u).lst ∧
      (r i u).thr = (r' i u).thr) : genStep r = genStep r' := by
  funext i q
  by_cases hi : i < P.h
  · simp only [genStep, dif_pos hi, (h ⟨i, hi⟩ q.1).1, (h ⟨i, hi⟩ q.2).2.1, (h ⟨i, hi⟩ q.1).2.2.1,
      (h ⟨i, hi⟩ q.1).2.2.2]
  · simp only [genStep, dif_neg hi]

lemma pathAux_congr {r r' : ORec K P} (h : genStep r = genStep r') :
    ∀ (q : Fin K.n × Fin K.n) (k i : ℕ), pathAux r q k i = pathAux r' q k i
  | q, 0, i => rfl
  | q, k + 1, i => by
    simp only [pathAux, h]
    cases genStep r' i q with
    | none => rfl
    | some q' => simp only [pathAux_congr h q' k (i + 1)]

lemma genStep_r_r0 (hK : K.Good) : genStep (scanRec (P := P) b a) = genStep (scanRec0 (P := P) b a) := by
  apply genStep_congr
  intro i u
  rw [r_eq hK, r0_eq hK]
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma genPath_r_r0 (hK : K.Good) : genPath (scanRec (P := P) b a) = genPath (scanRec0 (P := P) b a) := by
  funext p
  exact pathAux_congr (genStep_r_r0 hK) p _ _

/-- `V_i` and `G_i` of a record agreeing with the scan at every level are those of the scan. -/
lemma VG_eq (hK : K.Good) {r : ORec K P} (hA : ∀ i : Fin P.h, Agree r i (scanOut P b (K.key a) i)) :
    ∀ i ≤ P.h, Vr r i = (scanVG P b (K.key a) i).1 ∧ Gr r b i = (scanVG P b (K.key a) i).2
  | 0, _ => by
    refine ⟨by simp [Vr, scanVG], ?_⟩
    ext q
    simp only [mem_Gr, genPath_zero, Option.some.injEq, scanVG]
    exact ⟨fun ⟨p, hp, h⟩ => h ▸ hp, fun h => ⟨q, h, rfl⟩⟩
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := VG_eq hK hA i (by omega)
    exact VG_step (key_inj hK a) (by omega) (hA ⟨i, by omega⟩) h1 h2

/-! ### Facts on the scan output -/

section Out

variable {P : GParams} {b : ExtBranch K} {κ : Fin K.n → ℤ}

lemma lst_spec (hκ : Function.Injective κ) (i : ℕ) (u : Fin K.n) :
    (scanOut P b κ i).lst u ⊆ outOf (scanVG P b κ i).2 u \ ClK κ (scanOut P b κ i).own u ∧
      ((scanOut P b κ i).lst u).card ≤ P.t i ∧
      ((scanOut P b κ i).sel u = true → (scanOut P b κ i).lst u = ∅) := by
  have hI := scanOut_inv (P := P) (b := b) hκ i
  by_cases hu : u ∈ (scanVG P b κ i).1
  · have hS := hI.spec u hu
    rw [hS.lst, hS.sel]
    split_ifs with h
    · simp
    · simp only [subset_refl, true_and, decide_eq_true_eq]
      exact ⟨by omega, fun h' => absurd h' h⟩
  · rw [(hI.out u hu).2.1]; simp

lemma wit_thr (hκ : Function.Injective κ) {i : ℕ} {u y : Fin K.n}
    (hy : (scanOut P b κ i).wit u = some y) : ∃ x, (scanOut P b κ i).thr u = some x := by
  have hI := scanOut_inv (P := P) (b := b) hκ i
  by_cases hu : u ∈ (scanVG P b κ i).1
  · have hS := hI.spec u hu
    have hw := hS.wit
    have ht := hS.thr
    split_ifs at hw ht with h
    · rw [hw] at hy; cases hy
    · revert hw ht
      cases (ownersOf (scanOut P b κ i).own (outOf (scanVG P b κ i).2 u ∩
        ClK κ (scanOut P b κ i).own u)).toList.argmin κ with
      | none => intro hw; rw [hw] at hy; cases hy
      | some x => intro _ ht; exact ⟨x, ht⟩
  · rw [(hI.out u hu).2.2.2] at hy; cases hy

lemma wit_spec (hκ : Function.Injective κ) {i : ℕ} {u y : Fin K.n}
    (hy : (scanOut P b κ i).wit u = some y) :
    ∃ x, (scanOut P b κ i).thr u = some x ∧ (scanOut P b κ i).own y = some x ∧
      y ∈ outOf (scanVG P b κ i).2 u ∩ ClK κ (scanOut P b κ i).own u := by
  obtain ⟨x, hx⟩ := wit_thr hκ hy
  obtain ⟨-, -, y', hy', h1, h2, -⟩ := thr_spec hκ hx
  rw [hy] at hy'; cases hy'
  exact ⟨x, hx, h1, h2⟩

lemma thr_wit (hκ : Function.Injective κ) {i : ℕ} {u : Fin K.n} :
    ((scanOut P b κ i).thr u).isSome = ((scanOut P b κ i).wit u).isSome := by
  cases ht : (scanOut P b κ i).thr u with
  | none =>
    cases hw : (scanOut P b κ i).wit u with
    | none => rfl
    | some y => obtain ⟨x, hx⟩ := wit_thr hκ hw; rw [ht] at hx; cases hx
  | some x =>
    obtain ⟨-, -, y, hy, -⟩ := thr_spec hκ ht
    rw [hy]; rfl

lemma edist_sym_le {u v : Fin K.n} {R : ℕ∞} (h : (undir (G0 P b)).edist v u ≤ R) :
    (undir (G0 P b)).edist u v ≤ R := by rw [SimpleGraph.edist_comm]; exact h

end Out

/-! ### Domains -/

lemma ball_two {u v w : Fin K.n} {i : ℕ} (h1 : (undir (G0 P b)).edist u v ≤ 4 ^ i)
    (h2 : (undir (G0 P b)).edist v w ≤ 4 ^ i) : w ∈ ball P b (2 * 4 ^ i) u := by
  simp only [ball, mem_filter, mem_univ, true_and]
  calc (undir (G0 P b)).edist u w ≤ (undir (G0 P b)).edist u v + (undir (G0 P b)).edist v w :=
        SimpleGraph.edist_triangle
    _ ≤ 4 ^ i + 4 ^ i := add_le_add h1 h2
    _ = ((2 * 4 ^ i : ℕ) : ℕ∞) := by push_cast; ring

theorem inDom (hK : K.Good) (hb : b ∈ extBranches K P) :
    InDom b (scanRec (P := P) b a) := by
  have hκ := key_inj hK a
  have hspan := VG_span (P := P) hb hK.2.2.2 hκ
  intro i u
  rw [r_eq hK]
  simp only
  set o := scanOut P b (K.key a) i
  have hball : ∀ {R : ℕ} {v : Fin K.n}, (undir (G0 P b)).edist u v ≤ R → v ∈ ball P b R u := by
    intro R v h; simpa [ball] using h
  have hOut : ∀ {v}, v ∈ outOf (scanVG P b (K.key a) i).2 u → (undir (G0 P b)).edist u v ≤ 4 ^ (i : ℕ) :=
    fun h => hspan i _ (mem_outOf.1 h)
  have hOwn : ∀ {v w}, o.own v = some w → (undir (G0 P b)).edist v w ≤ 4 ^ (i : ℕ) :=
    fun h => edist_sym_le (hspan i _ (own_mem hκ h))
  obtain ⟨hl1, hl2, -⟩ := lst_spec (P := P) (b := b) hκ i u
  refine ⟨fun w hw => hball (by exact_mod_cast hOwn hw),
    fun v hv => hball (by exact_mod_cast (hOut (mem_sdiff.1 (hl1 hv)).1)), hl2, fun x hx => ?_, fun y hy => ?_, fun v x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨-, -, y, -, hyx, hy, -⟩ := thr_spec hκ hx
    exact ball_two (hOut (mem_inter.1 hy).1) (hOwn hyx)
  · obtain ⟨x, -, -, hy'⟩ := wit_spec hκ hy
    exact hball (by exact_mod_cast hOut (mem_inter.1 hy').1)
  · split_ifs at hx with hv
    exact ball_two (hOut (mem_sdiff.1 (hl1 hv)).1) (hOwn hx)
  · cases hw : o.wit u with
    | none => rw [hw] at hx; cases hx
    | some y =>
      rw [hw, Option.bind_some] at hx
      obtain ⟨x', -, -, hy'⟩ := wit_spec hκ hw
      exact ball_two (hOut (mem_inter.1 hy').1) (hOwn hx)

/-! ### Claims and certificates -/

lemma mem_claims {r : ORec K P} {i : Fin P.h} {c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)} :
    c ∈ claims r i ↔
      (c.1 = .own ∧ (r i c.2.1).own = some c.2.2.1 ∧ c.2.2.2 = c.2.1) ∨
      (c.1 = .list ∧ c.2.2.1 = c.2.1 ∧ c.2.2.2 ∈ (r i c.2.1).lst) ∨
      (c.1 = .wit ∧ c.2.2.1 = c.2.1 ∧ (r i c.2.1).wit = some c.2.2.2) := by
  obtain ⟨k, u, x, y⟩ := c
  unfold claims
  simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ((⟨v, hv⟩ | ⟨u', v, hv, he⟩) | ⟨u', hu⟩)
    · revert hv; cases h : (r i v).own with
      | none => simp
      | some w => simp only [mem_singleton, Prod.mk.injEq]; rintro ⟨rfl, rfl, rfl, rfl⟩; simp [h]
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      simp [hv]
    · revert hu; cases h : (r i u').wit with
      | none => simp
      | some w => simp only [mem_singleton, Prod.mk.injEq]; rintro ⟨rfl, rfl, rfl, rfl⟩; simp [h]
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · subst h1 h3; left; left; exact ⟨y, by simp [h2]⟩
    · subst h1 h2; left; right; exact ⟨x, y, h3, rfl⟩
    · subst h1 h2; right; exact ⟨x, by simp [h3]⟩

lemma genPath_none {r : ORec K P} {p : Fin K.n × Fin K.n} {j : ℕ} (h : (genPath r p)[j]? = none) :
    ∀ k, (genPath r p)[j + k]? = none
  | 0 => h
  | k + 1 => by rw [← Nat.add_assoc, genPath_succ, genPath_none h k]; rfl

lemma genPath_some {r : ORec K P} {p q : Fin K.n × Fin K.n} {i : ℕ} (h : (genPath r p)[i]? = some q)
    {j : ℕ} (hj : j ≤ i) : ∃ x, (genPath r p)[j]? = some x := by
  cases hx : (genPath r p)[j]? with
  | some x => exact ⟨x, rfl⟩
  | none =>
    have := genPath_none hx (i - j)
    rw [show j + (i - j) = i by omega, h] at this; cases this

/-- The certificate of an origin is valid. -/
lemma certOK_of_origin {r : ORec K P} (hI : InDom b r) {i : ℕ} {p q : Fin K.n × Fin K.n}
    (hp : p ∈ G0 P b) (h : (genPath r p)[i]? = some q) : CertOK b r i (certOf r i p) q := by
  have hc : ∀ j ≤ i, certAt (certOf r i p) q j = ((genPath r p)[j]?).getD p := by
    intro j hj
    unfold certAt certOf
    split_ifs with hji
    · rfl
    · rw [show j = i by omega, h]; rfl
  have hstep : ∀ j < i, genStep r j (certAt (certOf r i p) q j) =
      some (certAt (certOf r i p) q (j + 1)) := by
    intro j hj
    obtain ⟨x, hx⟩ := genPath_some h hj.le
    obtain ⟨y, hy⟩ := genPath_some h (show j + 1 ≤ i by omega)
    rw [hc j hj.le, hc (j + 1) hj, hx, hy]
    simp only [Option.getD_some]
    rw [genPath_succ, hx, Option.bind_some] at hy
    exact hy
  refine ⟨fun j hj => ?_, ?_, hstep⟩
  · have hs := hstep j hj
    set x := certAt (certOf r i p) q j
    set y := certAt (certOf r i p) q (j + 1)
    have hjh : j < P.h := by
      by_contra hc'; rw [genStep_ge r (by omega)] at hs; cases hs
    obtain ⟨u, v⟩ := x
    rw [genStep_iff r hjh] at hs
    rcases hs with ⟨-, w, hw, -, hy⟩ | ⟨-, -, x', w, hx', hw, -, hy⟩
    · rw [hy]
      simp only [ball, mem_filter, mem_univ, true_and]
      refine ⟨by simp, ?_⟩
      have := (hI ⟨j, hjh⟩ v).1 w hw
      simp only [ball, mem_filter, mem_univ, true_and] at this
      rw [SimpleGraph.edist_comm]; exact this
    · rw [hy]
      simp only [ball, mem_filter, mem_univ, true_and]
      have h1 := (hI ⟨j, hjh⟩ u).2.2.2.1 x' hx'
      have h2 := (hI ⟨j, hjh⟩ v).1 w hw
      simp only [ball, mem_filter, mem_univ, true_and] at h1 h2
      exact ⟨by rw [SimpleGraph.edist_comm]; exact h1, by rw [SimpleGraph.edist_comm]; exact h2⟩
  · unfold namedOrigin
    rw [hc 0 (Nat.zero_le _), genPath_zero]
    exact hp

lemma ordP_inj (b : ExtBranch K) (i : ℕ) : Function.Injective (ordP P b i) := by
  intro p p' h
  unfold ordP at h
  have hn : ∀ (x y : ℕ) (z w : Fin K.n), x * K.n + z = y * K.n + w → x = y ∧ z = w := by
    intro x y z w hxy
    have h1 := congrArg (· % K.n) hxy
    have h2 := congrArg (· / K.n) hxy
    have hz := z.2; have hw := w.2
    simp only [Nat.mul_add_mod_of_lt hz, Nat.mul_add_mod_of_lt hw] at h1

    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hz,
      Nat.add_comm (y * K.n), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hw] at h2
    exact ⟨by simpa using h2, Fin.ext h1⟩
  obtain ⟨h1, h2⟩ := hn _ _ _ _ h
  obtain ⟨h3, h4⟩ := hn _ _ _ _ h1
  exact Prod.ext h4 h2

/-- The least origin of a pair visited at level `i`. -/
lemma leastOrigin_spec {r : ORec K P} {i : ℕ} {q : Fin K.n × Fin K.n} (hq : q ∈ Gr r b i) :
    ∃ p0, leastOrigin b r i q = some p0 ∧ p0 ∈ G0 P b ∧ (genPath r p0)[i]? = some q ∧
      ∀ p ∈ G0 P b, (genPath r p)[i]? = some q → ordP P b i p0 ≤ ordP P b i p := by
  obtain ⟨p, hp, hpq⟩ := mem_Gr.1 hq
  unfold leastOrigin
  set L := ((G0 P b).filter fun p => (genPath r p)[i]? = some q).toList
  have hpL : p ∈ L := by simp [L, hp, hpq]
  cases h : L.argmin (ordP P b i) with
  | none => rw [List.argmin_eq_none] at h; rw [h] at hpL; simp at hpL
  | some p0 =>
    have hm := List.argmin_mem (f := ordP P b i) h
    simp only [L, mem_toList, mem_filter] at hm
    refine ⟨p0, rfl, hm.1, hm.2, fun p' hp' hp'q => ?_⟩
    exact List.le_of_mem_argmin (by simp [L, hp', hp'q]) h

/-! ### The direct checks -/

lemma VG_r (hK : K.Good) : ∀ i ≤ P.h, Vr (scanRec (P := P) b a) i = (scanVG P b (K.key a) i).1 ∧
    Gr (scanRec (P := P) b a) b i = (scanVG P b (K.key a) i).2 :=
  VG_eq hK (agreeR hK)

lemma VG_r0 (hK : K.Good) : ∀ i ≤ P.h, Vr (scanRec0 (P := P) b a) i = (scanVG P b (K.key a) i).1 ∧
    Gr (scanRec0 (P := P) b a) b i = (scanVG P b (K.key a) i).2 :=
  VG_eq hK (agree0 hK)

lemma certOf_r_r0 (hK : K.Good) (i : ℕ) (p : Fin K.n × Fin K.n) :
    certOf (scanRec (P := P) b a) i p = certOf (scanRec0 (P := P) b a) i p := by
  unfold certOf; rw [genPath_r_r0 hK]

/-- The certificate written for a pair of `G_i` is valid and names the least origin. -/
lemma certQ_spec (hK : K.Good) (hb : b ∈ extBranches K P) (i : Fin P.h) {q : Fin K.n × Fin K.n}
    (hq : q ∈ (scanVG P b (K.key a) i).2) :
    ∃ p0, certQ (P := P) b a i q = some (certOf (scanRec (P := P) b a) i p0) ∧
      CertOK b (scanRec (P := P) b a) i (certOf (scanRec (P := P) b a) i p0) q ∧
      (∀ p ∈ G0 P b, (genPath (scanRec (P := P) b a) p)[(i : ℕ)]? = some q →
        ordP P b i p0 ≤ ordP P b i p) ∧ (genPath (scanRec (P := P) b a) p0)[(i : ℕ)]? = some q := by
  rw [← (VG_r0 hK i i.2.le).2] at hq
  obtain ⟨p0, h1, h2, h3, h4⟩ := leastOrigin_spec hq
  refine ⟨p0, by unfold certQ; rw [h1, certOf_r_r0 hK]; rfl, ?_, ?_, by rw [genPath_r_r0 hK]; exact h3⟩
  · exact certOK_of_origin (inDom hK hb) h2 (by rw [genPath_r_r0 hK]; exact h3)
  · intro p hp hpq; rw [genPath_r_r0 hK] at hpq; exact h4 p hp hpq

theorem direct (hK : K.Good) (hb : b ∈ extBranches K P) : Direct b (scanRec (P := P) b a) := by
  have hκ := key_inj hK a
  intro i u
  have hV := (VG_r (P := P) (b := b) (a := a) hK i i.2.le).1
  set o := scanOut P b (K.key a) i with ho
  have hI := scanOut_inv (P := P) (b := b) hκ i
  have hr : ∀ v, scanRec (P := P) b a i v = _ := fun v => r_eq hK i v
  obtain ⟨hl1, hl2, hl3⟩ := lst_spec (P := P) (b := b) hκ i u
  -- the claimed pair of a claim of `r` lies in `G_i`
  have hcl : ∀ c ∈ claims (scanRec (P := P) b a) i, c.2.2 ∈ (scanVG P b (K.key a) i).2 := by
    intro c hc
    rw [mem_claims] at hc
    simp only [hr] at hc
    rcases hc with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · have := own_mem hκ h2
      rw [← h3] at this; exact this
    · have := mem_outOf.1 (mem_sdiff.1 ((lst_spec (P := P) (b := b) hκ i c.2.1).1 h3)).1
      have e : c.2.2 = (c.2.1, c.2.2.2) := Prod.ext h2 rfl
      rw [e]; exact this
    · obtain ⟨x, -, -, hy⟩ := wit_spec hκ h3
      have := mem_outOf.1 (mem_inter.1 hy).1
      have e : c.2.2 = (c.2.1, c.2.2.2) := Prod.ext h2 rfl
      rw [e]; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (D1)
    simp only [hr]
    intro hs
    have hu : u ∈ (scanVG P b (K.key a) i).1 := by
      by_contra hu; rw [(out_of_V hκ hu).1] at hs; cases hs
    have hS := hI.spec u hu
    have hn := hs ▸ hS.sel
    have hn' := of_decide_eq_true hn.symm
    refine lt_of_lt_of_le hn' (card_le_card fun v hv => ?_)
    simp only [mem_filter, mem_univ, true_and]
    exact hS.own hn' v hv
  · simp only [hr]; intro w hw; exact (hI.own u w hw).2.1
  · simp only [hr]; exact hl3
  · simp only [hr]; exact thr_wit hκ
  · simp only [hr]
    intro hs
    have hu : u ∈ (scanVG P b (K.key a) i).1 := by
      by_contra hu; rw [(out_of_V hκ hu).1] at hs; cases hs
    have hS := hI.spec u hu
    have hn' := of_decide_eq_true (hs ▸ hS.sel).symm
    rw [hS.thr, if_pos hn']
  · simp only [hr]
    intro y hy hyl
    obtain ⟨-, -, -, hy'⟩ := wit_spec hκ hy
    exact (mem_sdiff.1 (hl1 hyl)).2 (mem_inter.1 hy').2
  · simp only [hr]
    intro hw
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨x, hx, hyx, -⟩ := wit_spec hκ hy
    rw [hy, Option.bind_some, hyx, hx]
  · intro v; simp only [hr]
  · simp only [hr]
  · -- (D5)
    intro c hc hcu
    have hq := hcl c hc
    obtain ⟨p0, hp0, hok, -, -⟩ := certQ_spec hK hb i hq
    refine ⟨_, ?_, hok⟩
    have hc' := hc
    rw [mem_claims] at hc'
    simp only [hr] at hc'
    unfold certSlot
    rcases hc' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1] <;> simp only [hr]
    · rw [h2, Option.bind_some, ← hp0]; congr 1; exact Prod.ext rfl h3.symm
    · rw [if_pos h3, ← hp0]; congr 1; exact Prod.ext h2.symm rfl
    · rw [h3, Option.bind_some, ← hp0]; congr 1; exact Prod.ext h2.symm rfl
  · simp only [hr]
    intro h
    cases hw : o.own u with
    | none => rw [hw] at h; simp at h
    | some w =>
      refine ⟨(.own, u, (w, u)), ?_, rfl, rfl⟩
      rw [mem_claims]; left; exact ⟨rfl, by simp only [hr]; exact hw, rfl⟩
  · simp only [hr]; intro v h; by_contra hv; rw [if_neg hv] at h; simp at h
  · simp only [hr]
    intro h
    cases hw : o.wit u with
    | none => rw [hw] at h; simp at h
    | some y => rfl
  · -- (D7)
    intro hu
    rw [hV] at hu
    obtain ⟨h1, h2, h3, h4, h5⟩ := out_of_V hκ hu
    rw [hr]
    simp [Slot.fixed, h1, h2, h3, h4, h5]

/-! ### Keys at `V_h^𝔟` -/

/-- On `V_h^𝔟`, keys in the final intervals are the keys `κ_v^𝔟`. -/
lemma key_eq_κb (hb : b ∈ extBranches K P) (ha : InFinal P b a) {v : Fin K.n} (hv : v ∈ Vh b) :
    K.key a v = κb b v := by
  unfold extBranches at hb
  obtain ⟨st, hst, -, hall⟩ := (mem_filter.1 hb).2
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 (by simpa [Vh] using hv)
  have hA := hall v κ hκ
  have hE : endAllowed P b v = {(κ : ℤ)} := by
    obtain ⟨st', hes⟩ := Option.isSome_iff_exists.1 (show (endState P.Δs b).isSome by
      simp [endState, hst])
    have hI' : st'.I v = (((κ : ℕ) : ℤ), ((κ : ℕ) : ℤ)) := by
      simp only [endState, hst, Option.map_some, Option.some.injEq] at hes
      subst hes; simp [hκ]
    unfold endAllowed
    rw [hes]
    ext k
    simp only [mem_filter, mem_image, mem_range, mem_singleton, StripState.Allowed, hI']
    constructor
    · rintro ⟨-, h1, h2, -⟩; exact le_antisymm h2 h1
    · rintro rfl
      exact ⟨⟨κ, κ.2, rfl⟩, le_rfl, le_rfl, hA.2.2⟩
  have hα : αb P b v = κ := by unfold αb; rw [dif_pos (by rw [hE]; simp)]; simp [hE]
  have hω : ωb P b v = κ := by unfold ωb; rw [dif_pos (by rw [hE]; simp)]; simp [hE]
  have := ha v
  rw [hα, hω] at this
  unfold κb; rw [hκ]
  exact le_antisymm this.2 this.1

/-! ### The error word and the retained arcs -/

lemma VG_keys (hK : K.Good) (hG : ∀ e ∈ G0 P b, K.SatArc a e) :
    ∀ (i : ℕ), ∀ q ∈ (scanVG P b (K.key a) i).2, K.key a q.1 < K.key a q.2
  | 0, q, hq => hG q hq
  | i + 1, q, hq => VG_keys_succ (key_inj hK a) i q hq

/-- The certificate slot of a claim of the scan record holds the certificate of the least origin
of its pair. -/
lemma certSlot_spec (hK : K.Good) (hb : b ∈ extBranches K P) (i : Fin P.h)
    {c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)} (hc : c ∈ claims (scanRec (P := P) b a) i) :
    ∃ p0, certSlot (scanRec (P := P) b a) i c = some (certOf (scanRec (P := P) b a) i p0) ∧
      (∀ p ∈ G0 P b, (genPath (scanRec (P := P) b a) p)[(i : ℕ)]? = some c.2.2 →
        ordP P b i p0 ≤ ordP P b i p) ∧ (genPath (scanRec (P := P) b a) p0)[(i : ℕ)]? = some c.2.2 := by
  have hκ := key_inj hK a
  have hr : ∀ v, scanRec (P := P) b a i v = _ := fun v => r_eq hK i v
  have hq : c.2.2 ∈ (scanVG P b (K.key a) i).2 := by
    have hc' := hc
    rw [mem_claims] at hc'
    simp only [hr] at hc'
    rcases hc' with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
    · have := own_mem hκ h2
      rw [← h3] at this; exact this
    · have := mem_outOf.1 (mem_sdiff.1 ((lst_spec (P := P) (b := b) hκ i c.2.1).1 h3)).1
      have e : c.2.2 = (c.2.1, c.2.2.2) := Prod.ext h2 rfl
      rw [e]; exact this
    · obtain ⟨x, -, -, hy⟩ := wit_spec hκ h3
      have := mem_outOf.1 (mem_inter.1 hy).1
      have e : c.2.2 = (c.2.1, c.2.2.2) := Prod.ext h2 rfl
      rw [e]; exact this
  obtain ⟨p0, hp0, -, hmin, hpath⟩ := certQ_spec hK hb i hq
  refine ⟨p0, ?_, hmin, hpath⟩
  have hc' := hc
  rw [mem_claims] at hc'
  simp only [hr] at hc'
  unfold certSlot
  rcases hc' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1] <;> simp only [hr]
  · rw [h2, Option.bind_some, ← hp0]; congr 1; exact Prod.ext rfl h3.symm
  · rw [if_pos h3, ← hp0]; congr 1; exact Prod.ext h2.symm rfl
  · rw [h3, Option.bind_some, ← hp0]; congr 1; exact Prod.ext h2.symm rfl

theorem zcount_zero (hK : K.Good) (hb : b ∈ extBranches K P) (ha : InFinal P b a)
    (hG : ∀ e ∈ G0 P b, K.SatArc a e) (hVh : (scanVG P b (K.key a) P.h).1 = Vh b) :
    zcount b (scanRec (P := P) b a) = 0 := by
  have hκ := key_inj hK a
  unfold zcount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp hZ
  rcases hZ with ⟨i, q, hq, hn⟩ | ⟨q, hq, hn⟩
  · apply hn
    have hqG : q ∈ (scanVG P b (K.key a) i).2 := by
      rw [← (VG_r (P := P) (b := b) (a := a) hK i i.2.le).2]; exact mem_Gr.2 ⟨p, hp, hq⟩
    obtain ⟨hu, -⟩ := VG_sub hκ i q hqG
    have hI := scanOut_inv (P := P) (b := b) hκ i
    have hS := hI.spec q.1 hu
    have hr : ∀ v, scanRec (P := P) b a i v = _ := fun v => r_eq hK i v
    have hvO : q.2 ∈ outOf (scanVG P b (K.key a) i).2 q.1 := mem_outOf.2 hqG
    refine ⟨?_, ?_, ?_⟩
    · -- (Z1)
      simp only [hr]
      intro hs
      have hn' := of_decide_eq_true (hs ▸ hS.sel).symm
      by_cases hc : q.2 ∈ ClK (K.key a) (scanOut P b (K.key a) i).own q.1
      · obtain ⟨x, hx, -⟩ := mem_ClK.1 hc; rw [hx]; simp
      · rw [hS.own hn' q.2 (mem_sdiff.2 ⟨hvO, hc⟩)]; simp
    · -- (Z2)
      simp only [hr]
      intro hs hl
      have hn' : ¬ P.t i < (outOf (scanVG P b (K.key a) i).2 q.1 \ ClK (K.key a) (scanOut P b (K.key a) i).own q.1).card := by
        have := hS.sel; rw [hs] at this; simpa using this.symm
      have hc : q.2 ∈ ClK (K.key a) (scanOut P b (K.key a) i).own q.1 := by
        by_contra hc; apply hl; rw [hS.lst, if_neg hn']; exact mem_sdiff.2 ⟨hvO, hc⟩
      obtain ⟨w, hw, -⟩ := mem_ClK.1 hc
      have hskip : q.2 ∈ outOf (scanVG P b (K.key a) i).2 q.1 ∩
          ClK (K.key a) (scanOut P b (K.key a) i).own q.1 := mem_inter.2 ⟨hvO, hc⟩
      obtain ⟨x, hx⟩ : ∃ x, (scanOut P b (K.key a) i).thr q.1 = some x := by
        rw [hS.thr, if_neg hn']
        set S := outOf (scanVG P b (K.key a) i).2 q.1 ∩ ClK (K.key a) (scanOut P b (K.key a) i).own q.1
        have hwS : w ∈ ownersOf (scanOut P b (K.key a) i).own S := by
          unfold ownersOf; simp only [mem_biUnion, Option.mem_toFinset, Option.mem_def]
          exact ⟨q.2, hskip, hw⟩
        cases h : (ownersOf (scanOut P b (K.key a) i).own S).toList.argmin (K.key a) with
        | none =>
          rw [List.argmin_eq_none, toList_eq_nil] at h
          rw [h] at hwS; simp at hwS
        | some x => exact ⟨x, rfl⟩
      obtain ⟨-, -, y, hy, -, -, hmin⟩ := thr_spec hκ hx
      refine ⟨by rw [hx]; simp, by rw [hw]; simp, fun he => ⟨y, hy, ?_⟩⟩
      rw [hw, hx] at he
      exact (hmin q.2 hskip w hw).2 (Option.some.inj he)
    · -- (Z3)
      intro c hc hcq o' ho'
      obtain ⟨p0, hp0, hmin, hpath⟩ := certSlot_spec hK hb i hc
      unfold claimOrigin at ho'
      rw [hp0, Option.map_some, Option.some.injEq] at ho'
      have hno : namedOrigin (certOf (scanRec (P := P) b a) i p0) c.2.2 = p0 := by
        unfold namedOrigin certAt certOf
        split_ifs with h0
        · simp [genPath_zero]
        · have hi0 : (i : ℕ) = 0 := by omega
          rw [hi0, genPath_zero] at hpath
          exact (Option.some.inj hpath).symm
      rw [← ho', hno]
      exact hmin p hp (by rw [hcq]; exact hq)
  · -- (Z4)
    apply hn
    have hqG : q ∈ (scanVG P b (K.key a) P.h).2 := by
      rw [← (VG_r (P := P) (b := b) (a := a) hK P.h le_rfl).2]; exact mem_Gr.2 ⟨p, hp, hq⟩
    obtain ⟨h1, h2⟩ := VG_sub hκ P.h q hqG
    rw [hVh] at h1 h2
    rw [← key_eq_κb hb ha h1, ← key_eq_κb hb ha h2]
    exact VG_keys hK hG P.h q hqG

theorem satRetained (hK : K.Good) (hG : ∀ e ∈ G0 P b, K.SatArc a e) :
    SatRetained b (scanRec (P := P) b a) a := by
  have hκ := key_inj hK a
  intro e he
  obtain ⟨i, hi⟩ := Enc8PotEmbed.mem_retained he
  have hr : ∀ v, scanRec (P := P) b a i v = _ := fun v => r_eq hK i v
  have hkeys := VG_keys (P := P) (b := b) hK hG i
  rcases Enc8PotEmbed.mem_retainedAt hi with ⟨v, w, h1, rfl⟩ | ⟨u, v, h1, rfl⟩ |
    ⟨u, v, w, h1, h2, rfl⟩ | ⟨u, x, h1, rfl⟩ <;> simp only [hr] at h1 <;> dsimp only
  · exact hkeys _ (own_mem hκ h1)
  · exact hkeys _ (mem_outOf.1 (mem_sdiff.1 ((lst_spec (P := P) (b := b) hκ i u).1 h1)).1)
  · simp only [hr] at h2
    have hv := (lst_spec (P := P) (b := b) hκ i u).1 h1
    have hnc := (mem_sdiff.1 hv).2
    have hle : ¬ K.key a u < K.key a w := fun h => hnc (mem_ClK.2 ⟨w, h2, h⟩)
    have hne : w ≠ u := by
      rintro rfl
      have hs := ((scanOut_inv (P := P) (b := b) hκ i).own v w h2).2.1
      rw [(lst_spec (P := P) (b := b) hκ i w).2.2 hs] at h1; simp at h1
    exact lt_of_le_of_ne (not_lt.1 hle) fun h => hne (hκ h)
  · obtain ⟨-, -, y, -, hyx, hy, -⟩ := thr_spec hκ h1
    obtain ⟨x', hx', hlt⟩ := mem_ClK.1 (mem_inter.1 hy).2
    rw [hyx] at hx'; cases hx'
    exact hlt

/-- **`enc:scan-exact` (i).** -/
theorem scan_i (hK : K.Good) (hb : b ∈ extBranches K P) (ha : InFinal P b a)
    (hG : ∀ e ∈ G0 P b, K.SatArc a e) (hVh : (scanVG P b (K.key a) P.h).1 = Vh b) :
    scanRec (P := P) b a ∈ recs b ∧ zcount b (scanRec (P := P) b a) = 0 ∧
      SatRetained b (scanRec (P := P) b a) a := by
  refine ⟨?_, zcount_zero hK hb ha hG hVh, satRetained hK hG⟩
  unfold recs
  rw [mem_filter]
  refine ⟨mem_univ _, inDom hK hb, direct hK hb, ?_⟩
  rw [(VG_r hK P.h le_rfl).1, hVh]

end Enc8ScanI

end G

end PaperII.Batch8
