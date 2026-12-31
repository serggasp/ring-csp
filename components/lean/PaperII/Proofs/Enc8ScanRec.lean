/-
Paper II, Appendix A, Part G, `enc:scan-exact`: facts on records (P1)-(P4) and part (iii).
-/
import PaperII.Proofs.Enc8PotEmbed
import PaperII.Proofs.Enc8Retained
import PaperII.Proofs.Enc8Paths

namespace PaperII.Batch8

namespace G

namespace Enc8ScanRec

open Finset

variable {K : KeyData} {P : GParams}

/-! ### Generation paths -/

lemma genStep_ge (r : ORec K P) {i : ℕ} (hi : P.h ≤ i) (q : Fin K.n × Fin K.n) :
    genStep r i q = none := by
  unfold genStep; rw [dif_neg (by omega)]

lemma pathAux_zero (r : ORec K P) (q : Fin K.n × Fin K.n) (k i : ℕ) : (pathAux r q k i)[0]? = some q := by
  cases k <;> simp [pathAux]

lemma pathAux_succ (r : ORec K P) : ∀ (k : ℕ) (q : Fin K.n × Fin K.n) (i j : ℕ),
    (pathAux r q k i)[j + 1]? = if j < k then ((pathAux r q k i)[j]?).bind (genStep r (i + j)) else none
  | 0, q, i, j => by simp [pathAux]
  | k + 1, q, i, j => by
    simp only [pathAux]
    cases h : genStep r i q with
    | none =>
      rcases j with _ | j
      · simp [h]
      · simp
    | some q' =>
      simp only [List.getElem?_cons_succ]
      rcases j with _ | j
      · simp [h, pathAux_zero]
      · rw [pathAux_succ r k q' (i + 1) j]
        simp only [List.getElem?_cons_succ, Nat.add_lt_add_iff_right]
        rw [show i + 1 + j = i + (j + 1) by omega]

lemma genPath_zero (r : ORec K P) (p : Fin K.n × Fin K.n) : (genPath r p)[0]? = some p :=
  pathAux_zero r p _ _

lemma genPath_succ (r : ORec K P) (p : Fin K.n × Fin K.n) (j : ℕ) :
    (genPath r p)[j + 1]? = ((genPath r p)[j]?).bind (genStep r j) := by
  unfold genPath
  rw [pathAux_succ, Nat.zero_add]
  split_ifs with h
  · rfl
  · cases (pathAux r p P.h 0)[j]? with
    | none => rfl
    | some q => simp [genStep_ge r (by omega : P.h ≤ j)]

lemma mem_Gr {r : ORec K P} {b : ExtBranch K} {i : ℕ} {q : Fin K.n × Fin K.n} :
    q ∈ Gr r b i ↔ ∃ p ∈ G0 P b, (genPath r p)[i]? = some q := by
  classical
  unfold Gr
  simp only [mem_biUnion, Option.mem_toFinset, Option.mem_def]

/-! ### (P1) -/

variable {b : ExtBranch K} {r : ORec K P}

lemma owner_sel (hD : Direct b r) (i : Fin P.h) {v w : Fin K.n} (h : (r i v).own = some w) :
    (r i w).sel = true := (hD i v).2.1 w h

lemma thr_sel (hD : Direct b r) (i : Fin P.h) {u x : Fin K.n} (h : (r i u).thr = some x) :
    (r i x).sel = true := by
  obtain ⟨-, -, -, hiff, -, -, hcw, -, hcp, -⟩ := hD i u
  have hw : (r i u).wit.isSome := by rw [← hiff, h]; rfl
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hw
  have h1 := hcw hw
  rw [hcp, hy, h] at h1
  simp only [Option.bind_some] at h1
  exact owner_sel hD i h1

/-- (P1): a visited pair has distinct ends, both in `V_j(𝔯)`. -/
lemma visited_spec (hb : b ∈ extBranches K P) (hK : ∀ e ∈ K.arcs, e.1 ≠ e.2) (hD : Direct b r)
    {p : Fin K.n × Fin K.n} (hp : p ∈ G0 P b) :
    ∀ (j : ℕ) (q : Fin K.n × Fin K.n), (genPath r p)[j]? = some q →
      q.1 ≠ q.2 ∧ q.1 ∈ Vr r j ∧ q.2 ∈ Vr r j
  | 0, q, h => by
    rw [genPath_zero] at h; cases h
    exact ⟨hK _ (Enc8PotEmbed.G0_sub hb hp), by simp [Vr], by simp [Vr]⟩
  | j + 1, q', h => by
    rw [genPath_succ] at h
    cases hq : (genPath r p)[j]? with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq, Option.bind_some] at h
      refine ⟨Enc8PotEmbed.genStep_ne h, ?_⟩
      have hj : j < P.h := by
        by_contra hc; rw [genStep_ge r (by omega)] at h; cases h
      unfold genStep at h
      rw [dif_pos hj] at h
      split_ifs at h with hs hl
      · revert h
        cases ho : (r ⟨j, hj⟩ q.2).own with
        | none => simp
        | some w =>
          simp only
          split_ifs with hw
          · intro h; cases h
            exact ⟨Enc8Paths.mem_Vr_of_sel hD j hj _ hs,
              Enc8Paths.mem_Vr_of_sel hD j hj _ (owner_sel hD ⟨j, hj⟩ ho)⟩
          · simp
      · revert h
        cases ht : (r ⟨j, hj⟩ q.1).thr with
        | none => simp
        | some x =>
          cases ho : (r ⟨j, hj⟩ q.2).own with
          | none => simp
          | some w =>
            simp only
            split_ifs with hw
            · intro h; cases h
              exact ⟨Enc8Paths.mem_Vr_of_sel hD j hj _ (thr_sel hD ⟨j, hj⟩ ht),
                Enc8Paths.mem_Vr_of_sel hD j hj _ (owner_sel hD ⟨j, hj⟩ ho)⟩
            · simp

/-! ### (P2) -/

/-- A valid certificate of a claimed pair `q` of level `i` is the generation path of its named
origin. -/
lemma cert_path {i : ℕ} {ce : Cert K.n i} {q : Fin K.n × Fin K.n} (hc : CertOK b r i ce q) :
    ∀ j ≤ i, (genPath r (namedOrigin ce q))[j]? = some (certAt ce q j)
  | 0, _ => by rw [genPath_zero]; rfl
  | j + 1, hj => by
    rw [genPath_succ, cert_path hc j (by omega), Option.bind_some]
    exact hc.2.2 j (by omega)

/-- (P2): every positive claim of level `i` is a pair of `G_i(𝔯)`, with its named origin as an
origin. -/
lemma claim_mem_Gr (hD : Direct b r) (i : Fin P.h) {c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)}
    (hc : c ∈ claims r i) : ∃ ce, certSlot r i c = some ce ∧ CertOK b r i ce c.2.2 ∧
      (genPath r (namedOrigin ce c.2.2))[(i : ℕ)]? = some c.2.2 := by
  obtain ⟨ce, h1, h2⟩ := (hD i c.2.1).2.2.2.2.2.2.2.2.2.1 c hc rfl
  refine ⟨ce, h1, h2, ?_⟩
  have := cert_path h2 i le_rfl
  rw [this]
  simp [certAt]

/-! ### (P3) -/

lemma tl_succ (r : ORec K P) (u : Fin K.n) (j : ℕ) : tl r u (j + 1) = (tl r u j).bind (pstep r .tl j) := by
  have := Enc8Paths.pathFrom_succ r .tl 0 u j
  simpa [pathFrom, tl] using this

lemma hd_succ (r : ORec K P) (u : Fin K.n) (j : ℕ) : hd r u (j + 1) = (hd r u j).bind (pstep r .hd j) := by
  have := Enc8Paths.pathFrom_succ r .hd 0 u j
  simpa [pathFrom, hd] using this

/-- (P3): the generation path of `(u₀,v₀)` is `(tl_j(u₀), hd_j(v₀))`. -/
lemma genPath_tl_hd (hb : b ∈ extBranches K P) (hK : ∀ e ∈ K.arcs, e.1 ≠ e.2) (hD : Direct b r)
    {p : Fin K.n × Fin K.n} (hp : p ∈ G0 P b) :
    ∀ (j : ℕ) (q : Fin K.n × Fin K.n), (genPath r p)[j]? = some q →
      tl r p.1 j = some q.1 ∧ hd r p.2 j = some q.2
  | 0, q, h => by
    rw [genPath_zero] at h; cases h; exact ⟨rfl, rfl⟩
  | j + 1, q', h => by
    rw [genPath_succ] at h
    cases hq : (genPath r p)[j]? with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq, Option.bind_some] at h
      obtain ⟨ht, hh⟩ := genPath_tl_hd hb hK hD hp j q hq
      obtain ⟨-, hm1, hm2⟩ := visited_spec hb hK hD hp j q hq
      have hj : j < P.h := by
        by_contra hc; rw [genStep_ge r (by omega)] at h; cases h
      rw [tl_succ, hd_succ, ht, hh, Option.bind_some, Option.bind_some]
      simp only [pstep, dif_pos hj, if_pos hm1, if_pos hm2]
      unfold genStep at h
      rw [dif_pos hj] at h
      split_ifs at h with hs hl
      · revert h
        cases ho : (r ⟨j, hj⟩ q.2).own with
        | none => simp
        | some w =>
          simp only
          split_ifs with hw
          · intro h; cases h; simp [hs]
          · simp
      · revert h
        cases htr : (r ⟨j, hj⟩ q.1).thr with
        | none => simp
        | some x =>
          cases ho : (r ⟨j, hj⟩ q.2).own with
          | none => simp
          | some w =>
            simp only
            split_ifs with hw
            · intro h; cases h; simp [hs]
            · simp

/-! ### (P4) and (iii) -/

lemma edist_le_of_ball {R : ℕ} {u v : Fin K.n} (h : v ∈ ball P b R u) :
    (undir (G0 P b)).edist u v ≤ R := by
  simpa [ball] using h

/-- Head paths: entries of levels `j ≤ j'` (from `j0`) are at distance at most
`(4^{j0+j'} - 4^{j0+j})/3`. -/
lemma hdFrom_dist (hI : InDom b r) (j0 : ℕ) (v : Fin K.n) :
    ∀ (k : ℕ) (x : Fin K.n), hdFrom r j0 v k = some x →
      ∃ d : ℕ, (undir (G0 P b)).edist v x ≤ d ∧ 3 * d + 4 ^ j0 ≤ 4 ^ (j0 + k)
  | 0, x, h => by cases h; exact ⟨0, by simp, by simp⟩
  | k + 1, x, h => by
    simp only [hdFrom] at h
    cases hk : hdFrom r j0 v k with
    | none => rw [hk] at h; cases h
    | some w =>
      rw [hk] at h
      simp only at h
      split_ifs at h with h1 h2
      obtain ⟨d, hd, hdb⟩ := hdFrom_dist hI j0 v k w hk
      have hst := edist_le_of_ball ((hI ⟨j0 + k, h1⟩ w).1 x h)
      refine ⟨d + 4 ^ (j0 + k), ?_, ?_⟩
      · refine (SimpleGraph.edist_triangle (v := w)).trans ?_
        push_cast
        exact add_le_add hd hst
      · rw [← Nat.add_assoc, pow_succ]
        omega

/-- Tail paths: from `j0`, entries are at distance at most `2(4^{j0+k} - 4^{j0})/3`. -/
lemma tlFrom_dist (hI : InDom b r) (j0 : ℕ) (v : Fin K.n) :
    ∀ (k : ℕ) (x : Fin K.n), tlFrom r j0 v k = some x →
      ∃ d : ℕ, (undir (G0 P b)).edist v x ≤ d ∧ 3 * d + 2 * 4 ^ j0 ≤ 2 * 4 ^ (j0 + k)
  | 0, x, h => by cases h; exact ⟨0, by simp, by simp⟩
  | k + 1, x, h => by
    simp only [tlFrom] at h
    cases hk : tlFrom r j0 v k with
    | none => rw [hk] at h; cases h
    | some w =>
      rw [hk] at h
      simp only at h
      obtain ⟨d, hd, hdb⟩ := tlFrom_dist hI j0 v k w hk
      split_ifs at h with h1 h2 h3
      · cases h
        exact ⟨d + 2 * 4 ^ (j0 + k), hd.trans (by push_cast; exact le_self_add),
          by rw [← Nat.add_assoc, pow_succ]; omega⟩
      · have hst := edist_le_of_ball ((hI ⟨j0 + k, h1⟩ w).2.2.2.1 x h)
        refine ⟨d + 2 * 4 ^ (j0 + k), ?_, ?_⟩
        · refine (SimpleGraph.edist_triangle (v := w)).trans ?_
          push_cast
          exact add_le_add hd hst
        · rw [← Nat.add_assoc, pow_succ]
          omega

lemma hdFrom_add (j0 : ℕ) (v : Fin K.n) (a c : ℕ) :
    hdFrom r j0 v (a + c) = (hdFrom r j0 v a).bind fun w => hdFrom r (j0 + a) w c := by
  have := Enc8Paths.pathFrom_add r .hd j0 v a c
  simpa [pathFrom] using this

lemma tlFrom_add (j0 : ℕ) (v : Fin K.n) (a c : ℕ) :
    tlFrom r j0 v (a + c) = (tlFrom r j0 v a).bind fun w => tlFrom r (j0 + a) w c := by
  have := Enc8Paths.pathFrom_add r .tl j0 v a c
  simpa [pathFrom] using this

lemma hd_pair_dist (hI : InDom b r) (j0 j j' : ℕ) (v x y : Fin K.n) (hjj : j ≤ j')
    (hx : hdFrom r j0 v j = some x) (hy : hdFrom r j0 v j' = some y) :
    3 * (undir (G0 P b)).edist x y ≤ (4 ^ (j0 + j') - 4 ^ (j0 + j) : ℕ) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hjj
  rw [hdFrom_add, hx, Option.bind_some] at hy
  obtain ⟨d, hd, hdb⟩ := hdFrom_dist hI (j0 + j) x c y hy
  rw [← Nat.add_assoc]
  calc 3 * (undir (G0 P b)).edist x y ≤ 3 * (d : ℕ∞) := by gcongr
    _ = ((3 * d : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast (by omega)

lemma tl_pair_dist (hI : InDom b r) (j0 j j' : ℕ) (u x y : Fin K.n) (hjj : j ≤ j')
    (hx : tlFrom r j0 u j = some x) (hy : tlFrom r j0 u j' = some y) :
    3 * (undir (G0 P b)).edist x y ≤ (2 * (4 ^ (j0 + j') - 4 ^ (j0 + j)) : ℕ) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hjj
  rw [tlFrom_add, hx, Option.bind_some] at hy
  obtain ⟨d, hd, hdb⟩ := tlFrom_dist hI (j0 + j) x c y hy
  rw [← Nat.add_assoc]
  calc 3 * (undir (G0 P b)).edist x y ≤ 3 * (d : ℕ∞) := by gcongr
    _ = ((3 * d : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast (by omega)

lemma adj_edist_le_one {u v : Fin K.n} (h : (u, v) ∈ G0 P b) (hne : u ≠ v) :
    (undir (G0 P b)).edist u v ≤ 1 := by
  have : (undir (G0 P b)).Adj u v := by
    unfold undir; rw [SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl h⟩
  rw [SimpleGraph.edist_eq_one_iff_adj.2 this]

/-- A pair of `G_i(𝔯)` spans at most `4^i`. -/
lemma Gr_span (hb : b ∈ extBranches K P) (hK : ∀ e ∈ K.arcs, e.1 ≠ e.2) (hI : InDom b r)
    (hD : Direct b r) (i : ℕ) (q : Fin K.n × Fin K.n) (hq : q ∈ Gr r b i) :
    (undir (G0 P b)).edist q.1 q.2 ≤ 4 ^ i := by
  obtain ⟨p, hp, hpq⟩ := mem_Gr.1 hq
  obtain ⟨ht, hh⟩ := genPath_tl_hd hb hK hD hp i q hpq
  obtain ⟨d1, hd1, hb1⟩ := tlFrom_dist hI 0 p.1 i q.1 ht
  obtain ⟨d2, hd2, hb2⟩ := hdFrom_dist hI 0 p.2 i q.2 hh
  have h0 := adj_edist_le_one hp (hK _ (Enc8PotEmbed.G0_sub hb hp))
  have e1 : (undir (G0 P b)).edist q.1 p.1 ≤ d1 := by rw [SimpleGraph.edist_comm]; exact hd1
  calc (undir (G0 P b)).edist q.1 q.2
      ≤ (undir (G0 P b)).edist q.1 p.1 + (undir (G0 P b)).edist p.1 p.2 +
          (undir (G0 P b)).edist p.2 q.2 :=
        (SimpleGraph.edist_triangle (v := p.2)).trans
          (add_le_add_left SimpleGraph.edist_triangle _)
    _ ≤ (d1 : ℕ∞) + 1 + d2 := add_le_add (add_le_add e1 h0) hd2
    _ = ((d1 + 1 + d2 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ ((4 ^ i : ℕ) : ℕ∞) := by
        simp only [Nat.zero_add, pow_zero] at hb1 hb2
        exact_mod_cast (by omega)
    _ = 4 ^ i := by push_cast; ring

lemma retained_span (hI : InDom b r) {e : RArc K.n} (he : e ∈ retained b r) :
    ((e.rule = .own ∨ e.rule = .list) → (undir (G0 P b)).edist e.tail e.head ≤ 4 ^ e.lvl) ∧
    ((e.rule = .guard ∨ e.rule = .thr) → (undir (G0 P b)).edist e.tail e.head ≤ 2 * 4 ^ e.lvl) := by
  obtain ⟨i, hi⟩ := Enc8PotEmbed.mem_retained he
  rcases Enc8PotEmbed.mem_retainedAt hi with ⟨v, w, h1, rfl⟩ | ⟨u, v, h1, rfl⟩ |
    ⟨u, v, w, h1, h2, rfl⟩ | ⟨u, x, h1, rfl⟩
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have := edist_le_of_ball ((hI i v).1 w h1)
    rw [SimpleGraph.edist_comm]; exact_mod_cast this
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    exact_mod_cast edist_le_of_ball ((hI i u).2.1 h1)
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    have d1 := edist_le_of_ball ((hI i v).1 w h2)
    have d2 := edist_le_of_ball ((hI i u).2.1 h1)
    calc (undir (G0 P b)).edist w u ≤ (undir (G0 P b)).edist w v + (undir (G0 P b)).edist v u :=
          SimpleGraph.edist_triangle
      _ ≤ ((4 ^ (i : ℕ) : ℕ) : ℕ∞) + ((4 ^ (i : ℕ) : ℕ) : ℕ∞) := by
          rw [SimpleGraph.edist_comm (u := w), SimpleGraph.edist_comm (u := v) (v := u)]
          exact add_le_add d1 d2
      _ = 2 * 4 ^ (i : ℕ) := by push_cast; ring
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    exact_mod_cast edist_le_of_ball ((hI i u).2.2.2.1 x h1)

/-- **`enc:scan-exact` (iii).** -/
theorem scan_iii (K : KeyData) (P : GParams) (hK : K.Good) (hP : P.Pos) (b : ExtBranch K)
    (hb : b ∈ extBranches K P) : ∀ r ∈ recs (P := P) b,
      (∀ i < P.h, (P.t i + 1) * (Vr r (i + 1)).card ≤ (Vr r i).card) ∧
      (∀ i ≤ P.h, (Vr r i).card * P.Pp i ≤ K.n) ∧
      (∀ i : Fin P.h, (retainedAt b r i).card ≤ (2 * P.t i + 2) * (Vr r i).card) ∧
      (∀ i ≤ P.h, ∀ q ∈ Gr r b i, (undir (G0 P b)).edist q.1 q.2 ≤ 4 ^ i) ∧
      (∀ e ∈ retained b r, (e.rule = .own ∨ e.rule = .list) →
        (undir (G0 P b)).edist e.tail e.head ≤ 4 ^ e.lvl) ∧
      (∀ e ∈ retained b r, (e.rule = .guard ∨ e.rule = .thr) →
        (undir (G0 P b)).edist e.tail e.head ≤ 2 * 4 ^ e.lvl) ∧
      (∀ (j0 j j' : ℕ) (v x y : Fin K.n), j ≤ j' → hdFrom r j0 v j = some x →
        hdFrom r j0 v j' = some y →
        3 * (undir (G0 P b)).edist x y ≤ (4 ^ (j0 + j') - 4 ^ (j0 + j) : ℕ)) ∧
      (∀ (j0 j j' : ℕ) (u x y : Fin K.n), j ≤ j' → tlFrom r j0 u j = some x →
        tlFrom r j0 u j' = some y →
        3 * (undir (G0 P b)).edist x y ≤ (2 * (4 ^ (j0 + j') - 4 ^ (j0 + j)) : ℕ)) := by
  intro r hr
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hK0 := hK.2.2.2
  refine ⟨fun i hi => Enc8Retained.card_Vr_succ hD i hi,
    fun i _ => Enc8Retained.card_Vr_mul hD hP.2.1 i,
    fun i => Enc8Retained.card_retainedAt hI hD i,
    fun i _ q hq => Gr_span hb hK0 hI hD i q hq,
    fun e he h => (retained_span hI he).1 h, fun e he h => (retained_span hI he).2 h,
    fun j0 j j' v x y hj hx hy => hd_pair_dist hI j0 j j' v x y hj hx hy,
    fun j0 j j' u x y hj hx hy => tl_pair_dist hI j0 j j' u x y hj hx hy⟩

end Enc8ScanRec

end G

end PaperII.Batch8
