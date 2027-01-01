import PaperII.Proofs.Enc8BijGMainX01
import PaperII.Proofs.Enc7TreeComp

/-! `enc:bijection` (Part G), vertex part: **the compressed tree computed locally, on any `Fin n`
and along an order embedding.** `compTreeLocN` depends on the graph only through its restriction
and on the priorities only on the edges of the piece (`compTreeLocN_congr`); for the piece of a host
of the exposure with its terminals it is the set of compressed edges of the exterior data at that
host (`compTreeLocN_eq_ext`, as `compTreeLoc_eq_ext` of Part F); and it is transported along an
order embedding `e` for an acyclic piece and priorities agreeing on its edges (`compTreeLocN_gm`):
walks of the image graph between image vertices are the images of walks (`path_gm_iff`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG.Tr

open Finset PaperII.Batch6 PaperII.Batch6.Expo PaperII.Batch6.ExpoBase PaperII.Batch6.CentroidsProof

open Classical

noncomputable section

section Generic

variable {n : ℕ}

lemma adj_iff_of_restr' {G G' : SimpleGraph (Fin n)} {P : Finset (Fin n)} (h : restr G P = restr G' P)
    {u v : Fin n} (hu : u ∈ P) (hv : v ∈ P) : G.Adj u v ↔ G'.Adj u v := by
  have := congrArg (fun G => G.Adj u v) h
  simp only [restr_adj, hu, hv, and_true, eq_iff_iff] at this
  exact this

lemma compTreeLocN_congr {Fr Fr' : Frame n} {G G' : SimpleGraph (Fin n)}
    {P Tm : Finset (Fin n)} (h : restr G P = restr G' P)
    (hp : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → Fr.prio s(u, v) = Fr'.prio s(u, v)) (hh : Fin n) :
    compTreeLocN Fr G P Tm hh = compTreeLocN Fr' G' P Tm hh := by
  have key : ∀ st : Finset (Fin n), st ⊆ P →
      st.filter (fun v => (st.filter (G.Adj v)).card = 3) =
        st.filter (fun v => (st.filter (G'.Adj v)).card = 3) := by
    intro st hst
    apply Finset.filter_congr
    intro v hv
    rw [Finset.filter_congr (fun w hw => adj_iff_of_restr' h (hst hv) (hst hw))]
  unfold compTreeLocN
  simp only []
  rw [h, key _ (Finset.filter_subset _ _)]
  congr 1
  funext uv
  congr 1
  split_ifs with hq
  · congr 2
    apply List.map_congr_left
    intro e he
    have he' := SimpleGraph.Walk.edges_subset_edgeSet _ he
    induction e using Sym2.ind with
    | _ a b =>
    rw [SimpleGraph.mem_edgeSet, restr_adj] at he'
    exact hp a he'.2.1 b he'.2.2 ((adj_iff_of_restr' h he'.2.1 he'.2.2).2 he'.1)
  · rfl

lemma restr_restr' (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : restr (restr G P) P = restr G P := by
  ext u v; simp only [restr_adj]; tauto

lemma compTreeLocN_restr (Fr : Frame n) (G : SimpleGraph (Fin n)) (P Tm : Finset (Fin n)) (hh : Fin n) :
    compTreeLocN Fr (restr G P) P Tm hh = compTreeLocN Fr G P Tm hh :=
  compTreeLocN_congr (restr_restr' G P) (fun _ _ _ _ _ => rfl) hh

lemma compTreeLocN_eq_ext {F : Frame n} {T : SimpleGraph (Fin n)} (hh : H0 F T)
    (Be D : ℕ) {h : Fin n} (hhost : hostOf F T Be h = h) :
    compTreeLocN F T (pieceOf F T Be h) (terminalsOf F T Be (pieceOf F T Be h)) h =
      (extData F T Be D).comps.filter (fun cr => cr.host = h) := by
  set P := pieceOf F T Be h with hPdef
  have hmemP : ∀ t, t ∈ P ↔ hostOf F T Be t = h := by
    intro t
    constructor
    · exact Exposure2.hostOf_of_mem hh hhost
    · intro ht
      rw [hPdef, ← ht, Exposure2.pieceOf_hostOf hh t]
      exact (pieceOf_spec hh _ t).2
  have hac : (restr T P).IsAcyclic := hh.tree.isAcyclic.anti (restr_le T P)
  have hlab : ∀ u v ℓ, CompEdge F T Be P u v ℓ →
      (if hp : ∃ p : (restr T P).Walk u v, p.IsPath ∧ 0 < p.length then
        ((hp.choose.edges.map F.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)) =
        compLabel F T Be P u v := by
    intro u v ℓ hce
    rw [Exposure6.compLabel_spec hh hce]
    obtain ⟨-, -, p, hp, hlen, -, hmin⟩ := hce
    have hex : ∃ p : (restr T P).Walk u v, p.IsPath ∧ 0 < p.length := ⟨p, hp, hlen⟩
    rw [dif_pos hex]
    have := (hac.subsingleton_path u v).elim ⟨hex.choose, hex.choose_spec.1⟩ ⟨p, hp⟩
    have hpp : hex.choose = p := congrArg Subtype.val this
    rw [hpp, hmin]; rfl
  have hloc : compTreeLocN F T P (terminalsOf F T Be P) h =
      ((compVerts F T Be P ×ˢ compVerts F T Be P).filter fun uv => uv.1 < uv.2 ∧
        ∃ p : (restr T P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length ∧
          ∀ z ∈ p.support, z ≠ uv.1 → z ≠ uv.2 → z ∉ compVerts F T Be P).image fun uv =>
        (⟨h, uv.1, uv.2, if hp : ∃ p : (restr T P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length then
          ((hp.choose.edges.map F.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)⟩ :
          CompRec n) := rfl
  rw [hloc]
  ext cr
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, extData, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, hlt, p, hp, hlen, hin⟩, rfl⟩
    have hne : (p.edges.map F.prio) ≠ [] := by
      simp only [ne_eq, List.map_eq_nil_iff]
      intro he
      have h2 : p.edges.length = p.length := SimpleGraph.Walk.length_edges p
      rw [he] at h2
      simp only [List.length_nil] at h2
      omega
    obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.1 (List.isSome_min?_of_ne_nil hne)
    have hce : CompEdge F T Be P u v ℓ := ⟨hu, hv, p, hp, hlen, hin, hℓ⟩
    have huP := Exposure6.compEdge_mem hce
    have hpu : pieceOf F T Be u = P := by
      rw [hPdef, Exposure2.pieceOf_eq_iff_host hh, hhost]; exact (hmemP u).1 huP
    refine ⟨⟨u, v, ⟨hlt, ℓ, hpu ▸ hce⟩, ?_⟩, rfl⟩
    rw [hpu, (hmemP u).1 huP, hlab u v ℓ hce]
  · rintro ⟨⟨u, v, ⟨hlt, ℓ, hce⟩, rfl⟩, hhu⟩
    simp only at hhu
    have huP : u ∈ P := (hmemP u).2 hhu
    have hpu : pieceOf F T Be u = P := by
      rw [hPdef, Exposure2.pieceOf_eq_iff_host hh, hhost]; exact hhu
    rw [hpu] at hce ⊢
    obtain ⟨hu, hv, p, hp, hlen, hin, hmin⟩ := hce
    refine ⟨u, v, ⟨⟨hu, hv⟩, hlt, p, hp, hlen, hin⟩, ?_⟩
    rw [hhu, hlab u v ℓ ⟨hu, hv, p, hp, hlen, hin, hmin⟩]

end Generic

/-! ### Walks along an order embedding -/

variable {m n : ℕ} {e : Fin m ↪o Fin n}

/-- A walk of the image graph from an image vertex is the image of a walk. -/
lemma walk_gm_lift {H : SimpleGraph (Fin m)} {u v : Fin n} (p : (gm e H).Walk u v) :
    ∀ a, e a = u → ∃ c, e c = v ∧ ∃ q : H.Walk a c, q.support.map e = p.support ∧
      q.edges.map (Sym2.map e) = p.edges := by
  induction p with
  | nil => intro a ha; exact ⟨a, ha, SimpleGraph.Walk.nil, by simp [ha], by simp⟩
  | cons h p ih =>
    intro a ha
    subst ha
    obtain ⟨a', c', hac, ha', hc'⟩ := gm_adj_range h
    have := e.injective ha'; subst this
    subst hc'
    obtain ⟨c, hc, q, hs, he⟩ := ih c' rfl
    refine ⟨c, hc, SimpleGraph.Walk.cons hac q, ?_, ?_⟩
    · simp [hs]
    · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, he]
      rfl

lemma walk_gm_map {H : SimpleGraph (Fin m)} {a c : Fin m} (q : H.Walk a c) :
    ∃ p : (gm e H).Walk (e a) (e c), q.support.map e = p.support ∧
      q.edges.map (Sym2.map e) = p.edges := by
  induction q with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
  | cons h q ih =>
    obtain ⟨p, hs, he⟩ := ih
    refine ⟨SimpleGraph.Walk.cons (gm_adj.2 h) p, ?_, ?_⟩
    · simp [hs]
    · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, he]
      rfl

lemma isPath_iff_support {G : SimpleGraph (Fin n)} {u v : Fin n} {H : SimpleGraph (Fin m)} {a c : Fin m}
    (p : G.Walk u v) (q : H.Walk a c) (hs : q.support.map e = p.support) : p.IsPath ↔ q.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.isPath_def, ← hs]
  exact List.nodup_map_iff e.injective

lemma length_of_support {G : SimpleGraph (Fin n)} {u v : Fin n} {H : SimpleGraph (Fin m)} {a c : Fin m}
    (p : G.Walk u v) (q : H.Walk a c) (hs : q.support.map e = p.support) : p.length = q.length := by
  have h1 := SimpleGraph.Walk.length_support p
  have h2 := SimpleGraph.Walk.length_support q
  have := congrArg List.length hs
  rw [List.length_map] at this
  omega

/-- **Paths of the image graph between image vertices are the images of paths.** -/
lemma path_gm_iff (H : SimpleGraph (Fin m)) (a c : Fin m) (Q : List (Fin n) → ℕ → Prop) :
    (∃ p : (gm e H).Walk (e a) (e c), p.IsPath ∧ Q p.support p.length) ↔
      ∃ q : H.Walk a c, q.IsPath ∧ Q (q.support.map e) q.length := by
  constructor
  · rintro ⟨p, hp, hQ⟩
    obtain ⟨c', hc', q, hs, -⟩ := walk_gm_lift p a rfl
    have := (e.injective hc').symm; subst this
    refine ⟨q, (isPath_iff_support p q hs).1 hp, ?_⟩
    rw [hs, ← length_of_support p q hs]; exact hQ
  · rintro ⟨q, hq, hQ⟩
    obtain ⟨p, hs, -⟩ := walk_gm_map (e := e) q
    refine ⟨p, (isPath_iff_support p q hs).2 hq, ?_⟩
    rw [← hs, length_of_support p q hs]; exact hQ

/-- The label of `compTreeLocN` along the embedding, for an acyclic graph and priorities agreeing
on its edges. -/
lemma label_gm {H : SimpleGraph (Fin m)} (hac : H.IsAcyclic) {Fr : Frame m} {Fr' : Frame n}
    (hp : ∀ a c, H.Adj a c → Fr'.prio s(e a, e c) = Fr.prio s(a, c)) (a c : Fin m) :
    (if hq : ∃ p : (gm e H).Walk (e a) (e c), p.IsPath ∧ 0 < p.length then
        ((hq.choose.edges.map Fr'.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)) =
      (if hq : ∃ p : H.Walk a c, p.IsPath ∧ 0 < p.length then
        ((hq.choose.edges.map Fr.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)) := by
  have hiff := path_gm_iff (e := e) H a c (fun _ l => 0 < l)
  by_cases hq : ∃ p : H.Walk a c, p.IsPath ∧ 0 < p.length
  · have hq' : ∃ p : (gm e H).Walk (e a) (e c), p.IsPath ∧ 0 < p.length := hiff.2 hq
    rw [dif_pos hq, dif_pos hq']
    set p := hq'.choose with hpdef
    have hpP := hq'.choose_spec.1
    obtain ⟨c', hc', q, hs, he⟩ := walk_gm_lift p a rfl
    have := (e.injective hc').symm; subst this
    have hqP : q.IsPath := (isPath_iff_support p q hs).1 hpP
    have hqq : q = hq.choose :=
      congrArg Subtype.val ((hac.subsingleton_path a c).elim ⟨q, hqP⟩ ⟨hq.choose, hq.choose_spec.1⟩)
    rw [← he, ← hqq, List.map_map]
    congr 2
    apply List.map_congr_left
    intro z hz
    have hz' := SimpleGraph.Walk.edges_subset_edgeSet _ hz
    induction z using Sym2.ind with
    | _ u v =>
    exact hp u v hz'
  · have hq' : ¬ ∃ p : (gm e H).Walk (e a) (e c), p.IsPath ∧ 0 < p.length := fun h => hq (hiff.1 h)
    rw [dif_neg hq, dif_neg hq']

lemma map_compMap_image {α : Type*} (s : Finset α) (f : α → CompRec m) :
    (s.image f).map ⟨compMap e, compMap_inj e⟩ = s.image (compMap e ∘ f) := by
  rw [Finset.map_eq_image, Finset.image_image]; rfl

/-- **`compTreeLocN` along an order embedding**: for `G` with `G[P]` acyclic and priorities of `Fr'`
on the images of the edges of `G[P]` those of `Fr`, the local compressed tree of the image is the
image of the local compressed tree. -/
theorem compTreeLocN_gm {Fr : Frame m} {Fr' : Frame n} {G : SimpleGraph (Fin m)}
    {G' : SimpleGraph (Fin n)} {P Tm : Finset (Fin m)} (hG' : restr G' (sm e P) = gm e (restr G P))
    (hac : (restr G P).IsAcyclic)
    (hp : ∀ a c, (restr G P).Adj a c → Fr'.prio s(e a, e c) = Fr.prio s(a, c)) (hh : Fin m) :
    compTreeLocN Fr' G' (sm e P) (sm e Tm) (e hh) =
      (compTreeLocN Fr G P Tm hh).map ⟨compMap e, compMap_inj e⟩ := by
  -- walks in the restriction of the image graph
  have hR : restr G' (sm e P) = gm e (restr G P) := hG'
  have hadjG : ∀ a ∈ P, ∀ c ∈ P, G'.Adj (e a) (e c) ↔ G.Adj a c := by
    intro a ha c hc
    have h1 : (restr G' (sm e P)).Adj (e a) (e c) ↔ G'.Adj (e a) (e c) := by
      rw [restr_adj]; simp [mem_sm.2 ha, mem_sm.2 hc]
    rw [← h1, hG', gm_adj, restr_adj]
    simp [ha, hc]
  set st := P.filter fun v => ∃ t ∈ Tm, ∃ t' ∈ Tm, ∃ p : (restr G P).Walk t t',
    p.IsPath ∧ v ∈ p.support with hst
  set cv := Tm ∪ st.filter fun v => (st.filter (G.Adj v)).card = 3 with hcv
  have hstP : st ⊆ P := Finset.filter_subset _ _
  have hst' : ((sm e P).filter fun v => ∃ t ∈ sm e Tm, ∃ t' ∈ sm e Tm,
      ∃ p : (restr G' (sm e P)).Walk t t', p.IsPath ∧ v ∈ p.support) = sm e st := by
    rw [hR]
    ext z
    simp only [Finset.mem_filter, mem_sm', hst]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, t0, ⟨t, ht, rfl⟩, t1, ⟨t', ht', rfl⟩, hw⟩
      obtain ⟨q, hq, hQ⟩ := (path_gm_iff (e := e) (restr G P) t t' (fun s _ => e a ∈ s)).1 hw
      rw [List.mem_map] at hQ
      obtain ⟨a', ha', hae⟩ := hQ
      have := e.injective hae; subst this
      exact ⟨a', ⟨ha, t, ht, t', ht', q, hq, ha'⟩, rfl⟩
    · rintro ⟨a, ⟨ha, t, ht, t', ht', q, hq, ha'⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, e t, ⟨t, ht, rfl⟩, e t', ⟨t', ht', rfl⟩, ?_⟩
      exact (path_gm_iff (e := e) (restr G P) t t' (fun s _ => e a ∈ s)).2
        ⟨q, hq, List.mem_map.2 ⟨a, ha', rfl⟩⟩
  have hcv' : (sm e Tm ∪ (sm e st).filter fun v => ((sm e st).filter (G'.Adj v)).card = 3) =
      sm e cv := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, mem_sm', hcv]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨⟨a, ha, rfl⟩, hcard⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · refine ⟨a, Or.inr ⟨ha, ?_⟩, rfl⟩
        rw [← hcard]
        have : (sm e st).filter (G'.Adj (e a)) = sm e (st.filter (G.Adj a)) := by
          ext w; simp only [Finset.mem_filter, mem_sm']
          constructor
          · rintro ⟨⟨c, hc, rfl⟩, hadj⟩; exact ⟨c, ⟨hc, (hadjG a (hstP ha) c (hstP hc)).1 hadj⟩, rfl⟩
          · rintro ⟨c, ⟨hc, hadj⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, (hadjG a (hstP ha) c (hstP hc)).2 hadj⟩
        rw [this, card_sm]
    · rintro ⟨a, ha | ⟨ha, hcard⟩, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · refine Or.inr ⟨⟨a, ha, rfl⟩, ?_⟩
        rw [← hcard]
        have : (sm e st).filter (G'.Adj (e a)) = sm e (st.filter (G.Adj a)) := by
          ext w; simp only [Finset.mem_filter, mem_sm']
          constructor
          · rintro ⟨⟨c, hc, rfl⟩, hadj⟩; exact ⟨c, ⟨hc, (hadjG a (hstP ha) c (hstP hc)).1 hadj⟩, rfl⟩
          · rintro ⟨c, ⟨hc, hadj⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, (hadjG a (hstP ha) c (hstP hc)).2 hadj⟩
        rw [this, card_sm]
  have hloc : compTreeLocN Fr' G' (sm e P) (sm e Tm) (e hh) =
      ((sm e cv ×ˢ sm e cv).filter fun uv => uv.1 < uv.2 ∧
        ∃ p : (gm e (restr G P)).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length ∧
          ∀ z ∈ p.support, z ≠ uv.1 → z ≠ uv.2 → z ∉ sm e cv).image fun uv =>
        (⟨e hh, uv.1, uv.2, if hp : ∃ p : (gm e (restr G P)).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length then
          ((hp.choose.edges.map Fr'.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)⟩ :
          CompRec n) := by
    unfold compTreeLocN
    simp only []
    rw [hst']
    rw [hcv']
    rw [hR]
  have hloc0 : compTreeLocN Fr G P Tm hh =
      ((cv ×ˢ cv).filter fun uv => uv.1 < uv.2 ∧
        ∃ p : (restr G P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length ∧
          ∀ z ∈ p.support, z ≠ uv.1 → z ≠ uv.2 → z ∉ cv).image fun uv =>
        (⟨hh, uv.1, uv.2, if hp : ∃ p : (restr G P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length then
          ((hp.choose.edges.map Fr.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)⟩ :
          CompRec m) := rfl
  rw [hloc, hloc0, map_compMap_image]
  ext cr
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists, mem_sm',
    Function.comp]
  constructor
  · rintro ⟨u, v, ⟨⟨⟨a, ha, rfl⟩, ⟨c, hc, rfl⟩⟩, hlt, hw⟩, rfl⟩
    obtain ⟨q, hq, hlen, hin⟩ := (path_gm_iff (e := e) (restr G P) a c
      (fun s l => 0 < l ∧ ∀ z ∈ s, z ≠ e a → z ≠ e c → z ∉ sm e cv)).1
      (by obtain ⟨p, h1, h2, h3⟩ := hw; exact ⟨p, h1, h2, fun z hz k1 k2 hm => h3 z hz k1 k2 (mem_sm'.1 hm)⟩)
    refine ⟨a, c, ⟨⟨ha, hc⟩, e.lt_iff_lt.1 hlt, q, hq, hlen, fun w hw' h1 h2 hwc => ?_⟩, ?_⟩
    · exact hin (e w) (List.mem_map.2 ⟨w, hw', rfl⟩) (fun h => h1 (e.injective h))
        (fun h => h2 (e.injective h)) (mem_sm.2 hwc)
    · simp only [compMap]
      rw [label_gm hac hp a c]
  · rintro ⟨a, c, ⟨⟨ha, hc⟩, hlt, q, hq, hlen, hin⟩, rfl⟩
    refine ⟨e a, e c, ⟨⟨⟨a, ha, rfl⟩, ⟨c, hc, rfl⟩⟩, e.lt_iff_lt.2 hlt, ?_⟩, ?_⟩
    · obtain ⟨p, h1, h2, h3⟩ := (path_gm_iff (e := e) (restr G P) a c
        (fun s l => 0 < l ∧ ∀ z ∈ s, z ≠ e a → z ≠ e c → z ∉ sm e cv)).2
        ⟨q, hq, hlen, fun z hz h1 h2 hzc => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
          obtain ⟨w', hw', hww⟩ := mem_sm'.1 hzc
          have := (e.injective hww).symm; subst this
          exact hin w hw (fun h => h1 (h ▸ rfl)) (fun h => h2 (h ▸ rfl)) hw'⟩
      exact ⟨p, h1, h2, fun z hz k1 k2 hm => h3 z hz k1 k2 (mem_sm'.2 hm)⟩
    · simp only [compMap]
      rw [label_gm hac hp a c]

end

end PaperII.Batch8.G.BijG.Tr

#print axioms PaperII.Batch8.G.BijG.Tr.compTreeLocN_eq_ext
#print axioms PaperII.Batch8.G.BijG.Tr.compTreeLocN_gm
