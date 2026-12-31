import PaperII.Proofs.Enc7TreeX

/-! `enc:tree-part`: the compressed tree, statuses, local free count and names computed at a host
from its stored records are those of the exposure of `(𝔣, T)`. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

section General

variable {n : ℕ}

lemma adj_iff_of_restr {G G' : SimpleGraph (Fin n)} {P : Finset (Fin n)} (h : restr G P = restr G' P)
    {u v : Fin n} (hu : u ∈ P) (hv : v ∈ P) : G.Adj u v ↔ G'.Adj u v := by
  have := congrArg (fun G => G.Adj u v) h
  simp only [restr_adj, hu, hv, and_true, eq_iff_iff] at this
  exact this

end General

variable {x : RedInput} {C : ℕ}

lemma compTreeLoc_congr {Fr Fr' : Frame (nV x)} {G G' : SimpleGraph (Fin (nV x))}
    {P Tm : Finset (Fin (nV x))} (h : restr G P = restr G' P)
    (hp : ∀ u ∈ P, ∀ v ∈ P, G.Adj u v → Fr.prio s(u, v) = Fr'.prio s(u, v)) (hh : Fin (nV x)) :
    compTreeLoc Fr G P Tm hh = compTreeLoc Fr' G' P Tm hh := by
  have key : ∀ st : Finset (Fin (nV x)), st ⊆ P →
      st.filter (fun v => (st.filter (G.Adj v)).card = 3) =
        st.filter (fun v => (st.filter (G'.Adj v)).card = 3) := by
    intro st hst
    apply Finset.filter_congr
    intro v hv
    rw [Finset.filter_congr (fun w hw => adj_iff_of_restr h (hst hv) (hst hw))]
  unfold compTreeLoc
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
    exact hp a he'.2.1 b he'.2.2 ((adj_iff_of_restr h he'.2.1 he'.2.2).2 he'.1)
  · rfl

lemma compTreeLoc_eq_ext {F : Frame (nV x)} {T : SimpleGraph (Fin (nV x))} (hh : H0 F T)
    (Be D : ℕ) {h : Fin (nV x)} (hhost : hostOf F T Be h = h) :
    compTreeLoc F T (pieceOf F T Be h) (terminalsOf F T Be (pieceOf F T Be h)) h =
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
  -- the label of a compressed edge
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
  have hloc : compTreeLoc F T P (terminalsOf F T Be P) h =
      ((compVerts F T Be P ×ˢ compVerts F T Be P).filter fun uv => uv.1 < uv.2 ∧
        ∃ p : (restr T P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length ∧
          ∀ z ∈ p.support, z ≠ uv.1 → z ≠ uv.2 → z ∉ compVerts F T Be P).image fun uv =>
        (⟨h, uv.1, uv.2, if hp : ∃ p : (restr T P).Walk uv.1 uv.2, p.IsPath ∧ 0 < p.length then
          ((hp.choose.edges.map F.prio).min?).getD (toLex (0, 0)) else toLex (0, 0)⟩ :
          CompRec (nV x)) := rfl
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

end PaperII.Batch7.Proofs.TreePart
