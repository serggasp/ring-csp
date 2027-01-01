/-
`enc:assembly-fixed` (Paper II, Appendix A), the forward direction: assembly data satisfying
(A1)-(A4) form a pointer forest rooted at the hosts, so the sets `out_h` of the hosts partition
the vertices; then `T` is a spanning tree and the candidate agrees with the exterior data.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6AssemblyConds
import PaperII.Proofs.Enc6Exposure3

namespace PaperII.Batch6.AsmForward

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase AsmTree AsmKept AsmCanon AsmConds

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {ℓ0 Be : ℕ} {X : Cand n}
  {A : AsmData n}

/-- The pointer relation `a → b`. -/
def PR (A : AsmData n) (a b : Fin n) : Prop := ∃ k, A.ptr a = some (b, k)

lemma out_of_act {v : Fin n} (h : A.act v = true) : A.out v = A.S v := by
  unfold AsmData.out; rw [if_pos h]

lemma out_of_nact {v : Fin n} (h : A.act v = false) : A.out v = {v} := by
  unfold AsmData.out; simp [h]

lemma mem_R {v w : Fin n} : w ∈ A.R v ↔ PR A w v := by
  unfold AsmData.R PR; simp

section
variable (hC : Conds F T ℓ0 Be X A)
include hC

lemma self_mem_out (v : Fin n) : v ∈ A.out v := by
  unfold AsmData.out; split_ifs
  · exact (hC.1 v).1
  · exact Finset.mem_singleton_self v

lemma act_of_ptr {w v : Fin n} (h : PR A w v) : A.act v = true := by
  by_contra hn
  have hf : A.act v = false := by simpa using hn
  have hw : w ∈ A.R v := mem_R.mpr h
  rw [(hC.2.2.1 v hf).2] at hw; simp at hw

lemma out_ssub {w v : Fin n} (h : PR A w v) : A.out w ⊂ A.out v := by
  have hact := act_of_ptr hC h
  have hw : w ∈ A.R v := mem_R.mpr h
  obtain ⟨-, hvn, hS, -⟩ := hC.2.2.2.1 v hact
  rw [out_of_act hact (A := A), hS]
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w, hw, hx⟩)
  · intro he; exact hvn w hw (by rw [he]; exact Finset.mem_insert_self v _)

lemma reach_of_mem (v : Fin n) : ∀ x ∈ A.out v, Relation.ReflTransGen (PR A) x v := by
  suffices H : ∀ N, ∀ v, (A.out v).card ≤ N → ∀ x ∈ A.out v, Relation.ReflTransGen (PR A) x v by
    exact H _ v le_rfl
  intro N
  induction N with
  | zero =>
    intro v hv
    have := Finset.card_pos.mpr ⟨_, self_mem_out hC v⟩; omega
  | succ N ih =>
    intro v hv x hx
    cases hact : A.act v
    · rw [out_of_nact hact] at hx; rw [Finset.mem_singleton.mp hx]
    · obtain ⟨-, -, hS, -⟩ := hC.2.2.2.1 v hact
      rw [out_of_act hact, hS] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Relation.ReflTransGen.refl
      · obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
        have hk := mem_R.mp hw
        have := Finset.card_lt_card (out_ssub hC hk)
        exact Relation.ReflTransGen.tail (ih w (by omega) x hxw) hk

lemma mem_of_reach {x v : Fin n} (h : Relation.ReflTransGen (PR A) x v) : x ∈ A.out v := by
  induction h with
  | refl => exact self_mem_out hC x
  | tail _ hbc ih => exact (out_ssub hC hbc).1 ih

lemma exists_root (x : Fin n) : ∃ h ∈ X.hosts, Relation.ReflTransGen (PR A) x h := by
  suffices H : ∀ N, ∀ x, n - (A.out x).card ≤ N → ∃ h ∈ X.hosts, Relation.ReflTransGen (PR A) x h
    by exact H _ x le_rfl
  intro N
  induction N with
  | zero =>
    intro x hx
    by_cases hxh : x ∈ X.hosts
    · exact ⟨x, hxh, Relation.ReflTransGen.refl⟩
    · obtain ⟨⟨v, k⟩, hk⟩ := Option.ne_none_iff_exists'.mp ((hC.2.1 x).2 hxh)
      have h1 := Finset.card_lt_card (out_ssub hC ⟨k, hk⟩)
      have h2 : (A.out v).card ≤ n := by
        simpa using Finset.card_le_univ (A.out v)
      omega
  | succ N ih =>
    intro x hx
    by_cases hxh : x ∈ X.hosts
    · exact ⟨x, hxh, Relation.ReflTransGen.refl⟩
    · obtain ⟨⟨v, k⟩, hk⟩ := Option.ne_none_iff_exists'.mp ((hC.2.1 x).2 hxh)
      have h1 := Finset.card_lt_card (out_ssub hC ⟨k, hk⟩)
      have h2 : (A.out v).card ≤ n := by
        simpa using Finset.card_le_univ (A.out v)
      obtain ⟨h, hh, hr⟩ := ih v (by omega)
      exact ⟨h, hh, Relation.ReflTransGen.head ⟨k, hk⟩ hr⟩

omit hC in
lemma PR_func {a b c : Fin n} (h1 : PR A a b) (h2 : PR A a c) : b = c := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨k', hk'⟩ := h2
  rw [hk] at hk'; simp only [Option.some.injEq, Prod.mk.injEq] at hk'; exact hk'.1

lemma no_PR_host {h b : Fin n} (hh : h ∈ X.hosts) : ¬ PR A h b := by
  rintro ⟨k, hk⟩; rw [((hC.2.1 h).1 hh).1] at hk; cases hk

lemma root_unique {x h h' : Fin n} (hh : h ∈ X.hosts) (hh' : h' ∈ X.hosts)
    (r1 : Relation.ReflTransGen (PR A) x h) (r2 : Relation.ReflTransGen (PR A) x h') : h = h' := by
  revert r2
  induction r1 using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro r2
    rcases Relation.ReflTransGen.cases_head r2 with he | ⟨c, hc, _⟩
    · exact he
    · exact absurd hc (no_PR_host hC hh)
  | head hab _ ih =>
    intro r2
    rcases Relation.ReflTransGen.cases_head r2 with he | ⟨c, hc, hr⟩
    · subst he; exact absurd hab (no_PR_host hC hh')
    · exact ih (PR_func hab hc ▸ hr)

/-- The sets `out_h` of the hosts partition the vertices. -/
lemma part (v : Fin n) : ∃! h, h ∈ X.hosts ∧ v ∈ A.out h := by
  obtain ⟨h, hh, hr⟩ := exists_root hC v
  refine ⟨h, ⟨hh, mem_of_reach hC hr⟩, fun h' ⟨hh', hv'⟩ => ?_⟩
  exact (root_unique hC hh hh' hr (reach_of_mem hC h' v hv')).symm

end

section
variable (hC : Conds F T ℓ0 Be X A)
include hC

lemma reach_in_out {h a b : Fin n} (hh : h ∈ X.hosts) (ha : a ∈ A.out h) (hb : b ∈ A.out h) :
    T.Reachable a b :=
  ((hC.2.2.2.2.1 h hh).2.2.1 a ha b hb).mono (restr_le T _)

lemma quot_step {h h' : Fin n} (hh : h ∈ X.hosts) (hh' : h' ∈ X.hosts) (hq : X.quot.Adj h h') :
    ∃ x ∈ A.out h, ∃ y ∈ A.out h', T.Adj x y := by
  unfold Cand.quot at hq
  rw [SimpleGraph.fromRel_adj] at hq
  rcases hq.2 with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
  · obtain ⟨hadj, hu, -, -⟩ := (hC.2.2.2.2.2 h hh e he).1 h1
    obtain ⟨-, hv, -, -⟩ := (hC.2.2.2.2.2 h' hh' e he).2 h2
    exact ⟨e.u, hu, e.v, hv, hadj⟩
  · obtain ⟨hadj, hu, -, -⟩ := (hC.2.2.2.2.2 h' hh' e he).1 h1
    obtain ⟨-, hv, -, -⟩ := (hC.2.2.2.2.2 h hh e he).2 h2
    exact ⟨e.v, hv, e.u, hu, hadj.symm⟩

lemma T_connected (hE1 : X.E1) : T.Connected := by
  obtain ⟨h0, _⟩ := hE1.1
  have : Nonempty (Fin n) := ⟨h0⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨ha, ⟨hha, haa⟩, -⟩ := part hC a
  obtain ⟨hb, ⟨hhb, hbb⟩, -⟩ := part hC b
  obtain ⟨p⟩ := hE1.2.2.1 ha hha hb hhb
  suffices H : ∀ h h' (p : (restr X.quot X.hosts).Walk h h'), h ∈ X.hosts →
      ∀ x ∈ A.out h, ∀ y ∈ A.out h', T.Reachable x y from H _ _ p hha a haa b hbb
  intro h h' p
  induction p with
  | nil => intro hh x hx y hy; exact reach_in_out hC hh hx hy
  | cons hadj p ih =>
    intro hh x hx y hy
    rw [restr_adj] at hadj
    obtain ⟨hq, -, hh1⟩ := hadj
    obtain ⟨x', hx', y', hy', hxy⟩ := quot_step hC hh hh1 hq
    exact (reach_in_out hC hh hx hx').trans (hxy.reachable.trans (ih hh1 y' hy' y hy))

lemma ePairs_out {h : Fin n} (_hh : h ∈ X.hosts) :
    (ePairs T (A.out h)).card + 1 = (A.out h).card := by
  cases hact : A.act h
  · rw [out_of_nact hact]
    have : ePairs T {h} = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp
      simp only [Finset.mem_product, Finset.mem_singleton] at hp
      rw [hp.1, hp.2]; simp
    simp [this]
  · rw [out_of_act hact]; exact (hC.2.2.2.1 h hact).2.2.2.1.2

lemma out_disj {h h' : Fin n} (hh : h ∈ X.hosts) (hh' : h' ∈ X.hosts) (hne : h ≠ h') :
    Disjoint (A.out h) (A.out h') :=
  Finset.disjoint_left.mpr fun {v} hv hv' => hne ((part hC v).unique ⟨hh, hv⟩ ⟨hh', hv'⟩)

lemma edges_le (hE1 : X.E1) (hcuts : ∀ e ∈ X.cuts, e.u < e.v) :
    (ePairs T Finset.univ).card + 1 ≤ n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := ePairs T Finset.univ)
    (fun p => ∃ h ∈ X.hosts, p.1 ∈ A.out h ∧ p.2 ∈ A.out h)
  have hin : (ePairs T Finset.univ).filter (fun p => ∃ h ∈ X.hosts, p.1 ∈ A.out h ∧ p.2 ∈ A.out h) ⊆
      X.hosts.biUnion (fun h => ePairs T (A.out h)) := by
    intro p hp
    simp only [ePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    simp only [ePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    obtain ⟨hp1, h, hh, h1, h2⟩ := hp
    exact ⟨h, hh, ⟨h1, h2⟩, hp1⟩
  have hin' := (Finset.card_le_card hin).trans Finset.card_biUnion_le
  have hsum : ∑ h ∈ X.hosts, ((ePairs T (A.out h)).card + 1) = ∑ h ∈ X.hosts, (A.out h).card :=
    Finset.sum_congr rfl (fun h hh => ePairs_out hC hh)
  have hcov : ∑ h ∈ X.hosts, (A.out h).card = n := by
    rw [← Finset.card_biUnion (fun h hh h' hh' hne => out_disj hC hh hh' hne)]
    have : X.hosts.biUnion A.out = Finset.univ := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨h, ⟨hh, hv⟩, -⟩ := part hC v; exact ⟨h, hh, hv⟩
    rw [this]; simp
  have hcr : (ePairs T Finset.univ).filter (fun p => ¬ ∃ h ∈ X.hosts, p.1 ∈ A.out h ∧ p.2 ∈ A.out h) ⊆
      X.cuts.image (fun e => (e.u, e.v)) := by
    intro p hp
    simp only [ePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hlt, hadj⟩, hn⟩ := hp
    obtain ⟨h, ⟨hh, ha⟩, -⟩ := part hC p.1
    have hb : p.2 ∉ A.out h := fun hb => hn ⟨h, hh, ha, hb⟩
    obtain ⟨e, he, -, hor⟩ := ((hC.2.2.2.2.1 h hh).2.2.2 p.1 p.2).mp ⟨hadj, ha, hb⟩
    rcases hor with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Finset.mem_image.mpr ⟨e, he, by rw [h1, h2]⟩
    · exfalso; have := hcuts e he; rw [h1, h2] at this; exact lt_asymm hlt this
  have hcr' := (Finset.card_le_card hcr).trans Finset.card_image_le
  have hE := hE1.2.2.2
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  omega

theorem T_tree (hE1 : X.E1) (hcuts : ∀ e ∈ X.cuts, e.u < e.v) : T.IsTree := by
  have hc := T_connected hC hE1
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc, ?_⟩
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  have h2 := edges_le hC hE1 hcuts
  rw [ePairs_univ_card] at h2
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h1 ⊢
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1 ⊢
  omega

lemma pH_eq' {v h : Fin n} (hh : h ∈ X.hosts) (hv : v ∈ A.out h) :
    partHost X.hosts A.out v = h := by
  have hex : ∃ h ∈ X.hosts, v ∈ A.out h := ⟨h, hh, hv⟩
  unfold partHost; rw [dif_pos hex]
  exact (part hC v).unique hex.choose_spec ⟨hh, hv⟩

lemma cuts_eq (hE1 : X.E1) (hcuts : ∀ e ∈ X.cuts, e.u < e.v) :
    X.cuts = cutsOfParts F T X.hosts A.out := by
  ext e
  unfold cutsOfParts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro he
    obtain ⟨hu, hv⟩ := hE1.2.1 e he
    obtain ⟨hadj, hu1, hu2, hpr⟩ := (hC.2.2.2.2.2 e.hu hu e he).1 rfl
    obtain ⟨-, hv1, -, -⟩ := (hC.2.2.2.2.2 e.hv hv e he).2 rfl
    have p1 := pH_eq' hC hu hu1
    have p2 := pH_eq' hC hv hv1
    refine ⟨(e.u, e.v), ⟨hcuts e he, hadj, ?_⟩, ?_⟩
    · rw [p1, p2]; intro heq; exact hu2 (by rw [heq]; exact hv1)
    · simp only
      rw [p1, p2, ← hpr]
  · rintro ⟨⟨a, b⟩, ⟨hab, hadj, hne⟩, rfl⟩
    obtain ⟨h, ⟨hh, ha⟩, -⟩ := part hC a
    have pa := pH_eq' hC hh ha
    have hb : b ∉ A.out h := fun hb => hne (by simp only; rw [pa, pH_eq' hC hh hb])
    obtain ⟨e, he, hpr, hor⟩ := ((hC.2.2.2.2.1 h hh).2.2.2 a b).mp ⟨hadj, ha, hb⟩
    rcases hor with ⟨heu, hev, hhu⟩ | ⟨heu, hev, -⟩
    · obtain ⟨-, hv⟩ := hE1.2.1 e he
      obtain ⟨-, hv1, -, -⟩ := (hC.2.2.2.2.2 e.hv hv e he).2 rfl
      rw [hev] at hv1
      have pb := pH_eq' hC hv hv1
      simp only
      rw [pa, pb]
      obtain ⟨pr, u, v, hu', hv'⟩ := e
      simp only at heu hev hhu hpr pb ⊢
      subst heu hev hhu hpr
      exact he
    · exfalso; have := hcuts e he; rw [heu, hev] at this; exact lt_asymm hab this

theorem setting (hpos : ∀ v, 0 < F.mass v) (hE1 : X.E1) (hcuts : ∀ e ∈ X.cuts, e.u < e.v) :
    ExpoClaim.Setting F T X A.out where
  h0 := ⟨T_tree hC hE1 hcuts, hpos⟩
  part := part hC
  sub h hh := ⟨⟨h, self_mem_out hC h⟩, (hC.2.2.2.2.1 h hh).2.2.1⟩
  mass h hh := (hC.2.2.2.2.1 h hh).1
  lc h hh := by
    cases hact : A.act h
    · rw [out_of_nact hact]; exact lc_singleton F T h
    · rw [out_of_act hact]; exact (hC.2.2.2.1 h hact).2.2.2.2.1
  cuts := cuts_eq hC hE1 hcuts

/-- **The forward direction.** -/
theorem forward (hpos : ∀ v, 0 < F.mass v) (hE1 : X.E1) (hE2 : X.E2 Be)
    (hcuts : ∀ e ∈ X.cuts, e.u < e.v) :
    T.IsTree ∧ X.AgreeCore (extData F T Be 0) ∧ ∀ h ∈ X.hosts, A.out h = pieceOf F T Be h := by
  have hs := setting hC hpos hE1 hcuts
  have hexp : ∀ h ∈ X.hosts, X.exposed h = true → (A.out h).card = 1 := fun h hh he => by
    rw [(hC.2.2.2.2.1 h hh).2.1 he]; simp
  obtain ⟨hp, hag⟩ := Exposure3.realise hs hE2 hexp 0
  exact ⟨hs.h0.tree, hag, fun h hh => (pieceOf_eq hs.h0 (hp h hh).1 (self_mem_out hC h)).symm⟩

end

end PaperII.Batch6.AsmForward
