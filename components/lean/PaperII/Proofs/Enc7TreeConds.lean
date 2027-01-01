import PaperII.Proofs.Enc7TreeSound

/-! `enc:tree-part` (i): under (C5)-(C7), the assembly data of the computed fields satisfy
(A1)-(A4) of `enc:assembly-fixed` for the tree and frame of the primary fields. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof

open Classical

variable {x : RedInput} {C : ℕ}

lemma Be_pos' : 0 < Be x := by unfold Be; rw [ellR_eq]; have := LL_pos (x := x); positivity

lemma massOf_frame (𝔣 : Fields x C) (S : Finset (Fin (nV x))) : (frame 𝔣).massOf S = S.card := by
  simp [Frame.massOf, frame]

lemma frame_prio_ends (𝔣 : Fields x C) {e : Fin (M1 x)} {a b : Fin (nV x)}
    (h : ends x e = (a, b) ∨ ends x e = (b, a)) : (frame 𝔣).prio s(a, b) = prio 𝔣 e := by
  have hz : s(a, b) = s((ends x e).1, (ends x e).2) := by
    rcases h with h | h <;> rw [h]; exact Sym2.eq_swap
  simp only [frame, hz, eid_ends, Option.map_some, Option.getD_some]

lemma gammaHyp (𝔣 : Fields x C) : GammaHyp (frame 𝔣) (Γ x) := by
  refine ⟨Γ_connected x, deg_le x, fun _ => by simp [frame], ?_⟩
  intro z1 h1 z2 h2 hp
  induction z1 using Sym2.ind with
  | _ a b =>
  induction z2 using Sym2.ind with
  | _ c d =>
  rw [SimpleGraph.mem_edgeSet] at h1 h2
  obtain ⟨-, e, he⟩ := (Γ_adj x a b).1 h1
  obtain ⟨-, e', he'⟩ := (Γ_adj x c d).1 h2
  rw [frame_prio_ends 𝔣 he, frame_prio_ends 𝔣 he'] at hp
  have hv : (e : ℕ) = e' := by
    unfold prio at hp
    have := congrArg (fun p => (ofLex p).2) hp
    simpa using this
  have hee : e = e' := Fin.ext hv
  subst hee
  have k1 : s(a, b) = s((ends x e).1, (ends x e).2) := by
    rcases he with h | h <;> rw [h]; exact Sym2.eq_swap
  have k2 : s(c, d) = s((ends x e).1, (ends x e).2) := by
    rcases he' with h | h <;> rw [h]; exact Sym2.eq_swap
  rw [k1, k2]

lemma gr_le_Γ (T : Finset (Fin (M1 x))) : gr x T ≤ Γ x := by
  intro u v h
  rw [gr_adj_iff] at h
  rw [Γ_adj]
  obtain ⟨hne, e, -, he⟩ := h
  exact ⟨hne, e, he⟩

variable {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C} {cp : Fin (nV x) → Comp x C}

/-- The assembly data of the computed fields. -/
def asmOf (cp : Fin (nV x) → Comp x C) : AsmData (nV x) :=
  ⟨fun v => (cp v).act, fun v => (cp v).S, fun v => (cp v).ptr.map fun q => (q.1, (q.2 : ℕ))⟩

lemma asmOf_out (v : Fin (nV x)) : (asmOf cp).out v = (cp v).out v := by
  by_cases h : (cp v).act = true <;> simp [AsmData.out, asmOf, Comp.out, h]

lemma asmOf_ptr {v p : Fin (nV x)} {k : ℕ} :
    (asmOf cp).ptr v = some (p, k) ↔ ∃ kk : Fin (Kmax x + 1), (cp v).ptr = some (p, kk) ∧
      (kk : ℕ) = k := by
  simp only [asmOf, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, kk, h, rfl, rfl⟩; exact ⟨kk, h, rfl⟩
  · rintro ⟨kk, h, rfl⟩; exact ⟨p, kk, h, rfl, rfl⟩

lemma mem_R_iff (hC : ∀ v, CompShape v (cp v)) (v w : Fin (nV x)) :
    w ∈ (asmOf cp).R v ↔ ∃ q ∈ rcAz (zz pr cp) v, q.1 = w := by
  simp only [AsmData.R, Finset.mem_filter, Finset.mem_univ, true_and, asmOf_ptr]
  constructor
  · rintro ⟨k, kk, h, rfl⟩
    exact ⟨_, (mem_rcAz _ v _).2 ⟨kk, w, linkOK_of_ptr hC h, h, rfl⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨kk, w, -, h, rfl⟩ := (mem_rcAz _ v q).1 hq
    exact ⟨kk, kk, h, rfl⟩

/-- The decoded node words are the senders' sets and records. -/
lemma dec_eq (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp)
    {v : Fin (nV x)} {dec : Fin (nV x) × ℕ × List Bool → Finset (Fin (nV x)) × (Fin (nV x) → List Bool)}
    (hdec : ∀ q ∈ rcAz (zz pr cp) v, decNode (C := C) q.1 q.2.2 = some (dec q))
    {q : Fin (nV x) × ℕ × List Bool} (hq : q ∈ rcAz (zz pr cp) v) :
    dec q = ((cp q.1).out q.1, (cp q.1).recs) := by
  have h1 := hdec q hq
  obtain ⟨kk, w, -, h, rfl⟩ := (mem_rcAz _ v q).1 hq
  rw [decNode_sender hP hC hV w (recs_true hP hC hV w)] at h1
  exact (Option.some.inj h1).symm

lemma image_dec_eq (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v))
    (hV : Pass X pr cp) {v : Fin (nV x)}
    {dec : Fin (nV x) × ℕ × List Bool → Finset (Fin (nV x)) × (Fin (nV x) → List Bool)}
    (hdec : ∀ q ∈ rcAz (zz pr cp) v, decNode (C := C) q.1 q.2.2 = some (dec q)) :
    (rcAz (zz pr cp) v).image (fun q => (dec q).1) = ((asmOf cp).R v).image (asmOf cp).out := by
  ext Y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.1, (mem_R_iff hC v q.1).2 ⟨q, hq, rfl⟩, ?_⟩
    rw [dec_eq hP hC hV hdec hq, asmOf_out]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (mem_R_iff hC v w).1 hw
    exact ⟨q, hq, by rw [dec_eq hP hC hV hdec hq, asmOf_out]⟩

lemma biUnion_dec_eq (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v))
    (hV : Pass X pr cp) {v : Fin (nV x)}
    {dec : Fin (nV x) × ℕ × List Bool → Finset (Fin (nV x)) × (Fin (nV x) → List Bool)}
    (hdec : ∀ q ∈ rcAz (zz pr cp) v, decNode (C := C) q.1 q.2.2 = some (dec q)) :
    (rcAz (zz pr cp) v).biUnion (fun q => (dec q).1) = ((asmOf cp).R v).biUnion (asmOf cp).out := by
  ext y
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hy⟩
    refine ⟨q.1, (mem_R_iff hC v q.1).2 ⟨q, hq, rfl⟩, ?_⟩
    rwa [dec_eq hP hC hV hdec hq, ← asmOf_out] at hy
  · rintro ⟨w, hw, hy⟩
    obtain ⟨q, hq, rfl⟩ := (mem_R_iff hC v w).1 hw
    exact ⟨q, hq, by rwa [dec_eq hP hC hV hdec hq, ← asmOf_out]⟩

/-- The view of the stored records at `v` agrees with the primary fields inside `out_v`. -/
lemma view_out (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp)
    (v : Fin (nV x)) {vw : Fields x C × Finset (Fin (M1 x)) × (Fin (M1 x) → Option (CodeT x))}
    (hvw : view (C := C) ((cp v).out v) (cp v).recs = some vw) :
    FAgree ((cp v).out v) vw.1 (primData pr).1 ∧
      restr (gr x vw.2.1) ((cp v).out v) = restr (gr x (primData pr).2.1) ((cp v).out v) ∧
      (∀ e, Near ((cp v).out v) e → (e ∈ vw.2.1 ↔ e ∈ (primData pr).2.1)) ∧
      (∀ e, vw.2.2 e = if ¬ IsCopy x e ∧ Near ((cp v).out v) e then (pr (ends x e).1).own.code
        else none) := by
  obtain ⟨vw', h0, h1, h2, h3, h4⟩ := view_true_agree hP _ _ (recs_true hP hC hV v)
  rw [hvw] at h0
  cases h0
  exact ⟨h1, h2, h3, h4⟩

/-- **(A1)-(A4)** for the assembly data of the computed fields. -/
theorem conds_of_pass (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v))
    (hV : Pass X pr cp) :
    Conds (frame (primData pr).1) (gr x (primData pr).2.1) (ℓ0 x) (Be x) X (asmOf cp) := by
  have hBe := Be_pos' (x := x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- format
    intro v
    refine ⟨(hC v).2.1, (hC v).2.2.2.2.1, ?_⟩
    intro p k h
    obtain ⟨kk, h1, rfl⟩ := asmOf_ptr.1 h
    obtain ⟨a, b, -, -⟩ := (hC v).2.2.2.2.2.2 p kk h1
    refine ⟨a, b, ?_⟩
    have hk : (kk : ℕ) ≤ Kmax x := Nat.lt_succ_iff.1 kk.2
    exact (Nat.pow_le_pow_right (by norm_num) hk).trans (Nat.pow_log_le_self 2 hBe.ne')
  · -- (A1)
    intro v
    obtain ⟨a, b⟩ := (hV v).a1
    refine ⟨fun hv => ⟨by simp [asmOf, (a hv).1], (a hv).2⟩, fun hv => ?_⟩
    simpa [asmOf] using b hv
  · -- (A2)
    intro v hv
    obtain ⟨a, b⟩ := (hV v).a2 hv
    refine ⟨a, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨q, hq, -⟩ := (mem_R_iff hC v w).1 hw
    rw [b] at hq
    exact Finset.notMem_empty _ hq
  · -- (A3)
    intro v hv
    obtain ⟨dec, hdec, -, -, hdisj, hnot, hS, vw, hvw, htree, hlc, hfr, hmass⟩ := (hV v).c6 hv
    have hv' : (cp v).act = true := hv
    have hout : (cp v).out v = (cp v).S := by simp [Comp.out, hv']
    have hvw' : view (C := C) ((cp v).out v) (cp v).recs = some vw := by rw [hout]; exact hvw
    obtain ⟨-, hrestr, -, -⟩ := view_out hP hC hV v hvw'
    rw [hout] at hrestr
    have hrr : restr (grS (cp v).S vw.2.1) (cp v).S = restr (gr x (primData pr).2.1) (cp v).S := by
      unfold grS; rw [restr_restr _ subset_rfl, hrestr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw w' hw' hne
      obtain ⟨q, hq, rfl⟩ := (mem_R_iff hC v w).1 hw
      obtain ⟨q', hq', rfl⟩ := (mem_R_iff hC v w').1 hw'
      have := hdisj q hq q' hq' hne
      rwa [dec_eq hP hC hV hdec hq, dec_eq hP hC hV hdec hq', ← asmOf_out, ← asmOf_out] at this
    · intro w hw
      obtain ⟨q, hq, rfl⟩ := (mem_R_iff hC v w).1 hw
      have := hnot q hq
      rwa [dec_eq hP hC hV hdec hq, ← asmOf_out] at this
    · show (cp v).S = _
      rw [hS, biUnion_dec_eq hP hC hV hdec]
    · show IsTreeOn _ (cp v).S
      exact (isTreeOn_congr hrr).1 htree
    · show IsLC _ _ (cp v).S v
      exact (isLC_congr rfl hrr subset_rfl v).1 hlc
    · show Fr _ _ _ (cp v).S = _
      rw [fr_congr (F := frame (primData pr).1) (F' := frame vw.1) rfl hrr.symm, hfr,
        image_dec_eq hP hC hV hdec]
    · intro w k h
      obtain ⟨kk, h1, rfl⟩ := asmOf_ptr.1 h
      have hq : (w, (kk : ℕ), nodeWord x w ((cp w).out w) (cp w).recs) ∈ rcAz (zz pr cp) v :=
        (mem_rcAz _ v _).2 ⟨kk, w, linkOK_of_ptr hC h1, h1, rfl⟩
      show 2 ^ (kk : ℕ) ≤ (frame _).massOf (cp v).S ∧ (frame _).massOf (cp v).S < 2 ^ ((kk : ℕ) + 1)
      rw [massOf_frame]
      exact hmass _ hq
  · -- (A4)
    intro v hv
    obtain ⟨vw, hvw, hcard, hexp, hreach, hcut, hprio, -⟩ := (hV v).c7 hv
    obtain ⟨hA, hrestr, hmem, -⟩ := view_out hP hC hV v hvw
    rw [asmOf_out]
    refine ⟨by rw [massOf_frame]; exact hcard, hexp, ?_, ?_⟩
    · intro a ha b hb
      have := hreach a ha b hb
      unfold grS at this
      rwa [hrestr] at this
    · intro a b
      rw [gr_adj_iff]
      constructor
      · rintro ⟨⟨-, e, he, hends⟩, ha, hb⟩
        have hn : Near ((cp v).out v) e := by
          unfold Near; rcases hends with h | h <;> rw [h] <;> simp [ha]
        have he' := (hmem e hn).2 he
        obtain ⟨cr, hcr, hm⟩ := (hcut a b).1 ⟨e, he', hends, ha, hb⟩
        refine ⟨cr, hcr, ?_, hm⟩
        rw [hprio e he' cr hcr a b hends ha hb hm, frame_prio_ends _ hends, prio_congr hA hn]
      · rintro ⟨cr, hcr, -, hm⟩
        obtain ⟨e, he, hends, ha, hb⟩ := (hcut a b).2 ⟨cr, hcr, hm⟩
        have hn : Near ((cp v).out v) e := by
          unfold Near; rcases hends with h | h <;> rw [h] <;> simp [ha]
        refine ⟨⟨fun hab => hb (hab ▸ ha), e, (hmem e hn).1 he, hends⟩, ha, hb⟩
  · -- (A4), cut records at `v`
    intro v hv cr hcr
    obtain ⟨vw, hvw, -, -, -, hcut, hprio, -⟩ := (hV v).c7 hv
    obtain ⟨hA, -, hmem, -⟩ := view_out hP hC hV v hvw
    rw [asmOf_out]
    have key : ∀ a b, ((cr.u = a ∧ cr.v = b ∧ cr.hu = v) ∨ (cr.u = b ∧ cr.v = a ∧ cr.hv = v)) →
        (gr x (primData pr).2.1).Adj a b ∧ a ∈ (cp v).out v ∧ b ∉ (cp v).out v ∧
          cr.prio = (frame (primData pr).1).prio s(a, b) := by
      intro a b hm
      obtain ⟨e, he, hends, ha, hb⟩ := (hcut a b).2 ⟨cr, hcr, hm⟩
      have hn : Near ((cp v).out v) e := by
        unfold Near; rcases hends with h | h <;> rw [h] <;> simp [ha]
      refine ⟨(gr_adj_iff _ a b).2 ⟨fun hab => hb (hab ▸ ha), e, (hmem e hn).1 he, hends⟩, ha, hb,
        ?_⟩
      rw [hprio e he cr hcr a b hends ha hb hm, frame_prio_ends _ hends, prio_congr hA hn]
    refine ⟨fun h => key _ _ (Or.inl ⟨rfl, rfl, h⟩), fun h => ?_⟩
    obtain ⟨k1, k2, k3, k4⟩ := key cr.v cr.u (Or.inr ⟨rfl, rfl, h⟩)
    exact ⟨k1.symm, k2, k3, by rw [k4, Sym2.eq_swap]⟩

end PaperII.Batch7.Proofs.TreePart
