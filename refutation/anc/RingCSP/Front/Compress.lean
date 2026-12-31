module

public import RingCSP.Front.CNFShape

@[expose] public section

namespace RingCSP.Front

open RingCSP.Alg

namespace RCNF

theorem mem_occ (G : RCNF) (v : ℕ) : v ∈ G.occ ↔ ∃ cl ∈ G, ∃ l ∈ cl, l.1 = v := by
  simp only [occ, List.mem_dedup, List.mem_flatMap, List.mem_map]

theorem occ_nodup (G : RCNF) : G.occ.Nodup := List.nodup_dedup _

theorem occ_length_le (n : ℕ) (G : RCNF) (hwf : G.WF n) : G.occ.length ≤ n := by
  rw [← List.toFinset_card_of_nodup (occ_nodup G)]
  calc G.occ.toFinset.card ≤ (Finset.range n).card := by
        apply Finset.card_le_card
        intro v hv
        rw [List.mem_toFinset, mem_occ] at hv
        obtain ⟨cl, hcl, l, hl, rfl⟩ := hv
        exact Finset.mem_range.2 (hwf cl hcl l hl)
    _ = n := Finset.card_range n

theorem compress_length (G : RCNF) : G.compress.length = G.length := by
  simp [compress]

/-- Clause widths are unchanged. -/
theorem compress_getD_length (G : RCNF) (c : ℕ) :
    (G.compress.getD c []).length = (G.getD c []).length := by
  have := List.getD_map G [] (n := c) (fun cl : List (ℕ × Bool) =>
    cl.map fun l => ((occ G).idxOf l.1, l.2))
  simp only [List.map_nil] at this
  rw [compress, this, List.length_map]

theorem nil_mem_compress_iff (G : RCNF) : [] ∈ G.compress ↔ [] ∈ G := by
  simp only [compress, List.mem_map, List.map_eq_nil_iff, exists_eq_right]

private theorem compress_mem_occ_lt (G : RCNF) {cl : List (ℕ × Bool)} (hcl : cl ∈ G)
    {l : ℕ × Bool} (hl : l ∈ cl) : G.occ.idxOf l.1 < G.occ.length :=
  List.idxOf_lt_length_iff.2 ((mem_occ G l.1).2 ⟨cl, hcl, l, hl, rfl⟩)

theorem compress_WF (G : RCNF) : G.compress.WF G.occ.length := by
  intro cl' hcl' l' hl'
  simp only [compress, List.mem_map] at hcl'
  obtain ⟨cl, hcl, rfl⟩ := hcl'
  simp only [List.mem_map] at hl'
  obtain ⟨l, hl, rfl⟩ := hl'
  exact compress_mem_occ_lt G hcl hl

theorem compress_covers (G : RCNF) : G.compress.Covers G.occ.length := by
  intro v hv
  obtain ⟨cl, hcl, l, hl, hlv⟩ := (mem_occ G _).1 (List.getElem_mem hv)
  refine ⟨cl.map fun l => ((occ G).idxOf l.1, l.2), List.mem_map.2 ⟨cl, hcl, rfl⟩,
    ((occ G).idxOf l.1, l.2), List.mem_map.2 ⟨l, hl, rfl⟩, ?_⟩
  simp only [hlv]
  exact (occ_nodup G).idxOf_getElem v hv

private theorem compress_occ_lt (n : ℕ) (G : RCNF) (hwf : G.WF n) (j : Fin G.occ.length) :
    G.occ[j.1] < n := by
  obtain ⟨cl, hcl, l, hl, hlv⟩ := (mem_occ G _).1 (List.getElem_mem j.2)
  rw [← hlv]; exact hwf cl hcl l hl

/-- The occurring indices of `Fin n` are in bijection with `Fin |occ G|`. -/
private def compressEquiv (n : ℕ) (G : RCNF) (hwf : G.WF n) :
    {x : Fin n // x.val ∈ G.occ} ≃ Fin G.occ.length where
  toFun x := ⟨G.occ.idxOf x.1.1, List.idxOf_lt_length_iff.2 x.2⟩
  invFun j := ⟨⟨G.occ[j.1], compress_occ_lt n G hwf j⟩, List.getElem_mem j.2⟩
  left_inv x := by
    apply Subtype.ext; apply Fin.ext
    exact List.getElem_idxOf _
  right_inv j := by
    apply Fin.ext
    exact (occ_nodup G).idxOf_getElem j.1 j.2

theorem numSat_compress (n : ℕ) (G : RCNF) (hwf : G.WF n) :
    G.numSat n = 2 ^ (n - G.occ.length) * G.compress.numSat G.occ.length := by
  classical
  set m := G.occ.length with hm
  let eS := compressEquiv n G hwf
  let e : (Fin n → Bool) ≃ (Fin m → Bool) × ({x : Fin n // ¬ (x.val ∈ G.occ)} → Bool) :=
    (Equiv.piEquivPiSubtypeProd (fun x : Fin n => x.val ∈ G.occ) (fun _ => Bool)).trans
      (Equiv.prodCongr (eS.arrowCongr (Equiv.refl Bool)) (Equiv.refl _))
  have he1 : ∀ a : Fin n → Bool, ∀ j : Fin m, (e a).1 j = a (eS.symm j).1 := by
    intro a j; rfl
  -- the evaluation only depends on the first component
  have heval : ∀ a : Fin n → Bool,
      (G.eval fun v => if h : v < n then a ⟨v, h⟩ else false) =
      (G.compress.eval fun v => if h : v < m then (e a).1 ⟨v, h⟩ else false) := by
    intro a
    have hcl : ∀ cl ∈ G, (clauseEval cl fun v => if h : v < n then a ⟨v, h⟩ else false) =
        clauseEval (cl.map fun l => ((occ G).idxOf l.1, l.2))
          (fun v => if h : v < m then (e a).1 ⟨v, h⟩ else false) := by
      intro cl hcl
      have hl : ∀ l ∈ cl, ((if h : l.1 < n then a ⟨l.1, h⟩ else false) == l.2) =
          ((if h : (occ G).idxOf l.1 < m then (e a).1 ⟨(occ G).idxOf l.1, h⟩ else false)
            == l.2) := by
        intro l hl
        have hlt := compress_mem_occ_lt G hcl hl
        have hln := hwf cl hcl l hl
        rw [dite_eq_left hlt, dite_eq_left hln, he1]
        have : eS.symm ⟨G.occ.idxOf l.1, hlt⟩ =
            ⟨⟨l.1, hln⟩, (mem_occ G _).2 ⟨cl, hcl, l, hl, rfl⟩⟩ := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [this]
      simp only [clauseEval, List.any_map]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Function.comp]
      exact exists_congr fun l => and_congr_right fun hm => by rw [hl l hm]
    simp only [eval, compress, List.all_map]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp]
    exact forall₂_congr fun cl hm => by rw [hcl cl hm]
  have hcardS : Fintype.card {x : Fin n // x.val ∈ G.occ} = m := by
    rw [Fintype.card_congr eS, Fintype.card_fin]
  have hcardC : Fintype.card ({x : Fin n // ¬ (x.val ∈ G.occ)} → Bool) = 2 ^ (n - m) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, hcardS,
      Fintype.card_fin]
  unfold numSat
  set Q : (Fin m → Bool) → Bool :=
    fun b => G.compress.eval fun v => if h : v < m then b ⟨v, h⟩ else false with hQ
  have h1 : ((Finset.univ : Finset (Fin n → Bool)).filter fun a =>
      G.eval fun v => if h : v < n then a ⟨v, h⟩ else false) =
      ((Finset.univ.filter fun b => Q b) ×ˢ (Finset.univ :
        Finset ({x : Fin n // ¬ (x.val ∈ G.occ)} → Bool))).map e.symm.toEmbedding := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_symm, Finset.mem_product, and_true, heval, hQ]
  rw [h1, Finset.card_map, Finset.card_product, Finset.card_univ, hcardC, mul_comm]

/-- **W01** for formulas that need not mention every variable. -/
theorem numSat_eq_CG_rt_compress {R : Type} [CommRing R] (n : ℕ) (G : RCNF) (hwf : G.WF n) :
    (G.numSat n : R) =
      2 ^ (n - G.occ.length) * (CG_rt G.compress.scopes (G.compress.fn (R := R))).Z := by
  rw [numSat_compress n G hwf, CG_rt_fn_Z _ _ (compress_WF G) (compress_covers G)]
  push_cast; rfl

end RCNF

end RingCSP.Front
