module

public import RingCSP.Value.VDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem Parse_fold {α β : Type} (p : List ℕ → α × List ℕ) (enc : β → List ℕ) (f : β → α)
    (L : List β) (hL : ∀ x ∈ L, ∀ rest, p (enc x ++ rest) = (f x, rest)) (acc : List α)
    (rest : List ℕ) :
    (List.replicate L.length ()).foldl
      (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2))
      (acc, (L.map enc).flatten ++ rest) = (acc ++ L.map f, rest) := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [hL c (by simp)]
    rw [ih (fun c' hc' => hL c' (by simp [hc']))]
    simp

private theorem Parse_len {β : Type} (enc : β → List ℕ) (L : List β) (h : ∀ x ∈ L, enc x ≠ [])
    (rest : List ℕ) : L.length ≤ ((L.map enc).flatten ++ rest).length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have h1 := h c (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    have : (enc c).length ≠ 0 := by simpa using h1
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at h2 ⊢
    omega

private theorem Parse_loop {α β : Type} (p : List ℕ → α × List ℕ) (enc : β → List ℕ) (f : β → α)
    (L : List β) (hL : ∀ x ∈ L, ∀ rest, p (enc x ++ rest) = (f x, rest))
    (h : ∀ x ∈ L, enc x ≠ []) (rest : List ℕ) :
    loopV p L.length ((L.map enc).flatten ++ rest) = (L.map f, rest) := by
  unfold loopV
  rw [Nat.min_eq_left (Parse_len enc L h rest)]
  simpa using Parse_fold p enc f L hL [] rest

private theorem Parse_con (dom : List ℕ) (c : VConstr)
    (hc : c.cost.length = prodDom dom c.scope) (rest : List ℕ) :
    parseVCon dom ((c.scope.length :: (c.scope ++ c.cost)) ++ rest) = ((c.scope, c.cost), rest) := by
  simp only [parseVCon, List.cons_append, List.headD_cons, List.drop_succ_cons, List.drop_zero,
    List.append_assoc]
  rw [List.take_left' rfl, List.drop_left' rfl]
  have hmin : min (prodDom dom c.scope) (c.cost ++ rest).length = c.cost.length := by
    simp only [List.length_append]; omega
  rw [hmin, List.take_left' rfl, List.drop_left' rfl]

/-- Well-formed instances give well-formed tuples. -/
theorem toVT_wf (I : VInst) (hI : I.WellFormed) : VWF I.dom (toVT I).2.2 := by
  obtain ⟨hn, hd, hC⟩ := hI
  refine ⟨hd, ?_⟩
  intro c hc
  simp only [toVT, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hC c' hc'
  exact ⟨fun x hx => hn ▸ h1 x hx, h2, h3⟩

/-- **V01.** The parser inverts `h :: I.nats`. -/
theorem parseV_nats (h : ℕ) (I : VInst) (hI : I.WellFormed) : parseV (h :: I.nats) = (h, toVT I) := by
  have hn := hI.1
  have hC := hI.2.2
  simp only [parseV, VInst.nats, List.append_assoc, List.cons_append, List.nil_append,
    List.headD_cons, List.drop_succ_cons, List.drop_zero]
  rw [List.take_left' hn, List.drop_left' hn]
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
  have hW := Parse_loop (parseVCon I.dom) (fun c : VConstr => c.scope.length :: (c.scope ++ c.cost))
    (fun c => (c.scope, c.cost)) I.C
    (fun x hx rest => Parse_con I.dom x (hC x hx).2.2 rest) (fun x _ => by simp) []
  rw [List.append_nil] at hW
  rw [hW]
  rfl

/-- **V01.** The selector on an input word. -/
theorem vSel_vInput (h : ℕ) (I : VInst) (hI : I.WellFormed) :
    vSel (vInput h I) = vPrepT (h, toVT I) := by
  rw [vSel, vInput, RingCSP.Group3.decNats_encNats, parseV_nats h I hI]

end RingCSP.Value
