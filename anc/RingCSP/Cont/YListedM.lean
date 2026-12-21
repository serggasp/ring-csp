module

public import RingCSP.Cont.YMDefs
public import RingCSP.Cont.YListed
public import RingCSP.Cont.KMConts
public import RingCSP.Cont.HDown

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif Groundwork

/-- A binary operation on optional numbers with unit `none`, commutative, associative,
idempotent, and returning one of its arguments. -/
private abbrev FoldSL (op : Option ℕ → Option ℕ → Option ℕ) : Prop :=
  (∀ x, op none x = x) ∧ (∀ x, op x none = x) ∧ (∀ a b, op a b = op b a) ∧
    (∀ a b c, op (op a b) c = op a (op b c)) ∧ (∀ a, op a a = a) ∧
    (∀ a b, op a b = a ∨ op a b = b)

private theorem optMax_SL : FoldSL optMax := by
  refine ⟨fun x => rfl, fun x => ?_, fun a b => ?_, fun a b c => ?_, fun a => ?_, fun a b => ?_⟩
  · cases x <;> rfl
  · cases a <;> cases b <;> simp [optMax, max_comm]
  · cases a <;> cases b <;> cases c <;> simp [optMax, max_assoc]
  · cases a <;> simp [optMax]
  · rcases a with _ | a <;> rcases b with _ | b
    · simp [optMax]
    · simp [optMax]
    · simp [optMax]
    · rcases max_choice a b with h | h <;> simp [optMax, h]

private theorem optMin_SL : FoldSL optMin := by
  refine ⟨fun x => rfl, fun x => ?_, fun a b => ?_, fun a b c => ?_, fun a => ?_, fun a b => ?_⟩
  · cases x <;> rfl
  · cases a <;> cases b <;> simp [optMin, min_comm]
  · cases a <;> cases b <;> cases c <;> simp [optMin, min_assoc]
  · cases a <;> simp [optMin]
  · rcases a with _ | a <;> rcases b with _ | b
    · simp [optMin]
    · simp [optMin]
    · simp [optMin]
    · rcases min_choice a b with h | h <;> simp [optMin, h]

private theorem yOp_SL (mode : YMode) : FoldSL (yOp mode) := by
  unfold yOp
  split
  · exact optMin_SL
  · exact optMax_SL

private theorem yl_foldl_acc {op : Option ℕ → Option ℕ → Option ℕ} (h : FoldSL op)
    (L : List (Option ℕ)) : ∀ acc, L.foldl op acc = op acc (L.foldl op none) := by
  induction L with
  | nil => intro acc; exact (h.2.1 acc).symm
  | cons x L ih =>
    intro acc
    rw [List.foldl_cons, ih (op acc x), List.foldl_cons, h.1, ih x, h.2.2.2.1]

private theorem yl_foldl_append {op : Option ℕ → Option ℕ → Option ℕ} (h : FoldSL op)
    (L1 L2 : List (Option ℕ)) :
    (L1 ++ L2).foldl op none = op (L1.foldl op none) (L2.foldl op none) := by
  rw [List.foldl_append]
  exact yl_foldl_acc h L2 _

private theorem yl_foldl_mem {op : Option ℕ → Option ℕ → Option ℕ} (h : FoldSL op)
    (L : List (Option ℕ)) : L.foldl op none = none ∨ L.foldl op none ∈ L := by
  induction L with
  | nil => exact Or.inl rfl
  | cons x L ih =>
    rw [List.foldl_cons, h.1, yl_foldl_acc h L x]
    rcases h.2.2.2.2.2 x (L.foldl op none) with e | e
    · rw [e]
      right
      simp
    · rw [e]
      rcases ih with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem x h0)

private theorem yl_absorb {op : Option ℕ → Option ℕ → Option ℕ} (h : FoldSL op)
    (L : List (Option ℕ)) : ∀ x ∈ L, op (L.foldl op none) x = L.foldl op none := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons y L ih =>
    intro x hx
    have hcons : (y :: L).foldl op none = op y (L.foldl op none) := by
      rw [List.foldl_cons, h.1, yl_foldl_acc h L y]
    rw [hcons]
    rcases List.mem_cons.1 hx with e | e
    · rw [e, h.2.2.1 (op y _) y, ← h.2.2.2.1, h.2.2.2.2.1]
    · rw [h.2.2.2.1, ih x e]

private theorem yl_fold_eq {op : Option ℕ → Option ℕ → Option ℕ} (h : FoldSL op)
    (L1 L2 : List (Option ℕ)) (hm : ∀ x, x ∈ L1 ↔ x ∈ L2) :
    L1.foldl op none = L2.foldl op none := by
  have hA : op (L1.foldl op none) (L2.foldl op none) = L1.foldl op none := by
    rcases yl_foldl_mem h L2 with e | e
    · rw [e, h.2.1]
    · exact yl_absorb h L1 _ ((hm _).2 e)
  have hB : op (L2.foldl op none) (L1.foldl op none) = L2.foldl op none := by
    rcases yl_foldl_mem h L1 with e | e
    · rw [e, h.2.1]
    · exact yl_absorb h L2 _ ((hm _).1 e)
  exact (hA.symm.trans (h.2.2.1 _ _)).trans hB

private theorem yl_foldl_flatMap {α : Type} {op : Option ℕ → Option ℕ → Option ℕ}
    (h : FoldSL op) (Ks : List α) (N : ℕ) (V : α → ℕ → Option ℕ) :
    ∀ acc : Option ℕ,
      Ks.foldl (fun acc K => op acc ((List.range N).foldl (fun acc' idx => op acc' (V K idx))
        none)) acc =
        op acc ((Ks.flatMap fun K => (List.range N).map (V K)).foldl op none) := by
  have hinner : ∀ K : α, (List.range N).foldl (fun acc' idx => op acc' (V K idx)) none =
      ((List.range N).map (V K)).foldl op none := fun K => by rw [List.foldl_map]
  simp only [hinner]
  induction Ks with
  | nil => intro acc; simp only [List.foldl_nil, List.flatMap_nil]; exact (h.2.1 acc).symm
  | cons K Ks ih =>
    intro acc
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih, yl_foldl_append h, h.2.2.2.1]

theorem yAnswerM_eq (I : VDigraph) (hwf : I.WellFormed) (mode : YMode) (b : ℕ) :
    yAnswerM I mode b = yAnswer I mode b (yListed I.G) := by
  have hdc := memH_downClosed I.G hwf.1
  have hℓ : 1 ≤ hEll I.G.n := by
    unfold hEll
    exact Nat.le_add_left 1 _
  have hKi : ∀ K : Finset ℕ,
      K ∈ contsSpec I.G.arcs.length (hEll I.G.n) (hD I.G.n) (memH I.G) ↔ K ∈ hConts I.G := by
    intro K
    rw [← List.mem_toFinset, contsSpec_toFinset _ _ _ _ hdc hℓ]
    rfl
  have hL : ∀ A : Finset ℕ, A ∈ yListed I.G ↔
      ∃ C ∈ hConts I.G, ∃ i < I.G.arcs.length, insert i C = A := by
    intro A
    unfold yListed
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, Finset.mem_toList]
  have step1 : yAnswerM I mode b =
      (((contsSpec I.G.arcs.length (hEll I.G.n) (hD I.G.n) (memH I.G)).flatMap fun K =>
        (List.range ((yRoots I).1.length * I.G.arcs.length)).map fun idx =>
          yComb I mode b (yDAt I mode K idx).hamCounts)).foldl (yOp mode) none := by
    unfold yAnswerM
    exact (yl_foldl_flatMap (yOp_SL mode)
      (contsSpec I.G.arcs.length (hEll I.G.n) (hD I.G.n) (memH I.G))
      ((yRoots I).1.length * I.G.arcs.length)
      (fun K idx => yComb I mode b (yDAt I mode K idx).hamCounts) none).trans
      ((yOp_SL mode).1 _)
  have step2 : yAnswer I mode b (yListed I.G) =
      ((yRoots I).1.flatMap fun r => (yListed I.G).map fun A =>
        yComb I mode b (yD I mode r (yRoots I).2 A).hamCounts).foldl (yOp mode) none := by
    have hfun : (fun (acc o : Option ℕ) =>
        if mode = YMode.pc then optMin acc o else optMax acc o) = yOp mode := by
      funext acc o
      by_cases h : mode = YMode.pc <;> simp [yOp, h]
    unfold yAnswer
    rw [hfun]
  rw [step1, step2]
  apply yl_fold_eq (yOp_SL mode)
  intro x
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨K, hK, idx, hidx, rfl⟩
    have hm : 0 < I.G.arcs.length :=
      Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hidx)
    have hq : idx / I.G.arcs.length < (yRoots I).1.length :=
      (Nat.div_lt_iff_lt_mul hm).2 hidx
    refine ⟨(yRoots I).1.getD (idx / I.G.arcs.length) 0, ?_,
      insert (idx % I.G.arcs.length) K, ?_, rfl⟩
    · rw [List.getD_eq_getElem _ _ hq]
      exact List.getElem_mem _
    · rw [hL]
      exact ⟨K, (hKi K).1 hK, idx % I.G.arcs.length, Nat.mod_lt _ hm, rfl⟩
  · rintro ⟨r, hrr, A, hA, rfl⟩
    obtain ⟨C, hC, i, hi, rfl⟩ := (hL A).1 hA
    obtain ⟨q, hq, hqr⟩ := List.getElem_of_mem hrr
    have hm : 0 < I.G.arcs.length := lt_of_le_of_lt (Nat.zero_le _) hi
    refine ⟨C, (hKi C).2 hC, q * I.G.arcs.length + i, ?_, ?_⟩
    · have h1 : (q + 1) * I.G.arcs.length ≤ (yRoots I).1.length * I.G.arcs.length :=
        Nat.mul_le_mul_right _ hq
      rw [add_mul, one_mul] at h1
      linarith
    · have hdiv : (q * I.G.arcs.length + i) / I.G.arcs.length = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hi, zero_add]
      have hmod : (q * I.G.arcs.length + i) % I.G.arcs.length = i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      have hr' : (yRoots I).1.getD q 0 = r := by
        rw [List.getD_eq_getElem _ _ hq, hqr]
      unfold yDAt
      rw [hdiv, hmod, hr']

theorem yAnswerM_correct (I : VDigraph) (hwf : I.WellFormed) (b : ℕ) :
    IsOptMax (yAnswerM I .long b) I.IsCycle List.length ∧
      IsOptMin (yAnswerM I .pc b) I.IsCycle I.pcCost ∧
      IsOptMax (yAnswerM I .orient b) (fun c => I.IsCycle c ∧ I.cycWt c ≤ b) I.prize := by
  rw [yAnswerM_eq I hwf .long, yAnswerM_eq I hwf .pc, yAnswerM_eq I hwf .orient]
  exact yAnswer_listed I hwf b

end RingCSP.Cont.Y
