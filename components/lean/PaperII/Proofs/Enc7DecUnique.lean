import PaperII.Proofs.Enc7DecNodeAmbig

/-! **Node words are uniquely decodable** (the paper: "given `v`, `E_v` is injective").

Records are self-delimiting (prefix-free: fixed widths, and a code determines its length from
its grade and branch), so a node word is read from the front; the depth-first search from `w`
with fuel `nV + 1` visits exactly the vertices of `S` reachable from `w` in `Γ[S]`. Hence two
pairs `(S, r)`, `(S', r')` satisfying the conditions of `PF.decNode` with the same node word are
equal (`decNode_unique`), and `decNode` inverts `nodeWord` on such pairs (`decNode_nodeWord`). -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

variable {x : RedInput} {C : ℕ}

/-! ### Prefix-free sets of words -/

/-- A set of words is prefix-free (no word is a proper prefix of another, in the form used). -/
def PFree (P : List Bool → Prop) : Prop :=
  ∀ a b s t, P a → P b → a ++ s = b ++ t → a = b

lemma pfree_len (m : ℕ) : PFree (fun w => w.length = m) := by
  intro a b s t ha hb h
  exact (List.append_inj h (ha.trans hb.symm)).1

lemma pfree_mono {P Q : List Bool → Prop} (hQ : PFree Q) (h : ∀ w, P w → Q w) : PFree P :=
  fun a b s t ha hb hab => hQ a b s t (h a ha) (h b hb) hab

lemma pfree_dep {P : List Bool → Prop} {Q : List Bool → List Bool → Prop} (hP : PFree P)
    (hQ : ∀ a, P a → PFree (Q a)) :
    PFree (fun w => ∃ a b, P a ∧ Q a b ∧ w = a ++ b) := by
  rintro _ _ s t ⟨a, b, ha, hb, rfl⟩ ⟨a', b', ha', hb', rfl⟩ h
  simp only [List.append_assoc] at h
  have e1 := hP a a' _ _ ha ha' h
  subst e1
  have h2 := List.append_cancel_left h
  rw [hQ a ha b b' s t hb hb' h2]

lemma pfree_flatMap {α : Type} (l : List α) (P : α → List Bool → Prop)
    (hP : ∀ e ∈ l, PFree (P e)) :
    PFree (fun w => ∃ f : α → List Bool, (∀ e ∈ l, P e (f e)) ∧ w = l.flatMap f) := by
  induction l with
  | nil =>
    rintro _ _ s t ⟨f, -, rfl⟩ ⟨g, -, rfl⟩ -
    rfl
  | cons e l ih =>
    have ih' := ih (fun e' he' => hP e' (List.mem_cons_of_mem _ he'))
    refine pfree_mono (pfree_dep (Q := fun _ w => ∃ f : α → List Bool, (∀ e ∈ l, P e (f e)) ∧
      w = l.flatMap f) (hP e List.mem_cons_self) (fun _ _ => ih')) ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f e, l.flatMap f, hf e List.mem_cons_self,
      ⟨f, fun e' he' => hf e' (List.mem_cons_of_mem _ he'), rfl⟩, by simp⟩

/-! ### Fixed-width numbers and codes -/

lemma natBits_inj {m q q' : ℕ} (hq : q < 2 ^ m) (hq' : q' < 2 ^ m)
    (h : natBits m q = natBits m q') : q = q' := by
  unfold natBits at h
  have h2 := List.ofFn_injective h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · have := congrFun h2 ⟨m - 1 - i, by omega⟩
    simp only at this
    have e : m - 1 - (m - 1 - i) = i := by omega
    rwa [e] at this
  · replace hi := Nat.le_of_not_lt hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq' (Nat.pow_le_pow_right (by norm_num) hi))]

lemma natBits_length (m q : ℕ) : (natBits m q).length = m := by
  unfold natBits; simp

lemma codeSet_spec {w : ℕ} {c : Codes.Code} (h : c ∈ codeSet w) :
    1 ≤ c.ρ ∧ c.ρ ≤ w ∧ c.summand.length = Codes.Code.sumLen w ⟨c.ρ, c.plus, []⟩ := by
  unfold codeSet Codes.codesOf Codes.words at h
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at h
  obtain ⟨ρ, ⟨h1, h2⟩, b, -, s, ⟨f, rfl⟩, rfl⟩ := h
  exact ⟨h1, h2, by simp⟩

lemma pfree_code (w : ℕ) : PFree (fun s => ∃ c ∈ codeSet w, s = codeWord w c) := by
  refine pfree_mono (pfree_dep (P := fun a => a.length = Nat.clog 2 (w + 1) + 1)
    (Q := fun a b => ∃ c ∈ codeSet w, a = natBits (Nat.clog 2 (w + 1)) c.ρ ++ [c.plus] ∧
      b = c.summand) (pfree_len _) ?_) ?_
  · rintro a - b b' s t ⟨c, hc, rfl, rfl⟩ ⟨c', hc', ha, rfl⟩ h
    have hl := List.append_inj ha (by simp [natBits_length])
    have hm := codeSet_spec hc
    have hm' := codeSet_spec hc'
    have hlt : ∀ q, q ≤ w → q < 2 ^ Nat.clog 2 (w + 1) := fun q hq =>
      lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) _)
    have hρ := natBits_inj (hlt _ hm.2.1) (hlt _ hm'.2.1) hl.1
    have hp : c.plus = c'.plus := by simpa using hl.2
    have hlen : c.summand.length = c'.summand.length := by
      rw [hm.2.2, hm'.2.2, hρ, hp]
    exact (List.append_inj h hlen).1
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨natBits (Nat.clog 2 (w + 1)) c.ρ ++ [c.plus], c.summand, by simp [natBits_length],
      ⟨c, hc, rfl, rfl⟩, by simp [codeWord]⟩

/-! ### Entries and records -/

/-- The entries of an edge `e` (any well-formed fields, any pin bit). -/
def EntrySet (e : Fin (M1 x)) : List Bool → Prop :=
  fun w => ∃ ei : EInfo x C, ∃ pb : Bool, ei.WF e ∧ w = entry e ei pb

lemma pfree_entry (e : Fin (M1 x)) : PFree (EntrySet (C := C) e) := by
  refine pfree_mono (pfree_dep
    (P := fun a => a.length = 1 + (if IsItemE x e then dB x C + 1 else 0))
    (Q := fun a b => (a.head? = some true ∧ b = []) ∨
      (a.head? = some false ∧ ∃ c : CodeT x, b = true :: codeWord (wν x) c.val))
    (pfree_len _) ?_) ?_
  · rintro a - b b' s t hb hb' h
    rcases hb with ⟨h1, rfl⟩ | ⟨h1, c, rfl⟩ <;> rcases hb' with ⟨h1', rfl⟩ | ⟨h1', c', rfl⟩
    · rfl
    · rw [h1] at h1'; cases h1'
    · rw [h1] at h1'; cases h1'
    · simp only [List.cons_append, List.cons.injEq, true_and] at h
      rw [pfree_code (wν x) _ _ s t ⟨c.val, c.mem, rfl⟩ ⟨c'.val, c'.mem, rfl⟩ h]
  · rintro _ ⟨ei, pb, hwf, rfl⟩
    refine ⟨ei.mb :: (if IsItemE x e then natBits (dB x C) (dn ei.j) ++ [pb] else []),
      if ei.mb then [] else true :: codePart ei, ?_, ?_, ?_⟩
    · split_ifs <;> simp [natBits_length]; omega
    · cases hmb : ei.mb
      · right
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hwf.1.2 hmb)
        refine ⟨rfl, c, ?_⟩
        simp [codePart, hmb, hc]
      · left; simp
    · simp [entry]

/-- The records of a vertex `y`. -/
def RecSet (y : Fin (nV x)) : List Bool → Prop :=
  fun w => ∃ d : RecD x C, d.WF y ∧ w = recWord C y d

lemma pfree_rec (y : Fin (nV x)) : PFree (RecSet (C := C) y) := by
  let P : Fin (M1 x) → List Bool → Prop := fun e w =>
    if desEdge x y = some e then EntrySet (C := C) e w
    else if inEdge x y = some e then EntrySet (C := C) e w else w = []
  have hP : ∀ e ∈ edgesAt x y, PFree (P e) := by
    intro e _
    simp only [P]
    split_ifs
    · exact pfree_entry e
    · exact pfree_entry e
    · exact pfree_mono (pfree_len 0) (fun w h => by simp [h])
  refine pfree_mono (pfree_dep (pfree_flatMap _ P hP)
    (fun _ _ => pfree_len (if (y : ℕ) < n x then dB x C + dB x C else 0))) ?_
  rintro _ ⟨d, hwf, rfl⟩
  refine ⟨_, _, ⟨_, ?_, rfl⟩, ?_, rfl⟩
  · intro e _
    simp only [P]
    obtain ⟨h1, h2, -⟩ := hwf
    split_ifs with hd hi
    · rw [hd] at h1
      exact ⟨d.own, d.own.b, h1, rfl⟩
    · rw [hi] at h2
      obtain ⟨ei, hei, hwf'⟩ := h2
      refine ⟨ei, !ei.b, hwf', ?_⟩
      simp [hei]
    · rfl
  · split_ifs <;> simp [natBits_length]

lemma recSet_of_decRec {y : Fin (nV x)} {w : List Bool} (h : (decRec (C := C) y w).isSome) :
    RecSet (C := C) y w := by
  unfold decRec at h
  split_ifs at h with hh
  · obtain ⟨d, h1, h2⟩ := hh
    exact ⟨d, h1, h2.symm⟩
  · simp at h

/-! ### The depth-first search -/

/-- The step of the fold in `dfs`. -/
noncomputable def dstep (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) (fuel : ℕ)
    (acc : List Bool × Finset (Fin (nV x))) (y : Fin (nV x)) : List Bool × Finset (Fin (nV x)) :=
  if y ∈ S ∧ y ∉ acc.2 then
    (acc.1 ++ true :: (dfs x S r fuel acc.2 y).1, (dfs x S r fuel acc.2 y).2)
  else (acc.1 ++ [false], acc.2)

lemma dfs_succ (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) (fuel : ℕ)
    (vis : Finset (Fin (nV x))) (z : Fin (nV x)) :
    dfs x S r (fuel + 1) vis z = (nbrs x z).foldl (dstep S r fuel) (r z, insert z vis) := rfl

lemma fold_prefix (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) (fuel : ℕ) :
    ∀ (l : List (Fin (nV x))) (acc : List Bool × Finset (Fin (nV x))),
      ∃ t, (l.foldl (dstep S r fuel) acc).1 = acc.1 ++ t := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨[], by simp⟩
  | cons y l ih =>
    intro acc
    obtain ⟨t, ht⟩ := ih (dstep S r fuel acc y)
    rw [List.foldl_cons, ht]
    unfold dstep
    split_ifs
    · exact ⟨_, by simp; rfl⟩
    · exact ⟨_, by simp; rfl⟩

lemma adj_mem_nbrs {y y' : Fin (nV x)} (h : (Γ x).Adj y y') : y' ∈ nbrs x y := by
  have hne := h.ne
  obtain ⟨-, e, he⟩ := (Γ_adj x y y').1 h
  unfold nbrs
  refine List.mem_map.2 ⟨e, ?_, ?_⟩
  · unfold edgesAt
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    rcases he with he | he <;> rw [he] <;> simp
  · unfold other
    rcases he with he | he <;> rw [he]
    · simp
    · simp [Ne.symm hne]

/-- Uniqueness of the reading: two runs of the search with the same word (up to a suffix) agree,
and so do their records on the newly visited vertices. -/
lemma dfs_unique (S S' : Finset (Fin (nV x))) (r r' : Fin (nV x) → List Bool)
    (hr : ∀ y ∈ S, RecSet (C := C) y (r y)) (hr' : ∀ y ∈ S', RecSet (C := C) y (r' y)) :
    ∀ fuel (vis : Finset (Fin (nV x))) (z : Fin (nV x)), z ∈ S → z ∈ S' →
      ∀ s s', (dfs x S r fuel vis z).1 ++ s = (dfs x S' r' fuel vis z).1 ++ s' →
      dfs x S r fuel vis z = dfs x S' r' fuel vis z ∧
        ∀ y ∈ (dfs x S r fuel vis z).2, y ∉ vis → r y = r' y := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis z _ _ s s' _
    exact ⟨rfl, fun y hy hv => absurd hy hv⟩
  | succ fuel ih =>
    intro vis z hz hz' s s' h
    -- the fold
    have key : ∀ (l : List (Fin (nV x))) (acc : List Bool × Finset (Fin (nV x))),
        (l.foldl (dstep S r fuel) acc).1 ++ s = (l.foldl (dstep S' r' fuel) acc).1 ++ s' →
        l.foldl (dstep S r fuel) acc = l.foldl (dstep S' r' fuel) acc ∧
          ∀ y ∈ (l.foldl (dstep S r fuel) acc).2, y ∉ acc.2 → r y = r' y := by
      intro l
      induction l with
      | nil => intro acc _; exact ⟨rfl, fun y hy hv => absurd hy hv⟩
      | cons y l ihl =>
        intro acc hacc
        simp only [List.foldl_cons] at hacc ⊢
        obtain ⟨t1, ht1⟩ := fold_prefix S r fuel l (dstep S r fuel acc y)
        obtain ⟨t2, ht2⟩ := fold_prefix S' r' fuel l (dstep S' r' fuel acc y)
        have hstep : dstep S r fuel acc y = dstep S' r' fuel acc y ∧
            ∀ y' ∈ (dstep S r fuel acc y).2, y' ∉ acc.2 → r y' = r' y' := by
          rw [ht1, ht2] at hacc
          unfold dstep at hacc ⊢
          by_cases h1 : y ∈ S ∧ y ∉ acc.2 <;> by_cases h2 : y ∈ S' ∧ y ∉ acc.2
          · rw [if_pos h1, if_pos h2] at hacc ⊢
            simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
              List.cons.injEq, true_and] at hacc
            obtain ⟨e1, e2⟩ := ih acc.2 y h1.1 h2.1 _ _ hacc
            rw [e1]
            exact ⟨rfl, fun y' hy' hv => e2 y' (by rw [← e1] at hy'; exact hy') hv⟩
          · rw [if_pos h1, if_neg h2] at hacc
            simp at hacc
          · rw [if_neg h1, if_pos h2] at hacc
            simp at hacc
          · rw [if_neg h1, if_neg h2]
            exact ⟨rfl, fun y' hy' hv => absurd hy' hv⟩
        rw [← hstep.1] at hacc ⊢
        obtain ⟨e1, e2⟩ := ihl (dstep S r fuel acc y) hacc
        refine ⟨e1, fun y' hy' hv => ?_⟩
        by_cases hm : y' ∈ (dstep S r fuel acc y).2
        · exact hstep.2 y' hm hv
        · exact e2 y' hy' hm
    rw [dfs_succ, dfs_succ] at h ⊢
    obtain ⟨t1, ht1⟩ := fold_prefix S r fuel (nbrs x z) (r z, insert z vis)
    obtain ⟨t2, ht2⟩ := fold_prefix S' r' fuel (nbrs x z) (r' z, insert z vis)
    have hrz : r z = r' z := by
      rw [ht1, ht2] at h
      simp only [List.append_assoc] at h
      exact pfree_rec z _ _ _ _ (hr z hz) (hr' z hz') h
    rw [← hrz] at h ⊢
    obtain ⟨e1, e2⟩ := key (nbrs x z) (r z, insert z vis) h
    refine ⟨e1, fun y hy hv => ?_⟩
    by_cases hyz : y = z
    · rw [hyz]; exact hrz
    · exact e2 y hy (by simp [hyz, hv])

/-- Completeness of the search: with enough fuel, the visited set is closed under neighbours in
`S` of newly visited vertices. -/
lemma dfs_closed (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) :
    ∀ fuel (vis : Finset (Fin (nV x))) (z : Fin (nV x)), z ∉ vis → nV x < fuel + vis.card →
      insert z vis ⊆ (dfs x S r fuel vis z).2 ∧
      ∀ y ∈ (dfs x S r fuel vis z).2, y ∉ vis → ∀ y' ∈ nbrs x y, y' ∈ S →
        y' ∈ (dfs x S r fuel vis z).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis z _ hc
    have := Finset.card_le_univ vis
    simp only [Fintype.card_fin] at this
    omega
  | succ fuel ih =>
    intro vis z hz hc
    rw [dfs_succ]
    let Inv : List Bool × Finset (Fin (nV x)) → Prop := fun acc =>
      insert z vis ⊆ acc.2 ∧ ∀ y ∈ acc.2, y ∉ insert z vis → ∀ y' ∈ nbrs x y, y' ∈ S → y' ∈ acc.2
    have key : ∀ (l : List (Fin (nV x))) (acc : List Bool × Finset (Fin (nV x))), Inv acc →
        Inv (l.foldl (dstep S r fuel) acc) ∧ acc.2 ⊆ (l.foldl (dstep S r fuel) acc).2 ∧
        ∀ y' ∈ l, y' ∈ S → y' ∈ (l.foldl (dstep S r fuel) acc).2 := by
      intro l
      induction l with
      | nil => intro acc h; exact ⟨h, subset_rfl, by simp⟩
      | cons y l ihl =>
        intro acc hinv
        simp only [List.foldl_cons]
        have hs : Inv (dstep S r fuel acc y) ∧ acc.2 ⊆ (dstep S r fuel acc y).2 ∧
            (y ∈ S → y ∈ (dstep S r fuel acc y).2) := by
          unfold dstep
          by_cases h1 : y ∈ S ∧ y ∉ acc.2
          · rw [if_pos h1]
            have hcard : nV x < fuel + acc.2.card := by
              have := Finset.card_le_card hinv.1
              rw [Finset.card_insert_of_notMem hz] at this
              omega
            obtain ⟨d1, d2⟩ := ih acc.2 y h1.2 hcard
            refine ⟨⟨hinv.1.trans ((Finset.subset_insert _ _).trans d1), ?_⟩,
              (Finset.subset_insert _ _).trans d1, fun _ => d1 (Finset.mem_insert_self _ _)⟩
            intro y'' hy'' hn
            by_cases hm : y'' ∈ acc.2
            · intro y' hy' hyS
              exact (Finset.subset_insert _ _).trans d1 (hinv.2 y'' hm hn y' hy' hyS)
            · exact d2 y'' hy'' hm
          · rw [if_neg h1]
            refine ⟨hinv, subset_rfl, fun hy => ?_⟩
            by_contra hc'
            exact h1 ⟨hy, hc'⟩
        obtain ⟨e1, e2, e3⟩ := ihl _ hs.1
        refine ⟨e1, hs.2.1.trans e2, ?_⟩
        intro y' hy' hyS
        rcases List.mem_cons.1 hy' with rfl | hy'
        · exact e2 (hs.2.2 hyS)
        · exact e3 y' hy' hyS
    obtain ⟨⟨i1, i2⟩, -, i3⟩ := key (nbrs x z) (r z, insert z vis)
      ⟨subset_rfl, fun y hy hn => absurd hy hn⟩
    refine ⟨i1, fun y hy hv => ?_⟩
    by_cases hyz : y = z
    · subst hyz; exact i3
    · exact i2 y hy (by simp [hyz, hv])

/-- The vertices visited by the search writing `nodeWord w S r`, for `w ∈ S` with all of `S`
reachable from `w` in `Γ[S]`, are exactly `S`. -/
lemma dfs_visits (w : Fin (nV x)) (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool)
    (hw : w ∈ S) (hreach : ∀ y ∈ S, (Expo.restr (Γ x) S).Reachable w y) :
    (dfs x S r (nV x + 1) ∅ w).2 = S := by
  obtain ⟨c1, c2⟩ := dfs_closed S r (nV x + 1) ∅ w (Finset.notMem_empty _) (by simp)
  obtain ⟨-, s2, -⟩ := dfs_len S r (Finset.univ.sup fun y => (r y).length)
    (fun y => Finset.le_sup (f := fun y => (r y).length) (Finset.mem_univ y)) (nV x + 1) ∅ w
    (Finset.notMem_empty _)
  apply Finset.Subset.antisymm
  · intro y hy
    have := s2 hy
    simp only [Finset.empty_union, Finset.mem_insert] at this
    rcases this with rfl | h
    · exact hw
    · exact h
  · intro y hy
    obtain ⟨p⟩ := hreach y hy
    have walk : ∀ (a b : Fin (nV x)) (q : (Expo.restr (Γ x) S).Walk a b),
        a ∈ (dfs x S r (nV x + 1) ∅ w).2 → b ∈ (dfs x S r (nV x + 1) ∅ w).2 := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj q ihq =>
        intro ha
        apply ihq
        rename_i a' c _
        unfold Expo.restr at hadj
        rw [SimpleGraph.fromRel_adj] at hadj
        obtain ⟨-, ⟨hg, -, hc⟩ | ⟨hg, hc, -⟩⟩ := hadj
        · exact c2 a' ha (Finset.notMem_empty _) c (adj_mem_nbrs hg) hc
        · exact c2 a' ha (Finset.notMem_empty _) c (adj_mem_nbrs hg.symm) hc
    exact walk w y p (c1 (Finset.mem_insert_self _ _))

/-! ### Uniqueness of the reading -/

/-- **Node words are uniquely decodable**: two pairs satisfying the conditions of `PF.decNode`
with the same node word are equal. -/
theorem decNode_unique (w : Fin (nV x)) (S S' : Finset (Fin (nV x)))
    (r r' : Fin (nV x) → List Bool)
    (hw : w ∈ S) (hreach : ∀ y ∈ S, (Expo.restr (Γ x) S).Reachable w y)
    (hrec : ∀ y ∈ S, (decRec (C := C) y (r y)).isSome) (hnil : ∀ y ∉ S, r y = [])
    (hw' : w ∈ S') (hreach' : ∀ y ∈ S', (Expo.restr (Γ x) S').Reachable w y)
    (hrec' : ∀ y ∈ S', (decRec (C := C) y (r' y)).isSome) (hnil' : ∀ y ∉ S', r' y = [])
    (h : nodeWord x w S r = nodeWord x w S' r') : S = S' ∧ r = r' := by
  unfold nodeWord at h
  obtain ⟨e1, e2⟩ := dfs_unique (C := C) S S' r r' (fun y hy => recSet_of_decRec (hrec y hy))
    (fun y hy => recSet_of_decRec (hrec' y hy)) (nV x + 1) ∅ w hw hw' [] []
    (by simpa using h)
  have hv := dfs_visits w S r hw hreach
  have hv' := dfs_visits w S' r' hw' hreach'
  have hSS : S = S' := by rw [← hv, ← hv', e1]
  refine ⟨hSS, funext fun y => ?_⟩
  by_cases hy : y ∈ S
  · exact e2 y (by rw [hv]; exact hy) (Finset.notMem_empty _)
  · rw [hnil y hy, hnil' y (hSS ▸ hy)]

/-- `PF.decNode` inverts `nodeWord` on the pairs satisfying its conditions. -/
theorem decNode_nodeWord (w : Fin (nV x)) (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool)
    (hw : w ∈ S) (hreach : ∀ y ∈ S, (Expo.restr (Γ x) S).Reachable w y)
    (hrec : ∀ y ∈ S, (decRec (C := C) y (r y)).isSome) (hnil : ∀ y ∉ S, r y = []) :
    decNode (C := C) w (nodeWord x w S r) = some (S, r) := by
  have hex : ∃ S' : Finset (Fin (nV x)), ∃ r' : Fin (nV x) → List Bool, w ∈ S' ∧
      (∀ y ∈ S', (Expo.restr (Γ x) S').Reachable w y) ∧
      (∀ y ∈ S', (decRec (C := C) y (r' y)).isSome) ∧ (∀ y ∉ S', r' y = []) ∧
      nodeWord x w S' r' = nodeWord x w S r := ⟨S, r, hw, hreach, hrec, hnil, rfl⟩
  unfold decNode
  rw [dif_pos hex]
  obtain ⟨a1, a2, a3, a4, a5⟩ := hex.choose_spec.choose_spec
  obtain ⟨e1, e2⟩ := decNode_unique (C := C) w _ S _ r a1 a2 a3 a4 hw hreach hrec hnil a5
  exact congrArg some (Prod.ext e1 e2)

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.decNode_unique
#print axioms PaperII.Batch7.Proofs.decNode_nodeWord
