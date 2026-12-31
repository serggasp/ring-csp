import PaperII.Proofs.Enc7DecUnique
import PaperII.Proofs.Enc7RedIdCode
import PaperII.Proofs.Enc8PayloadG11

/-! `enc:bijection` (Part G), vertex part: **node words over `V^pot(𝔟)` are uniquely decodable**
(the paper: "given `v`, `E_v` is injective"; the docstring of `G.decNodeG` argues it, this file
proves it). Records `rec_z` are self-delimiting (prefix-free: a presence bit per slot, a relative
name, which is an Elias gamma number followed by a number of a width fixed by it, an entry of the
Part F format, and fixed-width bound records), so a node word is read from the front; the
depth-first search from `w` with fuel `|V^pot| + 1` visits exactly the vertices of `S` reachable
from `w` through `S` along record-listed neighbours. Hence two pairs `(S, r)`, `(S', r')`
satisfying the conditions of `decNodeG` with the same node word are equal (`decNodeG_unique`),
and `decNodeG` inverts `nodeWordG` on such pairs (`decNodeG_nodeWordG`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.Proofs

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-! ### Prefix-free relative names, entries and records -/

lemma natBitsV_length (m q : ℕ) : (G.natBits m q).length = m := by
  unfold G.natBits; simp

lemma pfree_gamma : PFree (fun a => ∃ c, a = Batch7.RedF.gamma c) := by
  rintro _ _ s t ⟨c, rfl⟩ ⟨c', rfl⟩ h
  rw [(RedIdCode.gamma_cancel c c' s t h).1]

lemma pfree_relName (z : PV x C b) : PFree (fun a => ∃ y, relName z y = a) := by
  refine pfree_mono (pfree_dep (P := fun a => ∃ c, a = Batch7.RedF.gamma c)
    (Q := fun a w => ∃ y, a = Batch7.RedF.gamma (pCls y) ∧
      G.natBits (Nat.clog 2 (nbrCls z (pCls y)).length) ((nbrCls z (pCls y)).idxOf y) = w)
    pfree_gamma ?_) ?_
  · rintro a - w w' s t ⟨y, ha, rfl⟩ ⟨y', ha', rfl⟩ h
    have hc : pCls y = pCls y' := (RedIdCode.gamma_cancel _ _ [] [] (by rw [← ha, ← ha'])).1
    refine (List.append_inj h ?_).1
    rw [natBitsV_length, natBitsV_length, hc]
  · rintro _ ⟨y, rfl⟩
    exact ⟨Batch7.RedF.gamma (pCls y),
      G.natBits (Nat.clog 2 (nbrCls z (pCls y)).length) ((nbrCls z (pCls y)).idxOf y),
      ⟨_, rfl⟩, ⟨y, rfl, rfl⟩, by rw [relName]⟩

lemma pfree_entS (z : PV x C b) (s : ESlot) :
    PFree (fun e => ∃ ei : EI x C, ei.WF s ∧ entryG z s (some ei) = e) := by
  by_cases hk : s.kind = 0
  · rintro _ _ u v ⟨ei, -, rfl⟩ ⟨ei', -, rfl⟩ -
    simp [entryG, hk]
  refine pfree_mono (pfree_dep
    (P := fun a => a.length = 1 + (if s.kind = 1 then dBG x C + 1 else 0))
    (Q := fun a w => (a.head? = some true ∧ w = []) ∨
      (a.head? = some false ∧ ∃ c : CodeW (wN x C), w = true :: Batch7.PF.codeWord (wN x C) c.1))
    (pfree_len _) ?_) ?_
  · rintro a - w w' u v hb hb' h
    rcases hb with ⟨h1, rfl⟩ | ⟨h1, c, rfl⟩ <;> rcases hb' with ⟨h1', rfl⟩ | ⟨h1', c', rfl⟩
    · rfl
    · rw [h1] at h1'; cases h1'
    · rw [h1] at h1'; cases h1'
    · simp only [List.cons_append, List.cons.injEq, true_and] at h
      rw [pfree_code (wN x C) _ _ u v ⟨c.1, c.2, rfl⟩ ⟨c'.1, c'.2, rfl⟩ h]
  · rintro _ ⟨ei, hwf, rfl⟩
    refine ⟨ei.mb :: (if s.kind = 1 then natBits (dBG x C) ((ei.j : ℕ) + 1) ++ [pinBit z ei] else []),
      if ei.mb then [] else true :: codePartG ei, ?_, ?_, ?_⟩
    · split_ifs <;> simp [natBitsV_length]; omega
    · cases hmb : ei.mb
      · right
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hwf.1.2 hmb)
        refine ⟨rfl, c, ?_⟩
        simp [codePartG, hmb, hc]
      · left; simp
    · simp [entryG, hk]

/-- The entries of slot `s` in the records of `z`. -/
def EntSet (z : PV x C b) (s : ESlot) : List Bool → Prop :=
  fun e => ∃ d : RecDG b z, d.WF ∧ entryG z s (d.fieldsAt s) = e

lemma pfree_ent (z : PV x C b) (s : ESlot) : PFree (EntSet z s) := by
  by_cases h1 : desSlot z = some s
  · refine pfree_mono (pfree_entS z s) ?_
    rintro _ ⟨d, hwf, rfl⟩
    have := hwf.1
    rw [h1] at this
    exact ⟨d.own, this, by simp [RecDG.fieldsAt, h1]⟩
  by_cases h2 : incSlot z = some s
  · refine pfree_mono (pfree_entS z s) ?_
    rintro _ ⟨d, hwf, rfl⟩
    have := hwf.2.1
    rw [h2] at this
    obtain ⟨ei, hei, hw⟩ := this
    exact ⟨ei, hw, by simp [RecDG.fieldsAt, h1, h2, hei]⟩
  · refine pfree_mono (pfree_len (entryG z s none).length) ?_
    rintro _ ⟨d, -, rfl⟩
    simp only [RecDG.fieldsAt, h1, h2, if_false]

/-- The words of slot `s` in the records of `z`. -/
def SlotSet (z : PV x C b) (s : ESlot) : List Bool → Prop :=
  fun w => w = [false] ∨ ∃ a e, (∃ y, relName z y = a) ∧ EntSet z s e ∧ w = true :: (a ++ e)

lemma pfree_slot (z : PV x C b) (s : ESlot) : PFree (SlotSet z s) := by
  have hP := pfree_dep (pfree_relName z) (fun _ _ => pfree_ent z s)
  rintro a a' u v ha ha' h
  rcases ha with rfl | ⟨p, e, hp, he, rfl⟩ <;> rcases ha' with rfl | ⟨p', e', hp', he', rfl⟩
  · rfl
  · simp at h
  · simp at h
  · simp only [List.cons_append, List.cons.injEq, true_and] at h
    have := hP (p ++ e) (p' ++ e') u v ⟨p, e, hp, he, rfl⟩ ⟨p', e', hp', he', rfl⟩ h
    rw [this]

/-- The records of a potential vertex `z`. -/
def RecSetG (z : PV x C b) : List Bool → Prop := fun w => ∃ d : RecDG b z, d.WF ∧ recWordG z d = w

lemma pfree_recG (z : PV x C b) : PFree (RecSetG z) := by
  refine pfree_mono (pfree_dep (pfree_flatMap (slotsOf b z) (SlotSet z) fun s _ => pfree_slot z s)
    (fun _ _ => pfree_len (if pKind z = 0 then dBG x C + dBG x C else 0))) ?_
  rintro _ ⟨d, hwf, rfl⟩
  refine ⟨_, _, ⟨_, ?_, rfl⟩, ?_, rfl⟩
  · intro s _
    show SlotSet z s (match d.nb s with
      | none => [false]
      | some w => true :: (relName z w ++ entryG z s (d.fieldsAt s)))
    cases d.nb s with
    | none => exact Or.inl rfl
    | some y => exact Or.inr ⟨_, _, ⟨y, rfl⟩, ⟨d, hwf, rfl⟩, rfl⟩
  · split_ifs <;> simp [natBitsV_length]

lemma recSetG_of_decRecG {z : PV x C b} {w : List Bool} (h : (decRecG z w).isSome) : RecSetG z w := by
  unfold decRecG at h
  split_ifs at h with hh
  · obtain ⟨d, h1, h2⟩ := hh
    exact ⟨d, h1, h2⟩
  · simp at h

/-! ### The depth-first search -/

/-- The step of the fold in `dfsG`. -/
def dstepG (S : Finset (PV x C b)) (r : PV x C b → List Bool) (fuel : ℕ)
    (acc : List Bool × Finset (PV x C b)) (y : PV x C b) : List Bool × Finset (PV x C b) :=
  if y ∈ S ∧ y ∉ acc.2 then
    (acc.1 ++ true :: (dfsG b S r fuel acc.2 y).1, (dfsG b S r fuel acc.2 y).2)
  else (acc.1 ++ [false], acc.2)

lemma dfsG_succ (S : Finset (PV x C b)) (r : PV x C b → List Bool) (fuel : ℕ)
    (vis : Finset (PV x C b)) (z : PV x C b) :
    dfsG b S r (fuel + 1) vis z = (nbrsW z (r z)).foldl (dstepG S r fuel) (r z, insert z vis) := rfl

lemma foldG_prefix (S : Finset (PV x C b)) (r : PV x C b → List Bool) (fuel : ℕ) :
    ∀ (l : List (PV x C b)) (acc : List Bool × Finset (PV x C b)),
      ∃ t, (l.foldl (dstepG S r fuel) acc).1 = acc.1 ++ t := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨[], by simp⟩
  | cons y l ih =>
    intro acc
    obtain ⟨t, ht⟩ := ih (dstepG S r fuel acc y)
    rw [List.foldl_cons, ht]
    unfold dstepG
    split_ifs
    · exact ⟨_, List.append_assoc _ _ _⟩
    · exact ⟨_, List.append_assoc _ _ _⟩

/-- Uniqueness of the reading: two runs of the search with the same word (up to a suffix) agree,
and so do their records on the newly visited vertices. -/
lemma dfsG_unique (S S' : Finset (PV x C b)) (r r' : PV x C b → List Bool)
    (hr : ∀ y ∈ S, RecSetG y (r y)) (hr' : ∀ y ∈ S', RecSetG y (r' y)) :
    ∀ fuel (vis : Finset (PV x C b)) (z : PV x C b), z ∈ S → z ∈ S' →
      ∀ s s', (dfsG b S r fuel vis z).1 ++ s = (dfsG b S' r' fuel vis z).1 ++ s' →
      dfsG b S r fuel vis z = dfsG b S' r' fuel vis z ∧
        ∀ y ∈ (dfsG b S r fuel vis z).2, y ∉ vis → r y = r' y := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis z _ _ s s' _
    exact ⟨rfl, fun y hy hv => absurd hy hv⟩
  | succ fuel ih =>
    intro vis z hz hz' s s' h
    have key : ∀ (l : List (PV x C b)) (acc : List Bool × Finset (PV x C b)),
        (l.foldl (dstepG S r fuel) acc).1 ++ s = (l.foldl (dstepG S' r' fuel) acc).1 ++ s' →
        l.foldl (dstepG S r fuel) acc = l.foldl (dstepG S' r' fuel) acc ∧
          ∀ y ∈ (l.foldl (dstepG S r fuel) acc).2, y ∉ acc.2 → r y = r' y := by
      intro l
      induction l with
      | nil => intro acc _; exact ⟨rfl, fun y hy hv => absurd hy hv⟩
      | cons y l ihl =>
        intro acc hacc
        simp only [List.foldl_cons] at hacc ⊢
        obtain ⟨t1, ht1⟩ := foldG_prefix S r fuel l (dstepG S r fuel acc y)
        obtain ⟨t2, ht2⟩ := foldG_prefix S' r' fuel l (dstepG S' r' fuel acc y)
        have hstep : dstepG S r fuel acc y = dstepG S' r' fuel acc y ∧
            ∀ y' ∈ (dstepG S r fuel acc y).2, y' ∉ acc.2 → r y' = r' y' := by
          rw [ht1, ht2] at hacc
          unfold dstepG at hacc ⊢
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
        obtain ⟨e1, e2⟩ := ihl (dstepG S r fuel acc y) hacc
        refine ⟨e1, fun y' hy' hv => ?_⟩
        by_cases hm : y' ∈ (dstepG S r fuel acc y).2
        · exact hstep.2 y' hm hv
        · exact e2 y' hy' hm
    rw [dfsG_succ, dfsG_succ] at h ⊢
    obtain ⟨t1, ht1⟩ := foldG_prefix S r fuel (nbrsW z (r z)) (r z, insert z vis)
    obtain ⟨t2, ht2⟩ := foldG_prefix S' r' fuel (nbrsW z (r' z)) (r' z, insert z vis)
    have hrz : r z = r' z := by
      rw [ht1, ht2] at h
      simp only [List.append_assoc] at h
      exact pfree_recG z _ _ _ _ (hr z hz) (hr' z hz') h
    rw [← hrz] at h ⊢
    obtain ⟨e1, e2⟩ := key (nbrsW z (r z)) (r z, insert z vis) h
    refine ⟨e1, fun y hy hv => ?_⟩
    by_cases hyz : y = z
    · rw [hyz]; exact hrz
    · exact e2 y hy (by simp [hyz, hv])

lemma card_PV_le (s : Finset (PV x C b)) : s.card ≤ nPV x C b := by
  have := Finset.card_le_univ s
  simpa using this

/-- Completeness of the search: with enough fuel, the visited set is closed under the listed
neighbours in `S` of newly visited vertices. -/
lemma dfsG_closed (S : Finset (PV x C b)) (r : PV x C b → List Bool) :
    ∀ fuel (vis : Finset (PV x C b)) (z : PV x C b), z ∉ vis → nPV x C b < fuel + vis.card →
      insert z vis ⊆ (dfsG b S r fuel vis z).2 ∧
      ∀ y ∈ (dfsG b S r fuel vis z).2, y ∉ vis → ∀ y' ∈ nbrsW y (r y), y' ∈ S →
        y' ∈ (dfsG b S r fuel vis z).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis z _ hc
    have := card_PV_le vis
    omega
  | succ fuel ih =>
    intro vis z hz hc
    rw [dfsG_succ]
    let Inv : List Bool × Finset (PV x C b) → Prop := fun acc =>
      insert z vis ⊆ acc.2 ∧ ∀ y ∈ acc.2, y ∉ insert z vis → ∀ y' ∈ nbrsW y (r y), y' ∈ S → y' ∈ acc.2
    have key : ∀ (l : List (PV x C b)) (acc : List Bool × Finset (PV x C b)), Inv acc →
        Inv (l.foldl (dstepG S r fuel) acc) ∧ acc.2 ⊆ (l.foldl (dstepG S r fuel) acc).2 ∧
        ∀ y' ∈ l, y' ∈ S → y' ∈ (l.foldl (dstepG S r fuel) acc).2 := by
      intro l
      induction l with
      | nil => intro acc h; exact ⟨h, subset_rfl, by simp⟩
      | cons y l ihl =>
        intro acc hinv
        simp only [List.foldl_cons]
        have hs : Inv (dstepG S r fuel acc y) ∧ acc.2 ⊆ (dstepG S r fuel acc y).2 ∧
            (y ∈ S → y ∈ (dstepG S r fuel acc y).2) := by
          unfold dstepG
          by_cases h1 : y ∈ S ∧ y ∉ acc.2
          · rw [if_pos h1]
            have hcard : nPV x C b < fuel + acc.2.card := by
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
    obtain ⟨⟨i1, i2⟩, -, i3⟩ := key (nbrsW z (r z)) (r z, insert z vis)
      ⟨subset_rfl, fun y hy hn => absurd hy hn⟩
    refine ⟨i1, fun y hy hv => ?_⟩
    by_cases hyz : y = z
    · subst hyz; exact i3
    · exact i2 y hy (by simp [hyz, hv])

/-- The vertices visited by the search writing `nodeWordG w S r`, for `w ∈ S` with all of `S`
reachable from `w` through `S` along listed neighbours, are exactly `S`. -/
lemma dfsG_visits (w : PV x C b) (S : Finset (PV x C b)) (r : PV x C b → List Bool)
    (hw : w ∈ S) (hreach : ∀ y ∈ S, Relation.ReflTransGen (fun a c => c ∈ S ∧ c ∈ nbrsW a (r a)) w y) :
    (dfsG b S r (nPV x C b + 1) ∅ w).2 = S := by
  obtain ⟨c1, c2⟩ := dfsG_closed S r (nPV x C b + 1) ∅ w (Finset.notMem_empty _) (by simp)
  obtain ⟨-, s2, -⟩ := Enc8PayloadG.dfsG_len S r (Finset.univ.sup fun y => (r y).length)
    (fun y => Finset.le_sup (f := fun y => (r y).length) (Finset.mem_univ y)) (nPV x C b + 1) ∅ w
    (Finset.notMem_empty _)
  apply Finset.Subset.antisymm
  · intro y hy
    have := s2 hy
    simp only [Finset.empty_union, Finset.mem_insert] at this
    rcases this with rfl | h
    · exact hw
    · exact h
  · have key : ∀ y, Relation.ReflTransGen (fun a c => c ∈ S ∧ c ∈ nbrsW a (r a)) w y →
        y ∈ (dfsG b S r (nPV x C b + 1) ∅ w).2 := by
      intro y hR
      induction hR with
      | refl => exact c1 (Finset.mem_insert_self _ _)
      | tail _ hst ih => exact c2 _ ih (Finset.notMem_empty _) _ hst.2 hst.1
    exact fun y hy => key y (hreach y hy)

/-! ### Uniqueness of the reading -/

/-- **Node words over `V^pot(𝔟)` are uniquely decodable**: two pairs satisfying the conditions of
`decNodeG` with the same node word are equal. -/
theorem decNodeG_unique (w : PV x C b) (S S' : Finset (PV x C b)) (r r' : PV x C b → List Bool)
    (hw : w ∈ S)
    (hreach : ∀ y ∈ S, Relation.ReflTransGen (fun a c => c ∈ S ∧ c ∈ nbrsW a (r a)) w y)
    (hrec : ∀ y ∈ S, (decRecG y (r y)).isSome) (hnil : ∀ y ∉ S, r y = [])
    (hw' : w ∈ S')
    (hreach' : ∀ y ∈ S', Relation.ReflTransGen (fun a c => c ∈ S' ∧ c ∈ nbrsW a (r' a)) w y)
    (hrec' : ∀ y ∈ S', (decRecG y (r' y)).isSome) (hnil' : ∀ y ∉ S', r' y = [])
    (h : nodeWordG b w S r = nodeWordG b w S' r') : S = S' ∧ r = r' := by
  unfold nodeWordG at h
  obtain ⟨e1, e2⟩ := dfsG_unique S S' r r' (fun y hy => recSetG_of_decRecG (hrec y hy))
    (fun y hy => recSetG_of_decRecG (hrec' y hy)) (nPV x C b + 1) ∅ w hw hw' [] []
    (by simpa using h)
  have hv := dfsG_visits w S r hw hreach
  have hv' := dfsG_visits w S' r' hw' hreach'
  have hSS : S = S' := by rw [← hv, ← hv', e1]
  refine ⟨hSS, funext fun y => ?_⟩
  by_cases hy : y ∈ S
  · exact e2 y (by rw [hv]; exact hy) (Finset.notMem_empty _)
  · rw [hnil y hy, hnil' y (hSS ▸ hy)]

/-- **`decNodeG` inverts `nodeWordG`** on the pairs satisfying its conditions. -/
theorem decNodeG_nodeWordG (w : PV x C b) (S : Finset (PV x C b)) (r : PV x C b → List Bool)
    (hw : w ∈ S)
    (hreach : ∀ y ∈ S, Relation.ReflTransGen (fun a c => c ∈ S ∧ c ∈ nbrsW a (r a)) w y)
    (hrec : ∀ y ∈ S, (decRecG y (r y)).isSome) (hnil : ∀ y ∉ S, r y = []) :
    decNodeG w (nodeWordG b w S r) = some (S, r) := by
  have hex : ∃ S' : Finset (PV x C b), ∃ r' : PV x C b → List Bool, w ∈ S' ∧
      (∀ y ∈ S', Relation.ReflTransGen (fun a c => c ∈ S' ∧ c ∈ nbrsW a (r' a)) w y) ∧
      (∀ y ∈ S', (decRecG y (r' y)).isSome) ∧ (∀ y ∉ S', r' y = []) ∧
      nodeWordG b w S' r' = nodeWordG b w S r := ⟨S, r, hw, hreach, hrec, hnil, rfl⟩
  unfold decNodeG
  rw [dif_pos hex]
  obtain ⟨a1, a2, a3, a4, a5⟩ := hex.choose_spec.choose_spec
  obtain ⟨e1, e2⟩ := decNodeG_unique w _ S _ r a1 a2 a3 a4 hw hreach hrec hnil a5
  exact congrArg some (Prod.ext e1 e2)

/-- A decoded node word satisfies the conditions of `decNodeG` and gives back the word. -/
theorem decNodeG_spec {w : PV x C b} {p : List Bool} {S : Finset (PV x C b)} {r : PV x C b → List Bool}
    (h : decNodeG w p = some (S, r)) :
    w ∈ S ∧ (∀ y ∈ S, Relation.ReflTransGen (fun a c => c ∈ S ∧ c ∈ nbrsW a (r a)) w y) ∧
      (∀ y ∈ S, (decRecG y (r y)).isSome) ∧ (∀ y ∉ S, r y = []) ∧ nodeWordG b w S r = p := by
  unfold decNodeG at h
  split at h
  · rename_i hh
    cases h
    exact hh.choose_spec.choose_spec
  · cases h

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.decNodeG_unique
#print axioms PaperII.Batch8.G.BijG.decNodeG_nodeWordG
#print axioms PaperII.Batch8.G.BijG.decNodeG_spec
