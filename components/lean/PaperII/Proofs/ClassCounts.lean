/-
Proof of `cor:class-counts`, reduction form (`PaperII.Batch3.CorClassCountsR`). Does not depend on
`TandonHyp`.

* `Circ`: a list of gates in which every gate either defines the next `k` fresh variables from the
  earlier ones (adders: `k = 2`, multiplexer gates: `k = 1`) or is a test (`k = 0`). Existence and
  uniqueness of the extension at which every defining gate is `1` (`circ_exists`, `circ_uniq`).
* `level_sum`, `tree_sum`: the adders preserve the weighted bit sum, so the bits `b_w` are the binary
  digits of `|U ∩ V_i|`; `mux_val`: the multiplexers evaluate `g_i` there.
-/
import PaperII.Proofs.ConnTools
import PaperII.Proofs.ConnCommon

namespace PaperII.Batch3.ClassCountsProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch3.ClassCounts

/-! ## Circuits -/

/-- `g` reads only the variables of its list. -/
def Reads (g : Gate) : Prop := ∀ B B' : ℕ → Bool, (∀ j ∈ g.1, B j = B' j) → g.2 B = g.2 B'

/-- `g` has values `0` and `1`. -/
def Bin (g : Gate) : Prop := ∀ B, g.2 B = 0 ∨ g.2 B = 1

/-- `g` defines the variables `f, …, f+k-1` from the variables below `f`. -/
def DefG (g : Gate) (f k : ℕ) : Prop :=
  (∀ B : ℕ → Bool, ∃ B' : ℕ → Bool, (∀ j, (j < f ∨ f + k ≤ j) → B' j = B j) ∧ g.2 B' = 1) ∧
  (∀ B B' : ℕ → Bool, (∀ j < f, B j = B' j) → g.2 B = 1 → g.2 B' = 1 → ∀ j < f + k, B j = B' j)

/-- A circuit with fresh variables from `f` on. -/
def Circ : List (Gate × ℕ × Bool) → ℕ → Prop
  | [], _ => True
  | (g, k, d) :: L, f => Reads g ∧ Bin g ∧ (∀ j ∈ g.1, j < f + k) ∧ (d = false → k = 0) ∧
      (d = true → DefG g f k) ∧ Circ L (f + k)

/-- Number of variables defined. -/
def tot (L : List (Gate × ℕ × Bool)) : ℕ := (L.map fun e => e.2.1).sum

/-- Every defining gate is `1`. -/
def AllDef (L : List (Gate × ℕ × Bool)) (B : ℕ → Bool) : Prop := ∀ e ∈ L, e.2.2 = true → e.1.2 B = 1

lemma tot_cons (e : Gate × ℕ × Bool) (L : List (Gate × ℕ × Bool)) : tot (e :: L) = e.2.1 + tot L := by
  simp [tot]

lemma tot_append (L1 L2 : List (Gate × ℕ × Bool)) : tot (L1 ++ L2) = tot L1 + tot L2 := by
  simp [tot]

lemma circ_append : ∀ (L1 L2 : List (Gate × ℕ × Bool)) (f : ℕ),
    Circ (L1 ++ L2) f ↔ Circ L1 f ∧ Circ L2 (f + tot L1)
  | [], L2, f => by simp [Circ, tot]
  | (g, k, d) :: L1, L2, f => by
    simp only [List.cons_append, Circ, tot_cons]
    rw [circ_append L1 L2 (f + k), add_assoc]
    tauto

theorem circ_exists : ∀ (L : List (Gate × ℕ × Bool)) (f : ℕ), Circ L f →
    ∀ B : ℕ → Bool, ∃ B' : ℕ → Bool, (∀ j < f, B' j = B j) ∧ AllDef L B'
  | [], f, _ => fun B => ⟨B, fun _ _ => rfl, fun e he => absurd he List.not_mem_nil⟩
  | (g, k, d) :: L, f, h => fun B => by
    obtain ⟨hR, _, hv, hd0, hd1, hL⟩ := h
    cases d with
    | false =>
      have hk := hd0 rfl
      subst hk
      obtain ⟨B2, h2, h3⟩ := circ_exists L (f + 0) hL B
      refine ⟨B2, fun j hj => h2 j (by omega), ?_⟩
      intro e he hed
      rcases List.mem_cons.1 he with rfl | he
      · simp at hed
      · exact h3 e he hed
    | true =>
      obtain ⟨B1, h1, hg⟩ := (hd1 rfl).1 B
      obtain ⟨B2, h2, h3⟩ := circ_exists L (f + k) hL B1
      refine ⟨B2, fun j hj => (h2 j (by omega)).trans (h1 j (Or.inl hj)), ?_⟩
      intro e he hed
      rcases List.mem_cons.1 he with rfl | he
      · show g.2 B2 = 1
        rw [hR B2 B1 fun j hj => h2 j (hv j hj)]; exact hg
      · exact h3 e he hed

theorem circ_uniq : ∀ (L : List (Gate × ℕ × Bool)) (f : ℕ), Circ L f →
    ∀ B B' : ℕ → Bool, (∀ j < f, B j = B' j) → AllDef L B → AllDef L B' → ∀ j < f + tot L, B j = B' j
  | [], f, _ => fun B B' h _ _ j hj => h j (by simpa [tot] using hj)
  | (g, k, d) :: L, f, h => fun B B' hB h1 h2 => by
    obtain ⟨_, _, _, hd0, hd1, hL⟩ := h
    rw [tot_cons, ← add_assoc]
    apply circ_uniq L (f + k) hL B B' _ (fun e he => h1 e (List.mem_cons_of_mem _ he))
      (fun e he => h2 e (List.mem_cons_of_mem _ he))
    cases d with
    | false => have hk := hd0 rfl; subst hk; simpa using hB
    | true =>
      exact (hd1 rfl).2 B B' hB (h1 _ (List.mem_cons_self ..) rfl) (h2 _ (List.mem_cons_self ..) rfl)

theorem circ_vars : ∀ (L : List (Gate × ℕ × Bool)) (f : ℕ), Circ L f →
    ∀ e ∈ L, Reads e.1 ∧ Bin e.1 ∧ ∀ j ∈ e.1.1, j < f + tot L
  | [], _, _ => fun e he => absurd he List.not_mem_nil
  | (g, k, d) :: L, f, h => fun e he => by
    obtain ⟨hR, hB, hv, _, _, hL⟩ := h
    rw [tot_cons]
    show _ ∧ _ ∧ ∀ j ∈ e.1.1, j < f + (k + tot L)
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨hR, hB, fun j hj => by have := hv j hj; omega⟩
    · obtain ⟨a, b, c⟩ := circ_vars L (f + k) hL e he
      exact ⟨a, b, fun j hj => by have := c j hj; omega⟩

/-! ## Adders -/

lemma bn_le (x : Bool) : bn x ≤ 1 := by cases x <;> decide

lemma bn_unique (x y x' y' : Bool) (h : bn x + 2 * bn y = bn x' + 2 * bn y') : x = x' ∧ y = y' := by
  revert h; revert x y x' y'; decide

lemma adder_def (f : ℕ) (S : (ℕ → Bool) → ℕ) (hS : ∀ B, S B ≤ 3)
    (hSr : ∀ B B' : ℕ → Bool, (∀ j < f, B j = B' j) → S B = S B') (g : Gate)
    (hg : ∀ B, g.2 B = if S B = bn (B f) + 2 * bn (B (f + 1)) then 1 else 0) : Bin g ∧ DefG g f 2 := by
  refine ⟨fun B => by rw [hg]; split_ifs <;> simp, ?_, ?_⟩
  · intro B
    set B' : ℕ → Bool := fun j => if j = f then decide (S B % 2 = 1) else
      if j = f + 1 then decide (2 ≤ S B) else B j with hB'
    have e1 : B' f = decide (S B % 2 = 1) := by simp [hB']
    have e2 : B' (f + 1) = decide (2 ≤ S B) := by simp [hB']
    have e3 : ∀ j, (j < f ∨ f + 2 ≤ j) → B' j = B j := by
      intro j hj; simp only [hB']; rw [if_neg (by omega), if_neg (by omega)]
    refine ⟨B', e3, ?_⟩
    rw [hg, if_pos]
    rw [hSr _ B (fun j hj => e3 j (Or.inl hj)), e1, e2]
    have := hS B
    interval_cases (S B) <;> decide
  · intro B B' hB h1 h2 j hj
    rw [hg] at h1 h2
    have e1 : S B = bn (B f) + 2 * bn (B (f + 1)) := by
      by_contra hc; rw [if_neg hc] at h1; norm_num at h1
    have e2 : S B' = bn (B' f) + 2 * bn (B' (f + 1)) := by
      by_contra hc; rw [if_neg hc] at h2; norm_num at h2
    rw [hSr B B' hB] at e1
    obtain ⟨u1, u2⟩ := bn_unique _ _ _ _ (e1.symm.trans e2)
    rcases (show j < f ∨ j = f ∨ j = f + 1 by omega) with h | rfl | rfl
    · exact hB j h
    · exact u1
    · exact u2

lemma fa_props (a b c f : ℕ) (ha : a < f) (hb : b < f) (hc : c < f) :
    Reads (fullAdder a b c f (f + 1)) ∧ Bin (fullAdder a b c f (f + 1)) ∧
      (∀ j ∈ (fullAdder a b c f (f + 1)).1, j < f + 2) ∧ DefG (fullAdder a b c f (f + 1)) f 2 := by
  have hd := adder_def f (fun B => bn (B a) + bn (B b) + bn (B c))
    (fun B => by have := bn_le (B a); have := bn_le (B b); have := bn_le (B c); omega)
    (fun B B' h => by simp only [h a ha, h b hb, h c hc]) (fullAdder a b c f (f + 1)) (fun B => rfl)
  refine ⟨fun B B' h => ?_, hd.1, fun j hj => ?_, hd.2⟩
  · simp only [fullAdder, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rw [h a (by simp), h b (by simp), h c (by simp), h f (by simp), h (f + 1) (by simp)]
  · simp only [fullAdder, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega

lemma ha_props (a b f : ℕ) (ha : a < f) (hb : b < f) :
    Reads (halfAdder a b f (f + 1)) ∧ Bin (halfAdder a b f (f + 1)) ∧
      (∀ j ∈ (halfAdder a b f (f + 1)).1, j < f + 2) ∧ DefG (halfAdder a b f (f + 1)) f 2 := by
  have hd := adder_def f (fun B => bn (B a) + bn (B b))
    (fun B => by have := bn_le (B a); have := bn_le (B b); omega)
    (fun B B' h => by simp only [h a ha, h b hb]) (halfAdder a b f (f + 1)) (fun B => rfl)
  refine ⟨fun B B' h => ?_, hd.1, fun j hj => ?_, hd.2⟩
  · simp only [halfAdder, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rw [h a (by simp), h b (by simp), h f (by simp), h (f + 1) (by simp)]
  · simp only [halfAdder, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega

/-- The annotated adders. -/
def annA (G : List Gate) : List (Gate × ℕ × Bool) := G.map fun g => (g, 2, true)

lemma tot_annA (G : List Gate) : tot (annA G) = 2 * G.length := by
  induction G with
  | nil => simp [tot, annA]
  | cons g G ih => simp only [annA, List.map_cons, tot_cons] at ih ⊢; rw [ih]; simp; ring

lemma level_struct (L : List ℕ) (f : ℕ) :
    (adderLevel L f).2.2.2 = f + 2 * (adderLevel L f).1.length ∧
    (adderLevel L f).1.length = L.length / 2 ∧ (adderLevel L f).2.2.1.length = L.length / 2 ∧
    (adderLevel L f).2.1.length = min L.length 1 ∧ (∀ g ∈ (adderLevel L f).1, g.1.length ≤ 5) ∧
    ∀ a ∈ (adderLevel L f).2.1 ++ (adderLevel L f).2.2.1, a ∈ L ∨ (f ≤ a ∧ a < (adderLevel L f).2.2.2) := by
  induction L, f using adderLevel.induct with
  | case1 f => simp [adderLevel]
  | case2 a f => simp [adderLevel]
  | case3 a b f => simp [adderLevel, halfAdder]
  | case4 a b c rest f ih =>
    rw [adderLevel.eq_4]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at h2 h3 h4 ⊢
    refine ⟨by rw [h1]; ring, by omega, by omega, by omega, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · simp [fullAdder]
      · exact h5 g hg
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · rcases h6 x (List.mem_append_left _ hx) with hx | hx
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · simp [hx]
          · right; omega
        · right; omega
      · right; omega
      · rcases h6 x (List.mem_append_right _ hx) with hx | hx
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · simp [hx]
          · right; omega
        · right; omega

lemma level_circ (L : List ℕ) (f : ℕ) (hL : ∀ a ∈ L, a < f) :
    Circ (annA (adderLevel L f).1) f ∧
    ∀ B, AllDef (annA (adderLevel L f).1) B →
      (L.map fun a => bn (B a)).sum = ((adderLevel L f).2.1.map fun a => bn (B a)).sum +
        2 * ((adderLevel L f).2.2.1.map fun a => bn (B a)).sum := by
  induction L, f using adderLevel.induct with
  | case1 f => simp [adderLevel, annA, Circ]
  | case2 a f => simp [adderLevel, annA, Circ]
  | case3 a b f =>
    obtain ⟨p1, p2, p3, p4⟩ := ha_props a b f (hL a (by simp)) (hL b (by simp))
    have e : adderLevel [a, b] f = ([halfAdder a b f (f + 1)], [f], [f + 1], f + 2) := by
      rw [adderLevel]
    rw [e]
    simp only [annA, List.map_cons, List.map_nil]
    refine ⟨⟨p1, p2, p3, by simp, fun _ => p4, trivial⟩, fun B hB => ?_⟩
    have := hB (halfAdder a b f (f + 1), 2, true) (List.mem_singleton_self _) rfl
    simp only [halfAdder] at this
    split_ifs at this with h
    · simp [h]
    · norm_num at this
  | case4 a b c rest f ih =>
    rw [adderLevel.eq_4]
    have hL' : ∀ x ∈ rest ++ [f], x < f + 2 := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have := hL x (by simp [hx]); omega
      · omega
    obtain ⟨c1, c2⟩ := ih hL'
    obtain ⟨p1, p2, p3, p4⟩ := fa_props a b c f (hL a (by simp)) (hL b (by simp)) (hL c (by simp))
    refine ⟨⟨p1, p2, p3, by simp, fun _ => p4, c1⟩, fun B hB => ?_⟩
    have hfa := hB _ (List.mem_cons_self ..) rfl
    have h2 := c2 B (fun e he hed => hB e (List.mem_cons_of_mem _ he) hed)
    simp only [fullAdder] at hfa
    split_ifs at hfa with h
    · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil] at h2 ⊢
      omega
    · norm_num at hfa

/-- The number with binary digits `B(b_0), B(b_1), …`. -/
def wsum (B : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | b :: bs => bn (B b) + 2 * wsum B bs

lemma annA_append (G1 G2 : List Gate) : annA (G1 ++ G2) = annA G1 ++ annA G2 := by
  simp [annA]

lemma allDef_append (L1 L2 : List (Gate × ℕ × Bool)) (B : ℕ → Bool) :
    AllDef (L1 ++ L2) B ↔ AllDef L1 B ∧ AllDef L2 B := by
  unfold AllDef
  simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    exacts [h1 e he, h2 e he]

lemma tree_props : ∀ (fuel : ℕ) (L : List ℕ) (f : ℕ), (∀ a ∈ L, a < f) → L.length < fuel →
    Circ (annA (adderTree fuel L f).1) f ∧
    (adderTree fuel L f).2.2 = f + 2 * (adderTree fuel L f).1.length ∧
    (∀ a ∈ (adderTree fuel L f).2.1, a < (adderTree fuel L f).2.2) ∧
    (∀ g ∈ (adderTree fuel L f).1, g.1.length ≤ 5) ∧
    (L ≠ [] → (adderTree fuel L f).1.length + 1 ≤ L.length ∧
      2 ^ (adderTree fuel L f).2.1.length ≤ 2 * L.length ∧ 1 ≤ (adderTree fuel L f).2.1.length) ∧
    (L = [] → (adderTree fuel L f).1 = [] ∧ (adderTree fuel L f).2.1 = []) ∧
    ∀ B, AllDef (annA (adderTree fuel L f).1) B →
      (L.map fun a => bn (B a)).sum = wsum B (adderTree fuel L f).2.1
  | 0, L, f, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, L, f, hL, hfuel => by
    rw [adderTree.eq_2]
    by_cases hE : L.isEmpty = true
    · rw [if_pos hE]
      have : L = [] := List.isEmpty_iff.1 hE
      subst this
      simp [annA, Circ, wsum]
    · rw [if_neg hE]
      dsimp only
      have hne : L ≠ [] := fun h => hE (List.isEmpty_iff.2 h)
      have hlen : 1 ≤ L.length := List.length_pos_iff.2 hne
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := level_struct L f
      obtain ⟨c1, c2⟩ := level_circ L f hL
      set r := adderLevel L f with hr
      have hc : ∀ a ∈ r.2.2.1, a < r.2.2.2 := by
        intro a ha
        rcases s6 a (List.mem_append_right _ ha) with ha | ha
        · have := hL a ha; omega
        · exact ha.2
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := tree_props fuel r.2.2.1 r.2.2.2 hc (by omega)
      set q := adderTree fuel r.2.2.1 r.2.2.2 with hq
      have hrem : ∃ x, r.2.1 = [x] := by
        match h : r.2.1, s4 with
        | [x], _ => exact ⟨x, rfl⟩
        | [], h4 => simp at h4; omega
        | _ :: _ :: _, h4 => simp at h4; omega
      obtain ⟨x, hx⟩ := hrem
      have hxlt : x < r.2.2.2 := by
        rcases s6 x (List.mem_append_left _ (by rw [hx]; simp)) with h | h
        · have := hL x h; omega
        · exact h.2
      refine ⟨?_, ?_, ?_, ?_, ?_, fun h => absurd h hne, ?_⟩
      · rw [annA_append, circ_append, tot_annA]
        exact ⟨c1, by rw [← s1]; exact t1⟩
      · rw [t2, List.length_append]; omega
      · intro a ha
        rw [hx] at ha
        rcases List.mem_append.1 ha with ha | ha
        · rw [List.mem_singleton.1 ha]; omega
        · exact t3 a ha
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        exacts [s5 g hg, t4 g hg]
      · intro _
        rw [List.length_append, hx, List.length_append, List.length_singleton]
        by_cases hc0 : r.2.2.1 = []
        · obtain ⟨e1, e2⟩ := t6 hc0
          rw [e1, e2]
          have : r.2.2.1.length = 0 := by rw [hc0]; rfl
          simp only [List.length_nil]; omega
        · obtain ⟨u1, u2, _⟩ := t5 hc0
          refine ⟨by omega, ?_, by omega⟩
          rw [pow_add, pow_one]
          omega
      · intro B hB
        rw [annA_append, allDef_append] at hB
        rw [c2 B hB.1, t7 B hB.2, hx]
        simp [wsum]

/-! ## Multiplexers -/

/-- A gate `1[B(f) = V(B)]` with `V` reading only variables below `f`. -/
lemma def1 (f : ℕ) (V : (ℕ → Bool) → Bool) (hV : ∀ B B' : ℕ → Bool, (∀ j < f, B j = B' j) → V B = V B')
    (g : Gate) (hg : ∀ B, g.2 B = if B f = V B then 1 else 0) : Bin g ∧ DefG g f 1 := by
  refine ⟨fun B => by rw [hg]; split_ifs <;> simp, ?_, ?_⟩
  · intro B
    have hu : ∀ j, j ≠ f → Function.update B f (V B) j = B j := fun j hj =>
      Function.update_of_ne hj _ _
    refine ⟨Function.update B f (V B), fun j hj => hu j (by omega), ?_⟩
    rw [hg, Function.update_self, if_pos]
    exact (hV _ _ fun j hj => hu j (by omega)).symm
  · intro B B' hB h1 h2 j hj
    rw [hg] at h1 h2
    have e1 : B f = V B := by by_contra hc; rw [if_neg hc] at h1; norm_num at h1
    have e2 : B' f = V B' := by by_contra hc; rw [if_neg hc] at h2; norm_num at h2
    rcases (show j < f ∨ j = f by omega) with h | rfl
    · exact hB j h
    · rw [e1, e2, hV B B' hB]

lemma circ_seq (g : ℕ → Gate) (f : ℕ) : ∀ n : ℕ,
    (∀ p < n, Reads (g p) ∧ Bin (g p) ∧ (∀ j ∈ (g p).1, j < f + p + 1) ∧ DefG (g p) (f + p) 1) →
    Circ ((List.range n).map fun p => (g p, 1, true)) f ∧ tot ((List.range n).map fun p => (g p, 1, true)) = n
  | 0, _ => by simp [Circ, tot]
  | n + 1, h => by
    obtain ⟨c1, c2⟩ := circ_seq g f n fun p hp => h p (by omega)
    rw [List.range_succ, List.map_append, circ_append, tot_append, c2]
    obtain ⟨h1, h2, h3, h4⟩ := h n (by omega)
    refine ⟨⟨c1, h1, h2, fun j hj => by have := h3 j hj; omega, by simp, fun _ => h4, trivial⟩, ?_⟩
    simp [tot]

/-- The index `o_{ℓ,p}`. -/
def oo (β base l p : ℕ) : ℕ := base + (2 ^ β - 2 ^ (β - l + 1)) + p

/-- The leaf gate. -/
def leafG (g : ℕ → Bool) (bs : List ℕ) (base p : ℕ) : Gate :=
  ([bs.getD 0 0, oo bs.length base 1 p], fun B =>
    if B (oo bs.length base 1 p) = g (2 * p + bn (B (bs.getD 0 0))) then 1 else 0)

/-- The inner gate. -/
def innerG (bs : List ℕ) (base l p : ℕ) : Gate :=
  ([bs.getD (l - 1) 0, oo bs.length base (l - 1) (2 * p), oo bs.length base (l - 1) (2 * p + 1),
      oo bs.length base l p], fun B =>
    if B (oo bs.length base l p) = (if B (bs.getD (l - 1) 0) then B (oo bs.length base (l - 1) (2 * p + 1))
      else B (oo bs.length base (l - 1) (2 * p))) then 1 else 0)

/-- The root gate. -/
def rootG (bs : List ℕ) (base : ℕ) : Gate :=
  ([oo bs.length base bs.length 0], fun B => if B (oo bs.length base bs.length 0) then 1 else 0)

/-- The inner gates. -/
def innerL (bs : List ℕ) (base : ℕ) : ℕ → List Gate
  | 0 => []
  | m + 1 => innerL bs base m ++ (List.range (2 ^ (bs.length - (2 + m)))).map (innerG bs base (2 + m))

lemma innerL_eq (bs : List ℕ) (base : ℕ) : ∀ m, innerL bs base m =
    (List.range' 2 m).flatMap fun l => (List.range (2 ^ (bs.length - l))).map (innerG bs base l)
  | 0 => rfl
  | m + 1 => by
    rw [innerL, innerL_eq bs base m, List.range'_concat, List.flatMap_append]
    simp

lemma mux_eq (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) :
    muxGates g bs base = ((List.range (2 ^ (bs.length - 1))).map (leafG g bs base) ++
      innerL bs base (bs.length - 1) ++ [rootG bs base], base + 2 ^ bs.length - 1) := by
  rw [innerL_eq]; rfl

lemma oo_one (β base p : ℕ) (hβ : 1 ≤ β) : oo β base 1 p = base + p := by
  unfold oo; rw [show β - 1 + 1 = β by omega]; simp

lemma oo_succ (β base l p : ℕ) (hl : 1 ≤ l) (hlβ : l < β) :
    oo β base (l + 1) p = oo β base l (2 ^ (β - l) + p) := by
  unfold oo
  have h1 : β - (l + 1) + 1 = β - l := by omega
  have h2 : β - l + 1 = (β - l) + 1 := rfl
  rw [h1, h2, pow_succ]
  have : 2 ^ (β - l) ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ (β - l) * 2 ≤ 2 ^ β := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Start of layer `ℓ`. -/
lemma oo_le (β base l p : ℕ) : base + p ≤ oo β base l p := by unfold oo; omega

lemma oo_top (β base : ℕ) (hβ : 1 ≤ β) : oo β base β 0 + 1 = base + 2 ^ β - 1 := by
  unfold oo
  rw [show β - β + 1 = 1 by omega, pow_one]
  have : 2 ≤ 2 ^ β := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) hβ
  omega

/-- Start of layer `ℓ` (`S (β+1)` is the end). -/
def St (β base l : ℕ) : ℕ := base + (2 ^ β - 2 ^ (β + 1 - l))

lemma ooS (β base l p : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ β) : oo β base l p = St β base l + p := by
  unfold oo St; rw [show β - l + 1 = β + 1 - l by omega]

lemma St_succ (β base l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ β) : St β base (l + 1) = St β base l + 2 ^ (β - l) := by
  unfold St
  rw [show β + 1 - l = (β - l) + 1 by omega, show β + 1 - (l + 1) = β - l by omega, pow_succ]
  have : 2 ^ (β - l) * 2 ≤ 2 ^ β := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma St_one (β base : ℕ) : St β base 1 = base := by simp [St]

lemma St_mono (β base l l' : ℕ) (h : l ≤ l') : St β base l ≤ St β base l' := by
  unfold St
  have : 2 ^ (β + 1 - l') ≤ 2 ^ (β + 1 - l) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma St_end (β base : ℕ) : St β base (β + 1) = base + 2 ^ β - 1 := by
  unfold St; simp only [Nat.sub_self, pow_zero]
  have : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  omega

/-- The annotated multiplexer gates. -/
def annM (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) : List (Gate × ℕ × Bool) :=
  ((List.range (2 ^ (bs.length - 1))).map (leafG g bs base)).map (fun x => (x, 1, true)) ++
    (innerL bs base (bs.length - 1)).map (fun x => (x, 1, true)) ++ [(rootG bs base, 0, false)]

lemma annM_gates (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) :
    (annM g bs base).map (·.1) = (muxGates g bs base).1 := by
  rw [mux_eq]; simp [annM, Function.comp_def]

lemma leaf_circ (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) (hβ : 1 ≤ bs.length)
    (hb : ∀ w, bs.getD w 0 < base) :
    Circ (((List.range (2 ^ (bs.length - 1))).map (leafG g bs base)).map (fun x => (x, 1, true))) base ∧
    tot (((List.range (2 ^ (bs.length - 1))).map (leafG g bs base)).map (fun x => (x, 1, true))) =
      2 ^ (bs.length - 1) := by
  rw [List.map_map]
  apply circ_seq (leafG g bs base) base
  intro p _
  have ho : oo bs.length base 1 p = base + p := oo_one _ _ _ hβ
  have hb0 := hb 0
  have hd := def1 (base + p) (fun B => g (2 * p + bn (B (bs.getD 0 0))))
    (fun B B' h => by rw [h (bs.getD 0 0) (by omega)]) (leafG g bs base p)
    (fun B => by unfold leafG; rw [ho])
  refine ⟨fun B B' h => ?_, hd.1, fun j hj => ?_, hd.2⟩
  · simp only [leafG, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rw [h _ (Or.inl rfl), h _ (Or.inr rfl)]
  · simp only [leafG, ho, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega

lemma layer_circ (bs : List ℕ) (base l : ℕ) (hl : 2 ≤ l) (hlβ : l ≤ bs.length)
    (hb : ∀ w, bs.getD w 0 < base) :
    Circ ((List.range (2 ^ (bs.length - l))).map (fun p => (innerG bs base l p, 1, true)))
      (St bs.length base l) ∧
    tot ((List.range (2 ^ (bs.length - l))).map (fun p => (innerG bs base l p, 1, true))) =
      2 ^ (bs.length - l) := by
  apply circ_seq (innerG bs base l) (St bs.length base l)
  intro p hp
  have ho : oo bs.length base l p = St bs.length base l + p := ooS _ _ _ _ (by omega) hlβ
  have hS := St_succ bs.length base (l - 1) (by omega) (by omega)
  rw [show l - 1 + 1 = l by omega, show bs.length - (l - 1) = (bs.length - l) + 1 by omega, pow_succ] at hS
  have ho1 : oo bs.length base (l - 1) (2 * p) = St bs.length base (l - 1) + 2 * p := ooS _ _ _ _ (by omega) (by omega)
  have ho2 : oo bs.length base (l - 1) (2 * p + 1) = St bs.length base (l - 1) + (2 * p + 1) :=
    ooS _ _ _ _ (by omega) (by omega)
  have hbl := hb (l - 1)
  have hbS : base ≤ St bs.length base (l - 1) := by
    have := St_mono bs.length base 1 (l - 1) (by omega); rwa [St_one] at this
  have hd := def1 (St bs.length base l + p) (fun B => if B (bs.getD (l - 1) 0) then B (oo bs.length base (l - 1) (2 * p + 1))
      else B (oo bs.length base (l - 1) (2 * p)))
    (fun B B' h => by
      rw [h (bs.getD (l - 1) 0) (by omega), h (oo bs.length base (l - 1) (2 * p + 1)) (by omega),
        h (oo bs.length base (l - 1) (2 * p)) (by omega)])
    (innerG bs base l p) (fun B => by unfold innerG; rw [ho])
  refine ⟨fun B B' h => ?_, hd.1, fun j hj => ?_, hd.2⟩
  · simp only [innerG, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rw [h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr (Or.inl rfl))),
      h _ (Or.inr (Or.inr (Or.inr rfl)))]
  · simp only [innerG, List.mem_cons, List.not_mem_nil, or_false] at hj
    rw [← ho]
    rcases hj with rfl | rfl | rfl | rfl <;> omega

lemma inner_circ (bs : List ℕ) (base : ℕ) (hb : ∀ w, bs.getD w 0 < base) : ∀ m, m + 1 ≤ bs.length →
    Circ ((innerL bs base m).map (fun x => (x, 1, true))) (St bs.length base 2) ∧
    tot ((innerL bs base m).map (fun x => (x, 1, true))) = St bs.length base (m + 2) - St bs.length base 2
  | 0, _ => by simp [innerL, Circ, tot]
  | m + 1, hm => by
    obtain ⟨c1, c2⟩ := inner_circ bs base hb m (by omega)
    obtain ⟨l1, l2⟩ := layer_circ bs base (2 + m) (by omega) (by omega) hb
    have hmono := St_mono bs.length base 2 (m + 2) (by omega)
    have hs := St_succ bs.length base (m + 2) (by omega) (by omega)
    rw [innerL, List.map_append, circ_append, tot_append, c2, List.map_map,
      show (2 : ℕ) + m = m + 2 from by omega]
    rw [show (2 : ℕ) + m = m + 2 from by omega] at l1 l2
    refine ⟨⟨c1, ?_⟩, ?_⟩
    · rw [show St bs.length base 2 + (St bs.length base (m + 2) - St bs.length base 2) =
        St bs.length base (m + 2) by omega]
      exact l1
    · have l2' : tot (List.map ((fun x => (x, 1, true)) ∘ innerG bs base (m + 2))
          (List.range (2 ^ (bs.length - (m + 2))))) = 2 ^ (bs.length - (m + 2)) := l2
      rw [l2', show m + 1 + 2 = m + 2 + 1 by omega, hs]
      omega

lemma mux_circ (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) (hβ : 1 ≤ bs.length)
    (hb : ∀ w, bs.getD w 0 < base) :
    Circ (annM g bs base) base ∧ tot (annM g bs base) = 2 ^ bs.length - 1 := by
  obtain ⟨a1, a2⟩ := leaf_circ g bs base hβ hb
  obtain ⟨b1, b2⟩ := inner_circ bs base hb (bs.length - 1) (by omega)
  have h2 := St_succ bs.length base 1 le_rfl hβ
  rw [St_one] at h2
  have hend := St_end bs.length base
  have hmono := St_mono bs.length base 2 (bs.length + 1) (by omega)
  have hβS := St_succ bs.length base bs.length hβ le_rfl
  rw [Nat.sub_self, pow_zero] at hβS
  have hro : oo bs.length base bs.length 0 = St bs.length base bs.length := by
    rw [ooS _ _ _ _ hβ le_rfl]; rfl
  rw [show bs.length - 1 + 2 = bs.length + 1 by omega] at b2
  have hr0 : tot [(rootG bs base, 0, false)] = 0 := by simp [tot]
  unfold annM
  rw [circ_append, circ_append, tot_append, tot_append, a2, b2, hr0, tot_append, a2, b2]
  rw [show 1 + 1 = 2 from rfl] at h2
  refine ⟨⟨⟨a1, by rw [← h2]; exact b1⟩, ?_⟩, ?_⟩
  · refine ⟨fun B B' h => ?_, fun B => ?_, fun j hj => ?_, fun _ => rfl, fun h => absurd h (by simp), trivial⟩
    · simp only [rootG, List.mem_singleton] at h ⊢
      rw [h _ rfl]
    · simp only [rootG]; split_ifs <;> simp
    · simp only [rootG, List.mem_singleton] at hj
      rw [hj, hro]
      omega
  · have : 2 ^ (bs.length - 1) * 2 = 2 ^ bs.length := by
      rw [← pow_succ, show bs.length - 1 + 1 = bs.length by omega]
    omega

/-- `Σ_{i < ℓ} 2^i B(b_i)`. -/
def wpre (B : ℕ → Bool) (bs : List ℕ) (l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, 2 ^ i * bn (B (bs.getD i 0))

lemma wsum_eq (B : ℕ → Bool) : ∀ bs : List ℕ, wsum B bs = wpre B bs bs.length
  | [] => by simp [wsum, wpre]
  | b :: bs => by
    rw [wsum, wsum_eq B bs, wpre, wpre, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul, pow_succ]
    rw [Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring

lemma mux_sem (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) (hβ : 1 ≤ bs.length) (B : ℕ → Bool)
    (hB : AllDef (annM g bs base) B) : ∀ l, 1 ≤ l → l ≤ bs.length → ∀ p < 2 ^ (bs.length - l),
      B (oo bs.length base l p) = g (2 ^ l * p + wpre B bs l) := by
  intro l hl1
  induction l with
  | zero => omega
  | succ l ih =>
    intro hl p hp
    by_cases h0 : l = 0
    · subst h0
      have hm : (leafG g bs base p, 1, true) ∈ annM g bs base := by
        unfold annM
        apply List.mem_append_left; apply List.mem_append_left
        rw [List.map_map]
        exact List.mem_map.2 ⟨p, List.mem_range.2 (by simpa using hp), rfl⟩
      have := hB _ hm rfl
      simp only [leafG] at this
      split_ifs at this with h
      · rw [h]; simp [wpre]
      · norm_num at this
    · have hm : (innerG bs base (l + 1) p, 1, true) ∈ annM g bs base := by
        unfold annM
        apply List.mem_append_left; apply List.mem_append_right
        rw [innerL_eq]
        apply List.mem_map.2
        refine ⟨innerG bs base (l + 1) p, ?_, rfl⟩
        apply List.mem_flatMap.2
        exact ⟨l + 1, List.mem_range'_1.2 ⟨by omega, by omega⟩,
          List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩⟩
      have := hB _ hm rfl
      simp only [innerG, Nat.add_sub_cancel] at this
      have heq : B (oo bs.length base (l + 1) p) = (if B (bs.getD l 0) then
          B (oo bs.length base l (2 * p + 1)) else B (oo bs.length base l (2 * p))) := by
        by_contra hc; rw [if_neg hc] at this; norm_num at this
      · rw [heq]
        have hp' : 2 * p + 1 < 2 ^ (bs.length - l) := by
          rw [show bs.length - l = (bs.length - (l + 1)) + 1 by omega, pow_succ]; omega
        have e1 := ih (by omega) (by omega) (2 * p) (by omega)
        have e2 := ih (by omega) (by omega) (2 * p + 1) hp'
        have hw : wpre B bs (l + 1) = wpre B bs l + 2 ^ l * bn (B (bs.getD l 0)) := by
          simp [wpre, Finset.sum_range_succ]
        rw [hw]
        cases hbit : B (bs.getD l 0)
        · simp only [Bool.false_eq_true, if_false, e1, bn]
          congr 1; ring
        · simp only [if_true, e2, bn]
          congr 1; ring

lemma mux_root (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) (hβ : 1 ≤ bs.length) (B : ℕ → Bool)
    (hB : AllDef (annM g bs base) B) :
    (rootG bs base).2 B = if g (wsum B bs) then 1 else 0 := by
  have := mux_sem g bs base hβ B hB bs.length hβ le_rfl 0 (by simp)
  simp only [rootG, this, mul_zero, zero_add, wsum_eq]

/-! ## One class -/

/-- `g_i`. -/
def gfun (k : ℕ) (A : Finset ℕ) : ℕ → Bool := fun c => decide (min c (k + 1) ∈ A)

/-- The annotated gates of one class. -/
def annC (k : ℕ) (A : Finset ℕ) (bits : List ℕ) (fresh : ℕ) : List (Gate × ℕ × Bool) :=
  annA (adderTree (bits.length + 1) bits fresh).1 ++
    annM (gfun k A) (adderTree (bits.length + 1) bits fresh).2.1 (adderTree (bits.length + 1) bits fresh).2.2

lemma getD_lt (base : ℕ) (h0 : 0 < base) : ∀ (bs : List ℕ), (∀ a ∈ bs, a < base) →
    ∀ w, bs.getD w 0 < base
  | [], _, w => by simpa using h0
  | b :: bs, h, 0 => by simpa using h b (by simp)
  | b :: bs, h, w + 1 => by
    rw [List.getD_cons_succ]; exact getD_lt base h0 bs (fun a ha => h a (by simp [ha])) w

lemma prod_ones (L : List (Gate × ℕ × Bool)) (B : ℕ → Bool) (hd : ∀ e ∈ L, e.2.2 = true)
    (hB : AllDef L B) : (L.map fun e => e.1.2 B).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hB e he (hd e he)

lemma tot_ones (L : List Gate) : tot (L.map fun x => (x, 1, true)) = L.length := by
  induction L with
  | nil => simp [tot]
  | cons a L ih => rw [List.map_cons, tot_cons, ih]; simp; ring

lemma annM_len (g : ℕ → Bool) (bs : List ℕ) (base : ℕ) (hβ : 1 ≤ bs.length)
    (hb : ∀ w, bs.getD w 0 < base) :
    (annM g bs base).length = 2 ^ bs.length ∧
    ((annM g bs base).map fun e => e.1.1.length).sum ≤ 4 * (2 ^ bs.length - 1) + 1 := by
  have ht := (mux_circ g bs base hβ hb).2
  have hr0 : tot [(rootG bs base, 0, false)] = 0 := by simp [tot]
  unfold annM at ht ⊢
  rw [tot_append, tot_append, tot_ones, tot_ones, hr0, List.length_map] at ht
  have h1 : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, List.map_append,
    List.sum_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  refine ⟨by omega, ?_⟩
  have e1 := ConnTools.sum_map_le (List.range (2 ^ (bs.length - 1)))
    (fun x => (leafG g bs base x).1.length) 4 (fun x _ => by simp [leafG])
  have e2 := ConnTools.sum_map_le (innerL bs base (bs.length - 1))
    (fun x => x.1.length) 4 (fun x hx => by
      rw [innerL_eq] at hx
      obtain ⟨l, _, hl⟩ := List.mem_flatMap.1 hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hl
      simp [innerG])
  simp only [rootG, List.length_singleton]
  omega

lemma annA_fst (G : List Gate) : (annA G).map (·.1) = G := by simp [annA, Function.comp_def]

lemma class_props (k : ℕ) (A : Finset ℕ) (bits : List ℕ) (fresh : ℕ) (hne : bits ≠ [])
    (hb : ∀ a ∈ bits, a < fresh) :
    (annC k A bits fresh).map (·.1) = (classGates k A bits fresh).1 ∧
    Circ (annC k A bits fresh) fresh ∧ fresh + tot (annC k A bits fresh) = (classGates k A bits fresh).2 ∧
    tot (annC k A bits fresh) + 3 ≤ 4 * bits.length ∧
    (annC k A bits fresh).length ≤ 3 * bits.length ∧
    ((annC k A bits fresh).map fun e => e.1.1.length).sum + 8 ≤ 13 * bits.length ∧
    (∀ e ∈ annC k A bits fresh, e.1.1.length ≤ 5) ∧
    ∀ B, AllDef (annC k A bits fresh) B → ((annC k A bits fresh).map fun e => e.1.2 B).prod =
      if gfun k A ((bits.map fun a => bn (B a)).sum) then 1 else 0 := by
  have hlen : 1 ≤ bits.length := List.length_pos_iff.2 hne
  obtain ⟨t1, t2, t3, t4, t5, -, t7⟩ := tree_props (bits.length + 1) bits fresh hb (by omega)
  obtain ⟨u1, u2, u3⟩ := t5 hne
  set ad := adderTree (bits.length + 1) bits fresh with had
  have h0 : 0 < ad.2.2 := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil bits hne
    have := hb a ha; omega
  have hgd := getD_lt ad.2.2 h0 ad.2.1 t3
  obtain ⟨m1, m2⟩ := mux_circ (gfun k A) ad.2.1 ad.2.2 u3 hgd
  obtain ⟨l1, l2⟩ := annM_len (gfun k A) ad.2.1 ad.2.2 u3 hgd
  have hcg : classGates k A bits fresh = (ad.1 ++ (muxGates (gfun k A) ad.2.1 ad.2.2).1,
      (muxGates (gfun k A) ad.2.1 ad.2.2).2) := rfl
  have hmx : (muxGates (gfun k A) ad.2.1 ad.2.2).2 = ad.2.2 + 2 ^ ad.2.1.length - 1 := by
    rw [mux_eq]
  have hac : annC k A bits fresh = annA ad.1 ++ annM (gfun k A) ad.2.1 ad.2.2 := rfl
  have hpow : 1 ≤ 2 ^ ad.2.1.length := Nat.one_le_two_pow
  rw [hcg, hac]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, annA_fst, annM_gates]
  · rw [circ_append, tot_annA, ← t2]; exact ⟨t1, m1⟩
  · rw [tot_append, tot_annA, m2, hmx, t2]; omega
  · rw [tot_append, tot_annA, m2]; omega
  · rw [List.length_append, l1]; simp only [annA, List.length_map]; omega
  · rw [List.map_append, List.sum_append]
    have := ConnTools.sum_map_le (annA ad.1) (fun e => e.1.1.length) 5 (fun e he => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he; exact t4 g hg)
    simp only [annA, List.length_map] at this ⊢
    omega
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he; exact t4 g hg
    · unfold annM at he
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
      rcases he with (⟨x, ⟨p, _, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩) | rfl
      · simp [leafG]
      · rw [innerL_eq] at hx
        obtain ⟨l, _, hl⟩ := List.mem_flatMap.1 hx
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hl
        simp [innerG]
      · simp [rootG]
  · intro B hB
    rw [allDef_append] at hB
    rw [List.map_append, List.prod_append, prod_ones _ B (fun e he => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 he; rfl) hB.1, one_mul, t7 B hB.1]
    have hB2 := hB.2
    unfold annM at hB2 ⊢
    rw [allDef_append] at hB2
    rw [List.map_append, List.prod_append, prod_ones _ B (fun e he => by
      simp only [List.mem_append, List.mem_map] at he
      rcases he with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> rfl) hB2.1, one_mul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mux_root (gfun k A) ad.2.1 ad.2.2 u3 B hB.2

/-! ## All classes -/

variable (X : VGraph) (nc : ℕ) (cls : Fin X.n → Fin nc) (k : ℕ) (𝒜 : Fin nc → Finset ℕ)

/-- The step of `allGates`. -/
def stepF (acc : List Gate × ℕ) (i : Fin nc) : List Gate × ℕ :=
  if members X nc cls i = [] then acc else
    ((acc.1 ++ (classGates k (𝒜 i) (members X nc cls i) acc.2).1),
      (classGates k (𝒜 i) (members X nc cls i) acc.2).2)

lemma allGates_eq : allGates X nc cls k 𝒜 = (List.finRange nc).foldl (stepF X nc cls k 𝒜) ([], X.n) := rfl

lemma members_lt (i : Fin nc) : ∀ a ∈ members X nc cls i, a < X.n := by
  intro a ha
  unfold members at ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 ha
  exact v.isLt

/-- The value of class `i` at `B`. -/
def cvalB (B : ℕ → Bool) (i : Fin nc) : ℚ :=
  if gfun k (𝒜 i) (((members X nc cls i).map fun a => bn (B a)).sum) then 1 else 0

lemma fold_props : ∀ (l : List (Fin nc)) (acc : List Gate × ℕ) (accA : List (Gate × ℕ × Bool)),
    accA.map (·.1) = acc.1 → Circ accA X.n → X.n + tot accA = acc.2 →
    ∃ newA : List (Gate × ℕ × Bool),
      (accA ++ newA).map (·.1) = (l.foldl (stepF X nc cls k 𝒜) acc).1 ∧ Circ (accA ++ newA) X.n ∧
      X.n + tot (accA ++ newA) = (l.foldl (stepF X nc cls k 𝒜) acc).2 ∧
      tot newA ≤ 4 * (l.map fun i => (members X nc cls i).length).sum ∧
      newA.length ≤ 3 * (l.map fun i => (members X nc cls i).length).sum ∧
      (newA.map fun e => e.1.1.length).sum ≤ 13 * (l.map fun i => (members X nc cls i).length).sum ∧
      (∀ e ∈ newA, e.1.1.length ≤ 5) ∧
      ∀ B, AllDef newA B → (newA.map fun e => e.1.2 B).prod =
        ((l.filter fun i => members X nc cls i ≠ []).map (cvalB X nc cls k 𝒜 B)).prod
  | [], acc, accA, h1, h2, h3 => ⟨[], by simpa using h1, by simpa using h2, by simpa [tot] using h3,
      by simp [tot], by simp, by simp, by simp, fun B _ => by simp⟩
  | i :: l, acc, accA, h1, h2, h3 => by
    rw [List.foldl_cons]
    by_cases hm : members X nc cls i = []
    · have hs : stepF X nc cls k 𝒜 acc i = acc := by simp [stepF, hm]
      rw [hs]
      obtain ⟨newA, r1, r2, r3, r4, r5, r6, r7, r8⟩ := fold_props l acc accA h1 h2 h3
      refine ⟨newA, r1, r2, r3, ?_, ?_, ?_, r7, fun B hB => ?_⟩
      · simp only [List.map_cons, List.sum_cons, hm, List.length_nil]; omega
      · simp only [List.map_cons, List.sum_cons, hm, List.length_nil]; omega
      · simp only [List.map_cons, List.sum_cons, hm, List.length_nil]; omega
      · rw [r8 B hB, List.filter_cons_of_neg (by simpa using hm)]
    · have hs : stepF X nc cls k 𝒜 acc i = (acc.1 ++ (classGates k (𝒜 i) (members X nc cls i) acc.2).1,
          (classGates k (𝒜 i) (members X nc cls i) acc.2).2) := by simp [stepF, hm]
      rw [hs]
      have hlt : ∀ a ∈ members X nc cls i, a < acc.2 := fun a ha => by
        have := members_lt X nc cls i a ha; omega
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := class_props k (𝒜 i) (members X nc cls i) acc.2 hm hlt
      set cA := annC k (𝒜 i) (members X nc cls i) acc.2
      obtain ⟨newA, r1, r2, r3, r4, r5, r6, r7, r8⟩ := fold_props l
        (acc.1 ++ (classGates k (𝒜 i) (members X nc cls i) acc.2).1,
          (classGates k (𝒜 i) (members X nc cls i) acc.2).2) (accA ++ cA)
        (by rw [List.map_append, h1, c1])
        (by rw [circ_append, h3]; exact ⟨h2, c2⟩)
        (by rw [tot_append, ← add_assoc, h3, c3])
      refine ⟨cA ++ newA, by rw [← List.append_assoc]; exact r1, by rw [← List.append_assoc]; exact r2,
        by rw [← List.append_assoc]; exact r3, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tot_append]; simp only [List.map_cons, List.sum_cons]; omega
      · rw [List.length_append]; simp only [List.map_cons, List.sum_cons]; omega
      · rw [List.map_append, List.sum_append]; simp only [List.map_cons, List.sum_cons]; omega
      · intro e he
        rcases List.mem_append.1 he with he | he
        exacts [c7 e he, r7 e he]
      · intro B hB
        rw [allDef_append] at hB
        rw [List.map_append, List.prod_append, c8 B hB.1, r8 B hB.2,
          List.filter_cons_of_pos (by simpa using hm), List.map_cons, List.prod_cons]
        rfl

lemma all_props : ∃ AA : List (Gate × ℕ × Bool),
      AA.map (·.1) = (allGates X nc cls k 𝒜).1 ∧ Circ AA X.n ∧
      X.n + tot AA = (allGates X nc cls k 𝒜).2 ∧
      tot AA ≤ 4 * ((List.finRange nc).map fun i => (members X nc cls i).length).sum ∧
      AA.length ≤ 3 * ((List.finRange nc).map fun i => (members X nc cls i).length).sum ∧
      (AA.map fun e => e.1.1.length).sum ≤
        13 * ((List.finRange nc).map fun i => (members X nc cls i).length).sum ∧
      (∀ e ∈ AA, e.1.1.length ≤ 5) ∧
      ∀ B, AllDef AA B → (AA.map fun e => e.1.2 B).prod =
        (((List.finRange nc).filter fun i => members X nc cls i ≠ []).map (cvalB X nc cls k 𝒜 B)).prod := by
  obtain ⟨AA, h⟩ := fold_props X nc cls k 𝒜 (List.finRange nc) ([], X.n) [] rfl trivial (by simp [tot])
  simp only [List.nil_append] at h
  rw [allGates_eq]
  exact ⟨AA, h⟩

lemma members_length (i : Fin nc) :
    (members X nc cls i).length = (Finset.univ.filter fun v => cls v = i).card := by
  unfold members
  rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext v; simp

lemma sum_members : ((List.finRange nc).map fun i => (members X nc cls i).length).sum = X.n := by
  rw [← Fin.sum_univ_def]
  simp_rw [members_length]
  rw [← Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (cls v))]
  simp

lemma gates_lt : ∀ gt ∈ (allGates X nc cls k 𝒜).1, ∀ j ∈ gt.1, j < (allGates X nc cls k 𝒜).2 := by
  obtain ⟨AA, a1, a2, a3, -⟩ := all_props X nc cls k 𝒜
  intro gt hgt j hj
  rw [← a1] at hgt
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hgt
  have := (circ_vars AA X.n a2 e he).2.2 j hj
  omega

lemma nX_eq : nX X nc cls k 𝒜 = (allGates X nc cls k 𝒜).2 := by
  obtain ⟨AA, -, -, a3, -⟩ := all_props X nc cls k 𝒜
  unfold nX; omega

lemma nX_le : nX X nc cls k 𝒜 ≤ 5 * X.n := by
  obtain ⟨AA, -, -, a3, a4, -⟩ := all_props X nc cls k 𝒜
  rw [nX_eq, ← a3]
  rw [sum_members] at a4
  omega

lemma scope_card {N : ℕ} (gt : Gate) : (gateCons (N := N) gt).scope.card ≤ gt.1.length := by
  unfold gateCons bcOf
  dsimp only
  calc (Finset.univ.filter fun x : Fin N => (x : ℕ) ∈ gt.1).card ≤ gt.1.toFinset.card :=
        Finset.card_le_card_of_injOn (fun x => (x : ℕ)) (fun x hx => by simpa using hx)
          (fun x _ y _ h => Fin.ext h)
    _ ≤ gt.1.length := List.toFinset_card_le _

lemma width_le : (ClassCounts.data X nc cls k 𝒜).Dk.D.I.totalWidth ≤ 13 * X.n := by
  obtain ⟨AA, a1, -, -, -, -, a6, -⟩ := all_props X nc cls k 𝒜
  rw [sum_members] at a6
  show (((allGates X nc cls k 𝒜).1.map gateCons ++ [bcOf ∅ fun _ => emptyFactor X nc cls 𝒜]).map
    fun c : BoolConstraint (nX X nc cls k 𝒜) ℚ => c.scope.card).sum ≤ _
  rw [List.map_append, List.sum_append, ← a1, List.map_map, List.map_map]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bcOf, Finset.card_empty, add_zero]
  calc _ ≤ (AA.map fun e => e.1.1.length).sum := by
        apply List.sum_le_sum
        intro e _
        exact scope_card e.1
    _ ≤ _ := a6

lemma S_le : (ClassCounts.data X nc cls k 𝒜).S ≤ 19 * X.n := by
  have h1 := nX_le X nc cls k 𝒜
  have h2 := width_le X nc cls k 𝒜
  show nX X nc cls k 𝒜 + (ClassCounts.data X nc cls k 𝒜).Dk.D.I.totalWidth + (∑ _i : Fin 1, X.n) + 0 ≤ _
  simp only [Finset.univ_unique, Finset.sum_singleton]
  omega

/-! ## The identity -/

/-- An assignment of `Fin nX` read on `ℕ`. -/
def ext (φ : Fin (nX X nc cls k 𝒜) → Bool) : ℕ → Bool :=
  fun j => if h : j < nX X nc cls k 𝒜 then φ ⟨j, h⟩ else false

lemma gate_val (gt : Gate) (hgt : gt ∈ (allGates X nc cls k 𝒜).1) (hR : Reads gt)
    (φ : Fin (nX X nc cls k 𝒜) → Bool) :
    (gateCons (N := nX X nc cls k 𝒜) gt).f (fun x => φ x) = gt.2 (ext X nc cls k 𝒜 φ) := by
  unfold gateCons bcOf
  dsimp only
  apply hR
  intro j hj
  have hlt : j < nX X nc cls k 𝒜 := by rw [nX_eq]; exact gates_lt X nc cls k 𝒜 gt hgt j hj
  unfold ext
  rw [dif_pos hlt, dif_pos hlt, dif_pos (by simpa using hj)]

lemma weight_eq (AA : List (Gate × ℕ × Bool)) (a1 : AA.map (·.1) = (allGates X nc cls k 𝒜).1)
    (a2 : Circ AA X.n) (φ : Fin (nX X nc cls k 𝒜) → Bool) :
    (ClassCounts.data X nc cls k 𝒜).Dk.weight φ =
      (AA.map fun e => e.1.2 (ext X nc cls k 𝒜 φ)).prod * emptyFactor X nc cls 𝒜 := by
  show (if ∀ c ∈ ([] : List (Clause (nX X nc cls k 𝒜))), c.holds φ then 1 else 0) *
    (((allGates X nc cls k 𝒜).1.map gateCons ++ [bcOf ∅ fun _ => emptyFactor X nc cls 𝒜]).map
      fun c : BoolConstraint (nX X nc cls k 𝒜) ℚ => c.f fun x => φ x).prod *
    (([] : List (BoolConstraint (nX X nc cls k 𝒜) ℚ)).map fun c => c.f fun x => φ x).prod = _
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, if_true, one_mul, List.map_nil,
    List.prod_nil, mul_one, List.map_append, List.prod_append, List.map_cons, List.prod_cons, bcOf]
  congr 1
  rw [← a1, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  exact gate_val X nc cls k 𝒜 e.1 (by rw [← a1]; exact List.mem_map_of_mem he)
    (circ_vars AA X.n a2 e he).1 φ

lemma prod_filter_split {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → ℚ) :
    ((l.filter fun x => p x).map f).prod * ((l.filter fun x => ¬ p x).map f).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [decide_not] at ih ⊢
    by_cases ha : p a
    · simp only [List.filter_cons, ha, decide_true, if_true, Bool.not_true, Bool.false_eq_true,
        if_false, List.map_cons, List.prod_cons]
      rw [← ih]; ring
    · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false, Bool.not_false,
        if_true, List.map_cons, List.prod_cons]
      rw [← ih]; ring

lemma count_members (U : Finset (Fin X.n)) (i : Fin nc) (B : ℕ → Bool)
    (hB : ∀ v : Fin X.n, B v = decide (v ∈ U)) :
    ((members X nc cls i).map fun a => bn (B a)).sum = (U.filter fun v => cls v = i).card := by
  unfold members
  rw [List.map_map]
  have hnd := (List.nodup_finRange X.n).filter (fun v => decide (cls v = i))
  rw [show ((fun a => bn (B a)) ∘ Fin.val : Fin X.n → ℕ) = fun v => if v ∈ U then 1 else 0 from
    funext fun v => by simp [Function.comp, hB v, bn]]
  rw [← List.sum_toFinset _ hnd, Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  ext v; simp [and_comm]

lemma ef_eq (U : Finset (Fin X.n)) : emptyFactor X nc cls 𝒜 =
    (((List.finRange nc).filter fun i => ¬ (members X nc cls i ≠ [])).map fun i =>
      if min (U.filter fun v => cls v = i).card (k + 1) ∈ 𝒜 i then (1 : ℚ) else 0).prod := by
  unfold emptyFactor
  simp only [ne_eq, not_not]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hm : members X nc cls i = [] := by simpa using (List.mem_filter.1 hi).2
  have h0 : (U.filter fun v => cls v = i).card = 0 := by
    have h1 := members_length X nc cls i
    rw [hm, List.length_nil] at h1
    have : (U.filter fun v => cls v = i) ⊆ Finset.univ.filter fun v => cls v = i := by
      intro v hv; simp only [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, hv.2⟩
    have := Finset.card_le_card this
    omega
  rw [h0]; simp

theorem phi_eq (s h : ℤ) :
    (ClassCounts.count X nc cls k 𝒜 s h : ℚ) = (ClassCounts.data X nc cls k 𝒜).Phi s h (fun _ => 1) := by
  obtain ⟨AA, a1, a2, a3, -, -, -, -, a8⟩ := all_props X nc cls k 𝒜
  have hN : nX X nc cls k 𝒜 = X.n + tot AA := by rw [nX_eq, a3]
  let B0 : Finset (Fin X.n) → ℕ → Bool := fun U j => if h : j < X.n then decide (⟨j, h⟩ ∈ U) else false
  have hex := fun U => circ_exists AA X.n a2 (B0 U)
  let BU : Finset (Fin X.n) → ℕ → Bool := fun U => Classical.choose (hex U)
  have hBU1 : ∀ U, ∀ j < X.n, BU U j = B0 U j := fun U => (Classical.choose_spec (hex U)).1
  have hBU2 : ∀ U, AllDef AA (BU U) := fun U => (Classical.choose_spec (hex U)).2
  let ι : Finset (Fin X.n) → Fin (nX X nc cls k 𝒜) → Bool := fun U x => BU U x
  have hext : ∀ U, ∀ j < nX X nc cls k 𝒜, ext X nc cls k 𝒜 (ι U) j = BU U j := fun U j hj => by
    simp only [ext, dif_pos hj, ι]
  have hvert : ∀ U, ∀ v : Fin X.n, ext X nc cls k 𝒜 (ι U) v = decide (v ∈ U) := fun U v => by
    rw [hext U v (by omega), hBU1 U v v.isLt]; simp [B0]
  have hval : ∀ U, ∀ e ∈ AA, e.1.2 (ext X nc cls k 𝒜 (ι U)) = e.1.2 (BU U) := fun U e he => by
    obtain ⟨hR, -, hv⟩ := circ_vars AA X.n a2 e he
    exact hR _ _ fun j hj => hext U j (by have := hv j hj; omega)
  have hall : ∀ U, AllDef AA (ext X nc cls k 𝒜 (ι U)) := fun U e he hd => by
    rw [hval U e he]; exact hBU2 U e he hd
  have hθ : (ClassCounts.data X nc cls k 𝒜).θ = true := rfl
  have hxV : ∀ (φ : Fin (nX X nc cls k 𝒜) → Bool) (v : Fin X.n),
      ext X nc cls k 𝒜 φ v = φ ((ClassCounts.data X nc cls k 𝒜).xV v) := fun φ v => by
    simp only [ext, dif_pos (show (v : ℕ) < nX X nc cls k 𝒜 by omega)]; rfl
  have hmem : ∀ (φ : Fin (nX X nc cls k 𝒜) → Bool) (v : Fin X.n),
      v ∈ (ClassCounts.data X nc cls k 𝒜).U φ ↔ φ ((ClassCounts.data X nc cls k 𝒜).xV v) = true :=
    fun φ v => by
      unfold VEData.U
      exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have hUι : ∀ U, (ClassCounts.data X nc cls k 𝒜).U (ι U) = U := fun U => by
    ext v
    refine (hmem (ι U) v).trans ?_
    show BU U v = true ↔ v ∈ U
    rw [hBU1 U v v.isLt]
    show (if h : (v : ℕ) < X.n then decide ((⟨v, h⟩ : Fin X.n) ∈ U) else false) = true ↔ v ∈ U
    split_ifs with hv
    · simp only [decide_eq_true_eq]; exact Iff.rfl
    · exact absurd v.isLt hv
  have hk : ∀ φ : Fin (nX X nc cls k 𝒜) → Bool, (ClassCounts.data X nc cls k 𝒜).Dk.D.kSel φ 0 =
      kInd X.G {v : Fin X.n | v ∈ (ClassCounts.data X nc cls k 𝒜).U φ} := fun φ => by
    show kInd X.G {v | φ ((ClassCounts.data X nc cls k 𝒜).xV v) = true} = _
    congr 1
    ext v
    simp only [Set.mem_setOf_eq]
    rw [hmem]
  rw [ConnTools.phi_eq_sum]
  unfold ClassCounts.count
  rw [ConnTools.card_filter_eq_sum]
  symm
  refine ConnTools.sum_eq_of_section ι ?_ _ _ ?_ ?_
  · intro U U' h
    rw [← hUι U, ← hUι U', h]
  · intro φ hφ
    by_contra hne
    have hw : (ClassCounts.data X nc cls k 𝒜).Dk.weight φ ≠ 0 := by
      intro h0; apply hne; split_ifs <;> simp [h0]
    rw [weight_eq X nc cls k 𝒜 AA a1 a2] at hw
    have hp := left_ne_zero_of_mul hw
    have hallφ : AllDef AA (ext X nc cls k 𝒜 φ) := by
      intro e he _
      have hne0 : e.1.2 (ext X nc cls k 𝒜 φ) ≠ 0 := fun h0 =>
        hp (List.prod_eq_zero (h0 ▸ List.mem_map_of_mem he))
      rcases (circ_vars AA X.n a2 e he).2.1 (ext X nc cls k 𝒜 φ) with h | h
      · exact absurd h hne0
      · exact h
    set U : Finset (Fin X.n) := Finset.univ.filter fun v : Fin X.n => ext X nc cls k 𝒜 φ v = true
    have hagree : ∀ j < X.n, ext X nc cls k 𝒜 φ j = BU U j := by
      intro j hj
      rw [hBU1 U j hj]
      simp only [B0, dif_pos hj, U, Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true]
    have hu := circ_uniq AA X.n a2 _ _ hagree hallφ (hBU2 U)
    apply hφ U
    funext x
    have h1 := hu x (by rw [← hN]; exact x.isLt)
    simp only [ext, dif_pos x.isLt] at h1
    exact h1.symm
  · intro U
    have hcU : (ClassCounts.data X nc cls k 𝒜).U (ι U) = U := hUι U
    have hkU : (ClassCounts.data X nc cls k 𝒜).Dk.D.kSel (ι U) 0 = kInd X.G {v : Fin X.n | v ∈ U} := by
      rw [hk]; congr 1; ext v; simp only [Set.mem_setOf_eq]; rw [hcU]; exact Iff.rfl
    have hc : ∀ i, cvalB X nc cls k 𝒜 (ext X nc cls k 𝒜 (ι U)) i =
        if min (U.filter fun v => cls v = i).card (k + 1) ∈ 𝒜 i then 1 else 0 := fun i => by
      unfold cvalB gfun
      rw [count_members X nc cls U i _ (hvert U)]
      simp
    have hW : (ClassCounts.data X nc cls k 𝒜).Dk.weight (ι U) =
        if ∀ i, min (U.filter fun v => cls v = i).card (k + 1) ∈ 𝒜 i then 1 else 0 := by
      rw [weight_eq X nc cls k 𝒜 AA a1 a2, a8 _ (hall U)]
      rw [List.map_congr_left (f := cvalB X nc cls k 𝒜 (ext X nc cls k 𝒜 (ι U))) (fun i _ => hc i)]
      rw [ef_eq X nc cls k 𝒜 U, prod_filter_split]
      rw [ConnTools.prod_map_eq_ite _ _ (fun i => min (U.filter fun v => cls v = i).card (k + 1) ∈ 𝒜 i)
        (fun i _ => rfl)]
      simp only [List.mem_finRange, true_imp_iff]
    have hconn : kInd X.G {v : Fin X.n | v ∈ U} = 1 ↔ X.Conn U := by
      rw [VGraph.Conn, ← ConnTools.kInd_eq_one_iff]; rfl
    by_cases hc1 : (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ X.Conn U
    · rw [if_pos ⟨by rw [hcU]; exact hc1.1, by rw [hcU]; exact hc1.2.1, fun i => by
          rw [Fin.fin_one_eq_zero i, hkU, hconn.2 hc1.2.2]; rfl,
          fun F hF => absurd hF List.not_mem_nil⟩, hW]
      by_cases hP : ∀ i, min (U.filter fun v => cls v = i).card (k + 1) ∈ 𝒜 i
      · rw [if_pos hP, if_pos ⟨hc1.1, hc1.2.1, hc1.2.2, hP⟩]
      · rw [if_neg hP, if_neg fun h' => hP h'.2.2.2]
    · rw [if_neg (fun hL => hc1 ⟨by rw [← hcU]; exact hL.1, by rw [← hcU]; exact hL.2.1,
          hconn.1 (by have := hL.2.2.1 0; rw [hkU] at this; exact_mod_cast this)⟩),
        if_neg (fun h' => hc1 ⟨h'.1, h'.2.1, h'.2.2.1⟩)]

/-! ## The hypotheses of (i) -/

lemma ratBits01 (q : ℚ) (h : q = 0 ∨ q = 1) : ratBits q ≤ 3 := by
  rcases h with rfl | rfl
  · rw [ConnTools.ratBits_zero]; omega
  · rw [ConnTools.ratBits_one]

lemma prod01 (l : List ℚ) (h : ∀ x ∈ l, x = 0 ∨ x = 1) : l.prod = 0 ∨ l.prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    rcases h a (by simp) with rfl | rfl
    · simp
    · rw [one_mul]; exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

lemma ef01 : emptyFactor X nc cls 𝒜 = 0 ∨ emptyFactor X nc cls 𝒜 = 1 := by
  unfold emptyFactor
  apply prod01
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> simp

lemma S_ge : 2 * X.n ≤ (ClassCounts.data X nc cls k 𝒜).S := by
  show 2 * X.n ≤ nX X nc cls k 𝒜 + (ClassCounts.data X nc cls k 𝒜).Dk.D.I.totalWidth + (∑ _i : Fin 1, X.n) + 0
  have : X.n ≤ nX X nc cls k 𝒜 := le_max_left _ _
  simp only [Finset.univ_unique, Finset.sum_singleton]
  omega

lemma cons_props : ∀ c ∈ (ClassCounts.data X nc cls k 𝒜).Dk.D.I.cons,
    c.scope.card ≤ 5 ∧ ∀ b, c.f b = 0 ∨ c.f b = 1 := by
  obtain ⟨AA, a1, a2, -, -, -, -, a7, -⟩ := all_props X nc cls k 𝒜
  intro c hc
  change c ∈ (allGates X nc cls k 𝒜).1.map gateCons ++ [bcOf ∅ fun _ => emptyFactor X nc cls 𝒜] at hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨gt, hgt, rfl⟩ := List.mem_map.1 hc
    rw [← a1] at hgt
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hgt
    refine ⟨(scope_card e.1).trans (a7 e he), fun b => ?_⟩
    unfold gateCons bcOf
    exact (circ_vars AA X.n a2 e he).2.1 _
  · cases hc with
    | head => exact ⟨by show (∅ : Finset (Fin (nX X nc cls k 𝒜))).card ≤ 5; simp,
        fun b => ef01 X nc cls 𝒜⟩
    | tail _ h => exact absurd h List.not_mem_nil

lemma cons_length : (ClassCounts.data X nc cls k 𝒜).Dk.D.I.cons.length ≤ 3 * X.n + 1 := by
  obtain ⟨AA, a1, -, -, -, a5, -⟩ := all_props X nc cls k 𝒜
  rw [sum_members] at a5
  change ((allGates X nc cls k 𝒜).1.map gateCons ++ [bcOf ∅ fun _ => emptyFactor X nc cls 𝒜]).length ≤ _
  rw [List.length_append, List.length_map, ← a1, List.length_map, List.length_singleton]
  omega

lemma veok (C : ℕ) (hκ : CostsBounded X.κ X.n C) (hn : 1 ≤ X.n) :
    VEOk 5 C (2 + C + 3 + (500 + 23)) (ClassCounts.data X nc cls k 𝒜) := by
  have hS := S_ge X nc cls k 𝒜
  set S := (ClassCounts.data X nc cls k 𝒜).S with hSdef
  have hκ' : ∀ v, (ClassCounts.data X nc cls k 𝒜).κ v ≤ S ^ C := fun v =>
    (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
  refine ⟨le_rfl, fun c hc => (cons_props X nc cls k 𝒜 c hc).1,
    fun a b h => Fin.castLE_injective (le_max_left X.n (allGates X nc cls k 𝒜).2) h, hκ', ?_⟩
  apply ConnCommon.encLen_le _ 500 2 C (by omega) _ (by simp [ClassCounts.data]) (by omega)
    (by show X.n ≤ S; omega) hκ'
  have hnX : nX X nc cls k 𝒜 ≤ S := by
    show nX X nc cls k 𝒜 ≤ nX X nc cls k 𝒜 + (ClassCounts.data X nc cls k 𝒜).Dk.D.I.totalWidth +
      (∑ _i : Fin 1, X.n) + 0
    omega
  have hlen := cons_length X nc cls k 𝒜
  have h1 : ∀ c ∈ (ClassCounts.data X nc cls k 𝒜).Dk.D.I.cons, boolConsLen c ≤ 106 * S := by
    intro c hc
    obtain ⟨p1, p2⟩ := cons_props X nc cls k 𝒜 c hc
    have := ConnCommon.boolConsLen_le c 3 (fun b => ratBits01 _ (p2 b))
    have hs := ConnCommon.size_le_self (nX X nc cls k 𝒜)
    have h32 : 2 ^ c.scope.card ≤ 32 := by
      calc 2 ^ c.scope.card ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) p1
        _ = 32 := by norm_num
    have : c.scope.card * (Nat.size (ClassCounts.data X nc cls k 𝒜).Dk.D.I.nX + 1) ≤ 5 * (S + 1) :=
      Nat.mul_le_mul p1 (by show Nat.size (nX X nc cls k 𝒜) + 1 ≤ S + 1; omega)
    omega
  have h2 := ConnTools.sum_map_le _ _ _ h1
  have hCk : ((ClassCounts.data X nc cls k 𝒜).Dk.Ck.map boolConsLen).sum = 0 := by
    simp [ClassCounts.data]
  rw [hCk, add_zero]
  calc _ ≤ (ClassCounts.data X nc cls k 𝒜).Dk.D.I.cons.length * (106 * S) := h2
    _ ≤ (3 * X.n + 1) * (106 * S) := Nat.mul_le_mul_right _ hlen
    _ ≤ (2 * S) * (106 * S) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 500 * S ^ 2 := by nlinarith

theorem corClassCountsR : CorClassCountsR := by
  intro C _
  refine ⟨2 + C + 3 + (500 + 23), fun X nc cls k 𝒜 hκ => ?_⟩
  refine ⟨fun s h _ => phi_eq X nc cls k 𝒜 s h, rfl, rfl, nX_le X nc cls k 𝒜, width_le X nc cls k 𝒜,
    S_le X nc cls k 𝒜, fun hn => veok X nc cls k 𝒜 C hκ hn⟩

end PaperII.Batch3.ClassCountsProof
