import PaperII.Proofs.Enc7NodeWord
import PaperII.Proofs.Enc7Frontier
import PaperII.Proofs.Enc7Rounding

/-! **enc:payload-fixed**: local values and payloads of `O(ℓ³)` bits, and the numbers of links
sent and received per cell. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

variable {x : RedInput}

/-! ### Width bounds -/

/-- The constant of the width bounds. -/
abbrev SW (B C : ℕ) : ℕ := c0 B + C + 2

lemma ellR_eq (x : RedInput) : ellR x = LL x := rfl

lemma lam_le_LL : x.lamR ≤ LL x + 1 := by
  unfold RedInput.lamR lam
  apply Nat.clog_le_of_le_pow
  show 2 * LL x ≤ 2 ^ (LL x + 1)
  have h : LL x ≤ 2 ^ LL x := Nat.le_of_lt Nat.lt_two_pow_self
  rw [pow_succ]
  omega

lemma wν_le' {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : wν x ≤ SW B C * LL x := by
  have h1 := wν_le x hC h
  have h2 := LL_pos x
  nlinarith

lemma lν_le' {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : lν x ≤ SW B C * LL x := by
  have h1 := lν_le x hC h
  have h2 := LL_pos x
  have h3 := lam_le_LL (x := x)
  nlinarith

lemma clog_succ_le_self (m : ℕ) : Nat.clog 2 (m + 1) ≤ m :=
  Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := m); omega)

lemma dB_le {B C : ℕ} (hC : 1 ≤ C) : dB x C ≤ SW B C * LL x := by
  have h1 : dB x C ≤ D x C := clog_succ_le_self _
  have h2 := D_le x hC
  have h3 : (C + 2) * LL x ≤ SW B C * LL x := Nat.mul_le_mul_right _ (by unfold SW; omega)
  omega

lemma codeMax_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : codeMax x ≤ 6 * (SW B C * LL x) := by
  have h1 := wν_le' hC h
  have h2 := lν_le' hC h
  have h3 : Nat.clog 2 (wν x + 1) ≤ wν x := clog_succ_le_self _
  have h4 : 1 ≤ SW B C * LL x := Nat.one_le_iff_ne_zero.2 (by
    have := LL_pos x; positivity)
  unfold codeMax
  omega

lemma r0_le {B C : ℕ} (hC : 1 ≤ C) : r0 x C ≤ 14 * (SW B C * LL x) := by
  have h1 := dB_le (x := x) (B := B) hC
  have h2 : 1 ≤ SW B C * LL x := Nat.one_le_iff_ne_zero.2 (by have := LL_pos x; positivity)
  unfold r0
  omega

lemma rmax_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : rmax x C ≤ 35 * (SW B C * LL x) := by
  have h1 := r0_le (x := x) (B := B) hC
  have h2 := codeMax_le hC h
  have h3 : 1 ≤ SW B C * LL x := Nat.one_le_iff_ne_zero.2 (by have := LL_pos x; positivity)
  unfold rmax
  omega

lemma Wc_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : Wc x C ≤ 9 * (SW B C * LL x) := by
  have h1 := dB_le (x := x) (B := B) hC
  have h2 := codeMax_le hC h
  have h3 : 1 ≤ SW B C * LL x := Nat.one_le_iff_ne_zero.2 (by have := LL_pos x; positivity)
  unfold Wc
  omega

lemma BW_len {m : ℕ} (w : BW m) : w.toL.length ≤ m := by
  unfold BW.toL
  rw [List.length_ofFn]
  have := w.len.2
  omega

lemma recs_len {C : ℕ} (c : Comp x C) (z : Fin (nV x)) : (c.recs z).length ≤ rmax x C :=
  BW_len _

/-- The length of a stored node word. -/
lemma node_len {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (v : Fin (nV x)) (c : Comp x C)
    (S : Finset (Fin (nV x))) (hS : S.card ≤ Be x) :
    (nodeWord x v S c.recs).length ≤ 78 * (SW B C * LL x ^ 3) := by
  have hL : 1 ≤ LL x := LL_pos x
  have hW : 1 ≤ SW B C := by unfold SW; omega
  have h1 := nodeWord_len v S c.recs (rmax x C) (recs_len c)
  have h2 := rmax_le (x := x) (B := B) hC h
  have h3 : (rmax x C + 4) * (S.card + 1) ≤ (35 * (SW B C * LL x) + 4) * (LL x ^ 2 + 1) := by
    refine Nat.mul_le_mul (by omega) ?_
    have : Be x = LL x ^ 2 := rfl
    omega
  refine h1.trans (h3.trans ?_)
  have hWL : 1 ≤ SW B C * LL x := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL2 : 1 ≤ LL x ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc (35 * (SW B C * LL x) + 4) * (LL x ^ 2 + 1)
      ≤ (39 * (SW B C * LL x)) * (2 * LL x ^ 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = 78 * (SW B C * LL x ^ 3) := by ring

lemma clog_add_two (m : ℕ) : Nat.clog 2 (m + 2) ≤ m + 1 :=
  Nat.clog_le_of_le_pow (by
    have := Nat.lt_two_pow_self (n := m + 1)
    omega)

lemma code_bits_le {C : ℕ} (o : Option (CodeT x)) :
    ((o.map fun cd => cd.1.bits (wν x)).getD 0) ≤ 6 * wν x := by
  cases o with
  | none => simp
  | some cd => exact (bits_le (wν x) (wν_pos x) cd.1 cd.2).2

/-- **Part (1) of enc:payload-fixed**: every local value has `O(ℓ³)` bits. -/
lemma lvBits_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (δ : Cell x) (z : LV x C δ) :
    lvBits x C δ z ≤ 200 * (SW B C * LL x ^ 3) := by
  have hL : 1 ≤ LL x := LL_pos x
  have hW : 1 ≤ SW B C := by unfold SW; omega
  set G := SW B C * LL x ^ 3 with hGdef
  have hSWL : SW B C * LL x ≤ G := by
    rw [hGdef]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  have hL2 : LL x ^ 2 ≤ G := by
    rw [hGdef]
    exact (Nat.pow_le_pow_right hL (by norm_num)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hWL1 : 1 ≤ SW B C * LL x := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hG1 : 1 ≤ G := hWL1.trans hSWL
  rcases δ with v | cc | u
  · have hdB := dB_le (x := x) (B := B) hC
    have hwν := wν_le' (x := x) hC h
    have hWc := Wc_le (x := x) hC h
    have hrmax := rmax_le (x := x) hC h
    have hcode := code_bits_le (x := x) (C := C) (z : VVal (C := C) v).1.1.own.code
    have hcopy : (((z : VVal (C := C) v).1.2.copy.map fun w => w.toL.length).getD 0) ≤ Wc x C := by
      rcases hco : (z : VVal (C := C) v).1.2.copy with _ | w
      · simp
      · simpa using BW_len w
    have hrcd : (z : VVal (C := C) v).1.2.rcd.toL.length ≤ rmax x C := BW_len _
    have hnode := node_len (x := x) hC h v (z : VVal (C := C) v).1.2
      (z : VVal (C := C) v).1.2.S z.2.2.2.2.1
    have hK : Nat.clog 2 (Kmax x + 2) ≤ LL x ^ 2 + 1 := by
      refine (clog_add_two _).trans ?_
      have : Kmax x ≤ Be x := Nat.log_le_self _ _
      have hBe : Be x = LL x ^ 2 := rfl
      omega
    have hDBe : Nat.clog 2 (D x C * Be x + 2) ≤ G + 1 := by
      refine (clog_add_two _).trans ?_
      have hD : D x C ≤ SW B C * LL x := by
        have := D_le x hC
        have : (C + 2) * LL x ≤ SW B C * LL x := Nat.mul_le_mul_right _ (by unfold SW; omega)
        omega
      have hBe : Be x = LL x ^ 2 := rfl
      have : D x C * Be x ≤ (SW B C * LL x) * LL x ^ 2 := by
        rw [hBe]; exact Nat.mul_le_mul_right _ hD
      have he : (SW B C * LL x) * LL x ^ 2 = G := by rw [hGdef]; ring
      omega
    show _ + _ + _ + _ + _ + _ + _ + _ + _ + _ ≤ _
    omega
  · simp only [lvBits]; omega
  · simp only [lvBits]; omega

lemma codeWord_len (w : ℕ) (c : Codes.Code) : (codeWord w c).length = c.bits w := by
  unfold codeWord Codes.Code.bits natBits
  simp [List.length_ofFn]
  omega

lemma codePart_len {C : ℕ} (ei : EInfo x C) : (codePart ei).length ≤ 6 * wν x := by
  unfold codePart
  split_ifs with hm
  · simp
  · rcases hc : ei.code with _ | cd
    · simp
    · simp only [Option.map_some, Option.getD_some, codeWord_len]
      exact (bits_le (wν x) (wν_pos x) cd.1 cd.2).2

lemma payWord_len {C : ℕ} (e : Fin (M1 x)) (ei : EInfo x C) :
    (payWord C e ei).length ≤ dB x C + 2 + 6 * wν x := by
  unfold payWord
  have := codePart_len (x := x) (C := C) ei
  split_ifs with hi
  · simp only [List.length_append, List.length_cons, List.length_nil, natBits,
      List.length_ofFn]
    omega
  · simp only [List.length_cons]
    omega

/-- **Part (2) of enc:payload-fixed**: every payload has `O(ℓ³)` bits. -/
lemma pay_len_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (ψ : Link x) (z : LV x C (snd x ψ)) :
    (((pay x C ψ z).map List.length).getD 0) ≤ 200 * (SW B C * LL x ^ 3) := by
  have hL : 1 ≤ LL x := LL_pos x
  have hW : 1 ≤ SW B C := by unfold SW; omega
  set G := SW B C * LL x ^ 3 with hGdef
  have hSWL : SW B C * LL x ≤ G := by
    rw [hGdef]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  have hWL1 : 1 ≤ SW B C * LL x := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hG1 : 1 ≤ G := hWL1.trans hSWL
  have hdB := dB_le (x := x) (B := B) hC
  have hwν := wν_le' (x := x) hC h
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t | ⟨kk, v, p⟩
  · have := payWord_len (x := x) (C := C) e (z : VVal (C := C) _).1.1.own
    simp only [pay, Option.map_some, Option.getD_some]
    omega
  · simp only [pay, Option.map_some, Option.getD_some, relWord]
    split <;> simp <;> omega
  · simp only [pay]
    split_ifs with hp
    · simp only [Option.map_some, Option.getD_some]
      have hc : ((z : VVal (C := C) v).1.2.out v).card ≤ Be x := by
        unfold Comp.out
        split_ifs
        · exact z.2.2.2.2.1
        · rw [Finset.card_singleton]
          have : Be x = LL x ^ 2 := rfl
          have : 1 ≤ LL x ^ 2 := Nat.one_le_pow _ _ (by omega)
          omega
      have := node_len (x := x) hC h v (z : VVal (C := C) v).1.2 _ hc
      omega
    · simp

/-! ### Counting the links -/

lemma noncopy_ends_inj {e e' : Fin (M1 x)} (h : ¬ IsCopy x e) (h' : ¬ IsCopy x e')
    (he : (ends x e).1 = (ends x e').1 ∨ (ends x e).2 = (ends x e').2) : e = e' := by
  unfold IsCopy at h h'
  have hM := M1_eq x
  have hn := n_pos x
  have h2 := e.2
  have h2' := e'.2
  have key : ∀ a : Fin (M1 x), ¬ (a : ℕ) < 2 * nI x →
      (((a : ℕ) < 3 * nI x ∧ ((ends x a).1 : ℕ) = n x + 2 * (a - 2 * nI x) ∧
        ((ends x a).2 : ℕ) = n x + 2 * (a - 2 * nI x) + 1) ∨
       (¬ (a : ℕ) < 3 * nI x ∧ ((ends x a).1 : ℕ) = a - 3 * nI x ∧
        ((ends x a).2 : ℕ) = a - 3 * nI x + 1)) := by
    intro a ha
    by_cases h3 : (a : ℕ) < 3 * nI x
    · exact Or.inl ⟨h3, ends_item x a (by omega) h3⟩
    · exact Or.inr ⟨h3, ends_dummy x a (by omega)⟩
  have ka := key e h
  have kb := key e' h'
  apply Fin.ext
  rcases he with he | he
  · have hv := Fin.val_eq_of_eq he
    rcases ka with ⟨_, e1, _⟩ | ⟨_, e1, _⟩ <;> rcases kb with ⟨_, f1, _⟩ | ⟨_, f1, _⟩ <;> omega
  · have hv := Fin.val_eq_of_eq he
    rcases ka with ⟨_, _, e2⟩ | ⟨_, _, e2⟩ <;> rcases kb with ⟨_, _, f2⟩ | ⟨_, _, f2⟩ <;> omega

lemma port_inj {i i' : Fin (nI x)} {s s' : Bool} (h : port x i s = port x i' s') :
    i = i' ∧ s = s' := by
  have hv : n x + 2 * (i : ℕ) + (if s then 1 else 0) = n x + 2 * (i' : ℕ) + (if s' then 1 else 0) :=
    Fin.val_eq_of_eq h
  rcases s <;> rcases s' <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hv <;>
    refine ⟨Fin.ext (by omega), ?_⟩ <;> first | rfl | (exfalso; omega)

lemma itemOfTest_inj {t t' : Fin (r' x)} (h : itemOfTest x t = itemOfTest x t') : t = t' := by
  have := Fin.val_eq_of_eq h
  unfold itemOfTest at this
  exact Fin.ext (by simpa using this)

/-- **Part (3) of enc:payload-fixed**, sending: a cell sends at most one link of each kind. -/
lemma sends_le_one {C : ℕ} (v : (δ : Cell x) → LV x C δ) (δ : Cell x) (κ : Fin 3) :
    (Finset.univ.filter fun ψ : Link x => snd x ψ = δ ∧ kindOf (ty x ψ) = κ ∧
      (pay x C ψ (v (snd x ψ))).isSome).card ≤ 1 := by
  refine Finset.card_le_one.2 ?_
  rintro ⟨l1, hl1⟩ hm1 ⟨l2, hl2⟩ hm2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
  obtain ⟨s1, k1, p1⟩ := hm1
  obtain ⟨s2, k2, p2⟩ := hm2
  rcases l1 with e1 | t1 | ⟨kk1, v1, q1⟩ <;> rcases l2 with e2 | t2 | ⟨kk2, v2, q2⟩ <;>
    simp only [ty, kindOf] at k1 k2 <;>
    first
      | (exfalso; rw [← k2] at k1; exact absurd k1 (by decide))
      | skip
  · -- two edge links
    simp only [snd] at s1 s2
    have : (ends x e1).1 = (ends x e2).1 := by
      have := s1.trans s2.symm; simpa using this
    exact Subtype.ext (congrArg Sum.inl (noncopy_ends_inj hl1 hl2 (Or.inl this)))
  · -- two outcome links
    simp only [snd] at s1 s2
    have hp : port x (itemOfTest x t1) false = port x (itemOfTest x t2) false := by
      have := s1.trans s2.symm; simpa using this
    exact Subtype.ext (congrArg (fun t => Sum.inr (Sum.inl t))
      (itemOfTest_inj (port_inj hp).1))
  · -- two assembly links
    simp only [snd] at s1 s2
    have hv : v1 = v2 := by have := s1.trans s2.symm; simpa using this
    subst hv
    have g1 : ((v (snd x ⟨.inr (.inr (kk1, v1, q1)), hl1⟩) : LV x C _) :
        VVal (C := C) v1).1.2.ptr = some (q1, kk1) := by
      simp only [pay] at p1
      split_ifs at p1 with hq
      · exact hq
      · simp at p1
    have g2 : ((v (snd x ⟨.inr (.inr (kk2, v1, q2)), hl2⟩) : LV x C _) :
        VVal (C := C) v1).1.2.ptr = some (q2, kk2) := by
      simp only [pay] at p2
      split_ifs at p2 with hq
      · exact hq
      · simp at p2
    have hq : some (q1, kk1) = some (q2, kk2) := by rw [← g1, ← g2]; rfl
    simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    rfl

lemma countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.countP_append, ih]

lemma card_idx {α : Type} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin l.length => p (l.get i)).card = l.countP p := by
  conv_rhs => rw [← List.map_get_finRange l]
  rw [List.countP_map, List.countP_eq_length_filter]
  rfl

lemma tests_countP_inl {B C : ℕ} (h : x.Hyp B C) (c : Fin (nc x)) :
    (tests x).countP (fun q => decide (q.2.2 = Sum.inl c)) ≤ max B 2 ^ 2 := by
  unfold tests
  rw [List.countP_append, countP_flatMap]
  have h2 : (List.ofFn fun i : Fin (k x) => (NF.bot x, uT x i, (Sum.inr i : Dest x))).countP
      (fun q => decide (q.2.2 = Sum.inl c)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    simp only [List.mem_ofFn, Set.mem_range] at ha
    obtain ⟨i, rfl⟩ := ha
    simp
  rw [h2, Nat.add_zero]
  have hmap : ∀ c' : Fin (nc x),
      ((((cons1 x).get c').scope ×ˢ ((cons1 x).get c').scope |>.filter fun q =>
        q.1 ≠ q.2 ∧ ι x q.1 < ι x q.2).toList.map fun q =>
          (q.1, q.2, (Sum.inl c' : Dest x))).countP (fun q => decide (q.2.2 = Sum.inl c)) =
      if c' = c then ((((cons1 x).get c').scope ×ˢ ((cons1 x).get c').scope |>.filter fun q =>
        q.1 ≠ q.2 ∧ ι x q.1 < ι x q.2).toList).length else 0 := by
    intro c'
    rw [List.countP_map]
    split_ifs with hc
    · subst hc
      rw [List.countP_eq_length]
      intro a _; simp
    · rw [List.countP_eq_zero]
      intro a _; simp [hc]
  rw [List.map_congr_left fun c' _ => hmap c', ← Fin.sum_univ_def]
  rw [Finset.sum_ite_eq' Finset.univ c (fun c' => _)]
  simp only [Finset.mem_univ, if_true]
  rw [Finset.length_toList]
  calc ((((cons1 x).get c).scope ×ˢ ((cons1 x).get c).scope).filter fun q =>
        q.1 ≠ q.2 ∧ ι x q.1 < ι x q.2).card
      ≤ (((cons1 x).get c).scope ×ˢ ((cons1 x).get c).scope).card := Finset.card_filter_le _ _
    _ = ((cons1 x).get c).scope.card ^ 2 := by rw [Finset.card_product]; ring
    _ ≤ max B 2 ^ 2 := Nat.pow_le_pow_left (scope_le x h _ (List.get_mem _ _)) 2

lemma tests_countP_inr (u : Fin (k x)) :
    (tests x).countP (fun q => decide (q.2.2 = Sum.inr u)) ≤ 1 := by
  unfold tests
  rw [List.countP_append]
  have h1 : ((List.finRange (nc x)).flatMap (fun c =>
      (((cons1 x).get c).scope ×ˢ ((cons1 x).get c).scope |>.filter fun q =>
        q.1 ≠ q.2 ∧ ι x q.1 < ι x q.2).toList.map fun q =>
          (q.1, q.2, (Sum.inl c : Dest x)))).countP (fun q => decide (q.2.2 = Sum.inr u)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    simp only [List.mem_flatMap, List.mem_map] at ha
    obtain ⟨c, _, q, _, rfl⟩ := ha
    simp
  rw [h1, Nat.zero_add]
  rw [List.ofFn_eq_map, List.countP_map]
  have : ((List.finRange (k x)).countP fun i => decide ((Sum.inr i : Dest x) = Sum.inr u)) =
      (List.finRange (k x)).countP (fun i => decide (i = u)) := by
    refine List.countP_congr ?_
    intro a _; simp
  rw [Function.comp_def]
  simp only []
  rw [this]
  have hnd := List.nodup_finRange (k x)
  have hc : ((List.finRange (k x)).countP fun i => decide (i = u)) =
      (List.finRange (k x)).count u := by
    rw [List.count_eq_countP]
    congr 1
  rw [hc]
  exact List.nodup_iff_count_le_one.1 hnd u

variable (x) in
/-- The destination cell of a test pair, as a function of the entry of `tests`. -/
def destOf (q : Fin (n x) × Fin (n x) × Dest x) : Cell x :=
  match q.2.2 with
  | .inl c => .inr (.inl c)
  | .inr u => .inr (.inr u)

lemma destCell_eq (t : Fin (r' x)) : destCell x t = destOf x ((tests x).get t) := rfl

/-- **Part (3) of enc:payload-fixed**, receiving *outcome* links. -/
lemma recv_outcome_le {B C : ℕ} (h : x.Hyp B C) (δ : Cell x) :
    (Finset.univ.filter fun ψ : Link x => rcv x ψ = δ ∧ kindOf (ty x ψ) = 1).card ≤
      max B 2 ^ 2 := by
  classical
  set T : Finset (Fin (r' x)) :=
    Finset.univ.filter (fun t : Fin (tests x).length => decide (destOf x ((tests x).get t) = δ))
      with hT
  have hsub : (Finset.univ.filter fun ψ : Link x => rcv x ψ = δ ∧ kindOf (ty x ψ) = 1) ⊆
      T.image (fun t => (⟨.inr (.inl t), trivial⟩ : Link x)) := by
    rintro ⟨l, hl⟩ hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨hr, hk⟩ := hm
    rcases l with e | t | ⟨kk, v, p⟩ <;> simp only [ty, kindOf] at hk
    · exact absurd hk (by decide)
    · simp only [Finset.mem_image, hT, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq]
      refine ⟨t, ?_, rfl⟩
      rw [← destCell_eq]
      simpa only [rcv] using hr
    · exact absurd hk (by decide)
  refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ?_)
  rw [hT, card_idx (tests x) (fun q => decide (destOf x q = δ))]
  have hb : (1 : ℕ) ≤ max B 2 ^ 2 := Nat.one_le_pow _ _ (by omega)
  rcases δ with v | c | u
  · have h0 : (tests x).countP (fun q => decide (destOf x q = Sum.inl v)) = 0 :=
      List.countP_eq_zero.2 (by
        intro a _
        rcases ha : a.2.2 with c' | u' <;> simp [destOf, ha])
    omega
  · refine le_trans (le_of_eq ?_) (tests_countP_inl h c)
    refine List.countP_congr ?_
    intro a _
    rcases ha : a.2.2 with c' | u' <;> simp [destOf, ha]
  · refine le_trans (le_trans (le_of_eq ?_) (tests_countP_inr u)) hb
    refine List.countP_congr ?_
    intro a _
    rcases ha : a.2.2 with c' | u' <;> simp [destOf, ha]

/-- **Part (3) of enc:payload-fixed**, receiving *edge* links (in fact at most one). -/
lemma recv_edge_le (δ : Cell x) :
    (Finset.univ.filter fun ψ : Link x => rcv x ψ = δ ∧ kindOf (ty x ψ) = 0).card ≤ 3 := by
  refine le_trans (Finset.card_le_one.2 ?_) (by norm_num)
  rintro ⟨l1, hl1⟩ hm1 ⟨l2, hl2⟩ hm2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
  obtain ⟨r1, k1⟩ := hm1
  obtain ⟨r2, k2⟩ := hm2
  rcases l1 with e1 | t1 | ⟨kk1, v1, q1⟩ <;> rcases l2 with e2 | t2 | ⟨kk2, v2, q2⟩ <;>
    simp only [ty, kindOf] at k1 k2 <;>
    first
      | (exfalso; exact absurd k1 (by decide))
      | (exfalso; exact absurd k2 (by decide))
      | skip
  have hv : (ends x e1).2 = (ends x e2).2 := by
    have h12 := r1.trans r2.symm
    simp only [rcv] at h12
    exact Sum.inl_injective h12
  exact Subtype.ext (congrArg Sum.inl (noncopy_ends_inj hl1 hl2 (Or.inr hv)))

set_option allowUnsafeReducibility true in
attribute [local irreducible] PaperII.Batch7.PF.Kmax PaperII.Batch7.PF.Be PaperII.Batch7.PF.ellR

lemma nV_pos (x : RedInput) : 0 < nV x := by
  have := nV_eq x; have := n_pos x; omega

lemma decNode_mem {C : ℕ} {w : Fin (nV x)} {pw : List Bool}
    {q : Finset (Fin (nV x)) × (Fin (nV x) → List Bool)}
    (h : decNode (C := C) w pw = some q) : w ∈ q.1 := by
  unfold decNode at h
  split_ifs at h with hex
  · have := hex.choose_spec.choose_spec.1
    simp only [Option.some.injEq] at h
    rw [← h]
    exact this

lemma chk_at {C : ℕ} (X : Expo.Cand (nV x)) (t : (Lsys x C X).Term)
    (hv : (Lsys x C X).Valid t) (p : Fin (nV x)) :
    Chk x C X (.inl p) (t (.inl p)) (fun ψ => pay x C ψ.1 (t (snd x ψ.1))) := by
  have h := hv (.inl p)
  simpa only [Lsys, decide_eq_true_eq] using h

lemma asm_pay_spec {C : ℕ} (tm : (δ : Cell x) → LV x C δ) (kk : Fin (Kmax x + 1))
    (v q : Fin (nV x)) (hl : LinkOK x (.inr (.inr (kk, v, q))))
    (hs : (pay x C ⟨.inr (.inr (kk, v, q)), hl⟩
      (tm (snd x ⟨.inr (.inr (kk, v, q)), hl⟩))).isSome = true) :
    ((tm (snd x ⟨.inr (.inr (kk, v, q)), hl⟩) : LV x C _) : VVal (C := C) v).1.2.ptr
      = some (q, kk) := by
  simp only [pay] at hs
  split_ifs at hs with hq
  · exact hq
  · simp at hs

/-- The degree bound for the tree read from the records. -/
lemma restr_deg_le (T : Finset (Fin (M1 x))) (S : Finset (Fin (nV x))) (y : Fin (nV x)) :
    (Finset.univ.filter ((Expo.restr (gr x T) S).Adj y)).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) (deg_le x y)
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  rw [restr_adj] at hz
  exact gr_mono (Finset.subset_univ T) hz.1

variable (x) in
/-- The received triple of a link (junk outside the *assembly* links). -/
noncomputable def qTriple {C : ℕ} (tm : (δ : Cell x) → LV x C δ) (ψ : Link x) :
    Fin (nV x) × ℕ × List Bool :=
  match ψ.1 with
  | .inr (.inr (kk, v, _)) => (v, (kk : ℕ), (pay x C ψ (tm (snd x ψ))).getD [])
  | _ => (⟨0, nV_pos x⟩, 0, [])

lemma qTriple_asm {C : ℕ} (tm : (δ : Cell x) → LV x C δ) (p v : Fin (nV x))
    (kk : Fin (Kmax x + 1)) (hl : LinkOK x (.inr (.inr (kk, v, p)))) :
    qTriple x tm ⟨.inr (.inr (kk, v, p)), hl⟩ =
      (v, (kk : ℕ), (pay x C ⟨.inr (.inr (kk, v, p)), hl⟩
        (tm (snd x ⟨.inr (.inr (kk, v, p)), hl⟩))).getD []) := rfl

lemma qTriple_mem {C : ℕ} (tm : (δ : Cell x) → LV x C δ) (p v : Fin (nV x))
    (kk : Fin (Kmax x + 1)) (hl : LinkOK x (.inr (.inr (kk, v, p))))
    (hs : (pay x C ⟨.inr (.inr (kk, v, p)), hl⟩
      (tm (snd x ⟨.inr (.inr (kk, v, p)), hl⟩))).isSome = true) :
    qTriple x tm ⟨.inr (.inr (kk, v, p)), hl⟩ ∈
      recvA (δ := (Sum.inl p : Cell x)) (fun ψ => pay x C ψ.1 (tm (snd x ψ.1))) := by
  rw [qTriple_asm]
  have hr : rcv x (⟨.inr (.inr (kk, v, p)), hl⟩ : Link x) = (Sum.inl p : Cell x) := rfl
  refine Finset.mem_image.2 ⟨⟨⟨.inr (.inr (kk, v, p)), hl⟩, hr⟩, ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨kk, v, p, rfl⟩, hs⟩

/-- **Part (3) of enc:payload-fixed**, receiving *assembly* links. -/
lemma recv_asm_le {C : ℕ} (X : Expo.Cand (nV x)) (t : (Lsys x C X).Term)
    (hv : (Lsys x C X).Valid t) (δ : Cell x) :
    (Finset.univ.filter fun ψ : Link x => rcv x ψ = δ ∧ kindOf (ty x ψ) = 2 ∧
      (pay x C ψ (t (snd x ψ))).isSome).card ≤ 4 ^ ℓ0 x := by
  rcases δ with p | cc | uu
  · obtain ⟨-, V⟩ := chk_at X t hv p
    have hshape : ∀ ψ ∈ Finset.univ.filter (fun ψ : Link x =>
        rcv x ψ = (Sum.inl p : Cell x) ∧ kindOf (ty x ψ) = 2 ∧
          (pay x C ψ (t (snd x ψ))).isSome),
        ∃ (kk : Fin (Kmax x + 1)) (v : Fin (nV x))
          (hl : LinkOK x (.inr (.inr (kk, v, p)))), ψ = ⟨.inr (.inr (kk, v, p)), hl⟩ := by
      rintro ⟨l, hl⟩ hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨hr, hk, hs⟩ := hm
      rcases l with e | tt | ⟨kk, v, q⟩ <;> simp only [ty, kindOf] at hk
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · simp only [rcv] at hr
        have hq : q = p := Sum.inl_injective hr
        subst hq
        exact ⟨kk, v, hl, rfl⟩
    have hmem : ∀ ψ ∈ Finset.univ.filter (fun ψ : Link x =>
        rcv x ψ = (Sum.inl p : Cell x) ∧ kindOf (ty x ψ) = 2 ∧
          (pay x C ψ (t (snd x ψ))).isSome),
        qTriple x t ψ ∈ recvA (δ := (Sum.inl p : Cell x))
          (fun ψ => pay x C ψ.1 (t (snd x ψ.1))) := by
      intro ψ hψ
      obtain ⟨kk, v, hl, rfl⟩ := hshape ψ hψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
      exact qTriple_mem t p v kk hl hψ.2.2
    have hsender : ∀ ψ1 ∈ Finset.univ.filter (fun ψ : Link x =>
        rcv x ψ = (Sum.inl p : Cell x) ∧ kindOf (ty x ψ) = 2 ∧
          (pay x C ψ (t (snd x ψ))).isSome), ∀ ψ2 ∈ Finset.univ.filter (fun ψ : Link x =>
        rcv x ψ = (Sum.inl p : Cell x) ∧ kindOf (ty x ψ) = 2 ∧
          (pay x C ψ (t (snd x ψ))).isSome),
        (qTriple x t ψ1).1 = (qTriple x t ψ2).1 → ψ1 = ψ2 := by
      intro ψ1 h1 ψ2 h2 hvv
      obtain ⟨kk1, v1, hl1, rfl⟩ := hshape ψ1 h1
      obtain ⟨kk2, v2, hl2, rfl⟩ := hshape ψ2 h2
      have e1 : (qTriple x t (⟨.inr (.inr (kk1, v1, p)), hl1⟩ : Link x)).1 = v1 := rfl
      have e2 : (qTriple x t (⟨.inr (.inr (kk2, v2, p)), hl2⟩ : Link x)).1 = v2 := rfl
      rw [e1, e2] at hvv
      subst hvv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have g1 := asm_pay_spec (C := C) t kk1 v1 p hl1 h1.2.2
      have g2 := asm_pay_spec (C := C) t kk2 v1 p hl2 h2.2.2
      have hsome : some (p, kk1) = some (p, kk2) := by rw [← g1, ← g2]; rfl
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      obtain ⟨-, rfl⟩ := hsome
      rfl
    by_cases hact : ((t (Sum.inl p) : LV x C (Sum.inl p)) : VVal (C := C) p).1.2.act = true
    · obtain ⟨dec, hdec, -, -, hdisj, -, -, vw, hvw, htree, -, hfr, -⟩ := V.c6 hact
      have hcard : (Finset.univ.filter fun ψ : Link x => rcv x ψ = (Sum.inl p : Cell x) ∧
          kindOf (ty x ψ) = 2 ∧ (pay x C ψ (t (snd x ψ))).isSome).card ≤
          ((recvA (δ := (Sum.inl p : Cell x)) (fun ψ => pay x C ψ.1 (t (snd x ψ.1)))).image
            fun q => (dec q).1).card := by
        refine Finset.card_le_card_of_injOn (fun ψ => (dec (qTriple x t ψ)).1)
          (fun ψ hψ => Finset.mem_image_of_mem _ (hmem ψ hψ)) ?_
        intro ψ1 h1 ψ2 h2 hset
        simp only at hset
        refine hsender ψ1 h1 ψ2 h2 ?_
        by_contra hne
        have m1 := decNode_mem (hdec _ (hmem ψ1 h1))
        have m2 := decNode_mem (hdec _ (hmem ψ2 h2))
        have hd := hdisj _ (hmem ψ1 h1) _ (hmem ψ2 h2) hne
        have m1' := m1
        rw [hset] at m1'
        exact Finset.disjoint_left.1 hd m1 m1'
      refine hcard.trans ?_
      · have hsub : Expo.IsSubtree (grS ((t (Sum.inl p) : LV x C (Sum.inl p)) :
            VVal (C := C) p).1.2.S vw.2.1)
            ((t (Sum.inl p) : LV x C (Sum.inl p)) : VVal (C := C) p).1.2.S := htree.1
        have hdeg := restr_deg_le (x := x) vw.2.1
          ((t (Sum.inl p) : LV x C (Sum.inl p)) : VVal (C := C) p).1.2.S
        have hfin := fr_ncard (frame vw.1)
          (grS ((t (Sum.inl p) : LV x C (Sum.inl p)) : VVal (C := C) p).1.2.S vw.2.1)
          ((t (Sum.inl p) : LV x C (Sum.inl p)) : VVal (C := C) p).1.2.S (ℓ0 x) hsub hdeg
        rw [hfr, Set.ncard_coe_finset] at hfin
        exact le_trans (Finset.card_le_card (Finset.subset_insert _ _)) hfin
    · have ha2 := V.a2 (by simpa using hact)
      have hempty : (Finset.univ.filter fun ψ : Link x => rcv x ψ = (Sum.inl p : Cell x) ∧
          kindOf (ty x ψ) = 2 ∧ (pay x C ψ (t (snd x ψ))).isSome) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ψ hψ
        have hq := hmem ψ hψ
        rw [ha2.2] at hq
        exact absurd hq (Finset.notMem_empty _)
      rw [hempty]
      simp
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨l, hl⟩ hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨hr, hk, -⟩ := hm
    rcases l with e | tt | ⟨kk, v, q⟩ <;> simp only [ty, kindOf] at hk
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · simp only [rcv] at hr; exact absurd hr (by simp)
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨l, hl⟩ hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨hr, hk, -⟩ := hm
    rcases l with e | tt | ⟨kk, v, q⟩ <;> simp only [ty, kindOf] at hk
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · simp only [rcv] at hr; exact absurd hr (by simp)

/-- **enc:payload-fixed** (payload per cell, fixed graph). -/
theorem encPayloadFixedM : PF.EncPayloadFixedM := by
  intro B C _ hC
  refine ⟨(200 * SW B C : ℕ), by positivity, fun x hx => ?_⟩
  have hL : 1 ≤ LL x := LL_pos x
  have hcast : ∀ m : ℕ, m ≤ 200 * (SW B C * LL x ^ 3) →
      (m : ℝ) ≤ ((200 * SW B C : ℕ) : ℝ) * ((ellR x : ℝ) ^ 3 + 1) := by
    intro m hm
    have h1 : (m : ℝ) ≤ ((200 * (SW B C * LL x ^ 3) : ℕ) : ℝ) := by exact_mod_cast hm
    refine h1.trans ?_
    rw [ellR_eq]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (LL x), Nat.cast_nonneg (α := ℝ) (SW B C),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (LL x)) 3]
  refine ⟨fun δ z => hcast _ (lvBits_le hC hx.1 δ z),
    fun ψ z => hcast _ (pay_len_le hC hx.1 ψ z), ?_⟩
  intro X _ t hval δ
  exact ⟨fun κ => sends_le_one (fun δ => t δ) δ κ, recv_edge_le δ,
    recv_outcome_le hx.1 δ, recv_asm_le X t hval δ⟩

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.encPayloadFixedM
