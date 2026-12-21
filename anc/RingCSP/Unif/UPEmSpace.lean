module

public import RingCSP.Unif.UPathDefs
public import RingCSP.Unif.UPEmBig

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

variable {Node : Type} (T : UTree Node UO) (need : Node → ℕ) (wr : OInstr UO → List ℕ)

/-- The scan of a choose node after `k` steps. -/
private def UPEmSpace_scan (n : Node) (k : ℕ) : ℕ :=
  (List.range k).foldl (fun best j => if T.score n j < T.score n best then j else best) 0

private theorem UPEmSpace_reachE_reach (root : Node) {m : Node} (h : T.ReachE root m) :
    T.Reach root m := by
  induction h with
  | refl => exact UTree.Reach.refl
  | step k _ hl _ hk ih => exact UTree.Reach.step k ih hl hk
  | choose _ hc hpos ih =>
    refine UTree.Reach.step _ ih ?_ (T.argminIdx_lt _ hpos)
    intro hleaf; rcases hleaf with h | h <;> rw [hc] at h <;> simp at h

/-- Per-frame invariant. -/
private def UPEmSpace_OK (root : Node) (b : ℕ) (fr : EmFrame Node) : Prop :=
  T.ReachE root fr.1 ∧ fr.2.1 ≤ T.arity fr.1 + 1 ∧ fr.2.2.1 < max 1 (T.arity fr.1) ∧
    fr.2.2.2 ≤ b ∧
    (T.kind fr.1 = .choose → fr.2.1 ≤ T.arity fr.1 → fr.2.2.1 = UPEmSpace_scan T fr.1 fr.2.1)

/-- Chain invariant of the stack. -/
private def UPEmSpace_Good (root : Node) (b : ℕ) : List (EmFrame Node) → Prop
  | [] => True
  | [fr] => fr.1 = root ∧ UPEmSpace_OK T root b fr
  | fr :: fr' :: rest => UPEmSpace_OK T root b fr ∧ ¬ T.IsLeaf fr'.1 ∧
      fr'.2.1 ≤ T.arity fr'.1 ∧ (T.kind fr'.1 = .choose → fr'.2.1 = T.arity fr'.1) ∧
      (∃ k < T.arity fr'.1, fr.1 = T.child fr'.1 k) ∧
      UPEmSpace_Good root b (fr' :: rest)

private theorem UPEmSpace_ok_mono (root : Node) {b b' : ℕ} (hb : b ≤ b') {fr : EmFrame Node}
    (h : UPEmSpace_OK T root b fr) : UPEmSpace_OK T root b' fr :=
  ⟨h.1, h.2.1, h.2.2.1, le_trans h.2.2.2.1 hb, h.2.2.2.2⟩

private theorem UPEmSpace_good_mono (root : Node) {b b' : ℕ} (hb : b ≤ b') :
    ∀ (l : List (EmFrame Node)), UPEmSpace_Good T root b l → UPEmSpace_Good T root b' l
  | [], _ => trivial
  | [_], h => ⟨h.1, UPEmSpace_ok_mono T root hb h.2⟩
  | _ :: b2 :: rest, h =>
    ⟨UPEmSpace_ok_mono T root hb h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      UPEmSpace_good_mono root hb (b2 :: rest) h.2.2.2.2.2⟩

private theorem UPEmSpace_good_ok (root : Node) (b : ℕ) :
    ∀ (l : List (EmFrame Node)), UPEmSpace_Good T root b l → ∀ fr ∈ l, UPEmSpace_OK T root b fr
  | [], _, _, h => by simp at h
  | [a], h, fr, hfr => by
    simp only [List.mem_singleton] at hfr; subst hfr; exact h.2
  | a :: b2 :: rest, h, fr, hfr => by
    rcases List.mem_cons.mp hfr with rfl | hfr
    · exact h.1
    · exact UPEmSpace_good_ok root b (b2 :: rest) h.2.2.2.2.2 fr hfr

private theorem UPEmSpace_good_top (root : Node) (b : ℕ) {fr : EmFrame Node}
    {rest : List (EmFrame Node)} (h : UPEmSpace_Good T root b (fr :: rest)) :
    UPEmSpace_OK T root b fr :=
  UPEmSpace_good_ok T root b _ h fr (by simp)

private theorem UPEmSpace_good_len (root : Node) (b : ℕ)
    (hh : ∀ m, T.Reach root m → T.HeightOK m) :
    ∀ (fr : EmFrame Node) (rest : List (EmFrame Node)), UPEmSpace_Good T root b (fr :: rest) →
      (fr :: rest).length + T.height fr.1 ≤ T.height root + 1
  | fr, [], h => by
    obtain ⟨h1, -⟩ := h; simp only [List.length_cons, List.length_nil, h1]; omega
  | fr, b2 :: rest, h => by
    obtain ⟨-, hl, -, -, ⟨k, hk, he⟩, hg⟩ := h
    have ih := UPEmSpace_good_len root b hh b2 rest hg
    have hr := UPEmSpace_reachE_reach T root (UPEmSpace_good_top T root b hg).1
    have := ((hh _ hr).1 hl).2 k hk
    rw [← he] at this
    simp only [List.length_cons] at ih ⊢
    omega

private theorem UPEmSpace_good_replace (root : Node) {b b' : ℕ} (hb : b ≤ b')
    {fr fr2 : EmFrame Node}
    {rest : List (EmFrame Node)} (h : UPEmSpace_Good T root b (fr :: rest))
    (hok : UPEmSpace_OK T root b' fr2) (he : fr2.1 = fr.1) :
    UPEmSpace_Good T root b' (fr2 :: rest) := by
  cases rest with
  | nil => exact ⟨he.trans h.1, hok⟩
  | cons b2 rest =>
    obtain ⟨-, h2, h3, h4, ⟨k, hk, hke⟩, h5⟩ := h
    exact ⟨hok, h2, h3, h4, ⟨k, hk, he.trans hke⟩, UPEmSpace_good_mono T root hb _ h5⟩

private theorem UPEmSpace_good_push (root : Node) (b : ℕ) {fr : EmFrame Node}
    {rest : List (EmFrame Node)} (h : UPEmSpace_Good T root b (fr :: rest))
    (hl : ¬ T.IsLeaf fr.1) (hka : fr.2.1 ≤ T.arity fr.1)
    (hch : T.kind fr.1 = .choose → fr.2.1 = T.arity fr.1) {k : ℕ} (hk : k < T.arity fr.1)
    (hre : T.ReachE root (T.child fr.1 k)) :
    UPEmSpace_Good T root b (UTree.frame0 (T.child fr.1 k) :: fr :: rest) := by
  refine ⟨⟨hre, ?_, ?_, ?_, ?_⟩, hl, hka, hch, ⟨k, hk, rfl⟩, h⟩
  · simp [UTree.frame0]
  · simp [UTree.frame0]
  · simp [UTree.frame0]
  · intro _ _; simp [UTree.frame0, UPEmSpace_scan]

/-- The state invariant. -/
private def UPEmSpace_Inv (root : Node) (N : ℕ) (s : EmState Node) : Prop :=
  UPEmSpace_Good T root s.2.2.1 s.1 ∧ s.2.2.2.1.length ≤ N

private theorem UPEmSpace_deliver (root : Node) (N : ℕ) {b b' v : ℕ} {fr : EmFrame Node}
    {rest : List (EmFrame Node)} (h : UPEmSpace_Good T root b (fr :: rest)) (hb : b ≤ b')
    (hv : v ≤ b') (nums : List ℕ) (pad : List Unit) (hp : pad.length ≤ N) :
    UPEmSpace_Inv T root N (T.deliverU wr v rest nums b' pad) := by
  cases rest with
  | nil => exact ⟨trivial, hp⟩
  | cons fr' rest =>
    obtain ⟨-, hl, hka, hch, -, hg⟩ := h
    obtain ⟨r1, r2, r3, r4, r5⟩ := UPEmSpace_good_top T root b hg
    obtain ⟨n, k, best, r⟩ := fr'
    simp only at hl hka hch r1 r2 r3 r4 r5
    unfold UTree.deliverU
    cases hkd : T.kind n <;> simp only [hkd] <;> (try split_ifs) <;>
      refine ⟨UPEmSpace_good_replace T root ?_ hg ⟨r1, ?_, r3, ?_, ?_⟩ rfl, hp⟩ <;>
      dsimp only <;>
      first
        | omega
        | (intro _ h; have := hch hkd; omega)
        | (intro hc; simp [hkd] at hc)

private theorem UPEmSpace_push (root : Node) (N : ℕ) (hN : ∀ m, T.ReachE root m → need m ≤ N)
    {b : ℕ} {fr : EmFrame Node}
    {rest : List (EmFrame Node)} (h : UPEmSpace_Good T root b (fr :: rest))
    (hl : ¬ T.IsLeaf fr.1) (hka : fr.2.1 ≤ T.arity fr.1)
    (hch : T.kind fr.1 = .choose → fr.2.1 = T.arity fr.1) {c : ℕ} (hc : c < T.arity fr.1)
    (hre : T.ReachE root (T.child fr.1 c))
    (nums : List ℕ) (pad : List Unit) (hp : pad.length ≤ N) :
    UPEmSpace_Inv T root N (T.pushU need fr c rest nums b pad) := by
  unfold UTree.pushU
  split_ifs with hn
  · exact ⟨UPEmSpace_good_push T root b h hl hka hch hc hre, hp⟩
  · refine ⟨h, ?_⟩
    have := hN _ (UPEmSpace_good_top T root b h).1
    simp only [List.length_cons]; omega

private theorem UPEmSpace_step (root : Node) (hh : ∀ m, T.Reach root m → T.HeightOK m)
    (N : ℕ) (hN : ∀ m, T.ReachE root m → need m ≤ N) (s : EmState Node)
    (hs : UPEmSpace_Inv T root N s) : UPEmSpace_Inv T root N (T.emStep need wr s) := by
  obtain ⟨st, nums, b, pad, done⟩ := s
  obtain ⟨hg, hp⟩ := hs
  simp only at hg hp
  cases done with
  | true => exact ⟨hg, hp⟩
  | false =>
    rcases st with _ | ⟨⟨n, k, best, r⟩, rest⟩
    · exact ⟨trivial, hp⟩
    · obtain ⟨o1, o2, o3, o4, o5⟩ := UPEmSpace_good_top T root b hg
      simp only at o1 o2 o3 o4 o5
      have hl : ∀ κ, T.kind n = κ → κ ≠ .const → κ ≠ .eval → ¬ T.IsLeaf n := by
        intro κ hk h1 h2 hc; rcases hc with hc | hc <;> rw [hk] at hc <;> simp_all
      unfold UTree.emStep
      cases hkd : T.kind n with
      | const =>
        simp only [hkd]
        exact UPEmSpace_deliver T wr root N hg (by omega) (by omega) _ _ hp
      | eval =>
        simp only [hkd]
        exact UPEmSpace_deliver T wr root N hg (by omega) (by omega) _ _ hp
      | sum =>
        simp only [hkd]
        split_ifs with hk ha
        · exact UPEmSpace_push T need root N hN hg (hl _ hkd (by simp) (by simp))
            (by simp; omega) (by intro hc; simp [hkd] at hc) hk
            (UTree.ReachE.step k o1 (hl _ hkd (by simp) (by simp)) (by simp [hkd]) hk) _ _ hp
        · exact UPEmSpace_deliver T wr root N hg (by omega) (by omega) _ _ hp
        · exact UPEmSpace_deliver T wr root N hg (by omega) (by simpa using o4) _ _ hp
      | prod =>
        simp only [hkd]
        split_ifs with hk ha
        · exact UPEmSpace_push T need root N hN hg (hl _ hkd (by simp) (by simp))
            (by simp; omega) (by intro hc; simp [hkd] at hc) hk
            (UTree.ReachE.step k o1 (hl _ hkd (by simp) (by simp)) (by simp [hkd]) hk) _ _ hp
        · exact UPEmSpace_deliver T wr root N hg (by omega) (by omega) _ _ hp
        · exact UPEmSpace_deliver T wr root N hg (by omega) (by simpa using o4) _ _ hp
      | choose =>
        simp only [hkd]
        by_cases hk : k < T.arity n
        · rw [ite_eq_left hk]
          refine ⟨UPEmSpace_good_replace T root le_rfl hg ⟨o1, by simp; omega, ?_, o4, ?_⟩ rfl,
            hp⟩
          · by_cases hs : T.score n k < T.score n best
            · simp only [ite_eq_left hs]; exact lt_of_lt_of_le hk (le_max_right _ _)
            · simp only [ite_eq_right hs]; exact o3
          · intro _ _
            have e := o5 hkd hk.le
            simp only [UPEmSpace_scan, List.range_succ, List.foldl_append, List.foldl_cons,
              List.foldl_nil] at e ⊢
            rw [← e]
        · rw [ite_eq_right hk]
          by_cases hk2 : k = T.arity n
          · rw [ite_eq_left hk2]
            have hpos := (hh n (UPEmSpace_reachE_reach T root o1)).2 hkd
            have hbe : best = T.argminIdx n := by
              rw [o5 hkd hk2.le, hk2]; rfl
            have hb : best < T.arity n := by
              rw [max_eq_right (by omega)] at o3; exact o3
            have hre : T.ReachE root (T.child n best) := by
              rw [hbe]; exact UTree.ReachE.choose o1 hkd hpos
            exact UPEmSpace_push T need root N hN hg (hl _ hkd (by simp) (by simp))
              (by simp; omega) (fun _ => hk2) hb hre _ _ hp
          · rw [ite_eq_right hk2]
            exact UPEmSpace_deliver T wr root N hg (by omega) (by simpa using o4) _ _ hp

/-- Numbers and instruction count only grow. -/
private theorem UPEmSpace_deliver_mono (v : ℕ) (rest : List (EmFrame Node)) (nums : List ℕ)
    (b : ℕ) (pad : List Unit) :
    nums <+: (T.deliverU wr v rest nums b pad).2.1 ∧ b ≤ (T.deliverU wr v rest nums b pad).2.2.1 := by
  cases rest with
  | nil => exact ⟨List.prefix_refl _, le_rfl⟩
  | cons fr rest =>
    obtain ⟨n, k, best, r⟩ := fr
    unfold UTree.deliverU
    cases hkd : T.kind n <;> simp only [hkd] <;> (try split_ifs) <;>
      exact ⟨by simp, by simp⟩

private theorem UPEmSpace_step_mono (s : EmState Node) :
    s.2.1 <+: (T.emStep need wr s).2.1 ∧ s.2.2.1 ≤ (T.emStep need wr s).2.2.1 := by
  obtain ⟨st, nums, b, pad, done⟩ := s
  cases done with
  | true => exact ⟨List.prefix_refl _, le_rfl⟩
  | false =>
    rcases st with _ | ⟨⟨n, k, best, r⟩, rest⟩
    · exact ⟨List.prefix_refl _, le_rfl⟩
    · unfold UTree.emStep
      have hp : ∀ fr c, (T.pushU need fr c rest nums b pad).2.1 = nums ∧
          (T.pushU need fr c rest nums b pad).2.2.1 = b := by
        intro fr c; unfold UTree.pushU; split_ifs <;> exact ⟨rfl, rfl⟩
      have hd := fun v nums' b' => UPEmSpace_deliver_mono T wr v rest nums' b' pad
      have hd2 : ∀ v (l : List ℕ) b', b ≤ b' →
          nums <+: (T.deliverU wr v rest (nums ++ l) b' pad).2.1 ∧
            b ≤ (T.deliverU wr v rest (nums ++ l) b' pad).2.2.1 := by
        intro v l b' hb
        obtain ⟨h1, h2⟩ := hd v (nums ++ l) b'
        exact ⟨(List.prefix_append _ _).trans h1, le_trans hb h2⟩
      cases hkd : T.kind n
      · simp only [hkd]
        split_ifs
        · rw [(hp _ _).1, (hp _ _).2]; exact ⟨List.prefix_refl _, le_rfl⟩
        · exact hd2 _ _ _ (by omega)
        · exact hd _ _ _
      · simp only [hkd]
        split_ifs
        · rw [(hp _ _).1, (hp _ _).2]; exact ⟨List.prefix_refl _, le_rfl⟩
        · exact hd2 _ _ _ (by omega)
        · exact hd _ _ _
      · simp only [hkd]; exact hd2 _ _ _ (by omega)
      · simp only [hkd]; exact hd2 _ _ _ (by omega)
      · simp only [hkd]
        split_ifs
        · exact ⟨List.prefix_refl _, le_rfl⟩
        · exact ⟨List.prefix_refl _, le_rfl⟩
        · rw [(hp _ _).1, (hp _ _).2]; exact ⟨List.prefix_refl _, le_rfl⟩
        · exact hd _ _ _

private theorem UPEmSpace_size_unit (l : List Unit) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (((a :: l).map fun x => size x + 1).sum + 1) = _
    change ((l.map fun x => size x + 1).sum + 1) = _ at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have : size a = 1 := rfl
    omega

private theorem UPEmSpace_size_prefix {α : Type} [HasSize α] {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    size l₁ ≤ size l₂ := by
  obtain ⟨t, rfl⟩ := h
  change ((l₁.map fun x => size x + 1).sum + 1) ≤ (((l₁ ++ t).map fun x => size x + 1).sum + 1)
  simp

private theorem UPEmSpace_size_nat (n : ℕ) : size n = n.size + 1 := rfl
private theorem UPEmSpace_size_prod {α β : Type} [HasSize α] [HasSize β] (p : α × β) :
    size p = size p.1 + size p.2 := rfl
private theorem UPEmSpace_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl

/-- **P03.** -/
theorem emitM_size_le [HasSize Node] (root : Node) (hh : ∀ m, T.Reach root m → T.HeightOK m)
    (N : ℕ) (hN : ∀ m, T.ReachE root m → need m ≤ N) (S₀ B : ℕ)
    (hS : ∀ m, T.ReachE root m → size m ≤ S₀) (hB : ∀ m, T.ReachE root m → T.arity m ≤ B)
    (hU : T.ulen (T.height root) root ≤ B) (i : ℕ) :
    size ((T.emitM need wr).step^[i] ((T.emitM need wr).init root)) ≤
      (T.height root + 2) * (S₀ + 4 * Nat.size (B + 1) + 8) +
        size ((T.emitF (T.height root) root 0).flatMap wr) + 2 * N + 8 := by
  set M := T.emitM need wr with hM
  have hstep : M.step = T.emStep need wr := rfl
  have hinit : M.init root = (([UTree.frame0 root], [], 0, [], false) : EmState Node) := rfl
  -- the invariant
  have hinv : ∀ j, UPEmSpace_Inv T root N (M.step^[j] (M.init root)) := by
    intro j
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply, hinit]
      refine ⟨⟨rfl, UTree.ReachE.refl, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
        simp [UTree.frame0, UPEmSpace_scan]
    | succ j ih =>
      rw [Function.iterate_succ_apply', hstep]
      exact UPEmSpace_step T need wr root hh N hN _ ih
  -- monotonicity
  have hmono : ∀ j d, (M.step^[j] (M.init root)).2.1 <+: (M.step^[j + d] (M.init root)).2.1 ∧
      (M.step^[j] (M.init root)).2.2.1 ≤ (M.step^[j + d] (M.init root)).2.2.1 := by
    intro j d
    induction d with
    | zero => exact ⟨List.prefix_refl _, le_rfl⟩
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', hstep]
      obtain ⟨h1, h2⟩ := UPEmSpace_step_mono T need wr (M.step^[j + d] (M.init root))
      exact ⟨ih.1.trans h1, le_trans ih.2 h2⟩
  -- the big step
  obtain ⟨t, -, pad', -, -, heq⟩ := emStep_big T need wr root hh N hN [] [] 0 []
  have ht : M.step^[t] (M.init root) =
      (([], [] ++ (T.emitF (T.height root) root 0).flatMap wr, 0 + T.ulen (T.height root) root,
        pad', true) : EmState Node) := by
    rw [hstep, hinit]; exact heq
  have hfix : ∀ d, M.step^[t + d] (M.init root) = M.step^[t] (M.init root) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ht, hstep]
      rfl
  have hfin : (M.step^[i] (M.init root)).2.1 <+: (T.emitF (T.height root) root 0).flatMap wr ∧
      (M.step^[i] (M.init root)).2.2.1 ≤ B := by
    have key : (M.step^[i] (M.init root)).2.1 <+: (M.step^[max i t] (M.init root)).2.1 ∧
        (M.step^[i] (M.init root)).2.2.1 ≤ (M.step^[max i t] (M.init root)).2.2.1 := by
      have := hmono i (max i t - i)
      rwa [Nat.add_sub_cancel' (le_max_left _ _)] at this
    have e : M.step^[max i t] (M.init root) = M.step^[t] (M.init root) := by
      have := hfix (max i t - t)
      rwa [Nat.add_sub_cancel' (le_max_right _ _)] at this
    rw [e, ht] at key
    simp only [List.nil_append, Nat.zero_add] at key
    exact ⟨key.1, le_trans key.2 hU⟩
  obtain ⟨hg, hp⟩ := hinv i
  obtain ⟨hpre, hb⟩ := hfin
  generalize M.step^[i] (M.init root) = s at hg hp hpre hb
  obtain ⟨st, nums, b, pad, done⟩ := s
  simp only at hg hp hpre hb
  set H := T.height root
  set Z := Nat.size (B + 1)
  have hsB : ∀ x, x ≤ B + 1 → size x ≤ Z + 1 := fun x hx => by
    simp only [UPEmSpace_size_nat]; exact Nat.succ_le_succ (Nat.size_le_size hx)
  set F := S₀ + 4 * Z + 8 with hF
  have hfr : ∀ fr ∈ st, size fr + 1 ≤ F := by
    intro fr hfr
    obtain ⟨o1, o2, o3, o4, -⟩ := UPEmSpace_good_ok T root b st hg fr hfr
    have e1 := hS _ o1
    have e2 := hB _ o1
    have e3 := hsB fr.2.1 (by omega)
    have e4 := hsB fr.2.2.2 (by omega)
    have e5 := hsB fr.2.2.1 (by
      have := max_le (show 1 ≤ B + 1 by omega) (show T.arity fr.1 ≤ B + 1 by omega); omega)
    rw [UPEmSpace_size_prod, UPEmSpace_size_prod, UPEmSpace_size_prod]
    omega
  have hlen : st.length ≤ H + 1 := by
    rcases st with _ | ⟨fr, rest⟩
    · simp
    · have := UPEmSpace_good_len T root b hh fr rest hg; omega
  have hsum : (st.map fun x => size x + 1).sum ≤ st.length • F := by
    have := List.sum_le_length_nsmul (st.map fun x => size x + 1) F (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hfr y hy)
    simpa using this
  rw [smul_eq_mul] at hsum
  have hmul : st.length * F ≤ (H + 1) * F := Nat.mul_le_mul_right _ hlen
  have hnums := UPEmSpace_size_prefix hpre
  have hsb := hsB b (by omega)
  have hpad := UPEmSpace_size_unit pad
  have hdone : size done = 1 := rfl
  change size st + (size nums + (size b + (size pad + size done))) ≤ _
  rw [UPEmSpace_size_list st]
  have : (H + 2) * F = (H + 1) * F + F := by ring
  rw [this]
  omega

/- Old proof of `emitM_size_le` (before the ReachE revision), for porting:

theorem emitM_size_le [HasSize Node] (root : Node) (hh : ∀ m, T.Reach root m → T.HeightOK m)
    (N : ℕ) (hN : ∀ m, T.Reach root m → need m ≤ N) (S₀ B : ℕ)
    (hS : ∀ m, T.Reach root m → size m ≤ S₀) (hB : ∀ m, T.Reach root m → T.arity m ≤ B)
    (hU : T.ulen (T.height root) root ≤ B) (i : ℕ) :
    size ((T.emitM need wr).step^[i] ((T.emitM need wr).init root)) ≤
      (T.height root + 2) * (S₀ + 4 * Nat.size (B + 1) + 8) +
        size ((T.emitF (T.height root) root 0).flatMap wr) + 2 * N + 8 := by
  set M := T.emitM need wr with hM
  have hstep : M.step = T.emStep need wr := rfl
  have hinit : M.init root = (([UTree.frame0 root], [], 0, [], false) : EmState Node) := rfl
  -- the invariant
  have hinv : ∀ j, UPEmSpace_Inv T root N (M.step^[j] (M.init root)) := by
    intro j
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply, hinit]
      refine ⟨⟨rfl, UTree.Reach.refl, ?_, ?_, ?_⟩, ?_⟩ <;> simp [UTree.frame0]
    | succ j ih =>
      rw [Function.iterate_succ_apply', hstep]
      exact UPEmSpace_step T need wr root hh N hN _ ih
  -- monotonicity
  have hmono : ∀ j d, (M.step^[j] (M.init root)).2.1 <+: (M.step^[j + d] (M.init root)).2.1 ∧
      (M.step^[j] (M.init root)).2.2.1 ≤ (M.step^[j + d] (M.init root)).2.2.1 := by
    intro j d
    induction d with
    | zero => exact ⟨List.prefix_refl _, le_rfl⟩
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', hstep]
      obtain ⟨h1, h2⟩ := UPEmSpace_step_mono T need wr (M.step^[j + d] (M.init root))
      exact ⟨ih.1.trans h1, le_trans ih.2 h2⟩
  -- the big step
  obtain ⟨t, -, pad', -, -, heq⟩ := emStep_big T need wr root hh N hN [] [] 0 []
  have ht : M.step^[t] (M.init root) =
      (([], [] ++ (T.emitF (T.height root) root 0).flatMap wr, 0 + T.ulen (T.height root) root,
        pad', true) : EmState Node) := by
    rw [hstep, hinit]; exact heq
  have hfix : ∀ d, M.step^[t + d] (M.init root) = M.step^[t] (M.init root) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ht, hstep]
      rfl
  have hfin : (M.step^[i] (M.init root)).2.1 <+: (T.emitF (T.height root) root 0).flatMap wr ∧
      (M.step^[i] (M.init root)).2.2.1 ≤ B := by
    have key : (M.step^[i] (M.init root)).2.1 <+: (M.step^[max i t] (M.init root)).2.1 ∧
        (M.step^[i] (M.init root)).2.2.1 ≤ (M.step^[max i t] (M.init root)).2.2.1 := by
      have := hmono i (max i t - i)
      rwa [Nat.add_sub_cancel' (le_max_left _ _)] at this
    have e : M.step^[max i t] (M.init root) = M.step^[t] (M.init root) := by
      have := hfix (max i t - t)
      rwa [Nat.add_sub_cancel' (le_max_right _ _)] at this
    rw [e, ht] at key
    simp only [List.nil_append, Nat.zero_add] at key
    exact ⟨key.1, le_trans key.2 hU⟩
  obtain ⟨hg, hp⟩ := hinv i
  obtain ⟨hpre, hb⟩ := hfin
  generalize M.step^[i] (M.init root) = s at hg hp hpre hb
  obtain ⟨st, nums, b, pad, done⟩ := s
  simp only at hg hp hpre hb
  set H := T.height root
  set Z := Nat.size (B + 1)
  have hsB : ∀ x, x ≤ B + 1 → size x ≤ Z + 1 := fun x hx => by
    simp only [UPEmSpace_size_nat]; exact Nat.succ_le_succ (Nat.size_le_size hx)
  set F := S₀ + 4 * Z + 8 with hF
  have hfr : ∀ fr ∈ st, size fr + 1 ≤ F := by
    intro fr hfr
    obtain ⟨o1, o2, o3, o4⟩ := UPEmSpace_good_ok T root b st hg fr hfr
    have e1 := hS _ o1
    have e2 := hB _ o1
    have e3 := hsB fr.2.1 (by omega)
    have e4 := hsB fr.2.2.2 (by omega)
    have e5 := hsB fr.2.2.1 (by
      have := max_le (show 1 ≤ B + 1 by omega) (show T.arity fr.1 ≤ B + 1 by omega); omega)
    rw [UPEmSpace_size_prod, UPEmSpace_size_prod, UPEmSpace_size_prod]
    omega
  have hlen : st.length ≤ H + 1 := by
    rcases st with _ | ⟨fr, rest⟩
    · simp
    · have := UPEmSpace_good_len T root b hh fr rest hg; omega
  have hsum : (st.map fun x => size x + 1).sum ≤ st.length • F := by
    have := List.sum_le_length_nsmul (st.map fun x => size x + 1) F (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hfr y hy)
    simpa using this
  rw [smul_eq_mul] at hsum
  have hmul : st.length * F ≤ (H + 1) * F := Nat.mul_le_mul_right _ hlen
  have hnums := UPEmSpace_size_prefix hpre
  have hsb := hsB b (by omega)
  have hpad := UPEmSpace_size_unit pad
  have hdone : size done = 1 := rfl
  change size st + (size nums + (size b + (size pad + size done))) ≤ _
  rw [UPEmSpace_size_list st]
  have : (H + 2) * F = (H + 1) * F + F := by ring
  rw [this]
  omega
-/

end RingCSP.Unif
