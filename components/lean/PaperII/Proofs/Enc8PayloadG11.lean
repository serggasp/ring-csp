/-
Paper II, Appendix A, Part G, `enc:payload`, part (b): every payload of every potential link at every
value of its sender has at most `Q^{11}` bits (both systems). Node words via the depth-first search.
-/
import PaperII.Proofs.Enc8PayloadG10

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.deprecated false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-! ### Node words -/

lemma slotsOf_length (z : PV x C b) : (slotsOf b z).length ≤ 3 := by
  unfold slotsOf; split_ifs <;> simp

lemma nbrsW_length (z : PV x C b) (w : List Bool) : (nbrsW z w).length ≤ 3 := by
  unfold nbrsW
  split
  · exact (List.length_filterMap_le _ _).trans (slotsOf_length z)
  · simp

lemma dfsG_len (S : Finset (PV x C b)) (r : PV x C b → List Bool) (R : ℕ)
    (hr : ∀ y, (r y).length ≤ R) :
    ∀ fuel (vis : Finset (PV x C b)) (z : PV x C b), z ∉ vis →
      vis ⊆ (dfsG b S r fuel vis z).2 ∧ (dfsG b S r fuel vis z).2 ⊆ insert z (vis ∪ S) ∧
      (dfsG b S r fuel vis z).1.length + (R + 4) * vis.card ≤
        (R + 4) * (dfsG b S r fuel vis z).2.card := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis z _
    simp only [dfsG, le_refl, List.length_nil, zero_add, true_and, and_true]
    exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  | succ fuel ih =>
    intro vis z hz
    simp only [dfsG]
    have key : ∀ (l : List (PV x C b)) (acc : List Bool × Finset (PV x C b)) (i : ℕ),
        i + l.length ≤ 3 → insert z vis ⊆ acc.2 → acc.2 ⊆ insert z (vis ∪ S) →
        acc.1.length + 3 + (R + 4) * vis.card ≤ (R + 4) * acc.2.card + i →
        let res := l.foldl (fun acc y =>
          if y ∈ S ∧ y ∉ acc.2 then
            (acc.1 ++ true :: (dfsG b S r fuel acc.2 y).1, (dfsG b S r fuel acc.2 y).2)
          else (acc.1 ++ [false], acc.2)) acc
        insert z vis ⊆ res.2 ∧ res.2 ⊆ insert z (vis ∪ S) ∧
          res.1.length + 3 + (R + 4) * vis.card ≤ (R + 4) * res.2.card + (i + l.length) := by
      intro l
      induction l with
      | nil => intro acc i _ h1 h2 h3; simpa using ⟨h1, h2, h3⟩
      | cons y l ihl =>
        intro acc i hl h1 h2 h3
        simp only [List.foldl_cons]
        split_ifs with hy
        · obtain ⟨hyS, hyv⟩ := hy
          obtain ⟨d1, d2, d3⟩ := ih acc.2 y hyv
          have := ihl (acc.1 ++ true :: (dfsG b S r fuel acc.2 y).1, (dfsG b S r fuel acc.2 y).2)
            (i + 1) (by simp at hl; omega) (h1.trans d1) (by
              intro w hw
              have := d2 hw
              simp only [Finset.mem_insert, Finset.mem_union] at this ⊢
              rcases this with rfl | h | h
              · exact Or.inr (Or.inr hyS)
              · have := h2 h; simpa using this
              · exact Or.inr (Or.inr h)) (by
              simp only [List.length_append, List.length_cons]
              omega)
          simp only [List.length_cons] at this ⊢
          convert this using 2
          omega
        · have := ihl (acc.1 ++ [false], acc.2) (i + 1) (by simp at hl; omega) h1 h2 (by
            simp only [List.length_append, List.length_singleton]; omega)
          simp only [List.length_cons] at this ⊢
          convert this using 2
          omega
    have := key (nbrsW z (r z)) (r z, insert z vis) 0 (by have := nbrsW_length z (r z); omega)
      le_rfl (Finset.insert_subset_insert _ Finset.subset_union_left) (by
        rw [Finset.card_insert_of_notMem hz]; have := hr z; simp only; nlinarith)
    obtain ⟨a1, a2, a3⟩ := this
    refine ⟨(Finset.subset_insert _ _).trans a1, a2, ?_⟩
    have := nbrsW_length z (r z)
    omega

lemma nodeWordG_len (v : PV x C b) (S : Finset (PV x C b)) (r : PV x C b → List Bool)
    (R : ℕ) (hr : ∀ y, (r y).length ≤ R) :
    (nodeWordG b v S r).length ≤ (R + 4) * (S.card + 1) := by
  obtain ⟨_, h2, h3⟩ := dfsG_len S r R hr (nPV x C b + 1) ∅ v (Finset.notMem_empty _)
  unfold nodeWordG
  simp only [Finset.card_empty, mul_zero, add_zero] at h3
  refine h3.trans (Nat.mul_le_mul_left _ ?_)
  refine (Finset.card_le_card h2).trans ?_
  rw [Finset.empty_union]
  exact (Finset.card_insert_le _ _)

/-! ### Basic payload lengths -/

lemma BW_toL_len {m : ℕ} (w : Batch7.PF.BW m) : w.toL.length ≤ m := Batch7.Proofs.BW_len w

lemma tCode_len (R : ℕ) (u : Fin (keyData x C).n) (o : Option (Fin (keyData x C).n)) :
    (tCode b R u o).length ≤ Q B C x + 1 := by
  unfold tCode
  rw [Enc8CheckProg.natBits_length]
  unfold bW
  apply Nat.clog_le_of_le_pow
  have h1 : (ball (params x) b R u).card ≤ (keyData x C).n := (card_le_univ _).trans (by simp)
  have := n_le_two_pow_Q (B := B) (x := x) (C := C)
  omega

lemma t4Code_len (R : ℕ) (u : Fin (keyData x C).n) (q) :
    (t4Code b R u q).length ≤ 4 * (Q B C x + 1) := by
  unfold t4Code
  simp only [List.length_append]
  have := tCode_len (B := B) (b := b) R u (some q.1)
  have := tCode_len (B := B) (b := b) R u (some q.2.1)
  have := tCode_len (B := B) (b := b) R u (some q.2.2.1)
  have := tCode_len (B := B) (b := b) R u (some q.2.2.2)
  omega

lemma payWordG_len (hx : x.Hyp B C) (hC : 1 ≤ C) (s : ESlot) (ei : EI x C) :
    (payWordG s ei).length ≤ 20 * Q B C x := by
  have hc : (codePartG ei).length ≤ 15 * Q B C x := by
    unfold codePartG
    split_ifs
    · simp
    · cases h : ei.code with
      | none => simp
      | some c =>
        simp only [Option.map_some, Option.getD_some]
        unfold Batch7.PF.codeWord
        simp only [List.length_append, List.length_cons]
        have h0 : (Batch7.PF.natBits (Nat.clog 2 (wN x C + 1)) c.1.ρ).length = Nat.clog 2 (wN x C + 1) := by
          unfold Batch7.PF.natBits; simp
        have h1 := (code_summand_le c.2).1
        have h2 := clog_le_self' (wN x C)
        have h3 := wN_le_Q (C := C) hx
        have h5 := Q_ge B C x 4 (by norm_num)
        omega
  have hd := dBG_le (B := B) (x := x) hC
  have h4 := Q_ge B C x 4 (by norm_num)
  unfold payWordG
  split_ifs
  · simp only [List.length_append, List.length_cons, List.length_nil, Enc8CheckProg.natBits_length]
    omega
  · simp only [List.length_cons]; omega

lemma insListWord_filter_len (l : List InsC) (p : InsC → Bool) :
    (insListWord (l.filter p)).length ≤ (insListWord l).length := by
  induction l with
  | nil => simp [insListWord]
  | cons a l ih =>
    unfold insListWord at *
    simp only [List.filter_cons]
    split_ifs <;> simp only [List.flatMap_cons, List.length_append] at * <;> omega

lemma payPos_len (hC : 1 ≤ C) (s : Side) (pv : PosV x C) (w : List Bool) (h : payPos s pv = some w) :
    w.length ≤ Q B C x ^ 7 := by
  unfold payPos at h
  obtain ⟨pc, -, rfl⟩ := Option.map_eq_some_iff.1 h
  refine (insListWord_filter_len _ _).trans ?_
  refine le_trans ?_ (I1G_le_Q (B := B) hC)
  unfold I1G
  exact Finset.le_sup (f := fun pc => (insListWord (insOf (x := x) (C := C) pc)).length) pc.2

lemma nodeWord_val_len (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    (z zz : PV x C b) (val : VValG b z) :
    (nodeWordG b zz (val.1.2.out zz) val.1.2.recs).length ≤ Q B C x ^ 3 := by
  refine (nodeWordG_len _ _ _ (rmaxG x C b) fun y => BW_toL_len _).trans ?_
  have hS : (val.1.2.out zz).card ≤ Q B C x := by
    unfold CompG.out
    split_ifs
    · exact (card_le_massG _).trans (val.2.2.2.2.1.trans Be_le_Q)
    · simp only [card_singleton]; exact Q_pos B C x
  have hr := rmaxG_le hx hC hb
  set q := Q B C x
  have h4 : 4096 ≤ q := Q_ge B C x 4096 le_rfl
  clear_value q
  have : (rmaxG x C b + 4) * ((val.1.2.out zz).card + 1) ≤ (70 * q + 4) * (q + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : q ^ 3 = q * q * q := by ring
  rw [e]; nlinarith

/-! ### The payload maps -/

lemma Q11_facts (hC : 1 ≤ C) :
    Q B C x + 1 + WLG x C ≤ Q B C x ^ 11 ∧ 4 * (Q B C x + 1) ≤ Q B C x ^ 11 ∧
    20 * Q B C x ≤ Q B C x ^ 11 ∧ Q B C x ^ 3 ≤ Q B C x ^ 11 ∧ Q B C x ^ 7 ≤ Q B C x ^ 11 ∧
    2 ≤ Q B C x ^ 11 := by
  have hW := WLG_le_Q (B := B) (x := x) hC
  have h4 : 4096 ≤ Q B C x := Q_ge B C x 4096 le_rfl
  have a1 : Q B C x ≤ Q B C x ^ 10 := Nat.le_self_pow (by norm_num) _
  have a2 := le_pow_succ_of (B := B) (C := C) (x := x) (a := Q B C x ^ 10) le_rfl 24 (by norm_num)
  simp only [Nat.reduceAdd] at a2
  have a3 : Q B C x ^ 3 ≤ Q B C x ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a4 : Q B C x ^ 7 ≤ Q B C x ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a5 : Q B C x ≤ Q B C x ^ 3 := Nat.le_self_pow (by norm_num) _
  refine ⟨by omega, by omega, by omega, a3, a4, by omega⟩

lemma payTask_len (hC : 1 ≤ C) {m : ℕ} (l : RL x C b m) (core : TaskCore x C) (w : List Bool)
    (h : payTask b l core = some w) : w.length ≤ Q B C x ^ 11 := by
  obtain ⟨f1, f2, -, -, -, f6⟩ := Q11_facts (B := B) (x := x) hC
  cases l <;> simp only [payTask, reduceCtorEq] at h
  case notice i v w' =>
    split_ifs at h; cases h; simp
  case copyL i u v =>
    split_ifs at h; cases h; have := tCode_len (B := B) (b := b) (3 * 4 ^ (i : ℕ)) u ((core.sl i).cpL v); omega
  case copyW i u y =>
    split_ifs at h; cases h; have := tCode_len (B := B) (b := b) (3 * 4 ^ (i : ℕ)) u (core.sl i).cpW; omega
  case cert i kd u j role y =>
    split at h
    · split_ifs at h <;> (cases h; exact (t4Code_len (B := B) _ _ _).trans f2)
    · cases h
  case arrF s j v y =>
    split_ifs at h with h1 h2
    · cases h; simp only [List.length_append]
      have := tCode_len (B := B) (b := b) (4 ^ ((j : ℕ) + 2)) v (core.af s ⟨j + 1, h2⟩)
      have := BW_toL_len (core.lf s j); omega
    · cases h; simp only [List.length_append, List.length_nil]
      have := BW_toL_len (core.lf s j); omega
  case arrS s j v y =>
    split at h
    · rename_i g _
      split_ifs at h with h1 h2
      · cases h; simp only [List.length_append]
        have := tCode_len (B := B) (b := b) (4 ^ ((params x).hbar + 2 + j)) v (g s ⟨j + 1, h2⟩)
        have := BW_toL_len (core.ls s j); omega
      · cases h; simp only [List.length_append, List.length_nil]
        have := BW_toL_len (core.ls s j); omega
    · cases h
  case junc s v w' =>
    split_ifs at h; cases h; have := BW_toL_len (core.ljn s); omega

lemma relWord_len (r : Batch7.PF.Rel) : (Batch7.PF.relWord r).length = 2 := by
  cases r <;> rfl

lemma payRow_len (q : Fin (M0 (params x) b)) (Y : Row (keyData x C)) (w : List Bool)
    (h : payRow q Y = some w) : w.length = 0 := by
  unfold payRow at h; split_ifs at h; cases h; rfl

lemma payM_len (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x)) (m : ℕ)
    (l : RL x C b m) (z : LVm b m (sndR l)) (w : List Bool) (h : payM b m l z = some w) :
    w.length ≤ Q B C x ^ 11 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := Q11_facts (B := B) (x := x) hC
  have fw : ∀ s ei, (payWordG s ei).length ≤ Q B C x ^ 11 := fun s ei => (payWordG_len hx hC s ei).trans f3
  cases l
  case notice i v w' => simp only [payM] at h; exact payTask_len hC _ _ w h
  case copyL i u v => simp only [payM] at h; exact payTask_len hC _ _ w h
  case copyW i u y => simp only [payM] at h; exact payTask_len hC _ _ w h
  case cert i kd u j r y => simp only [payM] at h; exact payTask_len hC _ _ w h
  case arrF s j v y => simp only [payM] at h; exact payTask_len hC _ _ w h
  case arrS s j v y => simp only [payM] at h; exact payTask_len hC _ _ w h
  case junc s v w' => simp only [payM] at h; exact payTask_len hC _ _ w h
  case edgeH zz z' =>
    simp only [payM] at h
    split_ifs at h
    all_goals first
      | cases h
      | (obtain ⟨val, -, h2⟩ := Option.bind_eq_some_iff.1 h
         first | (cases h2; exact fw _ _) | cases h2)
  case edgeP t =>
    simp only [payM] at h
    obtain ⟨zz, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact fw _ _
  case dummy v =>
    simp only [payM] at h
    split at h
    · split_ifs at h
      obtain ⟨val, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact fw _ _
    · cases h
  case copy v =>
    simp only [payM, Option.some.injEq] at h
    subst h
    split
    · exact (relName_le hx hb _ _).trans (by omega)
    · simp
  case outcome t =>
    simp only [payM] at h
    obtain ⟨zz, -, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [relWord_len]; exact f6
  case asmT kk zz p =>
    simp only [payM] at h
    split_ifs at h
    all_goals first
      | cases h
      | (obtain ⟨val, -, h2⟩ := Option.bind_eq_some_iff.1 h
         split at h2
         · cases h2; exact (nodeWord_val_len hx hC hb _ _ val).trans f4
         · cases h2)
  case asmP kk q p =>
    simp only [payM] at h
    obtain ⟨zz, -, h2⟩ := Option.bind_eq_some_iff.1 h
    split at h2
    · cases h2; exact (nodeWord_val_len hx hC hb _ _ _).trans f4
    · cases h2
  case request ς q =>
    simp only [payM] at h
    rw [payRow_len q z w h]; exact Nat.zero_le _
  case base s q =>
    simp only [payM] at h
    exact (payPos_len hC s z w h).trans f5

lemma payT_len (hC : 1 ≤ C) (m : ℕ)
    (l : RL x C b m) (z : LVt b m (sndR l)) (w : List Bool) (h : payT b m l z = some w) :
    w.length ≤ Q B C x ^ 11 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := Q11_facts (B := B) (x := x) hC
  cases l
  case notice i v w' => exact payTask_len hC (RL.notice (b := b) (m := m) i v w') z w h
  case copyL i u v => exact payTask_len hC (RL.copyL (b := b) (m := m) i u v) z w h
  case copyW i u y => exact payTask_len hC (RL.copyW (b := b) (m := m) i u y) z w h
  case cert i kd u j r y => exact payTask_len hC (RL.cert (b := b) (m := m) i kd u j r y) z w h
  case arrF s j v y => exact payTask_len hC (RL.arrF (b := b) (m := m) s j v y) z w h
  case arrS s j v y => exact payTask_len hC (RL.arrS (b := b) (m := m) s j v y) z w h
  case junc s v w' => exact payTask_len hC (RL.junc (b := b) (m := m) s v w') z w h
  case request ς q => rw [payRow_len q z w h]; exact Nat.zero_le _
  case base s q => exact (payPos_len hC s z w h).trans f5
  all_goals exact absurd h (fun h' => by cases h')

lemma optLen_le {o : Option (List Bool)} {M : ℕ} (h : ∀ w, o = some w → w.length ≤ M) :
    ((o.map List.length).getD 0) ≤ M := by
  cases o with
  | none => simp
  | some w => simpa using h w rfl

end Enc8PayloadG

end G

end PaperII.Batch8
