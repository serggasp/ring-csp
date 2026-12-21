module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.PPRec
public import RingCSP.Sparse2.PPSplit
public import RingCSP.Sparse2.LField
public import RingCSP.Sparse2.LIdx
public import RingCSP.ContSp.WhileRuns

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-! ### Size helpers -/

theorem PPFrame_size_cons {α : Type} [HasSize α] (a : α) (l : List α) :
    size (a :: l) = size a + 1 + size l := by
  simp only [size_list, List.map_cons, List.sum_cons]; omega

theorem PPFrame_size_le {α : Type} [HasSize α] (l : List α) (s : ℕ) (h : ∀ x ∈ l, size x ≤ s) :
    size l ≤ l.length * (s + 1) + 1 := by
  induction l with
  | nil => simp [size_list]
  | cons a l ih =>
    rw [PPFrame_size_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    nlinarith

theorem PPFrame_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons a l ih => rw [PPFrame_size_cons, List.length_cons]; omega

theorem PPFrame_natsize_le (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

theorem PPFrame_size_filter (l : List ℕ) (p : ℕ → Bool) : size (l.filter p) ≤ size l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · rw [PPFrame_size_cons, PPFrame_size_cons]; omega
    · rw [PPFrame_size_cons]; omega

theorem PPFrame_size_natList (l : List ℕ) (L M : ℕ) (hl : l.length ≤ L) (hM : ∀ x ∈ l, x ≤ M) :
    size l ≤ L * (M + 2) + 1 := by
  have h := PPFrame_size_le l (M + 1) (fun x hx => by
    have := hM x hx; have := PPFrame_natsize_le x; simp only [size_nat]; omega)
  have : l.length * (M + 1 + 1) ≤ L * (M + 2) := Nat.mul_le_mul hl le_rfl
  omega

theorem PPFrame_foldl_inv {α β : Type} (f : β → α → β) (P : β → Prop) (l : List α) (b : β)
    (hb : P b) (hf : ∀ b, ∀ x ∈ l, P b → P (f b x)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (f b a) (hf b a (by simp) hb) (fun b x hx hb => hf b x (by simp [hx]) hb)

theorem PPFrame_pow2P (pad : List Unit) (k : ℕ) : pow2P pad k ≤ 2 ^ pad.length := by
  have key : ∀ (l : List Unit) (c : ℕ), l.foldl (fun a _ => 2 * a) c = c * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons a l ih => intro c; rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring
  unfold pow2P
  rw [key, one_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by simp)

/-! ### Entries -/

theorem PPFrame_entry_aux {β : Type} (A : β × ℕ × List ℕ → β) (c : β × ℕ × List ℕ → Bool)
    (L : List Unit) (st : β × ℕ × List ℕ) (h1 : st.2.2.length ≤ st.2.1)
    (h2 : ∀ v ∈ st.2.2, v ≤ st.2.1) :
    (L.foldl (fun (st : β × ℕ × List ℕ) _ =>
        (A st, st.2.1 + 1, if c st then st.2.2 ++ [st.2.1 + 1] else st.2.2)) st).2.1 =
        st.2.1 + L.length ∧
      (L.foldl (fun (st : β × ℕ × List ℕ) _ =>
        (A st, st.2.1 + 1, if c st then st.2.2 ++ [st.2.1 + 1] else st.2.2)) st).2.2.length ≤
        st.2.1 + L.length ∧
      ∀ v ∈ (L.foldl (fun (st : β × ℕ × List ℕ) _ =>
        (A st, st.2.1 + 1, if c st then st.2.2 ++ [st.2.1 + 1] else st.2.2)) st).2.2,
        v ≤ st.2.1 + L.length := by
  induction L generalizing st with
  | nil => simpa using ⟨h1, h2⟩
  | cons a L ih =>
    rw [List.foldl_cons]
    have := ih (A st, st.2.1 + 1, if c st then st.2.2 ++ [st.2.1 + 1] else st.2.2) ?_ ?_
    · dsimp only at this
      simp only [List.length_cons] at this ⊢
      refine ⟨by omega, by omega, fun v hv => by have := this.2.2 v hv; omega⟩
    · split <;> simp <;> omega
    · intro v hv
      dsimp only at hv ⊢
      split at hv
      · simp at hv
        rcases hv with hv | hv
        · have := h2 v hv; omega
        · omega
      · have := h2 v hv; omega

theorem PPFrame_entry (lc : LCtx) (x : LIdx) :
    (lopEntry lc x).length ≤ lcN lc ∧ ∀ v ∈ lopEntry lc x, v ≤ lcN lc := by
  have hl : ((lcPad lc).take (lcN lc)).length ≤ lcN lc := by simp
  unfold lopEntry
  dsimp only
  generalize (Nat.bits (pow2P (lcPad lc) (lcFl lc).length +
    x.2.2 / pow2P (lcPad lc) (lcFl lc).length)).dropLast = ξ
  generalize (Nat.bits (pow2P (lcPad lc) (lcFl lc).length +
    x.2.2 % pow2P (lcPad lc) (lcFl lc).length)).dropLast = η
  have h := PPFrame_entry_aux (β := List Bool) (fun st => gfMul (lcFl lc) st.1 ξ)
    (fun st => x.2.1.contains (hashP (lcP lc) (lcC lc) x.1 (st.2.1 + 1)) &&
      gfIp (gfMul (lcFl lc) st.1 ξ) η) ((lcPad lc).take (lcN lc))
    (gfOne (lcFl lc), 0, []) (by simp) (by simp)
  exact ⟨by have := h.2.1; simp only at this ⊢; omega,
    fun v hv => by have := h.2.2 v hv; simp only at this; omega⟩

/-! ### The answers of the recursion are small -/

/-- An optional list of at most `B` indices `< m`. -/
def PPFrame_good (B m : ℕ) (o : Option (List ℕ)) : Prop :=
  ∀ l, o = some l → l.length ≤ B ∧ ∀ x ∈ l, x < m

theorem PPFrame_better_cases (I : PI) (o : Option (List ℕ)) (F : List ℕ) :
    better I o F = some F ∨ better I o F = o := by
  unfold better
  rcases o with _ | G
  · left; rfl
  · dsimp only; split_ifs <;> simp

theorem PPFrame_good_better {B m : ℕ} (I : PI) {o : Option (List ℕ)} {F : List ℕ}
    (ho : PPFrame_good B m o) (hF : F.length ≤ B) (hF' : ∀ x ∈ F, x < m) :
    PPFrame_good B m (better I o F) := by
  rcases PPFrame_better_cases I o F with h | h <;> rw [h]
  · intro l hl; cases hl; exact ⟨hF, hF'⟩
  · exact ho

theorem PPFrame_good_mono {B B' m : ℕ} {o : Option (List ℕ)} (h : PPFrame_good B m o)
    (hB : B ≤ B') : PPFrame_good B' m o := fun l hl => by
  have := h l hl; exact ⟨this.1.trans hB, this.2⟩

theorem PPFrame_mergeL (F₁ F₂ : List ℕ) :
    (mergeL F₁ F₂).length = F₁.length + F₂.length ∧ ∀ x ∈ mergeL F₁ F₂, x ∈ F₁ ∨ x ∈ F₂ := by
  induction F₂ generalizing F₁ with
  | nil => simp [mergeL]
  | cons a F₂ ih =>
    have e : mergeL F₁ (a :: F₂) = mergeL (F₁.orderedInsert (· ≤ ·) a) F₂ := rfl
    rw [e]
    obtain ⟨h1, h2⟩ := ih (F₁.orderedInsert (· ≤ ·) a)
    refine ⟨by rw [h1, List.orderedInsert_length]; simp; omega, fun x hx => ?_⟩
    rcases h2 x hx with h | h
    · rw [List.mem_orderedInsert] at h
      rcases h with h | h
      · right; simp [h]
      · left; exact h
    · right; simp [h]

theorem PPFrame_ppBase_good (I : PI) (g : List ℕ) :
    PPFrame_good 1 (piSets I).length (ppBase I g) := by
  unfold ppBase
  apply PPFrame_foldl_inv _ (PPFrame_good 1 (piSets I).length)
  · intro l hl; cases hl
  · intro o p hp ho
    split
    · obtain ⟨a, i⟩ := p
      have := (List.mem_zipIdx' hp).1
      exact PPFrame_good_better I ho (by simp) (by simpa using this)
    · exact ho

/-- The fold step of `ppRec` at fuel `k + 1`. -/
def PPFrame_step (ctx : PCtx) (k ρ : ℕ) (g : List ℕ) (best : Option (List ℕ)) (g' : List ℕ) :
    Option (List ℕ) :=
  match ppRec ctx k ((ρ + 1) / 2) (lOut g g') with
  | none => best
  | some F₁ => match ppRec ctx k (ρ / 2) (lIn g g') with
    | none => best
    | some F₂ => better ctx.2.1 best (mergeL F₁ F₂)

theorem PPFrame_rec_eq (ctx : PCtx) (k ρ : ℕ) (g : List ℕ) (hρ : ¬ ρ ≤ 1) :
    ppRec ctx (k + 1) ρ g = ((lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).map
      (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))))).foldl (PPFrame_step ctx k ρ g) none := by
  rw [ppRec, ite_eq_right_of_eq_false _ _ (eq_false hρ)]; rfl

theorem PPFrame_T_eq (ctx : PCtx) (k ρ : ℕ) (hρ : ¬ ρ ≤ 1) :
    ppT ctx (k + 1) ρ = fieldT (ppMu ctx ρ) +
      (lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).length *
        (ppT ctx k ((ρ + 1) / 2) + ppT ctx k (ρ / 2) + 4) + 4 := by
  rw [ppT, ite_eq_right_of_eq_false _ _ (eq_false hρ)]

theorem PPFrame_rec_good (ctx : PCtx) (k : ℕ) : ∀ ρ g,
    PPFrame_good (max ρ 1) (piSets ctx.2.1).length (ppRec ctx k ρ g) := by
  induction k with
  | zero => intro ρ g l hl; simp [ppRec] at hl
  | succ k ih =>
    intro ρ g
    by_cases hρ : ρ ≤ 1
    · rw [ppRec, ite_eq_left_of_eq_true _ _ (eq_true hρ)]
      exact PPFrame_good_mono (PPFrame_ppBase_good _ _) (le_max_right _ _)
    · rw [PPFrame_rec_eq ctx k ρ g hρ]
      apply PPFrame_foldl_inv _ _ _ _ (fun l hl => by cases hl)
      intro b g' _ hb
      unfold PPFrame_step
      split
      · exact hb
      · rename_i F₁ hF₁
        split
        · exact hb
        · rename_i F₂ hF₂
          obtain ⟨h1, h1'⟩ := ih _ _ F₁ hF₁
          obtain ⟨h2, h2'⟩ := ih _ _ F₂ hF₂
          obtain ⟨hm, hm'⟩ := PPFrame_mergeL F₁ F₂
          refine PPFrame_good_better _ hb ?_ ?_
          · rw [hm]; omega
          · intro x hx
            rcases hm' x hx with h | h
            · exact h1' x h
            · exact h2' x h

theorem PPFrame_good_size {B m L : ℕ} {o : Option (List ℕ)} (h : PPFrame_good B m o)
    (hB : B ≤ L) : size o ≤ L * (m + 2) + 2 := by
  rcases o with _ | l
  · simp
  · obtain ⟨h1, h2⟩ := h l rfl
    have := PPFrame_size_natList l L m (h1.trans hB) (fun x hx => (h2 x hx).le)
    simp only [size_some]; omega

/-! ### Frames -/

@[simp] theorem PPFrame_frAt_rho (f : PFr) fl i g' b : frRho (frAt f fl i g' b) = frRho f := rfl
@[simp] theorem PPFrame_frAt_g (f : PFr) fl i g' b : frG (frAt f fl i g' b) = frG f := rfl
@[simp] theorem PPFrame_frAt_fl (f : PFr) fl i g' b : frFl (frAt f fl i g' b) = fl := rfl
@[simp] theorem PPFrame_frAt_idx (f : PFr) fl i g' b : frIdx (frAt f fl i g' b) = i := rfl
@[simp] theorem PPFrame_frAt_cur (f : PFr) fl i g' b : frCur (frAt f fl i g' b) = g' := rfl
@[simp] theorem PPFrame_frAt_f1 (f : PFr) fl i g' b : frF1 (frAt f fl i g' b) = none := rfl
@[simp] theorem PPFrame_frAt_best (f : PFr) fl i g' b : frBest (frAt f fl i g' b) = b := rfl
@[simp] theorem PPFrame_frAt_ph (f : PFr) fl i g' b : frPh (frAt f fl i g' b) = 1 := rfl
@[simp] theorem PPFrame_frW_rho (f : PFr) F : frRho (frWait2 f F) = frRho f := rfl
@[simp] theorem PPFrame_frW_g (f : PFr) F : frG (frWait2 f F) = frG f := rfl
@[simp] theorem PPFrame_frW_fl (f : PFr) F : frFl (frWait2 f F) = frFl f := rfl
@[simp] theorem PPFrame_frW_idx (f : PFr) F : frIdx (frWait2 f F) = frIdx f := rfl
@[simp] theorem PPFrame_frW_cur (f : PFr) F : frCur (frWait2 f F) = frCur f := rfl
@[simp] theorem PPFrame_frW_f1 (f : PFr) F : frF1 (frWait2 f F) = some F := rfl
@[simp] theorem PPFrame_frW_best (f : PFr) F : frBest (frWait2 f F) = frBest f := rfl
@[simp] theorem PPFrame_frW_ph (f : PFr) F : frPh (frWait2 f F) = 2 := rfl
@[simp] theorem PPFrame_frNew_rho ρ g : frRho (frNew ρ g) = ρ := rfl
@[simp] theorem PPFrame_frNew_g ρ g : frG (frNew ρ g) = g := rfl
@[simp] theorem PPFrame_frNew_ph ρ g : frPh (frNew ρ g) = 0 := rfl

/-- The bound on the size of an optional answer. -/
def PPFrame_OB (L m : ℕ) : ℕ := L * (m + 2) + 2

/-- The bound on the size of a frame. -/
def PPFrame_FB (L m P sg : ℕ) : ℕ :=
  (L + 1) + sg + (2 * L + 1) + (P * P + (L + 1) * (L + 3) + L + 4) + (L * (L + 2) + 1) +
    2 * PPFrame_OB L m + 3

theorem PPFrame_frame_le {L m P sg : ℕ} (f : PFr) (h1 : frRho f ≤ L) (h2 : size (frG f) ≤ sg)
    (h3 : size (frFl f) ≤ 2 * L + 1) (h4 : size (frIdx f) ≤ P * P + (L + 1) * (L + 3) + L + 4)
    (h5 : size (frCur f) ≤ L * (L + 2) + 1) (h6 : size (frF1 f) ≤ PPFrame_OB L m)
    (h7 : size (frBest f) ≤ PPFrame_OB L m) (h8 : frPh f ≤ 2) : size f ≤ PPFrame_FB L m P sg := by
  obtain ⟨a, b, c, d, e, f1, g1, h⟩ := f
  simp only [frRho, frG, frFl, frIdx, frCur, frF1, frBest, frPh] at *
  have ha := PPFrame_natsize_le a
  have hh := PPFrame_natsize_le h
  change size a + (size b + (size c + (size d + (size e + (size f1 + (size g1 + size h)))))) ≤ _
  simp only [size_nat]
  unfold PPFrame_FB
  omega

theorem PPFrame_frNew_le {L m P sg ρ : ℕ} {g : List ℕ} (hρ : ρ ≤ L) (hg : size g ≤ sg) :
    size (frNew ρ g) ≤ PPFrame_FB L m P sg := by
  refine PPFrame_frame_le _ hρ hg ?_ ?_ ?_ ?_ ?_ (by simp [frNew, frPh]) <;>
    simp [frNew, frFl, frIdx, frCur, frF1, frBest, PPFrame_OB]

/-! ### Rounds -/

theorem PPFrame_pure_round {s s' : PS} (hsel : ppSel s = .inr s) (hp : ppPure s = .inl s')
    {T' S' : ℕ} {out : Option (List ℕ)} (h : (whileM ppBody).Runs s' T' S' out) :
    (whileM ppBody).Runs s (2 + T') (max (max (size s) (size s' + 1) + 3) S') out := by
  have h1 := Stepped.ofFun_runs ppPure s
  rw [hp] at h1
  have h2 : ppBody.Runs s 1 (max (size s) (size (Sum.inl s' : PS ⊕ Option (List ℕ))) + 1 + 1)
      (.inl s') := Stepped.branch_runs_inr hsel h1
  have h3 := whileM_cont ppBody h2 h
  refine h3.mono (by omega) ?_
  simp only [size_inl]
  omega

theorem PPFrame_field_round {s : PS} {μ TF SF : ℕ} {fl : List Bool}
    (hsel : ppSel s = .inl (s, μ)) (hF : fieldM.Runs (s.1.1, μ) TF SF fl)
    {T' S' : ℕ} {out : Option (List ℕ)} (h : (whileM ppBody).Runs (ppAfterField s fl) T' S' out) :
    (whileM ppBody).Runs s (TF + 3 + T')
      (max (max (size s + size μ + SF) (max (size s + size μ + size fl)
        (size (ppAfterField s fl) + 1) + 1) + 3) S') out := by
  have h1 : (Stepped.mapIn (fun p : PS × ℕ => (p.1.1.1, p.2)) fieldM).Runs (s, μ) TF SF fl :=
    Stepped.mapIn_runs hF
  have h2 := Stepped.ofFun_runs (fun q : (PS × ℕ) × List Bool =>
    (Sum.inl (ppAfterField q.1.1 q.2) : PS ⊕ Option (List ℕ))) ((s, μ), fl)
  have h3 := Stepped.bind_runs h1 h2
  have h4 : ppBody.Runs s _ _ _ := Stepped.branch_runs_inl hsel h3
  have h5 := whileM_cont ppBody h4 h
  refine h5.mono (by omega) ?_
  simp only [size_prod, size_inl]
  omega

/-! ### Facts of a level -/

theorem PPFrame_basic {ctx : PCtx} {ρ : ℕ} (hok : PCtxOK ctx ρ) :
    piN ctx.2.1 ≤ ctx.1.length ∧ ctx.2.2.1 * ρ ≤ ctx.1.length ∧ ρ ≤ piN ctx.2.1 ∧ 1 ≤ ρ ∧
      1 ≤ ctx.2.2.1 ∧ ctx.2.2.1 ≤ ctx.1.length ∧ Nat.clog 2 (piN ctx.2.1) + ctx.2.2.1 * ρ ≤ ctx.1.length := by
  obtain ⟨_, hd, h1, h2, h3, _⟩ := hok
  unfold ppPadLen at h3
  have : ctx.2.2.1 ≤ ctx.2.2.1 * ρ := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega, by omega, h2, h1, hd, by omega, by omega⟩

theorem PPFrame_ok_child {ctx : PCtx} {ρ ρ' : ℕ} (hok : PCtxOK ctx ρ) (h1 : 1 ≤ ρ') (h2 : ρ' ≤ ρ) :
    PCtxOK ctx ρ' := by
  obtain ⟨a, b, c, d, e, f⟩ := hok
  refine ⟨a, b, h1, by omega, ?_, f⟩
  unfold ppPadLen at *
  have : ctx.2.2.1 * ρ' ≤ ctx.2.2.1 * ρ := Nat.mul_le_mul_left _ h2
  omega

theorem PPFrame_level (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (hρ : 2 ≤ ρ) :
    2 * ppMu ctx ρ + 2 ≤ ctx.1.length ∧
    size (fieldOf (ppMu ctx ρ)) ≤ 2 * ctx.1.length + 1 ∧
    (∀ j ∈ lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ))), size j ≤
      ctx.2.2.2 * ctx.2.2.2 + (ctx.1.length + 1) * (ctx.1.length + 3) + ctx.1.length + 4) ∧
    (∀ j, size (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) j) ≤
      ctx.1.length * (ctx.1.length + 2) + 1) ∧
    Stepped.Orbit (lopNext (ppLc ctx ρ (fieldOf (ppMu ctx ρ))))
      (lopStart (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) (lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) := by
  obtain ⟨hnL, hdρ, hρn, -, hd1, -, hclog⟩ := PPFrame_basic hok
  have hlc := PPSplit_ok ctx ρ hok hρ
  obtain ⟨-, ha, hac, -, -, -⟩ := hlc
  set L := ctx.1.length
  have e1 : ctx.2.2.1 * (ρ / 2) * 2 ≤ ctx.2.2.1 * ρ := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ρ 2)
  have e2 : ctx.2.2.1 * ((ρ + 1) / 2) ≤ ctx.2.2.1 * ρ := Nat.mul_le_mul_left _ (by omega)
  have e3 : 1 ≤ ctx.2.2.1 * (ρ / 2) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hmu : ppMu ctx ρ = Nat.clog 2 (piN ctx.2.1) + 2 * (ctx.2.2.1 * (ρ / 2)) := rfl
  have hmuL : 2 * ppMu ctx ρ + 2 ≤ L := by
    rw [hmu]
    have : Nat.clog 2 (piN ctx.2.1) ≤ piN ctx.2.1 := by
      have := Nat.clog_le_of_le_pow (b := 2) (x := piN ctx.2.1) (y := piN ctx.2.1)
        (Nat.lt_two_pow_self).le
      exact this
    unfold PCtxOK ppPadLen at hok
    omega
  have hfl : (fieldOf (ppMu ctx ρ)).length = ppMu ctx ρ := (LExists_field _ (by rw [hmu]; omega)).1
  refine ⟨hmuL, ?_, ?_, ?_, LIdx_orbit _ ha hac⟩
  · have := PPFrame_size_le (fieldOf (ppMu ctx ρ)) 1 (fun x _ => by simp)
    rw [hfl] at this; omega
  · intro j hj
    have h := LIdx_size _ ha hac j hj
    have hHL : lHL (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) ≤ ctx.2.2.2 * ctx.2.2.2 := by
      unfold lHL; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hQ : Nat.size (lQ (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) ≤ L + 1 := by
      apply Nat.size_le.2
      calc lQ (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) ≤ 2 ^ L := PPFrame_pow2P _ _
        _ < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hc := PPFrame_natsize_le (lcC (ppLc ctx ρ (fieldOf (ppMu ctx ρ))))
    have hH := PPFrame_natsize_le (lHL (ppLc ctx ρ (fieldOf (ppMu ctx ρ))))
    have hA : lcA (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) = ctx.2.2.1 * (ρ / 2) := rfl
    have hC : lcC (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) = ctx.2.2.1 * ((ρ + 1) / 2) := rfl
    have hm : (lcA (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) + 1) *
        (size (lcC (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) + 2) ≤ (L + 1) * (L + 3) := by
      apply Nat.mul_le_mul
      · rw [hA]; omega
      · simp only [size_nat]; rw [hC] at hc ⊢; omega
    simp only [size_nat] at h hm
    omega
  · intro j
    obtain ⟨h1, h2⟩ := PPFrame_entry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) j
    have hN : lcN (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) = piN ctx.2.1 := rfl
    rw [hN] at h1 h2
    have := PPFrame_size_natList _ L L (h1.trans hnL) (fun v hv => (h2 v hv).trans hnL)
    exact this

/-! ### The space bound per frame -/

theorem PPFrame_size_state (c : PCtx) (st : List PFr) (r : Option (Option (List ℕ))) :
    size ((c, st, r) : PS) = size c + size st + size r := by
  show size c + (size st + size r) = _; omega

/-- The space per frame level. -/
def PPFrame_B (CF : ℕ) (ctx : PCtx) (sg : ℕ) : ℕ :=
  size ctx + 3 * PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 sg +
    PPFrame_OB ctx.1.length (piSets ctx.2.1).length + 1 + CF * (ctx.1.length + 2) ^ CF +
    3 * ctx.1.length + 30

theorem PPFrame_B_mono (CF : ℕ) (ctx : PCtx) {sg sg' : ℕ} (h : sg ≤ sg') :
    PPFrame_B CF ctx sg ≤ PPFrame_B CF ctx sg' := by
  unfold PPFrame_B PPFrame_FB; omega

theorem PPFrame_frAt_le {L m P sg : ℕ} (f : PFr) (fl : List Bool) (j : LIdx) (g' : List ℕ)
    (b : Option (List ℕ)) (h1 : frRho f ≤ L) (h2 : size (frG f) ≤ sg) (h3 : size fl ≤ 2 * L + 1)
    (h4 : size j ≤ P * P + (L + 1) * (L + 3) + L + 4) (h5 : size g' ≤ L * (L + 2) + 1)
    (h7 : size b ≤ PPFrame_OB L m) : size (frAt f fl j g' b) ≤ PPFrame_FB L m P sg :=
  PPFrame_frame_le _ h1 h2 h3 h4 h5 (by simp [frAt, frF1, PPFrame_OB]) h7 (by simp)

theorem PPFrame_frW_le {L m P sg : ℕ} (f : PFr) (fl : List Bool) (j : LIdx) (g' : List ℕ)
    (b : Option (List ℕ)) (F : List ℕ) (h1 : frRho f ≤ L) (h2 : size (frG f) ≤ sg)
    (h3 : size fl ≤ 2 * L + 1)
    (h4 : size j ≤ P * P + (L + 1) * (L + 3) + L + 4) (h5 : size g' ≤ L * (L + 2) + 1)
    (h7 : size b ≤ PPFrame_OB L m) (h6 : size (some F) ≤ PPFrame_OB L m) :
    size (frWait2 (frAt f fl j g' b) F) ≤ PPFrame_FB L m P sg :=
  PPFrame_frame_le _ (by simpa using h1) (by simpa using h2) (by simpa using h3)
    (by simpa using h4) (by simpa using h5) (by simpa using h6) (by simpa using h7) (by simp)

theorem PPFrame_go_size (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (hρ : 2 ≤ ρ) (f : PFr)
    (g : List ℕ) (hfr : frRho f = ρ) (hfg : frG f = g) (b : Option (List ℕ))
    (hb : size b ≤ PPFrame_OB ctx.1.length (piSets ctx.2.1).length) (o : Option LIdx)
    (ho : ∀ j, o = some j → j ∈ lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) (rest : List PFr) :
    size (ppGo ctx f (fieldOf (ppMu ctx ρ)) b o rest) ≤ size rest + size ctx +
      2 * (PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) + 1) +
      PPFrame_OB ctx.1.length (piSets ctx.2.1).length + 1 := by
  obtain ⟨hnL, -, hρn, -, -, -, -⟩ := PPFrame_basic hok
  obtain ⟨-, hfl, hidx, hent, -⟩ := PPFrame_level ctx ρ hok hρ
  rcases o with _ | j
  · simp only [ppGo]; rw [PPFrame_size_state, size_some]; omega
  · have hj := hidx j (ho j rfl)
    simp only [ppGo, hfr, hfg]
    rw [PPFrame_size_state, PPFrame_size_cons, PPFrame_size_cons, size_none]
    have h1 := PPFrame_frNew_le (L := ctx.1.length) (m := (piSets ctx.2.1).length) (P := ctx.2.2.2)
      (ρ := (ρ + 1) / 2) (g := lOut g (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) j))
      (sg := size g) (by omega) (PPFrame_size_filter _ _)
    have h2 := PPFrame_frAt_le (L := ctx.1.length) (m := (piSets ctx.2.1).length) (P := ctx.2.2.2)
      (sg := size g) f (fieldOf (ppMu ctx ρ)) j (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) j) b
      (by omega) (by rw [hfg]) hfl hj (hent j) hb
    omega

/-! ### The loop over the entries of one frame -/

theorem PPFrame_orbit_mem {τ : Type} {nxt : τ → Option τ} {o : Option τ} {l : List τ}
    (h : Stepped.Orbit nxt o l) (j : τ) (hj : o = some j) : j ∈ l := by
  cases h with
  | nil => cases hj
  | cons _ => cases hj; simp

theorem PPFrame_re0 {s : PS} {a b T' x y S' : ℕ} {out : Option (List ℕ)}
    (h : (whileM ppBody).Runs s (a + (b + T')) (max x (max y S')) out) :
    (whileM ppBody).Runs s (a + b + T') (max (max x y) S') out :=
  h.mono (by omega) (by omega)

theorem PPFrame_re1 {s : PS} {a b c T' x y z S' : ℕ} {out : Option (List ℕ)}
    (h : (whileM ppBody).Runs s (a + (b + (c + T'))) (max x (max y (max z S'))) out) :
    (whileM ppBody).Runs s (a + (b + c) + T') (max (max x (max y z)) S') out :=
  h.mono (by omega) (by omega)

theorem PPFrame_re2 {s : PS} {a b c d e T' x y z u v S' : ℕ} {out : Option (List ℕ)}
    (h : (whileM ppBody).Runs s (a + (b + (c + (d + (e + T')))))
      (max x (max y (max z (max u (max v S'))))) out) :
    (whileM ppBody).Runs s (a + (b + (c + (d + e))) + T') (max (max x (max y (max z (max u v)))) S') out :=
  h.mono (by omega) (by omega)

theorem PPFrame_absorb {ρ ρ' B x y : ℕ} (hy : y ≤ (ρ' + 1) * B) (h : ρ' + 1 ≤ ρ) (hx : x ≤ B) :
    x + y ≤ (ρ + 1) * B := by
  have : (ρ' + 2) * B ≤ (ρ + 1) * B := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem PPFrame_inner (CF : ℕ) (ctx : PCtx) (k ρ : ℕ) (g : List ℕ) (hok : PCtxOK ctx ρ)
    (hρ : 2 ≤ ρ) (hk : ρ ≤ k + 1)
    (IH : ∀ (ρ' : ℕ) (g' : List ℕ) (rest : List PFr) (T' S' : ℕ) (out : Option (List ℕ)),
      PCtxOK ctx ρ' → ρ' ≤ k →
      (whileM ppBody).Runs ((ctx, rest, some (ppRec ctx k ρ' g')) : PS) T' S' out →
      ∃ T S : ℕ, (whileM ppBody).Runs ((ctx, frNew ρ' g' :: rest, none) : PS) (T + T') (max S S') out ∧
        T ≤ (CF + 3) * ppT ctx k ρ' ∧ S ≤ size rest + (ρ' + 1) * PPFrame_B CF ctx (size g')) :
    ∀ (o : Option LIdx) (l : List LIdx), Stepped.Orbit (lopNext (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) o l →
      (∀ x ∈ l, x ∈ lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) →
      ∀ (f : PFr) (b : Option (List ℕ)) (rest : List PFr) (T' S' : ℕ) (out : Option (List ℕ)),
      frRho f = ρ → frG f = g → PPFrame_good ρ (piSets ctx.2.1).length b →
      (whileM ppBody).Runs ((ctx, rest, some ((l.map (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))))).foldl
        (PPFrame_step ctx k ρ g) b)) : PS) T' S' out →
      ∃ T S : ℕ, (whileM ppBody).Runs (ppGo ctx f (fieldOf (ppMu ctx ρ)) b o rest) (T + T') (max S S') out ∧
        T ≤ l.length * ((CF + 3) * (ppT ctx k ((ρ + 1) / 2) + ppT ctx k (ρ / 2) + 4)) ∧
        S ≤ size rest + (ρ + 1) * PPFrame_B CF ctx (size g) := by
  obtain ⟨hnL, -, hρn, -, -, -, -⟩ := PPFrame_basic hok
  obtain ⟨-, hfl, hidx, hent, -⟩ := PPFrame_level ctx ρ hok hρ
  have ok₁ : PCtxOK ctx ((ρ + 1) / 2) := PPFrame_ok_child hok (by omega) (by omega)
  have ok₂ : PCtxOK ctx (ρ / 2) := PPFrame_ok_child hok (by omega) (by omega)
  have hk₁ : (ρ + 1) / 2 ≤ k := by omega
  have hk₂ : ρ / 2 ≤ k := by omega
  have hFB : PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) + 8 +
      PPFrame_OB ctx.1.length (piSets ctx.2.1).length + size ctx +
      PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) ≤ PPFrame_B CF ctx (size g) := by
    unfold PPFrame_B; omega
  have hB1 : PPFrame_B CF ctx (size g) ≤ (ρ + 1) * PPFrame_B CF ctx (size g) :=
    Nat.le_mul_of_pos_left _ (by omega)
  intro o l horb
  induction horb with
  | nil =>
    intro _ f b rest T' S' out _ _ _ h
    refine ⟨0, 0, ?_, by simp, by simp⟩
    simpa [ppGo] using h
  | @cons i xs horb' ih =>
    intro hsub f b rest T' S' out hfr hfg hb h
    have hi : i ∈ lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) := hsub i (by simp)
    have hxs : ∀ x ∈ xs, x ∈ lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) :=
      fun x hx => hsub x (by simp [hx])
    have hnext : ∀ j, lopNext (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) i = some j →
        j ∈ lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) := by
      intro j hj
      rw [hj] at horb'
      cases horb'
      exact hxs j (by simp)
    have hbs : size b ≤ PPFrame_OB ctx.1.length (piSets ctx.2.1).length :=
      PPFrame_good_size hb (by omega)
    simp only [List.map_cons, List.foldl_cons] at h
    have hgo : ppGo ctx f (fieldOf (ppMu ctx ρ)) b (some i) rest =
        ((ctx, frNew ((ρ + 1) / 2) (lOut g (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) i)) ::
          frAt f (fieldOf (ppMu ctx ρ)) i (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) i) b :: rest,
          none) : PS) := by
      simp only [ppGo, hfr, hfg]
    rw [hgo]
    have hfa := PPFrame_frAt_le (L := ctx.1.length) (m := (piSets ctx.2.1).length) (P := ctx.2.2.2)
      (sg := size g) f (fieldOf (ppMu ctx ρ)) i (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) i) b
      (by omega) (by rw [hfg]) hfl (hidx i hi) (hent i) hbs
    have hg1 := PPFrame_B_mono CF ctx (PPFrame_size_filter g
      (fun v => !(lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) i).contains v))
    have hg2 := PPFrame_B_mono CF ctx (PPFrame_size_filter g
      (fun v => (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) i).contains v))
    have hgood₁ := PPFrame_rec_good ctx k ((ρ + 1) / 2)
      (lOut g (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) i))
    have hgood₂ := PPFrame_rec_good ctx k (ρ / 2)
      (lIn g (lopEntry (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) i))
    have hT₁ := Nat.le_refl ((CF + 3) * ppT ctx k ((ρ + 1) / 2))
    have hper : (CF + 3) * ppT ctx k ((ρ + 1) / 2) + (CF + 3) * ppT ctx k (ρ / 2) + 4 ≤
        (CF + 3) * (ppT ctx k ((ρ + 1) / 2) + ppT ctx k (ρ / 2) + 4) := by nlinarith
    rw [List.length_cons, add_mul, one_mul]
    have hgo_sz : ∀ (f' : PFr) (b' : Option (List ℕ)), frRho f' = ρ → frG f' = g →
        size b' ≤ PPFrame_OB ctx.1.length (piSets ctx.2.1).length → ∀ o' : Option LIdx,
        (∀ j, o' = some j → j ∈ lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) →
        size (ppGo ctx f' (fieldOf (ppMu ctx ρ)) b' o' rest) ≤ size rest + size ctx +
          2 * (PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) + 1) +
          PPFrame_OB ctx.1.length (piSets ctx.2.1).length + 1 :=
      fun f' b' h1 h2 h3 o' h4 => PPFrame_go_size ctx ρ hok hρ f' g h1 h2 b' h3 o' h4 rest
    clear hg1 hg2
    generalize fieldOf (ppMu ctx ρ) = fl at *
    have hent_i := hent i
    generalize lopEntry (ppLc ctx ρ fl) i = g' at *
    set lc := ppLc ctx ρ fl with hlcDef
    set fa := frAt f fl i g' b with hfaDef
    have hfaρ : frRho fa = ρ := by simp [fa, hfr]
    have hfag : frG fa = g := by simp [fa, hfg]
    have hsel1 : ∀ r, ppSel ((ctx, fa :: rest, some r) : PS) = .inr (ctx, fa :: rest, some r) := by
      intro r; simp [ppSel, fa]
    have hs1 : ∀ r : Option (List ℕ), size r ≤ PPFrame_OB ctx.1.length (piSets ctx.2.1).length →
        size ((ctx, fa :: rest, some r) : PS) ≤ size ctx +
          PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) + 1 + size rest +
          PPFrame_OB ctx.1.length (piSets ctx.2.1).length + 1 := by
      intro r hr
      rw [PPFrame_size_state, PPFrame_size_cons, size_some]; omega
    have hg1' : PPFrame_B CF ctx (size (lOut g g')) ≤ PPFrame_B CF ctx (size g) :=
      PPFrame_B_mono CF ctx (PPFrame_size_filter _ _)
    have hg2' : PPFrame_B CF ctx (size (lIn g g')) ≤ PPFrame_B CF ctx (size g) :=
      PPFrame_B_mono CF ctx (PPFrame_size_filter _ _)
    have hy₁ := Nat.mul_le_mul_left ((ρ + 1) / 2 + 1) hg1'
    have hy₂ := Nat.mul_le_mul_left (ρ / 2 + 1) hg2'
    cases hr₁ : ppRec ctx k ((ρ + 1) / 2) (lOut g g') with
    | none =>
      have hstep : PPFrame_step ctx k ρ g b g' = b := by unfold PPFrame_step; rw [hr₁]
      rw [hstep] at h
      obtain ⟨Ti, Si, hri, hTi, hSi⟩ := ih hxs fa b rest T' S' out hfaρ hfag hb h
      have hp : ppPure ((ctx, fa :: rest, some none) : PS) =
          .inl (ppGo ctx fa fl b (lopNext lc i) rest) := by
        simp [ppPure, fa, hfr, lc]
      have hround := PPFrame_pure_round (hsel1 none) hp hri
      obtain ⟨T₁, S₁, hr1, hT1, hS1⟩ :=
        IH _ (lOut g g') (fa :: rest) _ _ out ok₁ hk₁ (by rw [hr₁]; exact hround)
      have hs1n := hs1 none (by simp [PPFrame_OB])
      have hs1' := hgo_sz fa b hfaρ hfag hbs (lopNext lc i) hnext
      rw [PPFrame_size_cons] at hS1
      have hab := PPFrame_absorb (ρ := ρ) (x := size fa + 1) hy₁ (by omega) (by omega)
      refine ⟨T₁ + (2 + Ti), max S₁ (max (max (size ((ctx, fa :: rest, some none) : PS))
        (size (ppGo ctx fa fl b (lopNext lc i) rest) + 1) + 3) Si),
        PPFrame_re1 hr1, by omega, ?_⟩
      omega
    | some F₁ =>
      obtain ⟨hF1l, hF1m⟩ := hgood₁ F₁ hr₁
      have hF1s : size (some F₁) ≤ PPFrame_OB ctx.1.length (piSets ctx.2.1).length :=
        PPFrame_good_size (B := max ((ρ + 1) / 2) 1) (o := some F₁)
          (fun l hl => by cases hl; exact ⟨hF1l, hF1m⟩) (by omega)
      have hfw := PPFrame_frW_le (L := ctx.1.length) (m := (piSets ctx.2.1).length) (P := ctx.2.2.2)
        (sg := size g) f fl i g' b F₁ (by omega) (by rw [hfg]) hfl (hidx i hi) hent_i hbs hF1s
      set fw := frWait2 fa F₁ with hfwDef
      have hfwρ : frRho fw = ρ := by simp [fw, hfaρ]
      have hfwg : frG fw = g := by simp [fw, hfag]
      have hcand : ppCand ctx.2.1 fw (ppRec ctx k (ρ / 2) (lIn g g')) = PPFrame_step ctx k ρ g b g' := by
        unfold PPFrame_step; rw [hr₁]
        cases ppRec ctx k (ρ / 2) (lIn g g') <;> simp [ppCand, fw, fa]
      have hb' : PPFrame_good ρ (piSets ctx.2.1).length (PPFrame_step ctx k ρ g b g') := by
        unfold PPFrame_step; rw [hr₁]
        dsimp only
        split
        · exact hb
        · rename_i F₂ hF₂
          obtain ⟨h2, h2'⟩ := hgood₂ F₂ hF₂
          obtain ⟨hm, hm'⟩ := PPFrame_mergeL F₁ F₂
          refine PPFrame_good_better _ hb ?_ ?_
          · rw [hm]; omega
          · intro x hx
            rcases hm' x hx with h | h
            · exact hF1m x h
            · exact h2' x h
      have hbs' := PPFrame_good_size hb' (le_refl _ |>.trans (by omega : ρ ≤ ctx.1.length))
      obtain ⟨Ti, Si, hri, hTi, hSi⟩ := ih hxs fw _ rest T' S' out hfwρ hfwg hb' h
      have hsel3 : ppSel ((ctx, fw :: rest, some (ppRec ctx k (ρ / 2) (lIn g g'))) : PS) =
          .inr (ctx, fw :: rest, some (ppRec ctx k (ρ / 2) (lIn g g'))) := by simp [ppSel, fw]
      have hp3 : ppPure ((ctx, fw :: rest, some (ppRec ctx k (ρ / 2) (lIn g g'))) : PS) =
          .inl (ppGo ctx fw fl (PPFrame_step ctx k ρ g b g') (lopNext lc i) rest) := by
        rw [← hcand]
        simp [ppPure, fw, fa, hfr, lc]
      have hround3 := PPFrame_pure_round hsel3 hp3 hri
      obtain ⟨T₂, S₂, hr2, hT2, hS2⟩ :=
        IH _ (lIn g g') (fw :: rest) _ _ out ok₂ hk₂ hround3
      have hp1 : ppPure ((ctx, fa :: rest, some (some F₁)) : PS) =
          .inl (ctx, frNew (ρ / 2) (lIn g g') :: fw :: rest, none) := by
        simp [ppPure, fa, fw, hfr, hfg]
      have hround1 := PPFrame_pure_round (hsel1 _) hp1 hr2
      obtain ⟨T₁, S₁, hr1, hT1, hS1⟩ :=
        IH _ (lOut g g') (fa :: rest) _ _ out ok₁ hk₁ (by rw [hr₁]; exact hround1)
      have hs1s := hs1 (some F₁) hF1s
      have hs3 : size ((ctx, fw :: rest, some (ppRec ctx k (ρ / 2) (lIn g g'))) : PS) ≤ size ctx +
          PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) + 1 + size rest +
          PPFrame_OB ctx.1.length (piSets ctx.2.1).length + 1 := by
        have : size (ppRec ctx k (ρ / 2) (lIn g g')) ≤ PPFrame_OB ctx.1.length (piSets ctx.2.1).length :=
          PPFrame_good_size hgood₂ (by omega : max (ρ / 2) 1 ≤ ctx.1.length)
        rw [PPFrame_size_state, PPFrame_size_cons, size_some]; omega
      have hs2 : size ((ctx, frNew (ρ / 2) (lIn g g') :: fw :: rest, none) : PS) ≤ size ctx +
          2 * (PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) + 1) +
          size rest + 1 := by
        have := PPFrame_frNew_le (L := ctx.1.length) (m := (piSets ctx.2.1).length) (P := ctx.2.2.2)
          (ρ := ρ / 2) (g := lIn g g') (sg := size g) (by omega) (PPFrame_size_filter _ _)
        rw [PPFrame_size_state, PPFrame_size_cons, PPFrame_size_cons, size_none]; omega
      have hs3' := hgo_sz fw _ hfwρ hfwg hbs' (lopNext lc i) hnext
      rw [PPFrame_size_cons] at hS1 hS2
      have hab := PPFrame_absorb (ρ := ρ) (x := size fa + 1) hy₁ (by omega) (by omega)
      have hab2 := PPFrame_absorb (ρ := ρ) (x := size fw + 1) hy₂ (by omega) (by omega)
      refine ⟨T₁ + (2 + (T₂ + (2 + Ti))),
        max S₁ (max (max (size ((ctx, fa :: rest, some (some F₁)) : PS))
          (size ((ctx, frNew (ρ / 2) (lIn g g') :: fw :: rest, none) : PS) + 1) + 3)
          (max S₂ (max (max (size ((ctx, fw :: rest, some (ppRec ctx k (ρ / 2) (lIn g g'))) : PS))
            (size (ppGo ctx fw fl (PPFrame_step ctx k ρ g b g') (lopNext lc i) rest) + 1) + 3) Si))),
        PPFrame_re2 hr1, by omega, ?_⟩
      omega

/-! ### The induction on the fuel -/

theorem PPFrame_main (CF : ℕ) (hCF : ∀ (pad : List Unit) (μ : ℕ), 2 * μ + 2 ≤ pad.length →
      ∃ T S : ℕ, fieldM.Runs (pad, μ) T S (fieldOf μ) ∧ T ≤ CF * fieldT μ ∧
        S ≤ CF * (pad.length + 2) ^ CF) (ctx : PCtx) (k : ℕ) :
    ∀ (ρ : ℕ) (g : List ℕ) (rest : List PFr) (T' S' : ℕ) (out : Option (List ℕ)),
      PCtxOK ctx ρ → ρ ≤ k →
      (whileM ppBody).Runs ((ctx, rest, some (ppRec ctx k ρ g)) : PS) T' S' out →
      ∃ T S : ℕ, (whileM ppBody).Runs ((ctx, frNew ρ g :: rest, none) : PS) (T + T') (max S S') out ∧
        T ≤ (CF + 3) * ppT ctx k ρ ∧ S ≤ size rest + (ρ + 1) * PPFrame_B CF ctx (size g) := by
  induction k with
  | zero => intro ρ g rest T' S' out hok hk; exact absurd hok.2.2.1 (by omega)
  | succ k ih =>
    intro ρ g rest T' S' out hok hk h
    obtain ⟨hnL, -, hρn, hρ1, -, -, -⟩ := PPFrame_basic hok
    have hB1 : PPFrame_B CF ctx (size g) ≤ (ρ + 1) * PPFrame_B CF ctx (size g) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hFB := PPFrame_frNew_le (L := ctx.1.length) (m := (piSets ctx.2.1).length)
      (P := ctx.2.2.2) (ρ := ρ) (g := g) (sg := size g) (by omega) le_rfl
    have hs0 : size ((ctx, frNew ρ g :: rest, none) : PS) ≤ size ctx +
        PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) + size rest + 2 := by
      rw [PPFrame_size_state, PPFrame_size_cons, size_none]; omega
    by_cases hρ : ρ ≤ 1
    · have hρ1 : ρ = 1 := by omega
      subst hρ1
      have hrec : ppRec ctx (k + 1) 1 g = ppBase ctx.2.1 g := by rw [ppRec, ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
      rw [hrec] at h
      have hsel : ppSel ((ctx, frNew 1 g :: rest, none) : PS) = .inr (ctx, frNew 1 g :: rest, none) := by
        simp [ppSel]
      have hp : ppPure ((ctx, frNew 1 g :: rest, none) : PS) =
          .inl (ctx, rest, some (ppBase ctx.2.1 g)) := by
        simp [ppPure]
      have hr := PPFrame_pure_round hsel hp h
      have hbase : size (ppBase ctx.2.1 g) ≤ PPFrame_OB ctx.1.length (piSets ctx.2.1).length :=
        PPFrame_good_size (PPFrame_ppBase_good _ _) (by omega)
      have hs' : size ((ctx, rest, some (ppBase ctx.2.1 g)) : PS) ≤ size ctx + size rest +
          PPFrame_OB ctx.1.length (piSets ctx.2.1).length + 1 := by
        rw [PPFrame_size_state, size_some]; omega
      refine ⟨2, _, hr, ?_, ?_⟩
      · rw [ppT, ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]; omega
      · unfold PPFrame_B at hB1 ⊢; omega
    · have hρ2 : 2 ≤ ρ := by omega
      obtain ⟨hmuL, hfl, -, -, horb⟩ := PPFrame_level ctx ρ hok hρ2
      obtain ⟨TF, SF, hFr, hTF, hSF⟩ := hCF ctx.1 (ppMu ctx ρ) hmuL
      have hsel : ppSel ((ctx, frNew ρ g :: rest, none) : PS) =
          .inl ((ctx, frNew ρ g :: rest, none), ppMu ctx ρ) := by
        simp [ppSel, hρ2]
      have haf : ppAfterField ((ctx, frNew ρ g :: rest, none) : PS) (fieldOf (ppMu ctx ρ)) =
          ppGo ctx (frNew ρ g) (fieldOf (ppMu ctx ρ)) none
            (lopStart (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))) rest := rfl
      rw [PPFrame_rec_eq ctx k ρ g hρ] at h
      obtain ⟨Ti, Si, hri, hTi, hSi⟩ := PPFrame_inner CF ctx k ρ g hok hρ2 hk
        (fun ρ' g' rest T' S' out h1 h2 h3 => ih ρ' g' rest T' S' out h1 h2 h3) _ _ horb
        (fun _ hx => hx) (frNew ρ g) none rest T' S' out rfl rfl (fun l hl => by cases hl) h
      rw [← haf] at hri
      have hround := PPFrame_field_round hsel hFr hri
      have hgs := PPFrame_go_size ctx ρ hok hρ2 (frNew ρ g) g rfl rfl none
        (by simp [PPFrame_OB]) (lopStart (ppLc ctx ρ (fieldOf (ppMu ctx ρ))))
        (fun j hj => PPFrame_orbit_mem horb j hj) rest
      rw [← haf] at hgs
      have hmu := PPFrame_natsize_le (ppMu ctx ρ)
      refine ⟨TF + 3 + Ti, _, PPFrame_re0 hround, ?_, ?_⟩
      · rw [PPFrame_T_eq ctx k ρ hρ]
        have e : (CF + 3) * (fieldT (ppMu ctx ρ) +
            (lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).length *
              (ppT ctx k ((ρ + 1) / 2) + ppT ctx k (ρ / 2) + 4) + 4) =
            CF * fieldT (ppMu ctx ρ) + 3 * fieldT (ppMu ctx ρ) +
            (lopIdxList (ppLc ctx ρ (fieldOf (ppMu ctx ρ)))).length *
              ((CF + 3) * (ppT ctx k ((ρ + 1) / 2) + ppT ctx k (ρ / 2) + 4)) + 4 * (CF + 3) := by ring
        rw [e]; omega
      · simp only [size_nat]
        have hBdef : PPFrame_B CF ctx (size g) = size ctx +
            3 * PPFrame_FB ctx.1.length (piSets ctx.2.1).length ctx.2.2.2 (size g) +
            PPFrame_OB ctx.1.length (piSets ctx.2.1).length + 1 + CF * (ctx.1.length + 2) ^ CF +
            3 * ctx.1.length + 30 := rfl
        omega

/-! ### The final polynomial bound -/

theorem PPFrame_B_le (CF : ℕ) (ctx : PCtx) (ρ : ℕ) (g : List ℕ) (hok : PCtxOK ctx ρ) :
    (ρ + 1) * PPFrame_B CF ctx (size g) ≤
      (CF + 203) * (ctx.1.length + size ctx.2.1 + size g + 2) ^ (CF + 203) := by
  obtain ⟨hnL, -, hρn, -, hd1, hdL, -⟩ := PPFrame_basic hok
  have hP : ctx.2.2.2 ≤ 2 * ctx.1.length := by
    rw [hok.2.2.2.2.2]
    have := S2Basic_leastPrime_le (piN ctx.2.1) (by have := hok.2.2.1; omega)
    omega
  have hm : (piSets ctx.2.1).length ≤ size ctx.2.1 := by
    have e : size ctx.2.1 = size ctx.2.1.1 + (size ctx.2.1.2.1 + (size ctx.2.1.2.2.1 +
      size ctx.2.1.2.2.2)) := rfl
    have := PPFrame_length_le_size ctx.2.1.2.2.1
    unfold piSets; omega
  have hctx : size ctx = size ctx.1 + (size ctx.2.1 + (size ctx.2.2.1 + size ctx.2.2.2)) := rfl
  have hpad : size ctx.1 ≤ ctx.1.length * (1 + 1) + 1 := PPFrame_size_le ctx.1 1 (fun x _ => by simp)
  have hsd := PPFrame_natsize_le ctx.2.2.1
  have hsP := PPFrame_natsize_le ctx.2.2.2
  simp only [size_nat] at hctx
  generalize hX : ctx.1.length + size ctx.2.1 + size g + 2 = X
  have hX2 : 2 ≤ X := by omega
  have hXX : 2 * X ≤ X * X := Nat.mul_le_mul_right _ hX2
  have h1 : ctx.2.2.2 * ctx.2.2.2 ≤ (2 * X) * (2 * X) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (ctx.1.length + 1) * (ctx.1.length + 3) ≤ (X + 1) * (X + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : ctx.1.length * (ctx.1.length + 2) ≤ X * (X + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : ctx.1.length * ((piSets ctx.2.1).length + 2) ≤ X * (X + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : CF * (ctx.1.length + 2) ^ CF ≤ CF * X ^ CF :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hB : PPFrame_B CF ctx (size g) ≤ 200 * (X * X) + CF * X ^ CF := by
    unfold PPFrame_B PPFrame_FB PPFrame_OB
    have e2 : (X + 1) * (X + 3) = X * X + 4 * X + 3 := by ring
    have e3 : X * (X + 2) = X * X + 2 * X := by ring
    have e1 : (2 * X) * (2 * X) = 4 * (X * X) := by ring
    rw [e2] at h2; rw [e3] at h3 h4; rw [e1] at h1
    omega
  have hX1 : 1 ≤ X := by omega
  calc (ρ + 1) * PPFrame_B CF ctx (size g) ≤ X * (200 * (X * X) + CF * X ^ CF) :=
        Nat.mul_le_mul (by omega) hB
    _ = 200 * X ^ 3 + CF * X ^ (CF + 1) := by ring
    _ ≤ 200 * X ^ (CF + 203) + CF * X ^ (CF + 203) := by
        have := Nat.pow_le_pow_right hX1 (show 3 ≤ CF + 203 by omega)
        have := Nat.pow_le_pow_right hX1 (show CF + 1 ≤ CF + 203 by omega)
        have := Nat.mul_le_mul_left CF this
        omega
    _ ≤ (CF + 203) * X ^ (CF + 203) := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)

theorem PPFrame_runs : ∃ C : ℕ, ∀ (ctx : PCtx) (ρ : ℕ) (g : List ℕ) (rest : List PFr)
    (T' S' : ℕ) (out : Option (List ℕ)), PCtxOK ctx ρ →
    (whileM ppBody).Runs ((ctx, rest, some (ppVal ctx ρ g)) : PS) T' S' out →
    ∃ T S : ℕ, (whileM ppBody).Runs ((ctx, frNew ρ g :: rest, none) : PS) (T + T') (max S S') out ∧
      T ≤ C * ppT ctx ρ ρ ∧
      S ≤ size rest + C * (ctx.1.length + size ctx.2.1 + size g + 2) ^ C := by
  obtain ⟨CF, hCF⟩ := LField_runs
  refine ⟨CF + 203, ?_⟩
  intro ctx ρ g rest T' S' out hok h
  obtain ⟨T, S, hr, hT, hS⟩ := PPFrame_main CF hCF ctx ρ ρ g rest T' S' out hok le_rfl h
  refine ⟨T, S, hr, hT.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  have := PPFrame_B_le CF ctx ρ g hok
  omega

end RingCSP.Sparse2
