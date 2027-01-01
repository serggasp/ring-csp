/-
Paper II, Appendix A, Part G, `enc:locality` (ii): the number of order records,
`|𝓡_𝔟| ≤ 2^{Σ_{i<h} e_i ⌊n/P_i⌋}`, counting the slot domains of `tab:enc-record` level by level and
task by task, and the last bound of the second conjunct of `LocalityM`.
-/
import PaperII.Proofs.Enc8LocalityParts
import PaperII.Proofs.Enc8Numbers

namespace PaperII.Batch8

namespace G

namespace Enc8RecCount

open Finset

/-! ### Counting dependent sequences level by level -/

section Generic

variable {h : ℕ} {β : Fin h → Type} [∀ i, DecidableEq (β i)]

/-- The prefix of `f` of the levels `< k`. -/
def restr (k : ℕ) (f : (i : Fin h) → β i) : (i : Fin h) → Option (β i) :=
  fun i => if (i : ℕ) < k then some (f i) else none

/-- Truncation of a partial sequence to the levels `< k`. -/
def trunc (k : ℕ) (g : (i : Fin h) → Option (β i)) : (i : Fin h) → Option (β i) :=
  fun i => if (i : ℕ) < k then g i else none

omit [∀ i, DecidableEq (β i)] in
lemma trunc_restr (k : ℕ) (f : (i : Fin h) → β i) : trunc k (restr (k + 1) f) = restr k f := by
  funext i; simp only [trunc, restr]; split_ifs <;> first | rfl | omega

theorem card_le_prod (R : Finset ((i : Fin h) → β i))
    (T : (i : Fin h) → ((j : Fin h) → β j) → Finset (β i)) (c : Fin h → ℕ)
    (hdep : ∀ i f f', (∀ j : Fin h, j < i → f j = f' j) → T i f = T i f')
    (hc : ∀ i f, (T i f).card ≤ c i) (hR : ∀ f ∈ R, ∀ i, f i ∈ T i f) :
    R.card ≤ ∏ i, c i := by
  have key : ∀ k ≤ h, (R.image (restr k)).card ≤
      ∏ i ∈ univ.filter (fun i : Fin h => (i : ℕ) < k), c i := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show univ.filter (fun i : Fin h => (i : ℕ) < 0) = ∅ by ext; simp, prod_empty]
      apply card_le_one.2
      intro a ha a' ha'
      obtain ⟨f, -, rfl⟩ := mem_image.1 ha
      obtain ⟨f', -, rfl⟩ := mem_image.1 ha'
      funext i; simp [restr]
    | succ k ih =>
      intro hk
      have hk' : k < h := hk
      set s := R.image (restr (k + 1)) with hs
      have himg : s.image (trunc k) = R.image (restr k) := by
        rw [hs, image_image]
        congr 1
        funext f
        exact trunc_restr k f
      have hfib : ∀ a ∈ s.image (trunc k),
          (s.filter fun g => trunc k g = a).card ≤ c ⟨k, hk'⟩ := by
        intro a ha
        rw [himg] at ha
        obtain ⟨f0, hf0, rfl⟩ := mem_image.1 ha
        calc _ ≤ ((T ⟨k, hk'⟩ f0).image some).card := by
              apply card_le_card_of_injOn (fun g => g ⟨k, hk'⟩)
              · intro g hg
                obtain ⟨hgs, hga⟩ := mem_filter.1 hg
                obtain ⟨f, hf, rfl⟩ := mem_image.1 hgs
                simp only [restr, lt_add_one, ite_true]
                apply mem_image_of_mem
                rw [hdep ⟨k, hk'⟩ f0 f ?_]
                · exact hR f hf _
                intro j hj
                have := congrFun hga j
                have hj' : (j : ℕ) < k := hj
                simp only [trunc, restr, hj', ite_true, show (j : ℕ) < k + 1 by omega] at this
                exact (Option.some_injective _ this).symm
              · intro g hg g' hg' heq
                obtain ⟨hgs, hga⟩ := mem_filter.1 (mem_coe.1 hg)
                obtain ⟨hgs', hga'⟩ := mem_filter.1 (mem_coe.1 hg')
                obtain ⟨f, -, rfl⟩ := mem_image.1 hgs
                obtain ⟨f', -, rfl⟩ := mem_image.1 hgs'
                funext i
                rcases lt_trichotomy (i : ℕ) k with hi | hi | hi
                · have e1 := congrFun hga i
                  have e2 := congrFun hga' i
                  simp only [trunc, hi, ite_true] at e1 e2
                  rw [e1, e2]
                · have : i = ⟨k, hk'⟩ := Fin.ext hi
                  subst this
                  exact heq
                · simp [restr, show ¬ (i : ℕ) < k + 1 by omega]
          _ ≤ c ⟨k, hk'⟩ := card_image_le.trans (hc _ _)
      have hprod : univ.filter (fun i : Fin h => (i : ℕ) < k + 1) =
          insert ⟨k, hk'⟩ (univ.filter (fun i : Fin h => (i : ℕ) < k)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [hprod, prod_insert (by simp)]
      calc s.card ≤ c ⟨k, hk'⟩ * (s.image (trunc k)).card := card_le_mul_card_image s _ hfib
        _ ≤ _ := by
          rw [himg]
          exact Nat.mul_le_mul_left _ (ih (by omega))
  have hinj : Set.InjOn (restr h) (R : Set ((i : Fin h) → β i)) := by
    intro f _ f' _ heq
    funext i
    have := congrFun heq i
    simp only [restr, i.isLt, ite_true] at this
    exact Option.some_injective _ this
  rw [← card_image_of_injOn hinj]
  refine (key h le_rfl).trans (le_of_eq ?_)
  congr 1
  ext i
  simp

end Generic

/-! ### Certificates -/

section Certs

variable {K : KeyData} {P : GParams}

/-- The certificates of level `i` for the claimed pair `q` with valid indices. -/
noncomputable def certs (b : ExtBranch K) (i : ℕ) (q : Fin K.n × Fin K.n) : Finset (Cert K.n i) := by
  classical
  exact univ.filter fun c => ∀ j < i, (certAt c q j).1 ∈ ball P b (2 * 4 ^ j) (certAt c q (j + 1)).1 ∧
      (certAt c q j).2 ∈ ball P b (4 ^ j) (certAt c q (j + 1)).2

lemma certAt_init {i : ℕ} (c : Cert K.n (i + 1)) (q : Fin K.n × Fin K.n) (j : ℕ) (hj : j ≤ i) :
    certAt (Fin.init c) (c (Fin.last i)) j = certAt c q j := by
  unfold certAt
  by_cases h : j < i
  · simp only [h, dite_true, show j < i + 1 by omega, Fin.init]
    rfl
  · have : j = i := by omega
    subst this
    simp only [h, dite_false, lt_add_one, dite_true]
    rfl

/-- `|certs_i(q)| · (2Δ_s+1) ≤ (2Δ_s+1)^{4^i}`. -/
lemma card_certs {b : ExtBranch K} (hb : b ∈ extBranches K P) :
    ∀ (i : ℕ) (q : Fin K.n × Fin K.n),
      (certs (P := P) b i q).card * (2 * P.Δs + 1) ≤ (2 * P.Δs + 1) ^ (4 ^ i) := by
  classical
  set X := 2 * P.Δs + 1
  intro i
  induction i with
  | zero =>
    intro q
    have : (certs (P := P) b 0 q).card ≤ 1 := by
      refine (card_le_univ _).trans ?_
      simp
    simpa using Nat.mul_le_mul_right X this
  | succ i ih =>
    intro q
    set B := ball P b (2 * 4 ^ i) q.1 ×ˢ ball P b (4 ^ i) q.2
    have hmap : ∀ c ∈ certs (P := P) b (i + 1) q,
        (Fin.init c, c (Fin.last i)) ∈ B.biUnion fun q' => certs (P := P) b i q' ×ˢ {q'} := by
      intro c hc
      simp only [certs, mem_filter, mem_univ, true_and] at hc
      simp only [mem_biUnion, mem_product, mem_singleton]
      refine ⟨c (Fin.last i), ?_, ?_, rfl⟩
      · have := hc i (by omega)
        have e1 : certAt c q i = c (Fin.last i) := by
          unfold certAt; simp only [lt_add_one, dite_true]; rfl
        have e2 : certAt c q (i + 1) = q := by unfold certAt; simp
        rw [e1, e2] at this
        exact mem_product.2 this
      · simp only [certs, mem_filter, mem_univ, true_and]
        intro j hj
        rw [certAt_init c q j (by omega), certAt_init c q (j + 1) (by omega)]
        exact hc j (by omega)
    have hinj : Set.InjOn (fun c : Cert K.n (i + 1) => (Fin.init c, c (Fin.last i)))
        (certs (P := P) b (i + 1) q : Set _) := by
      intro c _ c' _ heq
      simp only [Prod.mk.injEq] at heq
      rw [← Fin.snoc_init_self c, ← Fin.snoc_init_self c', heq.1, heq.2]
    have h1 := card_le_card_of_injOn _ hmap hinj
    have h2 : (B.biUnion fun q' => certs (P := P) b i q' ×ˢ {q'}).card * X ≤
        B.card * X ^ (4 ^ i) := by
      refine (Nat.mul_le_mul_right X card_biUnion_le).trans ?_
      rw [sum_mul, ← smul_eq_mul]
      apply sum_le_card_nsmul
      intro q' _
      rw [card_product, card_singleton, mul_one]
      exact ih q'
    have hB : B.card ≤ X ^ (2 * 4 ^ i) * X ^ (4 ^ i) := by
      rw [card_product]
      exact Nat.mul_le_mul (Enc8Locality.card_ball_le hb _ _) (Enc8Locality.card_ball_le hb _ _)
    calc (certs (P := P) b (i + 1) q).card * X
        ≤ (B.biUnion fun q' => certs (P := P) b i q' ×ˢ {q'}).card * X := Nat.mul_le_mul_right X h1
      _ ≤ B.card * X ^ (4 ^ i) := h2
      _ ≤ X ^ (2 * 4 ^ i) * X ^ (4 ^ i) * X ^ (4 ^ i) := Nat.mul_le_mul_right _ hB
      _ = X ^ (4 ^ (i + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring

end Certs

/-! ### Small counting lemmas -/

lemma card_small_subsets {α : Type} [DecidableEq α] (B : Finset α) (t : ℕ) :
    (B.powerset.filter fun L => L.card ≤ t).card ≤ (B.card + 1) ^ t := by
  classical
  have hsub : B.powerset.filter (fun L => L.card ≤ t) ⊆
      (Fintype.piFinset fun _ : Fin t => insertNone B).image
        fun g => eraseNone (univ.image g) := by
    intro L hL
    simp only [mem_filter, mem_powerset] at hL
    obtain ⟨hLB, hLt⟩ := hL
    rw [mem_image]
    let e := L.equivFin
    refine ⟨fun k => if hk : (k : ℕ) < L.card then some (e.symm ⟨k, hk⟩).1 else none, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro k
      rw [mem_insertNone]
      intro a ha
      split_ifs at ha with hk
      · simp only [Option.mem_def, Option.some.injEq] at ha
        rw [← ha]
        exact hLB (e.symm ⟨k, hk⟩).2
      · simp at ha
    · ext x
      simp only [mem_eraseNone, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩
        split_ifs at hk with h
        · simp only [Option.some.injEq] at hk
          rw [← hk]
          exact (e.symm ⟨k, h⟩).2
      · intro hx
        refine ⟨Fin.castLE hLt (e ⟨x, hx⟩), ?_⟩
        have hlt : ((Fin.castLE hLt (e ⟨x, hx⟩) : Fin t) : ℕ) < L.card := (e ⟨x, hx⟩).2
        simp only [hlt, dite_true]
        simp
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp [Fintype.card_piFinset, card_insertNone]

lemma card_pi_ite {α γ : Type} [Fintype α] [DecidableEq α] [DecidableEq γ] (L : Finset α)
    (S : α → Finset γ) (d0 : γ) (m : ℕ) (hm : ∀ v ∈ L, (S v).card ≤ m) :
    (Fintype.piFinset fun v => if v ∈ L then S v else {d0}).card ≤ m ^ L.card := by
  rw [Fintype.card_piFinset]
  calc ∏ v, (if v ∈ L then S v else {d0}).card ≤ ∏ v, (if v ∈ L then m else 1) := by
        apply prod_le_prod' 
        intro v _
        split_ifs with h
        · exact hm v h
        · simp
    _ = m ^ L.card := by
        rw [prod_ite_mem univ L, univ_inter, prod_const]

lemma pow_add_one_le {X R : ℕ} (hX : 1 ≤ X) (hR : 1 ≤ R) : X ^ R + 1 ≤ (2 * X) ^ R := by
  rw [mul_pow]
  have h1 : 1 ≤ X ^ R := Nat.one_le_pow _ _ hX
  have h2 : 2 ≤ 2 ^ R := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  nlinarith

lemma bu {α β : Type} [DecidableEq β] (Z : ℕ) (s : Finset α) (f : α → Finset β) (k m e : ℕ)
    (hs : s.card ≤ Z ^ k) (hf : ∀ a ∈ s, (f a).card ≤ Z ^ m) (he : k + m = e) :
    (s.biUnion f).card ≤ Z ^ e := by
  refine (card_biUnion_le_card_mul s f _ hf).trans ?_
  rw [← he, pow_add]
  exact Nat.mul_le_mul_right _ hs

end Enc8RecCount

end G

end PaperII.Batch8

namespace PaperII.Batch8

namespace G

namespace Enc8RecCount

open Finset

/-! ### The slot domains at one task -/

section Slots

variable {K : KeyData} {P : GParams}

/-- `insertNone` of a ball. -/
noncomputable def optB (b : ExtBranch K) (R : ℕ) (u : Fin K.n) : Finset (Option (Fin K.n)) :=
  insertNone (ball P b R u)

/-- Lists: subsets of `Ball_{4^i}(u)` with at most `t` entries. -/
noncomputable def lsets (b : ExtBranch K) (i t : ℕ) (u : Fin K.n) : Finset (Finset (Fin K.n)) :=
  (ball P b (4 ^ i) u).powerset.filter fun L => L.card ≤ t

/-- Copies of list entries. -/
noncomputable def fL (b : ExtBranch K) (i : ℕ) (u : Fin K.n) (L : Finset (Fin K.n)) :
    Finset (Fin K.n → Option (Fin K.n)) :=
  Fintype.piFinset fun v => if v ∈ L then insertNone (ball P b (2 * 4 ^ i) u) else {none}

/-- Certificate slots of list entries. -/
noncomputable def cL (b : ExtBranch K) (i : ℕ) (u : Fin K.n) (L : Finset (Fin K.n)) :
    Finset (Fin K.n → Option (Cert K.n i)) :=
  Fintype.piFinset fun v => if v ∈ L then insertNone (certs (P := P) b i (u, v)) else {none}

/-- The owner certificate slot. -/
noncomputable def cO (b : ExtBranch K) (i : ℕ) (u : Fin K.n) (o : Option (Fin K.n)) :
    Finset (Option (Cert K.n i)) :=
  insertNone (match o with | some w => certs (P := P) b i (w, u) | none => ∅)

/-- The witness certificate slot. -/
noncomputable def cW (b : ExtBranch K) (i : ℕ) (u : Fin K.n) (o : Option (Fin K.n)) :
    Finset (Option (Cert K.n i)) :=
  insertNone (match o with | some y => certs (P := P) b i (u, y) | none => ∅)

/-- The slots at a task `u` of level `i` within the domains of `tab:enc-record`. -/
noncomputable def slots (b : ExtBranch K) (i t : ℕ) (u : Fin K.n) : Finset (Slot K.n i) :=
  (univ : Finset Bool).biUnion fun s =>
  (optB (P := P) b (4 ^ i) u).biUnion fun o =>
  (lsets (P := P) b i t u).biUnion fun L =>
  (optB (P := P) b (2 * 4 ^ i) u).biUnion fun th =>
  (optB (P := P) b (4 ^ i) u).biUnion fun wt =>
  (fL (P := P) b i u L).biUnion fun cl =>
  (optB (P := P) b (2 * 4 ^ i) u).biUnion fun cw =>
  (cO (P := P) b i u o).biUnion fun co =>
  (cL (P := P) b i u L).biUnion fun ctl =>
  (cW (P := P) b i u wt).image fun ctw => ⟨s, o, L, th, wt, cl, cw, co, ctl, ctw⟩

/-- `Y = 2^{⌈log₂(4Δ_s+2)⌉}`. -/
def Y (P : GParams) : ℕ := 2 ^ Nat.clog 2 (4 * P.Δs + 2)

lemma two_X_le_Y (P : GParams) : 2 * (2 * P.Δs + 1) ≤ Y P := by
  have := Nat.le_pow_clog (b := 2) (by norm_num) (4 * P.Δs + 2)
  unfold Y; omega

lemma Y_pos (P : GParams) : 1 ≤ Y P := Nat.one_le_two_pow

lemma card_optB {b : ExtBranch K} (hb : b ∈ extBranches K P) {R : ℕ} (hR : 1 ≤ R) (u : Fin K.n) :
    (optB (P := P) b R u).card ≤ Y P ^ R := by
  unfold optB
  rw [card_insertNone]
  calc (ball P b R u).card + 1 ≤ (2 * P.Δs + 1) ^ R + 1 :=
        Nat.add_le_add_right (Enc8Locality.card_ball_le hb R u) 1
    _ ≤ (2 * (2 * P.Δs + 1)) ^ R := pow_add_one_le (by omega) hR
    _ ≤ Y P ^ R := Nat.pow_le_pow_left (two_X_le_Y P) R

lemma card_certs_le {b : ExtBranch K} (hb : b ∈ extBranches K P) (i : ℕ) (q : Fin K.n × Fin K.n) :
    (insertNone (certs (P := P) b i q)).card ≤ Y P ^ (4 ^ i) := by
  rw [card_insertNone]
  have h := card_certs hb i q
  have h1 : (certs (P := P) b i q).card ≤ (2 * P.Δs + 1) ^ (4 ^ i) :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) h
  calc _ ≤ (2 * P.Δs + 1) ^ (4 ^ i) + 1 := by omega
    _ ≤ (2 * (2 * P.Δs + 1)) ^ (4 ^ i) := pow_add_one_le (by omega) (Nat.one_le_pow _ _ (by norm_num))
    _ ≤ Y P ^ (4 ^ i) := Nat.pow_le_pow_left (two_X_le_Y P) _

lemma Y_pow_two (P : GParams) (i : ℕ) : Y P ^ (2 * 4 ^ i) = (Y P ^ (4 ^ i)) ^ 2 := by
  rw [← pow_mul]; ring_nf

lemma Z_pos (P : GParams) (i : ℕ) : 1 ≤ Y P ^ (4 ^ i) := Nat.one_le_pow _ _ (Y_pos P)

lemma card_cOW (b : ExtBranch K) (hb : b ∈ extBranches K P) (i : ℕ) (u : Fin K.n)
    (o : Option (Fin K.n)) :
    (cO (P := P) b i u o).card ≤ (Y P ^ (4 ^ i)) ^ 1 ∧
    (cW (P := P) b i u o).card ≤ (Y P ^ (4 ^ i)) ^ 1 := by
  rw [pow_one]
  unfold cO cW
  cases o with
  | none => simp only [card_insertNone, card_empty]; exact ⟨Z_pos P i, Z_pos P i⟩
  | some w => exact ⟨card_certs_le hb i _, card_certs_le hb i _⟩

lemma card_slots {b : ExtBranch K} (hb : b ∈ extBranches K P) (i t : ℕ) (u : Fin K.n) :
    (slots (P := P) b i t u).card ≤ 2 * (Y P ^ (4 ^ i)) ^ (4 * t + 8) := by
  set Z := Y P ^ (4 ^ i)
  have hZ : 1 ≤ Z := Z_pos P i
  have h4 : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  have o1 : (optB (P := P) b (4 ^ i) u).card ≤ Z ^ 1 := by
    rw [pow_one]; exact card_optB hb h4 u
  have o2 : (optB (P := P) b (2 * 4 ^ i) u).card ≤ Z ^ 2 := by
    rw [← Y_pow_two]; exact card_optB hb (by omega) u
  have hl : (lsets (P := P) b i t u).card ≤ Z ^ t := by
    refine (card_small_subsets _ t).trans (Nat.pow_le_pow_left ?_ t)
    have := card_optB hb h4 u (P := P)
    unfold optB at this; rwa [card_insertNone] at this
  have hfL : ∀ L ∈ lsets (P := P) b i t u, (fL (P := P) b i u L).card ≤ Z ^ (2 * t) := by
    intro L hL
    have hLt : L.card ≤ t := (mem_filter.1 hL).2
    refine (card_pi_ite L _ none (Z ^ 2) fun v _ => ?_).trans ?_
    · have := o2; unfold optB at this; exact this
    · rw [pow_mul]; exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ hZ) hLt
  have hcL : ∀ L ∈ lsets (P := P) b i t u, (cL (P := P) b i u L).card ≤ Z ^ t := by
    intro L hL
    have hLt : L.card ≤ t := (mem_filter.1 hL).2
    refine (card_pi_ite L _ none Z fun v _ => card_certs_le hb i _).trans ?_
    exact Nat.pow_le_pow_right hZ hLt
  unfold slots
  refine (card_biUnion_le_card_mul _ _ (Z ^ (4 * t + 8)) fun s _ => ?_).trans (by simp)
  refine bu Z _ _ 1 (4 * t + 7) _ o1 (fun o _ => ?_) (by ring)
  refine bu Z _ _ t (3 * t + 7) _ hl (fun L hL => ?_) (by ring)
  refine bu Z _ _ 2 (3 * t + 5) _ o2 (fun th _ => ?_) (by ring)
  refine bu Z _ _ 1 (3 * t + 4) _ o1 (fun wt _ => ?_) (by ring)
  refine bu Z _ _ (2 * t) (t + 4) _ (hfL L hL) (fun cl _ => ?_) (by ring)
  refine bu Z _ _ 2 (t + 2) _ o2 (fun cw _ => ?_) (by ring)
  refine bu Z _ _ 1 (t + 1) _ (card_cOW b hb i u o).1 (fun co _ => ?_) (by ring)
  refine bu Z _ _ t 1 _ (hcL L hL) (fun ctl _ => ?_) (by ring)
  exact card_image_le.trans (card_cOW b hb i u wt).2

lemma claim_own_mem (r : ORec K P) (i : Fin P.h) (v w : Fin K.n) (h : (r i v).own = some w) :
    (ClaimKind.own, v, (w, v)) ∈ claims r i := by
  unfold claims
  refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨v, mem_univ _, ?_⟩))
  rw [h]; exact mem_singleton_self _

lemma claim_list_mem (r : ORec K P) (i : Fin P.h) (u v : Fin K.n) (h : v ∈ (r i u).lst) :
    (ClaimKind.list, u, (u, v)) ∈ claims r i := by
  unfold claims
  exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨u, mem_univ _, mem_image_of_mem _ h⟩))

lemma claim_wit_mem (r : ORec K P) (i : Fin P.h) (u y : Fin K.n) (h : (r i u).wit = some y) :
    (ClaimKind.wit, u, (u, y)) ∈ claims r i := by
  unfold claims
  refine mem_union_right _ (mem_biUnion.2 ⟨u, mem_univ _, ?_⟩)
  rw [h]; exact mem_singleton_self _

lemma own_of_claim (r : ORec K P) (i : Fin P.h) (c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n))
    (hc : c ∈ claims r i) (h1 : c.1 = .own) : (r i c.2.1).own = some c.2.2.1 := by
  unfold claims at hc
  simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_image] at hc
  rcases hc with (⟨v, hv⟩ | ⟨u, v, -, rfl⟩) | ⟨u, hu⟩
  · revert hv
    cases hw : (r i v).own with
    | none => simp
    | some w => intro hv; rw [mem_singleton] at hv; subst hv; exact hw
  · simp at h1
  · revert hu
    cases (r i u).wit with
    | none => simp
    | some y => intro hu; rw [mem_singleton] at hu; subst hu; simp at h1

lemma certs_of_ok {b : ExtBranch K} {r : ORec K P} {i : ℕ} {ce : Cert K.n i} {q : Fin K.n × Fin K.n}
    (h : CertOK b r i ce q) : ce ∈ certs (P := P) b i q := by
  classical
  unfold certs
  simp only [mem_filter, mem_univ, true_and]
  convert h.1

/-- Every slot of a record of `𝓡_𝔟` lies in the domains. -/
lemma mem_slots {b : ExtBranch K} {r : ORec K P} (hI : InDom b r) (hD : Direct b r) (i : Fin P.h)
    (u : Fin K.n) : r i u ∈ slots (P := P) b i (P.t i) u := by
  obtain ⟨hown, hlst, hlstc, hthr, hwit, hcpL, hcpW⟩ := hI i u
  obtain ⟨-, -, -, -, -, -, -, hD4a, -, hD5, hD5o, hD5l, hD5w, -⟩ := hD i u
  set s := r i u with hs
  have optmem : ∀ (o : Option (Fin K.n)) (R : ℕ), (∀ w, o = some w → w ∈ ball P b R u) →
      o ∈ optB (P := P) b R u := by
    intro o R ho
    unfold optB; rw [mem_insertNone]
    intro a ha; exact ho a ha
  unfold slots
  simp only [mem_biUnion, mem_image]
  refine ⟨s.sel, mem_univ _, s.own, optmem _ _ hown, s.lst, ?_, s.thr, optmem _ _ hthr, s.wit,
    optmem _ _ hwit, s.cpL, ?_, s.cpW, optmem _ _ hcpW, s.ctO, ?_, s.ctL, ?_, s.ctW, ?_, rfl⟩
  · simp only [lsets, mem_filter, mem_powerset]; exact ⟨hlst, hlstc⟩
  · simp only [fL, Fintype.mem_piFinset]
    intro v
    split_ifs with hv
    · rw [mem_insertNone]; intro a ha; exact hcpL v a ha
    · rw [mem_singleton, hD4a v, if_neg hv]
  · unfold cO
    cases ho : s.ctO with
    | none => exact none_mem_insertNone
    | some ce =>
      obtain ⟨c, hc, hc1, hc2⟩ := hD5o (by rw [ho]; rfl)
      have hw := own_of_claim r i c hc hc1
      rw [hc2] at hw
      obtain ⟨ce', hce', hok⟩ := hD5 _ (claim_own_mem r i u _ hw) rfl
      simp only [certSlot] at hce'
      rw [← hs, ho, Option.some.injEq] at hce'
      subst hce'
      rw [hw, mem_insertNone]
      intro a ha
      rw [Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact certs_of_ok hok
  · simp only [cL, Fintype.mem_piFinset]
    intro v
    split_ifs with hv
    · obtain ⟨ce', hce', hok⟩ := hD5 _ (claim_list_mem r i u v hv) rfl
      simp only [certSlot] at hce'
      rw [← hs] at hce'
      rw [hce', mem_insertNone]
      intro a ha
      rw [Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact certs_of_ok hok
    · rw [mem_singleton]
      cases h : s.ctL v with
      | none => rfl
      | some _ => exact absurd (hD5l v (by rw [h]; rfl)) hv
  · unfold cW
    cases hy : s.wit with
    | none =>
      cases h : s.ctW with
      | none => exact none_mem_insertNone
      | some _ => have := hD5w (by rw [h]; rfl); rw [hy] at this; simp at this
    | some y =>
      obtain ⟨ce', hce', hok⟩ := hD5 _ (claim_wit_mem r i u y hy) rfl
      simp only [certSlot] at hce'
      rw [← hs] at hce'
      rw [hce', mem_insertNone]
      intro a ha
      rw [Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact certs_of_ok hok

end Slots

/-! ### The number of records -/

section Records

variable {K : KeyData} {P : GParams}

/-- The level functions of level `i` with tasks `V`: slots in the domains on `V`, fixed outside. -/
noncomputable def levelSet (b : ExtBranch K) (i : ℕ) (V : Finset (Fin K.n)) :
    Finset (Fin K.n → Slot K.n i) :=
  Fintype.piFinset fun u => if u ∈ V then slots (P := P) b i (P.t i) u else {Slot.fixed K.n i}

lemma Vr_congr {r r' : ORec K P} : ∀ i : ℕ, (∀ j : Fin P.h, (j : ℕ) < i → r j = r' j) →
    Vr r i = Vr r' i
  | 0, _ => rfl
  | i + 1, h => by
    have ih := Vr_congr i fun j hj => h j (by omega)
    by_cases hi : i < P.h
    · rw [Enc8Retained.Vr_succ_eq i hi, Enc8Retained.Vr_succ_eq i hi, ih,
        h ⟨i, hi⟩ (by simp)]
    · simp [Vr, hi]

lemma two_pow_eRec (P : GParams) (i : ℕ) :
    2 * (Y P ^ (4 ^ i)) ^ (4 * P.t i + 8) = 2 ^ eRec P i := by
  unfold Y eRec
  rw [← pow_mul, ← pow_mul, ← pow_succ']
  congr 1
  ring

/-- `|𝓡_𝔟| ≤ 2^{Σ_{i<h} e_i ⌊n/P_i⌋}`. -/
theorem card_recs {b : ExtBranch K} (hb : b ∈ extBranches K P) (ht : ∀ i, 1 ≤ P.t i) :
    (recs (P := P) b).card ≤ 2 ^ (∑ i ∈ range P.h, eRec P i * nP K P i) := by
  classical
  let T : (i : Fin P.h) → ORec K P → Finset (Fin K.n → Slot K.n i) := fun i f =>
    if (Vr f i).card ≤ nP K P i then levelSet (P := P) b i (Vr f i) else ∅
  have h := card_le_prod (recs (P := P) b) T (fun i => 2 ^ (eRec P i * nP K P i)) ?_ ?_ ?_
  · refine h.trans (le_of_eq ?_)
    rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => eRec P i * nP K P i)]
  · intro i f f' hff
    have : Vr f i = Vr f' i := Vr_congr i fun j hj => hff j hj
    simp only [T, this]
  · intro i f
    simp only [T]
    split_ifs with hV
    · unfold levelSet
      refine (card_pi_ite _ _ _ _ fun u _ => card_slots hb i (P.t i) u).trans ?_
      rw [two_pow_eRec, pow_mul]
      exact Nat.pow_le_pow_right (Nat.one_le_two_pow) hV
    · simp
  · intro f hf i
    simp only [recs, mem_filter, mem_univ, true_and] at hf
    obtain ⟨hI, hD, -⟩ := hf
    simp only [T, Enc8Retained.card_Vr_le hD ht i, ite_true]
    unfold levelSet
    rw [Fintype.mem_piFinset]
    intro u
    split_ifs with hu
    · exact mem_slots hI hD i u
    · rw [mem_singleton]; exact Enc8Retained.slot_fixed hD i u hu

lemma three_pow_le (V : ℕ) : 3 ^ V ≤ 2 ^ ⌈(V : ℝ) * Real.logb 2 3⌉₊ := by
  have h3 : (3 : ℝ) ^ V ≤ (2 : ℝ) ^ (⌈(V : ℝ) * Real.logb 2 3⌉₊ : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast 2]
    calc (3 : ℝ) ^ (V : ℝ) = ((2 : ℝ) ^ (Real.logb 2 3)) ^ (V : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
      _ = (2 : ℝ) ^ (Real.logb 2 3 * V) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [mul_comm]; exact Nat.le_ceil _)
  exact_mod_cast h3

lemma pow_le_two_pow_clog (a m : ℕ) : a ^ m ≤ 2 ^ (m * Nat.clog 2 a) := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) a) m

/-- The last bound of the second conjunct of `LocalityM`. -/
theorem recs_bound {K : KeyData} {P : GParams} {b : ExtBranch K} (hb : b ∈ extBranches K P)
    (ht : ∀ i, 1 ≤ P.t i) :
    (recs (P := P) b).card * (2 * K.D) ^ (mRet K P + K.r') * (K.D + 1) ^ (2 * K.n) *
      3 ^ Vmax K P ≤ 2 ^ Hrec K P := by
  unfold Hrec
  rw [show ∀ a b c d : ℕ, 2 ^ (a + b + c + d) = 2 ^ a * 2 ^ b * 2 ^ c * 2 ^ d by
    intro a b c d; simp only [pow_add]]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (card_recs hb ht) ?_) ?_)
    (three_pow_le _)
  · exact pow_le_two_pow_clog _ _
  · exact pow_le_two_pow_clog _ _

end Records

/-- **enc:locality** (`LocalityM`). -/
theorem localityM : LocalityM := by
  refine ⟨Enc8LocalityParts.locality_part1, ?_, Enc8Numbers.locality_numbers⟩
  intro x C _ b hb r hr
  exact ⟨Enc8LocalityParts.nV_le x C hr, Enc8LocalityParts.M1_le x C hr,
    Enc8LocalityParts.Vpot_card_le x C hb,
    recs_bound hb (fun i => Enc8Retained.tStd_pos i)⟩

end Enc8RecCount

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8RecCount.localityM
