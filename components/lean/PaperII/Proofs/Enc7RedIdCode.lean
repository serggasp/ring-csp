/-
Paper II, Appendix A, proof of `enc:reduction-fixed`: the description words `RedF.codeD` are
injective on the descriptions that the reduction outputs (`RedF.DescOK`), so the decoder
`RedF.decF` returns the instance `RedF.build d` of every such description (`redF_decode`).
-/
import PaperII.Spec.Batch7

namespace PaperII.Batch7.Proofs.RedIdCode

open PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
  PaperII.Batch7.RedF

open Classical

/-! ### Cancelling concatenations -/

lemma flat_forall₂ {α α' β : Type*} (g : α → List β) (g' : α' → List β) (P : α → Prop)
    (P' : α' → Prop) (R : α → α' → Prop)
    (h : ∀ a b (t t' : List β), P a → P' b → g a ++ t = g' b ++ t' → R a b ∧ t = t') :
    ∀ (l : List α) (l' : List α') (t t' : List β), (∀ a ∈ l, P a) → (∀ b ∈ l', P' b) →
      l.length = l'.length → l.flatMap g ++ t = l'.flatMap g' ++ t' →
      List.Forall₂ R l l' ∧ t = t'
  | [], [], t, t', _, _, _, e => by simpa using e
  | a :: l, b :: l', t, t', hP, hP', hl, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨hr, e'⟩ := h a b _ _ (hP a (by simp)) (hP' b (by simp)) e
    obtain ⟨hf, ht⟩ := flat_forall₂ g g' P P' R h l l' t t' (fun a ha => hP a (by simp [ha]))
      (fun b hb => hP' b (by simp [hb])) (by simpa using hl) e'
    exact ⟨List.Forall₂.cons hr hf, ht⟩
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl

/-- `flat_forall₂` for encodings of a fixed length. -/
lemma flat_fixed {α α' β : Type*} (g : α → List β) (g' : α' → List β) (m : ℕ)
    (hg : ∀ a, (g a).length = m) (hg' : ∀ b, (g' b).length = m)
    (l : List α) (l' : List α') (t t' : List β) (hl : l.length = l'.length)
    (e : l.flatMap g ++ t = l'.flatMap g' ++ t') :
    List.Forall₂ (fun a b => g a = g' b) l l' ∧ t = t' :=
  flat_forall₂ g g' (fun _ => True) (fun _ => True) _ (fun a b t t' _ _ e =>
    List.append_inj e (by rw [hg, hg'])) l l' t t' (by simp) (by simp) hl e

lemma flat_same {α β : Type*} (g g' : α → List β) (m : ℕ)
    (hg : ∀ a, (g a).length = m) (hg' : ∀ b, (g' b).length = m)
    (l : List α) (t t' : List β) (e : l.flatMap g ++ t = l.flatMap g' ++ t') :
    (∀ a ∈ l, g a = g' a) ∧ t = t' := by
  obtain ⟨h, ht⟩ := flat_fixed g g' m hg hg' l l t t' rfl e
  exact ⟨List.forall₂_same.1 h, ht⟩

lemma flat_same' {α β : Type*} (g g' : α → List β) (m : ℕ)
    (hg : ∀ a, (g a).length = m) (hg' : ∀ b, (g' b).length = m)
    (l : List α) (e : l.flatMap g = l.flatMap g') : ∀ a ∈ l, g a = g' a :=
  (flat_same g g' m hg hg' l [] [] (by simpa using e)).1

/-! ### The gamma code -/

lemma natBits_succ (m v : ℕ) : natBits (m + 1) v = Nat.testBit v m :: natBits m v := by
  unfold natBits
  rw [List.ofFn_succ]
  simp only [Fin.val_zero, Fin.val_succ, List.cons.injEq]
  refine ⟨by simp, ?_⟩
  congr 1
  funext i
  congr 1
  omega

lemma rep_cancel : ∀ (p p' : ℕ) (u u' : List Bool),
    List.replicate p false ++ true :: u = List.replicate p' false ++ true :: u' → p = p' ∧ u = u'
  | 0, 0, u, u', e => by simpa using e
  | p + 1, 0, _, _, e => by simp [List.replicate_succ] at e
  | 0, p' + 1, _, _, e => by simp [List.replicate_succ] at e
  | p + 1, p' + 1, u, u', e => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at e
    obtain ⟨h1, h2⟩ := rep_cancel p p' u u' e
    exact ⟨by rw [h1], h2⟩

lemma gamma_eq (q : ℕ) : ∃ m, gamma q = List.replicate m false ++ true :: natBits m (q + 1) ∧
    q + 1 < 2 ^ (m + 1) ∧ Nat.testBit (q + 1) m = true := by
  have hs : 0 < Nat.size (q + 1) := Nat.size_pos.2 (by omega)
  obtain ⟨m, hm⟩ : ∃ m, Nat.size (q + 1) = m + 1 := ⟨Nat.size (q + 1) - 1, by omega⟩
  have h2 : 2 ^ m ≤ q + 1 := Nat.lt_size.1 (by omega)
  have h3 : q + 1 < 2 ^ (m + 1) := by rw [← hm]; exact Nat.lt_size_self _
  have htop : Nat.testBit (q + 1) m = true := by
    obtain ⟨r, hr⟩ : ∃ r, q + 1 = 2 ^ m + r := ⟨_, (Nat.add_sub_of_le h2).symm⟩
    rw [hr, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt]
    · rfl
    · rw [pow_succ] at h3; omega
  refine ⟨m, ?_, h3, htop⟩
  unfold gamma
  rw [hm, natBits_succ, htop]
  simp

lemma natBits_eq_testBit {m v v' : ℕ} (h : natBits m v = natBits m v') {i : ℕ} (hi : i < m) :
    Nat.testBit v i = Nat.testBit v' i := by
  unfold natBits at h
  have := congrFun (List.ofFn_injective h) ⟨m - 1 - i, by omega⟩
  simp only at this
  have e : m - 1 - (m - 1 - i) = i := by omega
  rwa [e] at this

lemma gamma_cancel (a b : ℕ) (t t' : Word) (e : gamma a ++ t = gamma b ++ t') :
    a = b ∧ t = t' := by
  obtain ⟨m, hm, ha, hta⟩ := gamma_eq a
  obtain ⟨m', hm', hb, htb⟩ := gamma_eq b
  rw [hm, hm'] at e
  simp only [List.append_assoc, List.cons_append] at e
  obtain ⟨rfl, e2⟩ := rep_cancel _ _ _ _ e
  obtain ⟨e3, rfl⟩ := List.append_inj e2 (by simp [natBits])
  refine ⟨?_, rfl⟩
  have : a + 1 = b + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rcases lt_trichotomy i m with h | rfl | h
    · exact natBits_eq_testBit e3 h
    · rw [hta, htb]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) h)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) h))]
  omega

lemma listCode_cancel (l l' : List ℕ) (t t' : Word) (e : listCode l ++ t = listCode l' ++ t') :
    l = l' ∧ t = t' := by
  unfold listCode at e
  simp only [List.append_assoc] at e
  obtain ⟨hl, e⟩ := gamma_cancel _ _ _ _ e
  obtain ⟨h, ht⟩ := flat_forall₂ gamma gamma (fun _ => True) (fun _ => True) Eq
    (fun a b t t' _ _ e => gamma_cancel a b t t' e) l l' t t' (by simp) (by simp) hl e
  exact ⟨List.forall₂_eq_eq_eq ▸ h, ht⟩

/-! ### The serialisations are injective -/

lemma zig_inj {a b : ℤ} (h : zig a = zig b) : a = b := by
  unfold zig at h
  split_ifs at h <;> omega

lemma serQ_inj {q q' : ℚ} (h : serQ q = serQ q') : q = q' := by
  simp only [serQ, List.cons.injEq, and_true] at h
  exact Rat.ext (zig_inj h.1) h.2

lemma sort_inj {n : ℕ} {s s' : Finset (Fin n)}
    (h : (s.sort (· ≤ ·)).map Fin.val = (s'.sort (· ≤ ·)).map Fin.val) : s = s' := by
  have h' := List.map_injective_iff.2 Fin.val_injective h
  rw [← Finset.sort_toFinset s (· ≤ ·), ← Finset.sort_toFinset s' (· ≤ ·), h']

/-- The serialisation of a further constraint (as in `serX`). -/
noncomputable def gF {n : ℕ} (lo hi : Fin n → ℕ) (c : OrderConstraint n ℚ) : List ℕ :=
  c.scope.card :: ((c.scope.sort (· ≤ ·)).map Fin.val ++
    (scopeBox c.scope lo hi).toList.flatMap fun a => serQ (c.f a))

lemma serQ_len (q : ℚ) : (serQ q).length = 2 := rfl

lemma gF_cancel {n : ℕ} (lo hi : Fin n → ℕ) (c c' : OrderConstraint n ℚ) (t t' : List ℕ)
    (hc : ∀ a, ¬ Realised c.scope lo hi a → c.f a = 0)
    (hc' : ∀ a, ¬ Realised c'.scope lo hi a → c'.f a = 0)
    (e : gF lo hi c ++ t = gF lo hi c' ++ t') : c = c' ∧ t = t' := by
  obtain ⟨s, f, inv⟩ := c
  obtain ⟨s', f', inv'⟩ := c'
  dsimp only at hc hc'
  simp only [gF, List.cons_append, List.nil_append, List.append_assoc,
    List.cons.injEq] at e
  obtain ⟨hcard, e⟩ := e
  obtain ⟨hs, e⟩ := List.append_inj e (by simp [hcard])
  have := sort_inj hs
  subst this
  obtain ⟨hf, ht⟩ := flat_same _ _ 2 (fun _ => rfl) (fun _ => rfl) _ _ _ e
  refine ⟨?_, ht⟩
  have hbox : ∀ a ∈ scopeBox s lo hi, f a = f' a := fun a ha =>
    serQ_inj (hf a (Finset.mem_toList.2 ha))
  have : f = f' := by
    funext a
    by_cases hr : Realised s lo hi a
    · obtain ⟨a', ha', hsame⟩ := hr
      rw [inv a a' hsame, inv' a a' hsame, hbox a' ha']
    · rw [hc a hr, hc' a hr]
  subst this
  rfl

lemma cmp_cancel {n : ℕ} (c c' : Comparison n)
    (h : [(c.x : ℕ), (c.x' : ℕ), if c.strict then 1 else 0] =
      [(c'.x : ℕ), (c'.x' : ℕ), if c'.strict then 1 else 0]) : c = c' := by
  obtain ⟨a, b, s⟩ := c
  obtain ⟨a', b', s'⟩ := c'
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : a = a' := Fin.ext h1
  have e2 : b = b' := Fin.ext h2
  subst e1 e2
  cases s <;> cases s' <;> simp_all

/-- **`serX` is injective on canonical inputs.** -/
theorem serX_inj {x x' : RedInput} (hc : x.I0.Canonical) (hc' : x'.I0.Canonical)
    (e : serX x = serX x') : x = x' := by
  obtain ⟨⟨n0, lo, hi, cmp, fur⟩, U, μ⟩ := x
  obtain ⟨⟨n0', lo', hi', cmp', fur'⟩, U', μ''⟩ := x'
  simp only [serX, OrderInst.m0, OrderInst.r, List.append_assoc, List.singleton_append,
    List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨hlo, e⟩ := List.append_inj e (by simp)
  have := List.ofFn_injective hlo; subst this
  obtain ⟨hhi, e⟩ := List.append_inj e (by simp)
  have := List.ofFn_injective hhi; subst this
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨hm, e⟩ := e
  obtain ⟨hcmp, e⟩ := flat_fixed _ _ 3 (fun _ => rfl) (fun _ => rfl) cmp cmp' _ _ hm e
  have : cmp = cmp' := by
    have := hcmp.imp (fun a b h => cmp_cancel a b h)
    exact List.forall₂_eq_eq_eq ▸ this
  subst this
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨hr, e⟩ := e
  obtain ⟨hfur, e⟩ := flat_forall₂ (gF lo hi) (gF lo hi)
    (fun c => ∀ a, ¬ Realised c.scope lo hi a → c.f a = 0)
    (fun c => ∀ a, ¬ Realised c.scope lo hi a → c.f a = 0) Eq
    (fun a b t t' ha hb e => gF_cancel lo hi a b t t' ha hb e) fur fur' _ _
    (fun c hc0 => hc c hc0) (fun c hc0 => hc' c hc0) hr e
  have : fur = fur' := List.forall₂_eq_eq_eq ▸ hfur
  subst this
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨hU, e⟩ := e
  obtain ⟨hU', e⟩ := List.append_inj e (by simp [hU])
  have := sort_inj hU'; subst this
  have : μ = μ'' := by simpa using e
  subst this
  rfl

/-! ### Candidates -/

/-- The normal form of a listed candidate (`toCand`, `normC`). -/
def NormC {nn : ℕ} (D : ℕ) (X : Expo.Cand nn) : Prop :=
  (∀ h, h ∉ X.hosts → X.hmass h = 0 ∧ X.exposed h = false) ∧
    ∀ t j, ¬ (t ∈ X.terms ∧ 1 ≤ j ∧ j ≤ D) → X.status t j = .none

lemma normC_of_mem {x : RedInput} {C : ℕ} {X : Expo.Cand (nV x)} (hX : X ∈ candSet x C) :
    NormC (D x C) X := by
  simp only [candSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hX
  obtain ⟨⟨r, rfl⟩, -⟩ := hX
  refine ⟨fun h hh => ?_, fun t j htj => ?_⟩
  · simp only [toCand] at hh ⊢
    simp [hh]
  · simp only [toCand]
    rw [dif_neg]
    exact htj

lemma stNum_inj {s s' : Expo.Status} (h : stNum s = stNum s') : s = s' := by
  rcases s with _ | b | _ <;> rcases s' with _ | b' | _ <;> (try cases b) <;> (try cases b') <;>
    simp_all [stNum]

/-- **`serCand` is injective on normalised candidates.** -/
theorem serCand_inj {nn D : ℕ} {X X' : Expo.Cand nn} (hX : NormC D X) (hX' : NormC D X')
    (e : serCand D X = serCand D X') : X = X' := by
  unfold serCand at e
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
    List.cons.injEq] at e
  obtain ⟨hh, e⟩ := e
  obtain ⟨hhost, e⟩ := flat_fixed _ _ 3 (fun _ => rfl) (fun _ => rfl) _ _ _ _
    (by simp [hh]) e
  have hhosts : X.hosts = X'.hosts := by
    apply sort_inj
    have h1 : List.Forall₂ (fun a b : Fin nn => (a : ℕ) = (b : ℕ)) (X.hosts.sort (· ≤ ·))
        (X'.hosts.sort (· ≤ ·)) := hhost.imp fun a b h => by
      simp only [List.cons.injEq] at h; exact h.1
    have h2 : List.Forall₂ (· = ·) ((X.hosts.sort (· ≤ ·)).map Fin.val)
        ((X'.hosts.sort (· ≤ ·)).map Fin.val) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact h1
    exact List.forall₂_eq_eq_eq ▸ h2
  have hpt : ∀ h ∈ X.hosts, X.hmass h = X'.hmass h ∧ X.exposed h = X'.exposed h := by
    intro h hmem
    rw [hhosts] at hhost
    have := List.forall₂_same.1 hhost h ((Finset.mem_sort _).2 (hhosts ▸ hmem))
    simp only [List.cons.injEq, true_and, and_true] at this
    refine ⟨this.1, ?_⟩
    have h2 : (if X.exposed h then 1 else 0 : ℕ) = if X'.exposed h then 1 else 0 := this.2
    revert h2
    cases X.exposed h <;> cases X'.exposed h <;> simp
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨hc, e⟩ := e
  obtain ⟨hcut, e⟩ := flat_fixed _ _ 6 (fun _ => rfl) (fun _ => rfl) _ _ _ _
    (by simp [hc]) e
  have hcuts : X.cuts = X'.cuts := by
    have : X.cuts.toList = X'.cuts.toList := by
      have := hcut.imp (fun a b h => show a = b by
        obtain ⟨p, u, v, hu, hv⟩ := a
        obtain ⟨q, u', v', hu', hv'⟩ := b
        simp only [List.cons.injEq, and_true] at h
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
        have e3 := Fin.ext h3; have e4 := Fin.ext h4; have e5 := Fin.ext h5; have e6 := Fin.ext h6
        have hp : p = q := Prod.ext h1 h2
        subst e3 e4 e5 e6 hp
        rfl)
      exact List.forall₂_eq_eq_eq ▸ this
    rw [← Finset.toList_toFinset X.cuts, ← Finset.toList_toFinset X'.cuts, this]
  simp only [List.cons_append, List.cons.injEq] at e
  obtain ⟨hcp, e⟩ := e
  obtain ⟨hcomp, e⟩ := flat_fixed _ _ 5 (fun _ => rfl) (fun _ => rfl) _ _ _ _
    (by simp [hcp]) e
  have hcomps : X.comps = X'.comps := by
    have : X.comps.toList = X'.comps.toList := by
      have := hcomp.imp (fun a b h => show a = b by
        obtain ⟨ho, u, v, p⟩ := a
        obtain ⟨ho', u', v', q⟩ := b
        simp only [List.cons.injEq, and_true] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        have e1 := Fin.ext h1; have e2 := Fin.ext h2; have e3 := Fin.ext h3
        have hp : p = q := Prod.ext h4 h5
        subst e1 e2 e3 hp
        rfl)
      exact List.forall₂_eq_eq_eq ▸ this
    rw [← Finset.toList_toFinset X.comps, ← Finset.toList_toFinset X'.comps, this]
  have hterms : X.terms = X'.terms := by
    unfold Expo.Cand.terms; rw [hcuts]
  rw [hterms] at e
  have hst := flat_same' _ _ D (fun _ => by simp) (fun _ => by simp) _ e
  obtain ⟨hosts, hm, ex, cuts, comps, st⟩ := X
  obtain ⟨hosts', hm', ex', cuts', comps', st'⟩ := X'
  simp only at hhosts hcuts hcomps hpt hst hterms
  subst hhosts hcuts hcomps
  have e1 : hm = hm' := by
    funext h
    by_cases hmem : h ∈ hosts
    · exact (hpt h hmem).1
    · exact (hX.1 h hmem).1.trans (hX'.1 h hmem).1.symm
  have e2 : ex = ex' := by
    funext h
    by_cases hmem : h ∈ hosts
    · exact (hpt h hmem).2
    · exact (hX.1 h hmem).2.trans (hX'.1 h hmem).2.symm
  have e3 : st = st' := by
    funext t j
    by_cases htj : t ∈ Expo.Cand.terms ⟨hosts, hm', ex', cuts, comps, st'⟩ ∧ 1 ≤ j ∧ j ≤ D
    · have := hst t (Finset.mem_sort _ |>.2 htj.1)
      have hj : j ∈ List.range' 1 D := List.mem_range'_1.2 ⟨htj.2.1, by omega⟩
      have := List.map_inj_left.1 this j hj
      exact stNum_inj this
    · exact (hX.2 t j htj).trans (hX'.2 t j htj).symm
  subst e1 e2 e3
  rfl

/-- **`serOuter` is injective.** -/
theorem serOuter_inj {x : RedInput} {C : ℕ} {X : Expo.Cand (nV x)}
    {o o' : (Lsys x C X).OuterData} (e : serOuter x C X o = serOuter x C X o') : o = o' := by
  unfold serOuter at e
  obtain ⟨hsub, e⟩ := flat_same _ _ 4 (fun _ => by simp) (fun _ => by simp) _ _ _ e
  have hcl := flat_same' _ _ 2 (fun _ => rfl) (fun _ => rfl) _ e
  obtain ⟨s, c, l⟩ := o
  obtain ⟨s', c', l'⟩ := o'
  have e1 : s = s' := by
    funext g i
    have := List.map_inj_left.1 (hsub g (List.mem_finRange g)) i (List.mem_finRange i)
    exact zig_inj this
  have e2 : c = c' ∧ l = l' := by
    constructor <;> funext γ <;>
    · have := hcl γ (Finset.mem_toList.2 (Finset.mem_univ γ))
      simp only [List.cons.injEq, and_true] at this
      first | exact this.1 | exact this.2
  obtain ⟨rfl, rfl⟩ := e2
  subst e1
  rfl

/-! ### Descriptions -/

/-- **`codeD` is injective on the descriptions that the reduction outputs.** -/
theorem codeD_inj {B C : ℕ} {d d' : Desc C} (hd : DescOK B C d) (hd' : DescOK B C d')
    (e : codeD d = codeD d') : d = d' := by
  cases d with
  | small x =>
    cases d' with
    | small x' =>
      simp only [codeD] at e
      obtain ⟨-, e⟩ := gamma_cancel _ _ _ _ e
      have := (listCode_cancel _ _ [] [] (by simpa using e)).1
      rw [serX_inj hd hd' this]
    | empty k => simp only [codeD] at e; exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
    | inst x' o' =>
      simp only [codeD, List.append_assoc] at e
      exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
  | empty k =>
    cases d' with
    | small x' => simp only [codeD] at e; exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
    | empty k' =>
      simp only [codeD] at e
      obtain ⟨-, e⟩ := gamma_cancel _ _ _ _ e
      have := (gamma_cancel k k' [] [] (by simpa using e)).1
      rw [this]
    | inst x' o' =>
      simp only [codeD, List.append_assoc] at e
      exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
  | inst x o =>
    cases d' with
    | small x' =>
      simp only [codeD, List.append_assoc] at e
      exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
    | empty k' =>
      simp only [codeD, List.append_assoc] at e
      exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
    | inst x' o' =>
      simp only [codeD, List.append_assoc] at e
      obtain ⟨-, e⟩ := gamma_cancel _ _ _ _ e
      obtain ⟨hx, e⟩ := listCode_cancel _ _ _ _ e
      have := serX_inj hd.1 hd'.1 hx
      subst this
      obtain ⟨hX, e⟩ := listCode_cancel _ _ _ _ e
      have e' := (listCode_cancel _ _ [] [] (by simpa using e)).1
      obtain ⟨X, od⟩ := o
      obtain ⟨X', od'⟩ := o'
      have hm := Finset.mem_sigma.1 hd.2
      have hm' := Finset.mem_sigma.1 hd'.2
      have := serCand_inj (normC_of_mem hm.1) (normC_of_mem hm'.1) hX
      subst this
      have h := serOuter_inj (x := x) (C := C) (X := X) (o := od) (o' := od') e'
      rw [h]

/-- **The decoder decodes**: for every description output by the reduction, `decF` applied to its
word is its instance. -/
theorem redF_decode (B C : ℕ) (d : Desc C) (hd : DescOK B C d) : decF B C (codeD d) = build d := by
  unfold decF
  have h : ∃ d' : Desc C, DescOK B C d' ∧ codeD d' = codeD d := ⟨d, hd, rfl⟩
  rw [dif_pos h]
  rw [codeD_inj h.choose_spec.1 hd h.choose_spec.2]

end PaperII.Batch7.Proofs.RedIdCode

#print axioms PaperII.Batch7.Proofs.RedIdCode.redF_decode
