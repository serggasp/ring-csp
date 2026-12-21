module

public import RingCSP.Rcsp.GenDefs

@[expose] public section

namespace RingCSP.Rcsp.RT

open RingCSPSpec

/-! ### Lists of constraints containing a variable -/

private lemma rtz_mem_cons {S : Shape} {x : Fin S.n} {c : Fin S.m} :
    c ∈ cons S x ↔ x ∈ S.scope c := by
  simp [cons, List.mem_filter, List.mem_finRange]

private lemma rtz_nodup {S : Shape} (x : Fin S.n) : (cons S x).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange _)

private lemma rtz_zip_ne_aux {α : Type} : ∀ (a : α) (t : List α), (a :: t).Nodup →
    ∀ p ∈ List.zip (a :: t) t, p.1 ≠ p.2 := by
  intro a t
  induction t generalizing a with
  | nil => intro _ p hp; simp at hp
  | cons c t ih =>
    intro hnd p hp
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact fun h => (List.nodup_cons.1 hnd).1 (List.mem_cons.2 (Or.inl h))
    · exact ih c (List.nodup_cons.1 hnd).2 p hp

private lemma rtz_zip_ne {α : Type} (l : List α) (hl : l.Nodup) :
    ∀ p ∈ List.zip l l.tail, p.1 ≠ p.2 := by
  cases l with
  | nil => intro p hp; simp at hp
  | cons a t => exact rtz_zip_ne_aux a t hl

private lemma rtz_chain_eq {α β : Type} (f : α → β) :
    ∀ (a : α) (l : List α), (∀ p ∈ List.zip (a :: l) l, f p.1 = f p.2) →
      ∀ b ∈ a :: l, f b = f a := by
  intro a l
  induction l generalizing a with
  | nil => intro _ b hb; simp at hb; simp [hb]
  | cons c t ih =>
    intro h b hb
    have h1 : f a = f c := h (a, c) (by simp)
    have h2 : ∀ p ∈ List.zip (c :: t) t, f p.1 = f p.2 := fun p hp =>
      h p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
    rcases List.mem_cons.1 hb with rfl | hb
    · rfl
    · rw [ih c h2 b hb, h1]

private lemma rtz_list_all_eq {α β : Type} (f : α → β) (l : List α)
    (h : ∀ p ∈ List.zip l l.tail, f p.1 = f p.2) : ∀ b ∈ l, ∀ d ∈ l, f b = f d := by
  cases l with
  | nil => intro b hb; simp at hb
  | cons a t =>
    have h' : ∀ p ∈ List.zip (a :: t) t, f p.1 = f p.2 := h
    intro b hb d hd
    rw [rtz_chain_eq f a t h' b hb, rtz_chain_eq f a t h' d hd]

private lemma rtz_linked_mem {S : Shape} {e : Sym2 (Fin S.m)} {x : Fin S.n}
    (h : Linked S e x) {c : Fin S.m} (hc : c ∈ e) : x ∈ S.scope c := by
  unfold Linked at h
  obtain ⟨⟨p1, p2⟩, hp, hpe⟩ := h
  have hp' : (p1, p2) ∈ List.zip (cons S x) (cons S x).tail := hp
  have h1 : p1 ∈ cons S x := (List.of_mem_zip hp').1
  have h2 : p2 ∈ cons S x := List.mem_of_mem_tail (List.of_mem_zip hp').2
  have hc' : c ∈ (s(p1, p2) : Sym2 (Fin S.m)) := by
    subst hpe
    exact hc
  rcases Sym2.mem_iff.1 hc' with rfl | rfl
  · exact rtz_mem_cons.1 h1
  · exact rtz_mem_cons.1 h2

private lemma rtz_linked_of_pair {S : Shape} {p1 p2 : Fin S.m} {x : Fin S.n}
    (hp : (p1, p2) ∈ List.zip (cons S x) (cons S x).tail) : Linked S s(p1, p2) x := by
  unfold Linked
  exact ⟨(p1, p2), hp, rfl⟩

private lemma rtz_dec : ∀ {S : Shape} (e : Sym2 (Fin S.m)), ¬ e.IsDiag →
    ∃ c b : Fin S.m, c ≠ b ∧ e = s(c, b) :=
  fun {S} => Sym2.ind (fun a b he => ⟨a, b, fun h => he (Sym2.mk_isDiag_iff.2 h), rfl⟩)

/-! ### Consistency of a function on the edges with the local assignments -/

/-- `z` is consistent with the local assignment `y` at constraint `c`: every copy of a
variable of `c` on an edge at `c` carries the value of `y`. -/
abbrev RTOk {S : Shape} (z : (rtGI S).Asg) (c : Fin S.m) (y : S.Assign (S.scope c)) : Prop :=
  ∀ (b : {b : Fin S.m // b ≠ c}) (x : {x : Fin S.n // Linked S s(c, b.1) x}) (hx : x.1 ∈ S.scope c),
    (rtGI S).nbr z c b x = y ⟨x.1, hx⟩

/-- A family of local assignments agrees on every variable. -/
abbrev RTAgree {S : Shape} (Y : (c : Fin S.m) → S.Assign (S.scope c)) : Prop :=
  ∀ (c c' : Fin S.m) (x : Fin S.n) (hc : x ∈ S.scope c) (hc' : x ∈ S.scope c'),
    Y c ⟨x, hc⟩ = Y c' ⟨x, hc'⟩

/-- The value of `Y` on the variable `x`, read at `d` (none if `x` is not in the scope). -/
private def rtzV {S : Shape} (x : Fin S.n) (Y : (c : Fin S.m) → S.Assign (S.scope c))
    (d : Fin S.m) : Option (Fin (S.dom x)) :=
  if hd : x ∈ S.scope d then some (Y d ⟨x, hd⟩) else none

private lemma rtz_V_eq {S : Shape} (Y : (c : Fin S.m) → S.Assign (S.scope c)) {x : Fin S.n}
    {d : Fin S.m} (hd : x ∈ S.scope d) : rtzV x Y d = some (Y d ⟨x, hd⟩) := by
  unfold rtzV
  rw [dif_pos hd]

/-- Transport of the value of `z` along an equality of edges. -/
private lemma rtz_transport {S : Shape} (z : (rtGI S).Asg) {e : (rtGI S).Edge} {d d' : Fin S.m}
    (hne : d ≠ d') (he : e.1 = s(d, d')) (x : {x : Fin S.n // Linked S e.1 x})
    (hL : Linked S s(d, d') x.1) :
    z e x = z ⟨s(d, d'), fun h => hne (Sym2.mk_isDiag_iff.1 h)⟩ ⟨x.1, hL⟩ := by
  obtain ⟨e, he0⟩ := e
  dsimp only at he
  subst he
  rfl

/-- Two consistent constraints sharing a variable `x` see the same value. -/
private lemma rtz_pair {S : Shape} (z : (rtGI S).Asg) (Y : (c : Fin S.m) → S.Assign (S.scope c))
    (h : ∀ c, RTOk z c (Y c)) {d d' : Fin S.m} (hne : d ≠ d') {x : Fin S.n}
    (hL : Linked S s(d, d') x) (hd : x ∈ S.scope d) (hd' : x ∈ S.scope d') :
    Y d ⟨x, hd⟩ = Y d' ⟨x, hd'⟩ := by
  have hL' : Linked S s(d', d) x := by
    rw [Sym2.eq_swap]
    exact hL
  have e1 : (rtGI S).nbr z d ⟨d', hne.symm⟩ ⟨x, hL⟩ = Y d ⟨x, hd⟩ :=
    h d ⟨d', hne.symm⟩ ⟨x, hL⟩ hd
  have e2 : (rtGI S).nbr z d' ⟨d, hne⟩ ⟨x, hL'⟩ = Y d' ⟨x, hd'⟩ :=
    h d' ⟨d, hne⟩ ⟨x, hL'⟩ hd'
  have hn : ¬ (s(d, d') : Sym2 (Fin S.m)).IsDiag := fun h => hne (Sym2.mk_isDiag_iff.1 h)
  have e3 := rtz_transport z (e := ⟨s(d, d'), hn⟩) hne.symm Sym2.eq_swap ⟨x, hL⟩ hL'
  exact e1.symm.trans (e3.trans e2)

private lemma rtz_agree_of_ok {S : Shape} (z : (rtGI S).Asg)
    (Y : (c : Fin S.m) → S.Assign (S.scope c)) (h : ∀ c, RTOk z c (Y c)) : RTAgree Y := by
  intro c c' x hc hc'
  have hlink : ∀ p ∈ List.zip (cons S x) (cons S x).tail, rtzV x Y p.1 = rtzV x Y p.2 := by
    rintro ⟨p1, p2⟩ hp
    have hp1 : p1 ∈ cons S x := (List.of_mem_zip hp).1
    have hp2 : p2 ∈ cons S x := List.mem_of_mem_tail (List.of_mem_zip hp).2
    have hne : p1 ≠ p2 := rtz_zip_ne (cons S x) (rtz_nodup x) (p1, p2) hp
    show rtzV x Y p1 = rtzV x Y p2
    rw [rtz_V_eq Y (rtz_mem_cons.1 hp1), rtz_V_eq Y (rtz_mem_cons.1 hp2),
      rtz_pair z Y h hne (rtz_linked_of_pair hp) (rtz_mem_cons.1 hp1) (rtz_mem_cons.1 hp2)]
  have hall := rtz_list_all_eq (rtzV x Y) (cons S x) hlink c (rtz_mem_cons.2 hc) c'
    (rtz_mem_cons.2 hc')
  rw [rtz_V_eq Y hc, rtz_V_eq Y hc'] at hall
  exact Option.some.inj hall

/-- An agreeing family determines exactly one consistent edge function. -/
private lemma rtz_exists_unique {S : Shape} (Y : (c : Fin S.m) → S.Assign (S.scope c))
    (hA : RTAgree Y) : ∃ w : (rtGI S).Asg, ∀ z : (rtGI S).Asg, (∀ c, RTOk z c (Y c)) ↔ z = w := by
  choose cc bb hcb hdec using fun e : {e : Sym2 (Fin S.m) // ¬ e.IsDiag} => rtz_dec e.1 e.2
  have hmem : ∀ e : {e : Sym2 (Fin S.m) // ¬ e.IsDiag}, cc e ∈ e.1 := fun e => by
    rw [hdec e]
    exact Sym2.mem_mk_left _ _
  refine ⟨fun e x => Y (cc e) ⟨x.1, rtz_linked_mem x.2 (hmem e)⟩,
    fun z => ⟨fun h => ?_, fun hz => ?_⟩⟩
  · funext e x
    show z e x = Y (cc e) ⟨x.1, rtz_linked_mem x.2 (hmem e)⟩
    have hL : Linked S s(cc e, bb e) x.1 := by
      rw [← hdec e]
      exact x.2
    rw [rtz_transport z (hcb e) (hdec e) x hL]
    exact h (cc e) ⟨bb e, (hcb e).symm⟩ ⟨x.1, hL⟩ (rtz_linked_mem x.2 (hmem e))
  · subst hz
    intro c
    intro b x hx
    exact hA _ _ _ _ _

/-- The sum over edge functions of the consistency indicator. -/
private lemma rtz_fiber {S : Shape} {R : Type} [CommRing R]
    (Y : (c : Fin S.m) → S.Assign (S.scope c)) (g : R) :
    ∑ z : (rtGI S).Asg, (if (∀ a, RTOk z a (Y a)) then g else 0) =
      if RTAgree Y then g else 0 := by
  by_cases hA : RTAgree Y
  · obtain ⟨w, hw⟩ := rtz_exists_unique Y hA
    rw [if_pos hA, Finset.sum_eq_single w]
    · rw [if_pos ((hw w).2 rfl)]
    · intro z _ hz
      rw [if_neg (fun h => hz ((hw z).1 h))]
    · intro h
      exact absurd (Finset.mem_univ w) h
  · rw [if_neg hA]
    apply Finset.sum_eq_zero
    intro z _
    rw [if_neg (fun h => hA (rtz_agree_of_ok z Y h))]

theorem Z_rtGI (S : Shape) (hcov : ∀ x, ∃ c, x ∈ S.scope c) :
    OVal.Eq (rtGI S).Z (specZ S) := by
  intro R inst env
  show (∑ z : (rtGI S).Asg, ∏ a : Fin S.m, (rtGI S).F a ((rtGI S).nbr z a) R env) =
    ∑ φ : S.FullAssign, ∏ c : Fin S.m, env ⟨c, fun x => φ x⟩
  have hF : ∀ z : (rtGI S).Asg, ∏ a : Fin S.m, (rtGI S).F a ((rtGI S).nbr z a) R env =
      ∑ Y ∈ Fintype.piFinset (fun a =>
          (Finset.univ : Finset (S.Assign (S.scope a))).filter (fun y => RTOk z a y)),
        ∏ a, env ⟨a, Y a⟩ := by
    intro z
    have h1 : ∏ a : Fin S.m, (rtGI S).F a ((rtGI S).nbr z a) R env =
        ∏ a : Fin S.m, ∑ y ∈ (Finset.univ : Finset (S.Assign (S.scope a))).filter
          (fun y => RTOk z a y), env ⟨a, y⟩ := rfl
    rw [h1, Finset.prod_univ_sum]
  have hpi : ∀ z : (rtGI S).Asg,
      ∑ Y ∈ Fintype.piFinset (fun a =>
          (Finset.univ : Finset (S.Assign (S.scope a))).filter (fun y => RTOk z a y)),
        ∏ a, env ⟨a, Y a⟩ =
      ∑ Y : (c : Fin S.m) → S.Assign (S.scope c),
        (if (∀ a, RTOk z a (Y a)) then ∏ a, env ⟨a, Y a⟩ else 0) := by
    intro z
    rw [← Finset.sum_filter]
    congr 1
    ext Y
    simp [Fintype.mem_piFinset]
  simp only [hF, hpi]
  rw [Finset.sum_comm]
  simp only [rtz_fiber]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun φ c y => φ y.1)
    (fun Y x => Y (hcov x).choose ⟨x, (hcov x).choose_spec⟩) ?_ ?_ ?_ ?_ ?_
  · intro φ _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c c' x hc hc' => rfl⟩
  · intro Y _
    exact Finset.mem_univ _
  · intro φ _
    rfl
  · intro Y hY
    have hY' := (Finset.mem_filter.1 hY).2
    funext c y
    obtain ⟨x, hc⟩ := y
    exact hY' _ _ _ _ _
  · intro φ _
    rfl

end RingCSP.Rcsp.RT
