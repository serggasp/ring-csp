module

public import RingCSP.Cont.TDefs

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

namespace TPad

theorem padN_ge (n : ℕ) (hn : 2 ≤ n) : n ≤ padN n ∧ padN n < 2 * n ∧ 1 ≤ tDelta n := by
  have h1 : n - 1 ≤ 2 ^ Nat.clog 2 (n - 1) := Nat.le_pow_clog (by norm_num) _
  refine ⟨?_, ?_, le_max_left _ _⟩
  · unfold padN tDelta
    have : 2 ^ Nat.clog 2 (n - 1) ≤ 2 ^ max 1 (Nat.clog 2 (n - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega
  · unfold padN tDelta
    rcases Nat.lt_or_ge n 3 with h | h
    · have : n = 2 := by omega
      subst this; decide
    · have hc : 1 ≤ Nat.clog 2 (n - 1) := Nat.clog_pos (by norm_num) (by omega)
      rw [max_eq_right hc]
      have := Nat.pow_pred_clog_lt_self 2 (show 1 < n - 1 by omega); rw [Nat.pred_eq_sub_one] at this
      have e : 2 ^ Nat.clog 2 (n - 1) = 2 * 2 ^ (Nat.clog 2 (n - 1) - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega

theorem padN_padN (n : ℕ) : padN (padN n) = padN n := by
  unfold padN tDelta
  simp only [Nat.add_sub_cancel]
  rw [Nat.clog_pow _ _ (by norm_num)]
  simp

theorem mem_padG_arcs (G : Digraph) (x : ℕ × ℕ × ℕ) : x ∈ (padG G).arcs ↔
    (∃ a ∈ G.arcs, x = (if a.1 = 0 ∧ G.n < padN G.n then padN G.n - 1 else a.1, a.2.1, a.2.2)) ∨
      ∃ j < padN G.n - G.n, x = (if j = 0 then 0 else G.n + j - 1, G.n + j, 0) := by
  simp only [padG, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩

theorem padG_wf (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) : (padG G).WellFormed := by
  obtain ⟨hle, -, -⟩ := padN_ge G.n hn
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [mem_padG_arcs] at hx
    show x.1 < padN G.n ∧ x.2.1 < padN G.n ∧ x.1 ≠ x.2.1 ∧ x.2.2 ≤ G.W
    rcases hx with ⟨a, ha, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hwf.1 a ha
      dsimp only
      split_ifs with h <;> omega
    · dsimp only
      split_ifs with h <;> omega
  · simp only [padG, List.map_append, List.map_map]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · have := hwf.2
      have e : ((fun a : ℕ × ℕ × ℕ => (a.1, a.2.1)) ∘ fun a : ℕ × ℕ × ℕ =>
          (if a.1 = 0 ∧ G.n < padN G.n then padN G.n - 1 else a.1, a.2.1, a.2.2)) =
          (fun p : ℕ × ℕ => (if p.1 = 0 ∧ G.n < padN G.n then padN G.n - 1 else p.1, p.2)) ∘
            (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1)) := by
        funext a; rfl
      rw [e, ← List.map_map]
      refine this.map_on ?_
      intro p hp q hq hpq
      simp only [List.mem_map] at hp hq
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨b, hb, rfl⟩ := hq
      have ha1 := (hwf.1 a ha).1
      have hb1 := (hwf.1 b hb).1
      simp only [Prod.mk.injEq] at hpq ⊢
      obtain ⟨h1, h2⟩ := hpq
      refine ⟨?_, h2⟩
      split_ifs at h1 <;> omega
    · refine List.Nodup.map ?_ List.nodup_range
      intro i j h
      simp only [Function.comp, Prod.mk.injEq] at h
      omega
    · intro p hp q hq hpq
      simp only [List.mem_map, List.mem_range, Function.comp] at hp hq
      obtain ⟨a, ha, rfl⟩ := hp
      obtain ⟨j, hj, rfl⟩ := hq
      have := (hwf.1 a ha).2.1
      simp only [Prod.mk.injEq] at hpq
      omega

theorem arcWt_of_mem (G : Digraph) (hwf : G.WellFormed) {u v w : ℕ} (h : (u, v, w) ∈ G.arcs) :
    G.arcWt u v = w := by
  unfold Digraph.arcWt
  cases hf : List.find? (fun a : ℕ × ℕ × ℕ => decide (a.1 = u ∧ a.2.1 = v)) G.arcs with
  | none =>
    have := List.find?_eq_none.1 hf _ h
    simp at this
  | some a =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have := List.inj_on_of_nodup_map hwf.2 hm h (by simp [hp.1, hp.2])
    simp [this]

set_option linter.unusedSectionVars false
section
variable (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) (hlt : G.n < padN G.n)
include hwf hn hlt

theorem pad_arc_old {u v w : ℕ} (h : (u, v, w) ∈ G.arcs) (hu : u ≠ 0) : (u, v, w) ∈ (padG G).arcs := by
  rw [mem_padG_arcs]; left; exact ⟨_, h, by simp [hu]⟩

theorem pad_arc_zero {v w : ℕ} (h : (0, v, w) ∈ G.arcs) : (padN G.n - 1, v, w) ∈ (padG G).arcs := by
  rw [mem_padG_arcs]; left; exact ⟨_, h, by simp [hlt]⟩

theorem pad_arc_first : (0, G.n, 0) ∈ (padG G).arcs := by
  rw [mem_padG_arcs]; right; exact ⟨0, by omega, by simp⟩

theorem pad_arc_path {x : ℕ} (h1 : G.n ≤ x) (h2 : x + 1 < padN G.n) : (x, x + 1, 0) ∈ (padG G).arcs := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [mem_padG_arcs]; right; refine ⟨k + 1, by omega, ?_⟩
  simp only [Prod.mk.injEq]
  rw [if_neg (by omega)]; exact ⟨by omega, by omega, trivial⟩

theorem pad_out {x y w : ℕ} (h : (x, y, w) ∈ (padG G).arcs) :
    (x = 0 → y = G.n) ∧ (G.n ≤ x → x + 1 < padN G.n → y = x + 1) ∧
      (1 ≤ x → x < G.n → (x, y, w) ∈ G.arcs) ∧ (x = padN G.n - 1 → (0, y, w) ∈ G.arcs) := by
  have hm3 : 3 ≤ padN G.n := by omega
  rw [mem_padG_arcs] at h
  rcases h with ⟨a, ha, he⟩ | ⟨j, hj, he⟩
  · have := hwf.1 a ha
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl, rfl⟩ := he
    by_cases ha0 : a.1 = 0
    · simp only [ha0, hlt, and_self, ite_true] at h1
      subst h1
      refine ⟨by omega, by omega, by omega, fun _ => ?_⟩
      rw [← ha0]; exact ha
    · simp only [ha0, false_and, ite_false] at h1
      subst h1
      refine ⟨by omega, by omega, fun _ _ => ha, by omega⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl, rfl⟩ := he
    split_ifs at h1 with hj0 <;> subst h1 <;> refine ⟨by omega, by omega, by omega, by omega⟩
end

def Reach (f : ℕ → ℕ) (x y : ℕ) : Prop := ∃ j, f^[j] x = y

theorem Reach.refl' (f : ℕ → ℕ) (x : ℕ) : Reach f x x := ⟨0, rfl⟩
theorem Reach.step (f : ℕ → ℕ) (x : ℕ) : Reach f x (f x) := ⟨1, rfl⟩
theorem Reach.trans' {f : ℕ → ℕ} {x y z : ℕ} (h1 : Reach f x y) (h2 : Reach f y z) : Reach f x z := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
  exact ⟨b + a, Function.iterate_add_apply f b a x⟩

theorem fwd_orbit (n m : ℕ) (f g : ℕ → ℕ) (hn : 2 ≤ n) (hm : n < m)
    (g0 : g 0 = n) (gpath : ∀ x, n ≤ x → x + 1 < m → g x = x + 1) (glast : g (m - 1) = f 0)
    (gold : ∀ x, 1 ≤ x → x < n → g x = f x) (flt : ∀ x < n, f x < n)
    (forb : ∀ v < n, ∀ w < n, Reach f v w) : ∀ v < m, ∀ w < m, Reach g v w := by
  -- path from 0
  have hp : ∀ i, i < m - n → Reach g 0 (n + i) := by
    intro i; induction i with
    | zero => intro _; rw [Nat.add_zero, ← g0]; exact Reach.step g 0
    | succ i ih =>
      intro hi
      have := gpath (n + i) (by omega) (by omega)
      exact (ih (by omega)).trans' (by rw [← Nat.add_assoc, ← this]; exact Reach.step g _)
  have hq : ∀ i, i < m - n → Reach g (n + i) (m - 1) := by
    intro i hi
    obtain ⟨k, hk⟩ : ∃ k, n + i + k = m - 1 := ⟨m - 1 - (n + i), by omega⟩
    induction k generalizing i with
    | zero => rw [← hk]; exact Reach.refl' g _
    | succ k ih =>
      have := gpath (n + i) (by omega) (by omega)
      exact (Reach.step g _).trans' (by rw [this]; exact ih (i + 1) (by omega) (by omega))
  have hstep : ∀ x < n, Reach g x (f x) := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · have := (hp (m - n - 1) (by omega)).trans' (Reach.step g _)
      rwa [show n + (m - n - 1) = m - 1 by omega, glast] at this
    · rw [← gold x hx0 hx]; exact Reach.step g x
  have hf : ∀ x < n, ∀ j, Reach g x (f^[j] x) := by
    intro x hx j
    induction j generalizing x with
    | zero => exact Reach.refl' g x
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      exact (hstep x hx).trans' (ih _ (flt x hx))
  have hf' : ∀ x < n, ∀ y < n, Reach g x y := by
    intro x hx y hy
    obtain ⟨j, rfl⟩ := forb x hx y hy
    exact hf x hx j
  have to0 : ∀ v < m, Reach g v 0 := by
    intro v hv
    by_cases hvn : v < n
    · exact hf' v hvn 0 (by omega)
    · have h1 := hq (v - n) (by omega)
      rw [show n + (v - n) = v by omega] at h1
      have h2 := h1.trans' (Reach.step g _)
      rw [glast] at h2
      exact h2.trans' (hf' _ (flt 0 (by omega)) 0 (by omega))
  have from0 : ∀ w < m, Reach g 0 w := by
    intro w hw
    by_cases hwn : w < n
    · exact hf' 0 (by omega) w hwn
    · have := hp (w - n) (by omega)
      rwa [show n + (w - n) = w by omega] at this
  intro v hv w hw
  exact (to0 v hv).trans' (from0 w hw)

theorem bwd_orbit (n m : ℕ) (f g : ℕ → ℕ) (_hn : 2 ≤ n) (hm : n < m)
    (g0 : g 0 = n) (gpath : ∀ x, n ≤ x → x + 1 < m → g x = x + 1)
    (glt : ∀ x < m, g x < m) (gold : ∀ x, 1 ≤ x → x < n → g x < n) (glast : g (m - 1) < n)
    (hf0 : f 0 = g (m - 1)) (hf : ∀ x, 1 ≤ x → x < n → f x = g x)
    (gorb : ∀ v < m, ∀ w < m, Reach g v w) : ∀ v < n, ∀ w < n, Reach f v w := by
  let c : ℕ → ℕ := fun x => if 1 ≤ x ∧ x < n then x else 0
  have hc : ∀ x < m, Reach f (c x) (c (g x)) := by
    intro x hx
    by_cases h1 : 1 ≤ x ∧ x < n
    · have e : c x = x := if_pos h1
      rw [e]
      have : c (g x) = f x := by
        have hg := gold x h1.1 h1.2
        rw [hf x h1.1 h1.2]
        show (if 1 ≤ g x ∧ g x < n then g x else 0) = g x
        split_ifs with h2
        · rfl
        · omega
      rw [this]; exact Reach.step f x
    · have e : c x = 0 := if_neg h1
      rw [e]
      by_cases hx0 : x = 0
      · subst hx0
        have : c (g 0) = 0 := by rw [g0]; show (if 1 ≤ n ∧ n < n then n else 0) = 0; simp
        rw [this]; exact Reach.refl' f 0
      · have hxn : n ≤ x := by omega
        by_cases hxl : x + 1 < m
        · have : c (g x) = 0 := by
            rw [gpath x hxn hxl]; show (if 1 ≤ x + 1 ∧ x + 1 < n then x + 1 else 0) = 0
            rw [if_neg (by omega)]
          rw [this]; exact Reach.refl' f 0
        · have hxm : x = m - 1 := by omega
          subst hxm
          have : c (g (m - 1)) = f 0 := by
            rw [hf0]; show (if 1 ≤ g (m - 1) ∧ g (m - 1) < n then g (m - 1) else 0) = g (m - 1)
            split_ifs with h2
            · rfl
            · omega
          rw [this]; exact Reach.step f 0
  have hk : ∀ k, ∀ x < m, Reach f (c x) (c (g^[k] x)) := by
    intro k
    induction k with
    | zero => intro x _; exact Reach.refl' f _
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      exact (hc x hx).trans' (ih _ (glt x hx))
  intro v hv w hw
  obtain ⟨k, hk'⟩ := gorb v (by omega) w (by omega)
  have := hk k v (by omega)
  rw [hk'] at this
  have cv : c v = v := by
    show (if 1 ≤ v ∧ v < n then v else 0) = v
    split_ifs with h <;> omega
  have cw : c w = w := by
    show (if 1 ≤ w ∧ w < n then w else 0) = w
    split_ifs with h <;> omega
  rwa [cv, cw] at this

theorem succN_lt (G : Digraph) (s : Fin G.n → Fin G.n) (h : 0 < G.n) (x : ℕ) : succN G s x < G.n := by
  unfold succN; split_ifs <;> simp [h]

theorem succN_fin (G : Digraph) (s : Fin G.n → Fin G.n) (v : Fin G.n) : succN G s v = s v := by
  simp [succN]

theorem iter_val (G : Digraph) (s : Fin G.n → Fin G.n) (j : ℕ) (v : Fin G.n) :
    ((s^[j] v : Fin G.n) : ℕ) = (succN G s)^[j] v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, succN_fin]

theorem isHam_iff (G : Digraph) (s : Fin G.n → Fin G.n) : G.IsHam s ↔
    (∀ v < G.n, G.IsArc v (succN G s v)) ∧ ∀ v < G.n, ∀ w < G.n, Reach (succN G s) v w := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv w hw => ?_⟩
    · have := h1 ⟨v, hv⟩; rwa [← succN_fin] at this
    · obtain ⟨j, hj⟩ := h2 ⟨v, hv⟩ ⟨w, hw⟩
      exact ⟨j, by rw [← iter_val G s j ⟨v, hv⟩, hj]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun v w => ?_⟩
    · rw [← succN_fin]; exact h1 v v.2
    · obtain ⟨j, hj⟩ := h2 v v.2 w w.2
      exact ⟨j, Fin.ext (by rw [iter_val, hj])⟩

theorem hamWt_eq (G : Digraph) (s : Fin G.n → Fin G.n) :
    G.hamWt s = ∑ v ∈ range G.n, G.arcWt v (succN G s v) := by
  unfold Digraph.hamWt
  rw [← Fin.sum_univ_eq_sum_range (fun v => G.arcWt v (succN G s v))]
  simp [succN_fin]

theorem wt_sum (F Gf : ℕ → ℕ) (n m : ℕ) (hn : 1 ≤ n) (hm : n < m) (h0 : F 0 = 0)
    (hpath : ∀ x, n ≤ x → x + 1 < m → F x = 0) (hold : ∀ x, 1 ≤ x → x < n → F x = Gf x)
    (hlast : F (m - 1) = Gf 0) : ∑ v ∈ range m, F v = ∑ v ∈ range n, Gf v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
  obtain ⟨n0, rfl⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ (fun i => F (n0 + 1 + i)) k,
    Finset.sum_range_succ' F n0, Finset.sum_range_succ' Gf n0]
  have e1 : ∑ i ∈ range k, F (n0 + 1 + i) = 0 :=
    Finset.sum_eq_zero fun i hi => hpath _ (by omega) (by have := Finset.mem_range.1 hi; omega)
  have e2 : ∑ i ∈ range n0, F (i + 1) = ∑ i ∈ range n0, Gf (i + 1) :=
    Finset.sum_congr rfl fun i hi => hold _ (by omega) (by have := Finset.mem_range.1 hi; omega)
  have e3 : F (n0 + 1 + k) = Gf 0 := by rw [← hlast]; congr 1
  rw [e1, e2, e3, h0]; ring

def phiN (n m : ℕ) (f : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v = 0 then n else if v < n then f v else if v + 1 < m then v + 1 else f 0

def psiN (m : ℕ) (g : ℕ → ℕ) (v : ℕ) : ℕ := if v = 0 then g (m - 1) else g v

def padFwd (G : Digraph) (hn : 0 < G.n) (hlt : G.n < padN G.n) (s : Fin G.n → Fin G.n) :
    Fin (padG G).n → Fin (padG G).n := fun v =>
  ⟨phiN G.n (padN G.n) (succN G s) v, by
    show phiN G.n (padN G.n) (succN G s) v < padN G.n
    have := succN_lt G s hn
    have hv : (v : ℕ) < padN G.n := v.2
    unfold phiN; split_ifs <;> first | omega | (have := this 0; omega) | (have := this v; omega)⟩

def padBwd (G : Digraph) (hn : 0 < G.n) (t : Fin (padG G).n → Fin (padG G).n) :
    Fin G.n → Fin G.n := fun v =>
  if h : psiN (padN G.n) (succN (padG G) t) v < G.n then ⟨_, h⟩ else ⟨0, hn⟩

theorem succN_padFwd (G : Digraph) (hn : 0 < G.n) (hlt : G.n < padN G.n) (s : Fin G.n → Fin G.n)
    (v : ℕ) (hv : v < padN G.n) :
    succN (padG G) (padFwd G hn hlt s) v = phiN G.n (padN G.n) (succN G s) v := by
  simp only [succN, padFwd]; rw [dif_pos (show v < (padG G).n from hv)]

theorem succN_padBwd (G : Digraph) (hn : 0 < G.n) (t : Fin (padG G).n → Fin (padG G).n)
    (v : ℕ) (hv : v < G.n) (h : psiN (padN G.n) (succN (padG G) t) v < G.n) :
    succN G (padBwd G hn t) v = psiN (padN G.n) (succN (padG G) t) v := by
  simp only [succN, padBwd]; rw [dif_pos hv, dif_pos h]

section
variable (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) (hlt : G.n < padN G.n)
include hwf hn hlt

theorem pad_bwd (t : Fin (padG G).n → Fin (padG G).n) (ht : (padG G).IsHam t) :
    G.IsHam (padBwd G (by omega) t) ∧ (padG G).hamWt t = G.hamWt (padBwd G (by omega) t) ∧
      padFwd G (by omega) hlt (padBwd G (by omega) t) = t := by
  have hm3 : 3 ≤ padN G.n := by omega
  have hHwf := padG_wf G hwf hn
  set g := succN (padG G) t with hg
  set f := succN G (padBwd G (by omega) t) with hf
  have hn0 : 0 < G.n := by omega
  rw [isHam_iff] at ht
  obtain ⟨ha, horb⟩ := ht
  have hpad : ∀ x < padN G.n, ∃ w, (x, g x, w) ∈ (padG G).arcs := fun x hx => ha x hx
  have g0 : g 0 = G.n := by
    obtain ⟨w, hw⟩ := hpad 0 (by omega); exact (pad_out G hwf hn hlt hw).1 rfl
  have gpath : ∀ x, G.n ≤ x → x + 1 < padN G.n → g x = x + 1 := by
    intro x h1 h2; obtain ⟨w, hw⟩ := hpad x (by omega); exact (pad_out G hwf hn hlt hw).2.1 h1 h2
  have gold : ∀ x, 1 ≤ x → x < G.n → ∃ w, (x, g x, w) ∈ G.arcs := by
    intro x h1 h2; obtain ⟨w, hw⟩ := hpad x (by omega)
    exact ⟨w, (pad_out G hwf hn hlt hw).2.2.1 h1 h2⟩
  have glast : ∃ w, (0, g (padN G.n - 1), w) ∈ G.arcs := by
    obtain ⟨w, hw⟩ := hpad (padN G.n - 1) (by omega)
    exact ⟨w, (pad_out G hwf hn hlt hw).2.2.2 rfl⟩
  have goldlt : ∀ x, 1 ≤ x → x < G.n → g x < G.n := by
    intro x h1 h2; obtain ⟨w, hw⟩ := gold x h1 h2; exact (hwf.1 _ hw).2.1
  have glastlt : g (padN G.n - 1) < G.n := by
    obtain ⟨w, hw⟩ := glast; exact (hwf.1 _ hw).2.1
  have hf0 : f 0 = g (padN G.n - 1) := by
    rw [hf, succN_padBwd G _ t 0 hn0 (by unfold psiN; rw [if_pos rfl]; exact glastlt)]
    simp [psiN, hg]
  have hfx : ∀ x, 1 ≤ x → x < G.n → f x = g x := by
    intro x h1 h2
    have hx0 : x ≠ 0 := by omega
    rw [hf, succN_padBwd G _ t x h2 (by unfold psiN; rw [if_neg hx0]; exact goldlt x h1 h2)]
    simp [psiN, hx0, hg]
  have glt : ∀ x < padN G.n, g x < padN G.n := fun x _ => succN_lt (padG G) t (by show 0 < padN G.n; omega) x
  refine ⟨?_, ?_, ?_⟩
  · refine (isHam_iff _ _).2 ⟨fun v hv => ?_, bwd_orbit G.n (padN G.n) f g hn hlt g0 gpath glt goldlt glastlt hf0 hfx horb⟩
    show G.IsArc v (f v)
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · rw [hf0]; exact glast
    · rw [hfx v hv0 hv]; exact gold v hv0 hv
  · rw [hamWt_eq, hamWt_eq]
    show ∑ v ∈ range (padN G.n), (padG G).arcWt v (g v) = ∑ v ∈ range G.n, G.arcWt v (f v)
    apply wt_sum _ _ G.n (padN G.n) (by omega) hlt
    · rw [g0]; exact arcWt_of_mem _ hHwf (pad_arc_first G hwf hn hlt)
    · intro x h1 h2; rw [gpath x h1 h2]; exact arcWt_of_mem _ hHwf (pad_arc_path G hwf hn hlt h1 h2)
    · intro x h1 h2
      obtain ⟨w, hw⟩ := gold x h1 h2
      rw [hfx x h1 h2, arcWt_of_mem _ hwf hw]
      exact arcWt_of_mem _ hHwf (pad_arc_old G hwf hn hlt hw (by omega))
    · obtain ⟨w, hw⟩ := glast
      rw [hf0, arcWt_of_mem _ hwf hw]
      exact arcWt_of_mem _ hHwf (pad_arc_zero G hwf hn hlt hw)
  · funext v
    apply Fin.ext
    rw [show ((t v : Fin (padG G).n) : ℕ) = g v from (succN_fin (padG G) t v).symm]
    show phiN G.n (padN G.n) f v = g v
    have hv : (v : ℕ) < padN G.n := v.2
    show phiN G.n (padN G.n) f v = g v
    unfold phiN
    split_ifs with h1 h2 h3
    · rw [h1, g0]
    · rw [hfx v (by omega) h2]
    · rw [gpath v (by omega) h3]
    · rw [hf0]; congr 1; omega

theorem pad_fwd (s : Fin G.n → Fin G.n) (hs : G.IsHam s) :
    (padG G).IsHam (padFwd G (by omega) hlt s) ∧ padBwd G (by omega) (padFwd G (by omega) hlt s) = s := by
  have hm3 : 3 ≤ padN G.n := by omega
  set f := succN G s with hf
  set g := succN (padG G) (padFwd G (by omega) hlt s) with hg
  have hgv : ∀ v < padN G.n, g v = phiN G.n (padN G.n) f v := fun v hv => succN_padFwd G _ hlt s v hv
  have flt : ∀ x, f x < G.n := succN_lt G s (by omega)
  rw [isHam_iff] at hs
  obtain ⟨ha, horb⟩ := hs
  have g0 : g 0 = G.n := by rw [hgv 0 (by omega)]; simp [phiN]
  have gpath : ∀ x, G.n ≤ x → x + 1 < padN G.n → g x = x + 1 := by
    intro x h1 h2; rw [hgv x (by omega)]; unfold phiN
    rw [if_neg (by omega), if_neg (by omega), if_pos h2]
  have glast : g (padN G.n - 1) = f 0 := by
    rw [hgv _ (by omega)]; unfold phiN
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have gold : ∀ x, 1 ≤ x → x < G.n → g x = f x := by
    intro x h1 h2; rw [hgv x (by omega)]; unfold phiN
    rw [if_neg (by omega), if_pos h2]
  refine ⟨?_, ?_⟩
  · refine (isHam_iff _ _).2 ⟨fun v hv => ?_, fwd_orbit G.n (padN G.n) f g hn hlt g0 gpath glast gold
      (fun x _ => flt x) horb⟩
    change v < padN G.n at hv
    show (padG G).IsArc v (g v)
    by_cases h0 : v = 0
    · subst h0; rw [g0]; exact ⟨0, pad_arc_first G hwf hn hlt⟩
    by_cases h1 : v < G.n
    · rw [gold v (by omega) h1]
      obtain ⟨w, hw⟩ := ha v h1
      exact ⟨w, pad_arc_old G hwf hn hlt hw h0⟩
    by_cases h2 : v + 1 < padN G.n
    · rw [gpath v (by omega) h2]; exact ⟨0, pad_arc_path G hwf hn hlt (by omega) h2⟩
    · have : v = padN G.n - 1 := by omega
      subst this; rw [glast]
      obtain ⟨w, hw⟩ := ha 0 (by omega)
      exact ⟨w, pad_arc_zero G hwf hn hlt hw⟩
  · funext v
    have hv : (v : ℕ) < G.n := v.2
    have key : psiN (padN G.n) g v = s v := by
      unfold psiN
      split_ifs with h0
      · rw [glast, hf, ← succN_fin G s v, h0]
      · rw [gold v (by omega) hv, hf, succN_fin]
    simp only [padBwd]
    rw [← hg, dif_pos (by rw [key]; exact (s v).2)]
    exact Fin.ext key
end

end TPad

open TPad in
theorem padG_spec (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) :
    (padG G).WellFormed ∧ (padG G).n = padN G.n ∧ padN (padG G).n = (padG G).n ∧
      G.n ≤ padN G.n ∧ padN G.n < 2 * G.n ∧ (padG G).W = G.W ∧
      (padG G).arcs.length = G.arcs.length + (padN G.n - G.n) := by
  obtain ⟨h1, h2, -⟩ := TPad.padN_ge G.n hn
  exact ⟨TPad.padG_wf G hwf hn, rfl, TPad.padN_padN _, h1, h2, rfl, by simp [padG]⟩

open TPad in
theorem hamCount_padG (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) (w : ℕ) :
    (padG G).hamCount w = G.hamCount w := by
  obtain ⟨hle, -, -⟩ := padN_ge G.n hn
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : padG G = G := by
      obtain ⟨n, W, arcs⟩ := G
      simp only at heq
      simp only [padG, ← heq, lt_irrefl, and_false, if_false, Nat.sub_self, List.range_zero,
        List.map_nil, List.append_nil, List.map_id']
    rw [this]
  · unfold Digraph.hamCount
    refine Finset.card_bij' (fun t _ => padBwd G (by omega) t) (fun s _ => padFwd G (by omega) hlt s)
      ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨h1, h2, -⟩ := pad_bwd G hwf hn hlt t ht.1
      exact ⟨h1, h2 ▸ ht.2⟩
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨h1, h2⟩ := pad_fwd G hwf hn hlt s hs.1
      refine ⟨h1, ?_⟩
      rw [(pad_bwd G hwf hn hlt _ h1).2.1, h2]; exact hs.2
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact (pad_bwd G hwf hn hlt t ht.1).2.2
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact (pad_fwd G hwf hn hlt s hs.1).2

end RingCSP.Cont
