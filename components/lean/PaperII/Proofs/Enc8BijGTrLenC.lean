import PaperII.Proofs.Enc8BijGTrLenB
import PaperII.Proofs.Enc8BijGTrArr

/-! `enc:bijection` (Part G): **the length of the array and junction kind of a trial term, split
into entries and lists.** A paid array link `(s, j, v, y)` carries the next entry of the segment
and the list `L^s_j(v)`, a paid second-segment link the next entry and `L'^s_j(v)` (only at tasks
with a second segment), a paid junction link `L^s_jn(v)`; the links are determined by `(s, j, v)`,
resp. `(s, v)`. An entry of level `j` is an index in `Ball_{4^j}(v)`, of at most `2λ4^j + 1` bits
as `2Δ_s + 1 ≤ 4^λ`, so the entries total at most `B_arr` (`enc:paths` (ii)). -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-! ### Entries -/

lemma two_delta_le : 2 * (params x).Δs + 1 ≤ 2 ^ (2 * (params x).lam) := by
  have h1 : 1 ≤ (params x).ell := Enc8Final.ell_pos' x.Ngen
  have h2 : 2 * (params x).ell ≤ 2 ^ (params x).lam := Nat.le_pow_clog (by norm_num) _
  have h3 : (2 * (params x).ell) ^ 2 ≤ (2 ^ (params x).lam) ^ 2 := Nat.pow_le_pow_left h2 2
  have e : (2 ^ (params x).lam) ^ 2 = 2 ^ (2 * (params x).lam) := by rw [← pow_mul, mul_comm]
  have hD : (params x).Δs = (params x).ell ^ 2 := rfl
  rw [e] at h3
  rw [hD]
  nlinarith

/-- **An index in `Ball_R(v)` takes at most `2λR + 1` bits.** -/
lemma tCode_le (hb : b ∈ extBranches (keyData x C) (params x)) (R : ℕ) (v : Fin (keyData x C).n)
    (o : Option (Fin (keyData x C).n)) : (tCode b R v o).length ≤ 2 * (params x).lam * R + 1 := by
  unfold tCode
  rw [Enc8CheckProg.natBits_length]
  unfold bW
  apply Nat.clog_le_of_le_pow
  have h1 := Enc8Locality.card_ball_le hb R v
  have h2 : (2 * (params x).Δs + 1) ^ R ≤ (2 ^ (2 * (params x).lam)) ^ R := Nat.pow_le_pow_left two_delta_le R
  rw [← pow_mul] at h2
  have h3 : 1 ≤ 2 ^ (2 * (params x).lam * R) := Nat.one_le_two_pow
  rw [pow_succ]
  omega

variable (b) in
/-- The entry carried by a first-segment array link. -/
def entF (core : TaskCore x C) (s : Side) (j : Fin (params x).hbar) (v : Fin (keyData x C).n) : List Bool :=
  if h : (j : ℕ) + 1 < (params x).hbar then tCode b (4 ^ ((j : ℕ) + 2)) v (core.af s ⟨j + 1, h⟩) else []

variable (b) in
/-- The entry carried by a second-segment array link. -/
def entS (s : Side) (j : Fin ((params x).h - (params x).hbar)) (v : Fin (keyData x C).n)
    (g : Side → Fin ((params x).h - (params x).hbar) → Option (Fin (keyData x C).n)) : List Bool :=
  if h : (j : ℕ) + 1 < (params x).h - (params x).hbar then
    tCode b (4 ^ ((params x).hbar + 2 + j)) v (g s ⟨j + 1, h⟩) else []

/-- The weight of an entry of level `i`. -/
def gE (i : ℕ) : ℕ := 2 * (params x).lam * 4 ^ i + 1

lemma entF_le (hb : b ∈ extBranches (keyData x C) (params x)) (core : TaskCore x C) (s : Side)
    (j : Fin (params x).hbar) (v : Fin (keyData x C).n) :
    (entF b core s j v).length ≤ if 2 + (j : ℕ) ≤ (params x).hbar then gE (x := x) (2 + j) else 0 := by
  unfold entF
  split_ifs with h1 h2
  · have := tCode_le hb (4 ^ ((j : ℕ) + 2)) v (core.af s ⟨j + 1, h1⟩)
    unfold gE; rw [add_comm 2 (j : ℕ)]; exact this
  · omega
  · simp
  · simp

lemma entS_le (hb : b ∈ extBranches (keyData x C) (params x)) (s : Side)
    (j : Fin ((params x).h - (params x).hbar)) (v : Fin (keyData x C).n) g :
    (entS b s j v g).length ≤
      if (params x).hbar + 2 + (j : ℕ) ≤ (params x).h then gE (x := x) ((params x).hbar + 2 + j) else 0 := by
  unfold entS
  split_ifs with h1 h2
  · exact tCode_le hb _ v _
  · omega
  · simp
  · simp

/-- Reindexing the entries of a segment. -/
lemma sum_reidx (m c M : ℕ) (g : ℕ → ℕ) (hc : 1 ≤ c) :
    ∑ j : Fin m, (if c + (j : ℕ) ≤ M then g (c + j) else 0) ≤ ∑ i ∈ Icc 1 M, g i := by
  rw [← sum_filter]
  rw [← sum_image (f := g) (s := univ.filter fun j : Fin m => c + (j : ℕ) ≤ M)
    (g := fun j : Fin m => c + (j : ℕ)) (fun j _ j' _ e => Fin.ext (by simpa using e))]
  refine sum_le_sum_of_subset (fun i hi => ?_)
  simp only [mem_image, mem_filter, mem_univ, true_and] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  simp only [mem_Icc]
  omega

/-! ### The array and junction links by key -/

variable (x C) in
/-- The keys of the array and junction links: `(s, j, v)` first segment, `(s, j, v)` second
segment, `(s, v)` junction. -/
abbrev K7 := (Side × Fin (params x).hbar × Fin (keyData x C).n) ⊕
  (Side × Fin ((params x).h - (params x).hbar) × Fin (keyData x C).n) ⊕ (Side × Fin (keyData x C).n)

/-- The key of an array or junction link. -/
def key7 {m : ℕ} : RL x C b m → Option (K7 x C)
  | .arrF s j v _ => some (.inl (s, j, v))
  | .arrS s j v _ => some (.inr (.inl (s, j, v)))
  | .junc s v _ => some (.inr (.inr (s, v)))
  | _ => none

variable (b) in
/-- The payload length of the paid link with a given key. -/
def F7 (cr : Fin (keyData x C).n → TaskCore x C) : Option (K7 x C) → ℕ
  | none => 0
  | some (.inl (s, j, v)) => (entF b (cr v) s j v).length + ((cr v).lf s j).toL.length
  | some (.inr (.inl (s, j, v))) => match (cr v).as with
    | none => 0
    | some g => (entS b s j v g).length + ((cr v).ls s j).toL.length
  | some (.inr (.inr (s, v))) => ((cr v).ljn s).toL.length

/-- **The array and junction kind of a trial term: length by key.** -/
theorem trial_arr_len_key (t : (Ltr b S).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 7), ((Ltr b S).outer t).len γ ≤
      ∑ k : K7 x C, F7 b (coresOf t) (some k) := by
  have h1 := sum_len_le (Ltr b S) t (fun ϑ => kindT ϑ = 7)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  have hA : ∀ ψ ∈ paidP (Ltr b S) t (fun ϑ => kindT ϑ = 7),
      plen (Ltr b S) t ψ = F7 b (coresOf t) (key7 ψ.1) := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    rcases kind7_arr ψ.1 hψ.1 with ⟨s, j, v, y, hq⟩ | ⟨s, j, v, y, hq⟩ | ⟨s, v, w, hq⟩
    · have hy := paid_arrF t ψ hq hψ.2
      obtain ⟨l, hl⟩ := ψ
      simp only at hq
      subst hq
      unfold plen
      show (Option.map List.length (payTask b (m := S.length) (.arrF s j v y) (coresOf t v))).getD 0 =
        F7 b (coresOf t) (key7 (RL.arrF s j v y))
      simp only [payTask, if_pos hy, key7, F7, entF, Option.map_some, Option.getD_some, List.length_append]
    · obtain ⟨g, hg, hy⟩ := paid_arrS t ψ hq hψ.2
      obtain ⟨l, hl⟩ := ψ
      simp only at hq
      subst hq
      unfold plen
      show (Option.map List.length (payTask b (m := S.length) (.arrS s j v y) (coresOf t v))).getD 0 =
        F7 b (coresOf t) (key7 (RL.arrS s j v y))
      simp only [payTask, hg, if_pos hy, key7, F7, entS, Option.map_some, Option.getD_some, List.length_append]
    · have hy := paid_junc t ψ hq hψ.2
      obtain ⟨l, hl⟩ := ψ
      simp only at hq
      subst hq
      unfold plen
      show (Option.map List.length (payTask b (m := S.length) (.junc s v w) (coresOf t v))).getD 0 =
        F7 b (coresOf t) (key7 (RL.junc s v w))
      simp only [payTask, if_pos hy, key7, F7, Option.map_some, Option.getD_some]
  rw [sum_congr rfl hA]
  have hinj : Set.InjOn (fun ψ : (Ltr b S).Link => key7 ψ.1) (paidP (Ltr b S) t (fun ϑ => kindT ϑ = 7)) := by
    intro ψ hψ ψ' hψ' he
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hψ hψ'
    apply Subtype.ext
    rcases kind7_arr ψ.1 hψ.1 with ⟨s, j, v, y, hq⟩ | ⟨s, j, v, y, hq⟩ | ⟨s, v, w, hq⟩ <;>
    rcases kind7_arr ψ'.1 hψ'.1 with ⟨s', j', v', y', hq'⟩ | ⟨s', j', v', y', hq'⟩ | ⟨s', v', w', hq'⟩ <;>
    simp only [hq, hq', key7, Option.some.injEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq] at he
    · obtain ⟨rfl, rfl, rfl⟩ := he
      have e1 := paid_arrF t ψ hq hψ.2
      have e2 := paid_arrF t ψ' hq' hψ'.2
      rw [e1] at e2; cases e2
      rw [hq, hq']
    · obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨g, hg, e1⟩ := paid_arrS t ψ hq hψ.2
      obtain ⟨g', hg', e2⟩ := paid_arrS t ψ' hq' hψ'.2
      rw [hg] at hg'; cases hg'
      rw [e1] at e2; cases e2
      rw [hq, hq']
    · obtain ⟨rfl, rfl⟩ := he
      have e1 := paid_junc t ψ hq hψ.2
      have e2 := paid_junc t ψ' hq' hψ'.2
      rw [e1] at e2; cases e2
      rw [hq, hq']
  rw [← sum_image (f := F7 b (coresOf t)) hinj]
  refine (sum_le_sum_of_subset (subset_univ _)).trans (le_of_eq ?_)
  rw [Fintype.sum_option]
  simp only [F7, zero_add]

variable (b) in
/-- The entry carried by a second-segment array link at a task with a second segment (`0` at other
tasks). -/
def entSo (cr : Fin (keyData x C).n → TaskCore x C) (s : Side) (j : Fin ((params x).h - (params x).hbar))
    (v : Fin (keyData x C).n) : ℕ :=
  match (cr v).as with
  | none => 0
  | some g => (entS b s j v g).length

lemma F7_S_le (cr : Fin (keyData x C).n → TaskCore x C) (s : Side) (j : Fin ((params x).h - (params x).hbar))
    (v : Fin (keyData x C).n) :
    F7 b cr (some (.inr (.inl (s, j, v)))) ≤ entSo b cr s j v + ((cr v).ls s j).toL.length := by
  unfold F7 entSo
  rcases h : (cr v).as with _ | g <;> simp [h]

/-- **The entries of the array links: at most `B_arr` bits.** -/
theorem entries_le (hb : b ∈ extBranches (keyData x C) (params x)) (cr : Fin (keyData x C).n → TaskCore x C)
    (Vs : Finset (Fin (keyData x C).n)) (hVs : ∀ v, (cr v).as.isSome → v ∈ Vs)
    (hV : Vs.card ≤ nP (keyData x C) (params x) (params x).hbar) :
    (∑ s : Side, ∑ j : Fin (params x).hbar, ∑ v, (entF b (cr v) s j v).length) +
      (∑ s : Side, ∑ j : Fin ((params x).h - (params x).hbar), ∑ v, entSo b cr s j v) ≤ BarrG x C := by
  have hF : ∀ s : Side, ∑ j : Fin (params x).hbar, ∑ v, (entF b (cr v) s j v).length ≤
      (keyData x C).n * ∑ i ∈ Icc 1 (params x).hbar, gE (x := x) i := by
    intro s
    calc _ ≤ ∑ j : Fin (params x).hbar, ∑ _v : Fin (keyData x C).n,
          (if 2 + (j : ℕ) ≤ (params x).hbar then gE (x := x) (2 + j) else 0) :=
          sum_le_sum fun j _ => sum_le_sum fun v _ => entF_le hb _ s j v
      _ = (keyData x C).n * ∑ j : Fin (params x).hbar, (if 2 + (j : ℕ) ≤ (params x).hbar then gE (x := x) (2 + j) else 0) := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_reidx _ 2 _ _ (by norm_num))
  have hS : ∀ s : Side, ∑ j : Fin ((params x).h - (params x).hbar), ∑ v, entSo b cr s j v ≤
      nP (keyData x C) (params x) (params x).hbar * ∑ i ∈ Icc 1 (params x).h, gE (x := x) i := by
    intro s
    set e : Fin ((params x).h - (params x).hbar) → ℕ := fun j =>
      if (params x).hbar + 2 + (j : ℕ) ≤ (params x).h then gE (x := x) ((params x).hbar + 2 + j) else 0
    calc _ ≤ ∑ j : Fin ((params x).h - (params x).hbar), ∑ v ∈ Vs, e j := by
          refine sum_le_sum fun j _ => ?_
          rw [← sum_subset (subset_univ Vs) (fun v _ hv => ?_)]
          · refine sum_le_sum fun v _ => ?_
            unfold entSo
            rcases h : (cr v).as with _ | g
            · exact Nat.zero_le _
            · exact entS_le hb s j v g
          · unfold entSo
            rcases h : (cr v).as with _ | g
            · rfl
            · exact absurd (hVs v (by rw [h]; rfl)) hv
      _ = Vs.card * ∑ j, e j := by simp only [sum_const, smul_eq_mul, mul_sum]
      _ ≤ nP (keyData x C) (params x) (params x).hbar * ∑ j, e j := Nat.mul_le_mul_right _ hV
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_reidx _ _ _ _ (by omega))
  rw [univ_side, sum_pair (by simp), sum_pair (by simp)]
  have := hF .tl; have := hF .hd; have := hS .tl; have := hS .hd
  unfold BarrG
  simp only [gE, mul_assoc] at *
  omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trial_arr_len_key
#print axioms PaperII.Batch8.G.BijG.entries_le
