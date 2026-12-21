module

public import RingCSP.TspRand.RDefs
public import RingCSP.Cont.SCEta
public import RingCSP.TspRand.RLayout

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem RCode_getD_inj (D : List (ℕ × Bool)) (hD : D.Nodup) {x y : ℕ} (hx : x < D.length)
    (hy : y < D.length) (h : D.getD x (0, false) = D.getD y (0, false)) : x = y := by
  rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at h
  exact (List.Nodup.getElem_inj_iff hD).1 h

theorem RCode_image_inj (D : List (ℕ × Bool)) (hD : D.Nodup) (S S' : Finset ℕ)
    (hS : ∀ x ∈ S, x < D.length) (hS' : ∀ x ∈ S', x < D.length)
    (h : S.image (fun j => D.getD j (0, false)) = S'.image (fun j => D.getD j (0, false))) :
    S = S' := by
  ext i
  constructor
  · intro hi
    have hm : D.getD i (0, false) ∈ S.image (fun j => D.getD j (0, false)) :=
      Finset.mem_image_of_mem _ hi
    rw [h, Finset.mem_image] at hm
    obtain ⟨j, hj, hji⟩ := hm
    have := RCode_getD_inj D hD (hS' j hj) (hS i hi) hji
    rw [← this]
    exact hj
  · intro hi
    have hm : D.getD i (0, false) ∈ S'.image (fun j => D.getD j (0, false)) :=
      Finset.mem_image_of_mem _ hi
    rw [← h, Finset.mem_image] at hm
    obtain ⟨j, hj, hji⟩ := hm
    have := RCode_getD_inj D hD (hS j hj) (hS' i hi) hji
    rw [← this]
    exact hj

theorem RCode_toFinset_map (f : ℕ → ℕ × Bool) (l : List ℕ) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext x
  simp

theorem RCode_lt_of_some (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ)
    (L : List (ℕ × Bool)) (h : rBSet P r φ b = some L) :
    rBVal P r φ b < Nat.choose (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) := by
  by_contra hc
  unfold rBSet at h
  rw [if_neg hc] at h
  simp at h

theorem RCode_eq_map (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ)
    (L : List (ℕ × Bool)) (h : rBSet P r φ b = some L) :
    L = (unrankSub (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) (rBVal P r φ b)).map
      fun i => (rDom P b.1 b.2).getD i (0, false) := by
  have hc := RCode_lt_of_some P r φ b L h
  unfold rBSet at h
  rw [if_pos hc] at h
  exact (Option.some.inj h).symm

theorem rDom_nodup (P : Digraph) (p q : ℕ) : (rDom P p q).Nodup := by
  unfold rDom
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => by simp, ?_⟩
  have hn : List.Pairwise (· ≠ ·) ((List.range P.arcs.length).filter fun i =>
      decide ((arcAt P i).1 % tZ P.n = p ∧ (arcAt P i).2 % tZ P.n = q)) :=
    (List.nodup_range.filter _)
  refine List.Pairwise.imp (fun {a b} hab => ?_) hn
  show List.Disjoint [(a, false), (a, true)] [(b, false), (b, true)]
  rw [List.disjoint_left]
  intro x hx1 hx2
  obtain ⟨i, c⟩ := x
  simp only [List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hx1 hx2
  rcases hx1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hx2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    exact hab (h1.symm.trans h2)

/-- A valid block encodes `g` distinct pairs of its domain. -/
theorem rBSet_some (P : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ) (L : List (ℕ × Bool))
    (h : rBSet P r φ b = some L) :
    L.length = rgAt (tZ P.n) r b.1 b.2 ∧ L.Nodup ∧ ∀ x ∈ L, x ∈ rDom P b.1 b.2 := by
  have hc := RCode_lt_of_some P r φ b L h
  have hL := RCode_eq_map P r φ b L h
  obtain ⟨h1, h2, h3⟩ := RingCSP.Cont.SC.unrankSub_spec _ _ _ hc
  subst hL
  refine ⟨by rw [List.length_map]; exact h1, ?_, ?_⟩
  · exact List.Nodup.map_on
      (fun x hx y hy hxy => RCode_getD_inj _ (rDom_nodup P b.1 b.2) (h3 x hx) (h3 y hy) hxy)
      h2.nodup
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [List.getD_eq_getElem _ _ (h3 i hi)]
    exact List.getElem_mem _

/-- The set encoded by a valid block determines its bits (bit values `≤ 1`). -/
theorem rBSet_inj (P : Digraph) (r : List ℕ) (φ φ' : ℕ → ℕ) (hφ : ∀ x, φ x ≤ 1)
    (hφ' : ∀ x, φ' x ≤ 1) (b : ℕ × ℕ) (L L' : List (ℕ × Bool)) (h : rBSet P r φ b = some L)
    (h' : rBSet P r φ' b = some L') (hLL : L.toFinset = L'.toFinset) :
    ∀ i < rBits P r b, φ (rOff P r b + i) = φ' (rOff P r b + i) := by
  have hc := RCode_lt_of_some P r φ b L h
  have hc' := RCode_lt_of_some P r φ' b L' h'
  have hL := RCode_eq_map P r φ b L h
  have hL' := RCode_eq_map P r φ' b L' h'
  obtain ⟨_, _, h3⟩ := RingCSP.Cont.SC.unrankSub_spec _ _ _ hc
  obtain ⟨_, _, h3'⟩ := RingCSP.Cont.SC.unrankSub_spec _ _ _ hc'
  have hS : (unrankSub (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) (rBVal P r φ b)).toFinset
      = (unrankSub (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) (rBVal P r φ' b)).toFinset := by
    apply RCode_image_inj _ (rDom_nodup P b.1 b.2)
    · intro x hx; exact h3 x (List.mem_toFinset.1 hx)
    · intro x hx; exact h3' x (List.mem_toFinset.1 hx)
    · rw [← RCode_toFinset_map, ← RCode_toFinset_map, ← hL, ← hL']
      exact hLL
  have hcc : rBVal P r φ b = rBVal P r φ' b :=
    ((RingCSP.Cont.SC.unrankSub_bijOn (rDom P b.1 b.2).length
      (rgAt (tZ P.n) r b.1 b.2)).injOn (Set.mem_Iio.2 hc) (Set.mem_Iio.2 hc') hS)
  have hval := hcc
  unfold rBVal at hval
  have hmem : ∀ ψ : ℕ → ℕ, (∀ x, ψ x ≤ 1) →
      ((List.range (rBits P r b)).map fun i => ψ (rOff P r b + i)) ∈
        {vs : List ℕ | vs.length = rBits P r b ∧ ∀ v ∈ vs, v < 2} := by
    intro ψ hψ
    refine ⟨by simp, fun v hv => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
    have := hψ (rOff P r b + i)
    omega
  have hlist := (RingCSP.Cont.SC.ofBitsL_bijOn (rBits P r b)).injOn
    (hmem φ hφ) (hmem φ' hφ') hval
  intro i hi
  have := congrArg (fun l => l[i]?) hlist
  simpa [List.getElem?_map, List.getElem?_range, hi] using this

/-- Every `g`-subset of the domain is encoded by some bits of the block. -/
theorem rBSet_surj (P : Digraph) (r : List ℕ) (b : ℕ × ℕ) (T : Finset (ℕ × Bool))
    (hT : T ⊆ (rDom P b.1 b.2).toFinset) (hcard : T.card = rgAt (tZ P.n) r b.1 b.2) :
    ∃ bits : List Bool, bits.length = rBits P r b ∧
      ∀ φ : ℕ → ℕ, (∀ i < rBits P r b, φ (rOff P r b + i) = (bits.getD i false).toNat) →
        ∃ L, rBSet P r φ b = some L ∧ L.toFinset = T := by
  classical
  have hD := rDom_nodup P b.1 b.2
  obtain ⟨U, hUdef⟩ : ∃ U : Finset ℕ, U = (Finset.range (rDom P b.1 b.2).length).filter
      (fun i => (rDom P b.1 b.2).getD i (0, false) ∈ T) := ⟨_, rfl⟩
  have hUlt : ∀ x ∈ U, x < (rDom P b.1 b.2).length := by
    intro x hx
    rw [hUdef] at hx
    exact Finset.mem_range.1 (Finset.mem_filter.1 hx).1
  have hUimg : U.image (fun j => (rDom P b.1 b.2).getD j (0, false)) = T := by
    rw [hUdef]
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hx
      have hxD : x ∈ rDom P b.1 b.2 := List.mem_toFinset.1 (hT hx)
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 hxD
      refine ⟨i, ⟨hi, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ hi, hix]
        exact hx
      · rw [List.getD_eq_getElem _ _ hi, hix]
  have hcardU : U.card = rgAt (tZ P.n) r b.1 b.2 := by
    have hinj : Set.InjOn (fun j => (rDom P b.1 b.2).getD j (0, false)) (U : Set ℕ) :=
      fun x hx y hy hxy => RCode_getD_inj _ hD (hUlt x hx) (hUlt y hy) hxy
    have h := Finset.card_image_of_injOn hinj
    rw [hUimg, hcard] at h
    exact h.symm
  have hUmem : U ∈ (Finset.range (rDom P b.1 b.2).length).powersetCard
      (rgAt (tZ P.n) r b.1 b.2) :=
    Finset.mem_powersetCard.2 ⟨fun x hx => Finset.mem_range.2 (hUlt x hx), hcardU⟩
  obtain ⟨c, hc, hcU⟩ := (RingCSP.Cont.SC.unrankSub_bijOn (rDom P b.1 b.2).length
    (rgAt (tZ P.n) r b.1 b.2)).surjOn (Finset.mem_coe.2 hUmem)
  have hcU' : (unrankSub (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) c).toFinset = U := hcU
  have hcC : c < 2 ^ rBits P r b :=
    lt_of_lt_of_le (Set.mem_Iio.1 hc) (RingCSP.Cont.SC.choose_le_two_pow_blkBits _ _)
  obtain ⟨vs, hvs, hval⟩ := (RingCSP.Cont.SC.ofBitsL_bijOn (rBits P r b)).surjOn
    (Set.mem_Iio.2 hcC)
  obtain ⟨hl, hv⟩ := hvs
  refine ⟨vs.map (fun v => decide (v ≠ 0)), by simp [hl], ?_⟩
  intro φ hφ
  have hlist : (List.range (rBits P r b)).map (fun i => φ (rOff P r b + i)) = vs := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      have hi0 : i < rBits P r b := by simpa [hl] using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [hφ i hi0]
      have hvi : vs[i] < 2 := hv _ (List.getElem_mem _)
      have hi' : i < (vs.map fun v => decide (v ≠ 0)).length := by simpa using h2
      rw [List.getD_eq_getElem _ _ hi', List.getElem_map]
      rcases (show vs[i] = 0 ∨ vs[i] = 1 by omega) with h0 | h0 <;> simp [h0]
  have hrv : rBVal P r φ b = c := by
    unfold rBVal
    rw [hlist]
    exact hval
  have hlt : rBVal P r φ b < Nat.choose (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) := by
    rw [hrv]
    exact Set.mem_Iio.1 hc
  refine ⟨(unrankSub (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2) c).map
    (fun i => (rDom P b.1 b.2).getD i (0, false)), ?_, ?_⟩
  · unfold rBSet
    rw [if_pos hlt, hrv]
  · rw [RCode_toFinset_map, hcU', hUimg]

end RingCSP.TspRand
