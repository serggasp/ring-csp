module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpecCont RingCSPSpecUniform Finset

private def gS (A : List ℕ) : List (List ℕ) := A.dedup.sublists.filter fun s => decide (s ≠ [])

private theorem covToPack_sets (I : CovInst) : (covToPack I).sets = I.sets.flatMap gS := rfl

private theorem mem_gS {A s : List ℕ} : s ∈ gS A ↔ s.Sublist A.dedup ∧ s ≠ [] := by
  simp [gS, List.mem_sublists]

private theorem J_get_mem (I : CovInst) {i : ℕ} (hi : i < (covToPack I).m) :
    (covToPack I).sets.getD i [] ∈ (covToPack I).sets := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

private theorem J_wtOf (I : CovInst) {i : ℕ} (hi : i < (covToPack I).m) :
    (covToPack I).wtOf i = (((covToPack I).sets.getD i []).map fun v => I.u.getD v 0).sum := by
  have hwt : (covToPack I).wt = (covToPack I).sets.map
      fun s => (s.map fun v => I.u.getD v 0).sum := rfl
  have hi' : i < (covToPack I).sets.length := hi
  unfold PackInst.wtOf
  rw [hwt, List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi']
  simp

private theorem I_setOf (I : CovInst) {a : ℕ} (ha : a < I.m) :
    I.setOf a = (I.sets[a]'ha).toFinset := by
  unfold CovInst.setOf; rw [List.getD_eq_getElem _ _ ha]

private theorem J_parent (I : CovInst) {i : ℕ} (hi : i < (covToPack I).m) :
    ∃ (a : ℕ) (ha : a < I.m), (covToPack I).sets.getD i [] ∈ gS (I.sets[a]'ha) := by
  have h := J_get_mem I hi
  rw [covToPack_sets, List.mem_flatMap] at h
  obtain ⟨A, hA, hs⟩ := h
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hA
  exact ⟨a, ha, hs⟩

private theorem F1 (I : CovInst) {i : ℕ} (hi : i < (covToPack I).m) :
    ∃ a < I.m, (covToPack I).setOf i ⊆ I.setOf a ∧ ((covToPack I).setOf i).Nonempty ∧
      (covToPack I).wtOf i = ∑ v ∈ (covToPack I).setOf i, I.u.getD v 0 := by
  obtain ⟨a, ha, hs⟩ := J_parent I hi
  rw [mem_gS] at hs
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · rw [I_setOf I ha]
    intro v hv
    have : v ∈ (covToPack I).sets.getD i [] := by simpa [PackInst.setOf] using hv
    simpa using (List.mem_dedup.1 (hs.1.subset this))
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hs.2
    exact ⟨x, by simpa [PackInst.setOf] using hx⟩
  · rw [J_wtOf I hi]
    have hnd : ((covToPack I).sets.getD i []).Nodup := hs.1.nodup (List.nodup_dedup _)
    exact (List.sum_toFinset _ hnd).symm

private theorem F2 (I : CovInst) {a : ℕ} (ha : a < I.m) {T : Finset ℕ} (hT : T ⊆ I.setOf a)
    (hne : T.Nonempty) : ∃ i < (covToPack I).m, (covToPack I).setOf i = T := by
  rw [I_setOf I ha] at hT
  set s := (I.sets[a]'ha).dedup.filter (fun v => decide (v ∈ T)) with hs
  have hsT : s.toFinset = T := by
    ext v
    simp only [hs, List.mem_toFinset, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by simpa using hT h, h⟩
  have hsg : s ∈ gS (I.sets[a]'ha) := by
    rw [mem_gS]
    refine ⟨List.filter_sublist, ?_⟩
    obtain ⟨x, hx⟩ := hne
    intro h0
    have : x ∈ s.toFinset := by rw [hsT]; exact hx
    simp [h0] at this
  have hmem : s ∈ (covToPack I).sets := by
    rw [covToPack_sets, List.mem_flatMap]
    exact ⟨_, List.getElem_mem ha, hsg⟩
  obtain ⟨i, hi, hsi⟩ := List.mem_iff_getElem.1 hmem
  refine ⟨i, hi, ?_⟩
  unfold PackInst.setOf
  rw [List.getD_eq_getElem _ _ hi, hsi, hsT]

private theorem step1 (I : CovInst) {P : Finset ℕ} (hP : (covToPack I).IsPacking P) :
    ∃ S, I.Feasible S ∧ (covToPack I).weight P ≤ I.value S := by
  obtain ⟨hlt, hcard, hdisj⟩ := hP
  have hF : ∀ i ∈ P, ∃ a < I.m, (covToPack I).setOf i ⊆ I.setOf a ∧
      ((covToPack I).setOf i).Nonempty ∧
      (covToPack I).wtOf i = ∑ v ∈ (covToPack I).setOf i, I.u.getD v 0 :=
    fun i hi => F1 I (hlt i hi)
  choose! π hπ using hF
  refine ⟨P.image π, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    exact (hπ i hi).1
  · exact (Finset.card_image_le).trans hcard
  · unfold PackInst.weight CovInst.value
    calc ∑ i ∈ P, (covToPack I).wtOf i
        = ∑ i ∈ P, ∑ v ∈ (covToPack I).setOf i, I.u.getD v 0 :=
          Finset.sum_congr rfl fun i hi => (hπ i hi).2.2.2
      _ = ∑ v ∈ P.biUnion (covToPack I).setOf, I.u.getD v 0 :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ v ∈ (P.image π).biUnion I.setOf, I.u.getD v 0 := by
          apply Finset.sum_le_sum_of_subset
          intro v hv
          obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.1 hv
          exact Finset.mem_biUnion.2 ⟨π i, Finset.mem_image_of_mem _ hi, (hπ i hi).2.1 hvi⟩

private theorem step2 (I : CovInst) {S : Finset ℕ} (hS : I.Feasible S) :
    ∃ P, (covToPack I).IsPacking P ∧ (covToPack I).weight P = I.value S := by
  obtain ⟨hlt, hcard⟩ := hS
  classical
  let T : ℕ → Finset ℕ := fun a => (I.setOf a).filter fun v => ∀ a' ∈ S, v ∈ I.setOf a' → a ≤ a'
  have hTsub : ∀ a, T a ⊆ I.setOf a := fun a => Finset.filter_subset _ _
  have hTdisj : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → Disjoint (T a) (T a') := by
    intro a ha a' ha' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [T, Finset.mem_filter] at hv hv'
    exact hne (le_antisymm (hv.2 a' ha' hv'.1) (hv'.2 a ha hv.1))
  set S' := S.filter fun a => (T a).Nonempty with hS'
  have hF : ∀ a ∈ S', ∃ i < (covToPack I).m, (covToPack I).setOf i = T a := by
    intro a ha
    rw [hS', Finset.mem_filter] at ha
    exact F2 I (hlt a ha.1) (hTsub a) ha.2
  choose! ι hι using hF
  have hinj : Set.InjOn ι S' := by
    intro a ha a' ha' h
    by_contra hne
    have hd := hTdisj a (Finset.mem_filter.1 ha).1 a' (Finset.mem_filter.1 ha').1 hne
    have e : T a = T a' := by rw [← (hι a ha).2, ← (hι a' ha').2, h]
    rw [e] at hd
    have hn := (Finset.mem_filter.1 ha').2
    exact (Finset.disjoint_self_iff_empty _).1 hd ▸ hn |>.ne_empty rfl |>.elim
  refine ⟨S'.image ι, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    exact (hι a ha).1
  · exact (Finset.card_image_of_injOn hinj).le.trans ((Finset.card_filter_le _ _).trans hcard)
  · intro i hi i' hi' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi')
    have hne' : a ≠ a' := fun h => hne (by rw [h])
    show Disjoint ((covToPack I).setOf (ι a)) ((covToPack I).setOf (ι a'))
    rw [(hι a ha).2, (hι a' ha').2]
    exact hTdisj a (Finset.mem_filter.1 ha).1 a' (Finset.mem_filter.1 ha').1 hne'
  · unfold PackInst.weight CovInst.value
    have hU : S'.biUnion T = S.biUnion I.setOf := by
      ext v
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨a, ha, hv⟩
        exact ⟨a, (Finset.mem_filter.1 ha).1, hTsub a hv⟩
      · rintro ⟨a, ha, hv⟩
        have hne : (S.filter fun a => v ∈ I.setOf a).Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, hv⟩⟩
        set a0 := (S.filter fun a => v ∈ I.setOf a).min' hne with ha0
        have h0 := Finset.min'_mem _ hne
        rw [← ha0, Finset.mem_filter] at h0
        have hvT : v ∈ T a0 := by
          simp only [T, Finset.mem_filter]
          refine ⟨h0.2, fun a' ha' hva' => ?_⟩
          exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ha', hva'⟩)
        exact ⟨a0, Finset.mem_filter.2 ⟨h0.1, ⟨v, hvT⟩⟩, hvT⟩
    rw [← hU, Finset.sum_biUnion (fun a ha a' ha' hne => hTdisj a (Finset.mem_filter.1 ha).1 a'
      (Finset.mem_filter.1 ha').1 hne), Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨b, hb, hb2, hb3, hb4⟩ := F1 I (hι a ha).1
    rw [hb4, (hι a ha).2]

theorem covToPack_isMax (I : CovInst) (hI : I.WellFormed) (v : ℕ) :
    IsMax v (covToPack I).IsPacking (covToPack I).weight ↔ IsMax v I.Feasible I.value := by
  constructor
  · rintro ⟨⟨P, hP, hPv⟩, hmax⟩
    obtain ⟨S, hS, hle⟩ := step1 I hP
    refine ⟨⟨S, hS, le_antisymm ?_ (hPv ▸ hle)⟩, ?_⟩
    · obtain ⟨P', hP', hw⟩ := step2 I hS
      exact hw ▸ hmax P' hP'
    · intro S' hS'
      obtain ⟨P', hP', hw⟩ := step2 I hS'
      exact hw ▸ hmax P' hP'
  · rintro ⟨⟨S, hS, hSv⟩, hmax⟩
    refine ⟨⟨(step2 I hS).choose, (step2 I hS).choose_spec.1, ?_⟩, ?_⟩
    · rw [(step2 I hS).choose_spec.2, hSv]
    · intro P hP
      obtain ⟨S', hS', hle⟩ := step1 I hP
      exact hle.trans (hmax S' hS')

theorem covToPack_k (I : CovInst) : (covToPack I).k = I.k := rfl

theorem covToPack_wf (I : CovInst) (hI : I.WellFormed) : (covToPack I).WellFormed := by
  refine ⟨by simp [covToPack], ?_⟩
  intro x hx
  have hwt : (covToPack I).wt = (covToPack I).sets.map
      fun s => (s.map fun v => I.u.getD v 0).sum := rfl
  rw [hwt, List.mem_map] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  rw [covToPack_sets, List.mem_flatMap] at hs
  obtain ⟨A, hA, hsA⟩ := hs
  rw [mem_gS] at hsA
  have hsub : ∀ v ∈ s, v ∈ A := fun v hv => List.mem_dedup.1 (hsA.1.subset hv)
  have h1 : ∀ v ∈ s, I.u.getD v 0 ≤ I.W := by
    intro v hv
    have hv' := hI.1 A hA v (hsub v hv)
    rw [List.getD_eq_getElem _ _ hv']
    exact hI.2 _ (List.getElem_mem hv')
  have h2 : s.length ≤ A.length := (hsA.1.length_le).trans (List.dedup_sublist A).length_le
  have h3 : A.length ≤ (I.sets.map List.length).foldr max 0 := by
    have : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
      intro l x hx
      induction l with
      | nil => simp at hx
      | cons y l ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_max_left _ _
        · exact (ih hx).trans (le_max_right _ _)
    exact this _ _ (List.mem_map_of_mem hA)
  calc (s.map fun v => I.u.getD v 0).sum ≤ s.length • I.W := by
        have := List.sum_le_length_nsmul (s.map fun v => I.u.getD v 0) I.W (by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
          exact h1 v hv)
        simpa using this
    _ = s.length * I.W := rfl
    _ ≤ ((I.sets.map List.length).foldr max 0) * I.W := Nat.mul_le_mul_right _ (h2.trans h3)
    _ = (covToPack I).W := by simp only [covToPack]; ring

theorem covToPack_card (d : ℕ) (I : CovInst) (hd : ∀ i < I.m, (I.setOf i).card ≤ d) :
    ∀ i < (covToPack I).m, ((covToPack I).setOf i).card ≤ d := by
  intro i hi
  obtain ⟨a, ha, hs, -, -⟩ := F1 I hi
  exact (Finset.card_le_card hs).trans (hd a ha)

private theorem enc_len (k : ℕ) : (encNat k).length = 2 * k.size + 1 := by
  unfold encNat
  rw [List.length_append, List.length_flatMap, ← Nat.size_eq_bits_len]
  simp
  omega

private theorem encs_len (l : List ℕ) :
    (encNats l).length = (l.map fun k => 2 * k.size + 1).sum := by
  unfold encNats
  rw [List.length_flatMap]
  simp [enc_len]

private theorem len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  rw [encs_len]
  induction l with
  | nil => simp
  | cons a l ih => simp; omega

private theorem lt_pow_of_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x < 2 ^ (encNats l).length := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · refine lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [enc_len]; omega
    · exact lt_of_lt_of_le (ih hx) (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem encs_le (l : List ℕ) (E : ℕ) (h : ∀ y ∈ l, y < 2 ^ E) :
    (encNats l).length ≤ l.length * (2 * E + 1) := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
    have hx : x.size ≤ E := Nat.size_le.mpr (h x (by simp))
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    rw [enc_len]
    nlinarith

private theorem foldr_max_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons]
    exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem set_len_le_nats (I : CovInst) {A : List ℕ} (hA : A ∈ I.sets) :
    A.length + 1 ≤ I.nats.length := by
  unfold CovInst.nats
  have h1 : (A.length :: A).length ≤ (I.sets.map fun A => A.length :: A).flatten.length := by
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hA))
  simp only [List.length_append, List.length_cons] at h1 ⊢
  omega

theorem covToPack_W (I : CovInst) : (covToPack I).W ≤ I.W * ((encNats I.nats).length + 1) := by
  show I.W * (I.sets.map List.length).foldr max 0 ≤ _
  refine Nat.mul_le_mul_left _ ?_
  have := foldr_max_le (I.sets.map List.length) (encNats I.nats).length (by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    have := set_len_le_nats I hA
    have := len_le_enc I.nats
    omega)
  omega

private theorem dedup_le (d : ℕ) (I : CovInst) (hd : ∀ i < I.m, (I.setOf i).card ≤ d)
    {A : List ℕ} (hA : A ∈ I.sets) : A.dedup.length ≤ d := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hA
  have := hd a ha
  rw [I_setOf I ha, List.card_toFinset] at this
  exact this

private theorem sets_len_le (ls : List (List ℕ)) :
    ls.length ≤ (ls.map fun A => A.length :: A).flatten.length := by
  induction ls with
  | nil => simp
  | cons A ls ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_cons]
    omega

private theorem J_m_le (d : ℕ) (I : CovInst) (hd : ∀ i < I.m, (I.setOf i).card ≤ d) :
    (covToPack I).m ≤ I.m * 2 ^ d := by
  show (I.sets.flatMap gS).length ≤ I.sets.length * 2 ^ d
  rw [List.length_flatMap]
  have := List.sum_le_length_nsmul (I.sets.map fun A => (gS A).length) (2 ^ d) (by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    calc (gS A).length ≤ A.dedup.sublists.length := List.length_filter_le _ _
      _ = 2 ^ A.dedup.length := List.length_sublists _
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (dedup_le d I hd hA))
  simpa using this

private theorem J_set_facts (d : ℕ) (I : CovInst) (hd : ∀ i < I.m, (I.setOf i).card ≤ d)
    {s : List ℕ} (hs : s ∈ (covToPack I).sets) :
    s.length ≤ d ∧ (∀ v ∈ s, v ∈ I.nats) ∧
      (s.map fun v => I.u.getD v 0).sum ≤ d * 2 ^ (encNats I.nats).length := by
  rw [covToPack_sets, List.mem_flatMap] at hs
  obtain ⟨A, hA, hsA⟩ := hs
  rw [mem_gS] at hsA
  have h1 : s.length ≤ d :=
    hsA.1.length_le.trans (dedup_le d I hd hA)
  have hAn : ∀ v ∈ A, v ∈ I.nats := by
    intro v hv
    unfold CovInst.nats
    simp only [List.mem_append]
    right
    rw [List.mem_flatten]
    exact ⟨A.length :: A, List.mem_map_of_mem hA, List.mem_cons_of_mem _ hv⟩
  have hsub : ∀ v ∈ s, v ∈ A := fun v hv => List.mem_dedup.1 (hsA.1.subset hv)
  refine ⟨h1, fun v hv => hAn v (hsub v hv), ?_⟩
  have := List.sum_le_length_nsmul (s.map fun v => I.u.getD v 0) (2 ^ (encNats I.nats).length) (by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    by_cases hv' : v < I.u.length
    · rw [List.getD_eq_getElem _ _ hv']
      refine (lt_pow_of_mem _ _ ?_).le
      unfold CovInst.nats
      simp only [List.mem_append]
      left; left; right
      exact List.getElem_mem hv'
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _)
  simp only [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ h1)

private theorem dsq_le (d : ℕ) : (d + 2) ^ 2 ≤ 5 * 2 ^ d := by
  induction d with
  | zero => norm_num
  | succ n ih =>
    have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [e]; nlinarith

private theorem arith (d L : ℕ) (hL : 2 ≤ L) :
    (3 + L * 2 ^ d * (d + 2)) * (4 * L + 2 * d + 1) ≤ 4 ^ (d + 1) * (L + 1) ^ 3 := by
  have h1 := dsq_le d
  have h2 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ (d + 1) = 4 * (2 ^ d * 2 ^ d) := by
    rw [pow_succ, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow, ← pow_add]
    rw [← two_mul, pow_mul']; ring_nf
  set T := 2 ^ d with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  rw [h4]
  have e1 : (d + 2) * (4 * L + 2 * d + 1) ≤ 8 * L * T + 10 * T := by nlinarith
  have e2 : (3 + L * T * (d + 2)) * (4 * L + 2 * d + 1)
      = 3 * (4 * L + 2 * d + 1) + L * T * ((d + 2) * (4 * L + 2 * d + 1)) := by ring
  rw [e2]
  have e3 : L * T * ((d + 2) * (4 * L + 2 * d + 1)) ≤ L * T * (8 * L * T + 10 * T) :=
    Nat.mul_le_mul_left _ e1
  have hTT : T ≤ T * T := Nat.le_mul_self T
  have hTT1 : 1 ≤ T * T := hT1.trans hTT
  have e4 : 3 * (4 * L + 2 * d + 1) ≤ T * T * (12 * L + 6) := by nlinarith
  have e5 : L * T * (8 * L * T + 10 * T) + T * T * (12 * L + 6) ≤ 4 * (T * T) * (L + 1) ^ 3 := by
    have : 8 * L ^ 2 + 22 * L + 6 ≤ 4 * (L + 1) ^ 3 := by nlinarith
    calc L * T * (8 * L * T + 10 * T) + T * T * (12 * L + 6)
        = T * T * (8 * L ^ 2 + 22 * L + 6) := by ring
      _ ≤ T * T * (4 * (L + 1) ^ 3) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  omega

theorem covToPack_len (d : ℕ) (I : CovInst) (hd : ∀ i < I.m, (I.setOf i).card ≤ d) :
    (encNats (covToPack I).nats).length ≤ 4 ^ (d + 1) * ((encNats I.nats).length + 1) ^ 3 := by
  set L := (encNats I.nats).length with hLdef
  have hL3 : 3 ≤ L := by
    have h1 := len_le_enc I.nats
    have h2 : 3 ≤ I.nats.length := by
      unfold CovInst.nats; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    omega
  have hmL : I.m ≤ L := by
    have h1 := len_le_enc I.nats
    have h2 := sets_len_le I.sets
    have h3 : (I.sets.map fun A => A.length :: A).flatten.length ≤ I.nats.length := by
      unfold CovInst.nats; simp only [List.length_append]; omega
    show I.sets.length ≤ L
    omega
  have hJm : (covToPack I).m ≤ L * 2 ^ d :=
    (J_m_le d I hd).trans (Nat.mul_le_mul_right _ hmL)
  have hfacts : ∀ s ∈ (covToPack I).sets, s.length ≤ d ∧ (∀ v ∈ s, v ∈ I.nats) ∧
      (s.map fun v => I.u.getD v 0).sum ≤ d * 2 ^ L := fun s hs => J_set_facts d I hd hs
  have hdlt : d < 2 ^ d := Nat.lt_two_pow_self
  have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
  have hpos : 0 < 2 ^ L := by positivity
  -- all numbers are small
  have hmem : ∀ x ∈ (covToPack I).nats, x < 2 ^ (2 * L + d) := by
    intro x hx
    have hp : 2 ^ (2 * L + d) = 2 ^ L * 2 ^ L * 2 ^ d := by rw [pow_add, two_mul, pow_add]
    have hA1 : 2 ^ L ≤ 2 ^ L * 2 ^ L * 2 ^ d :=
      (Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hA2 : 2 ^ L * 2 ^ d ≤ 2 ^ L * 2 ^ L * 2 ^ d :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hpos)
    unfold PackInst.nats at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hx) | hx
    · -- k
      have : I.k < 2 ^ L := lt_pow_of_mem _ _ (by
        unfold CovInst.nats; simp)
      show I.k < _
      rw [hp]
      exact this.trans_le hA1
    · -- W
      have hW : I.W < 2 ^ L := lt_pow_of_mem _ _ (by unfold CovInst.nats; simp)
      have hl : (I.sets.map List.length).foldr max 0 ≤ L := by
        apply foldr_max_le
        intro x hx
        obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
        have := set_len_le_nats I hA
        have := len_le_enc I.nats
        omega
      show I.W * (I.sets.map List.length).foldr max 0 < _
      rw [hp]
      calc I.W * (I.sets.map List.length).foldr max 0 ≤ I.W * L := Nat.mul_le_mul_left _ hl
        _ < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' hW hLlt
        _ ≤ 2 ^ L * 2 ^ L * 2 ^ d := Nat.le_mul_of_pos_right _ (by positivity)
    · -- m
      show (covToPack I).m < _
      rw [hp]
      calc (covToPack I).m ≤ L * 2 ^ d := hJm
        _ < 2 ^ L * 2 ^ d := Nat.mul_lt_mul_of_pos_right hLlt (by positivity)
        _ ≤ 2 ^ L * 2 ^ L * 2 ^ d := hA2
    · -- sets
      rw [List.mem_flatten] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
      obtain ⟨h1, h2, -⟩ := hfacts s hs
      rw [hp]
      rcases List.mem_cons.1 hxl with rfl | hxs
      · calc s.length ≤ d := h1
          _ < 2 ^ d := hdlt
          _ ≤ 2 ^ L * 2 ^ L * 2 ^ d := Nat.le_mul_of_pos_left _ (by positivity)
      · calc x < 2 ^ L := lt_pow_of_mem _ _ (h2 x hxs)
          _ ≤ 2 ^ L * 2 ^ L * 2 ^ d := hA1
    · -- weights
      have hwt : (covToPack I).wt = (covToPack I).sets.map
          fun s => (s.map fun v => I.u.getD v 0).sum := rfl
      rw [hwt] at hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, -, h3⟩ := hfacts s hs
      rw [hp]
      calc (s.map fun v => I.u.getD v 0).sum ≤ d * 2 ^ L := h3
        _ < 2 ^ d * 2 ^ L := Nat.mul_lt_mul_of_pos_right hdlt hpos
        _ = 2 ^ L * 2 ^ d := mul_comm _ _
        _ ≤ 2 ^ L * 2 ^ L * 2 ^ d := hA2
  have hlen : (covToPack I).nats.length ≤ 3 + (covToPack I).m * (d + 2) := by
    unfold PackInst.nats
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hwl : (covToPack I).wt.length = (covToPack I).m := by simp [covToPack, PackInst.m]
    have hfl : ((covToPack I).sets.map fun A => A.length :: A).flatten.length ≤
        (covToPack I).m * (d + 1) := by
      rw [List.length_flatten, List.map_map]
      have := List.sum_le_length_nsmul
        ((covToPack I).sets.map ((List.length ∘ fun A => A.length :: A))) (d + 1) (by
          intro x hx
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
          have := (hfacts s hs).1
          simp; omega)
      simpa [PackInst.m] using this
    have : (covToPack I).sets.length = (covToPack I).m := rfl
    have h2 : (covToPack I).m * (d + 2) = (covToPack I).m * (d + 1) + (covToPack I).m := by ring
    omega
  have h1 := encs_le _ _ hmem
  refine h1.trans ?_
  have hmono : (covToPack I).nats.length * (2 * (2 * L + d) + 1) ≤
      (3 + L * 2 ^ d * (d + 2)) * (4 * L + 2 * d + 1) := by
    have : 2 * (2 * L + d) + 1 = 4 * L + 2 * d + 1 := by ring
    rw [this]
    refine Nat.mul_le_mul ?_ le_rfl
    calc (covToPack I).nats.length ≤ 3 + (covToPack I).m * (d + 2) := hlen
      _ ≤ 3 + L * 2 ^ d * (d + 2) := by gcongr
  exact hmono.trans (arith d L (by omega))

end RingCSP.Cont.Pack
