module

public import RingCSP.Cont.TTriples

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

/-! ## Hamiltonian cycles as tours -/

section TourBasics

variable {G : Digraph}

theorem tS_succN_lt (s : Fin G.n → Fin G.n) (hn : 0 < G.n) (v : ℕ) : succN G s v < G.n := by
  unfold succN; split_ifs <;> simp [hn]

theorem tS_tourV_succ (s : Fin G.n → Fin G.n) (k : ℕ) :
    tourV G s (k + 1) = succN G s (tourV G s k) := by
  unfold tourV; rw [Function.iterate_succ_apply']

theorem tS_tourV_eq (s : Fin G.n → Fin G.n) (hn : 0 < G.n) (k : ℕ) :
    tourV G s k = ((s^[k] ⟨0, hn⟩ : Fin G.n) : ℕ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tS_tourV_succ, ih, Function.iterate_succ_apply']
    unfold succN; simp

theorem tS_ham_inj (s : Fin G.n → Fin G.n) (hs : G.IsHam s) (hn : 2 ≤ G.n) :
    Function.Injective s := by
  rw [Finite.injective_iff_surjective]
  intro w
  obtain ⟨j, hj⟩ := hs.2 (s w) w
  cases j with
  | zero =>
    exfalso
    -- the orbit of `w` is `{w}`
    have hfix : s w = w := hj
    have hall : ∀ k, s^[k] w = w := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
    have h0 : (⟨0, by omega⟩ : Fin G.n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    obtain ⟨k0, hk0⟩ := hs.2 w ⟨0, by omega⟩
    obtain ⟨k1, hk1⟩ := hs.2 w ⟨1, by omega⟩
    rw [hall] at hk0 hk1
    exact h0 (hk0.symm.trans hk1)
  | succ j =>
    refine ⟨s^[j] (s w), ?_⟩
    rw [← Function.iterate_succ_apply' s]; exact hj

theorem tS_period (s : Fin G.n → Fin G.n) (hs : G.IsHam s) (x : Fin G.n) (p : ℕ) (hp : 0 < p)
    (hx : s^[p] x = x) : G.n ≤ p := by
  have hper : Function.IsPeriodicPt s p x := hx
  have hsurj : ∀ w : Fin G.n, w ∈ (Finset.range p).image (fun m => s^[m] x) := by
    intro w
    obtain ⟨j, hj⟩ := hs.2 x w
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨j % p, Nat.mod_lt _ hp, by rw [hper.iterate_mod_apply]; exact hj⟩
  have : (Finset.univ : Finset (Fin G.n)) ⊆ (Finset.range p).image (fun m => s^[m] x) :=
    fun w _ => hsurj w
  have := Finset.card_le_card this
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.trans (Finset.card_image_le.trans (by simp))

theorem tS_iter_inj (s : Fin G.n → Fin G.n) (hs : G.IsHam s) (hn : 2 ≤ G.n) (x : Fin G.n)
    (i j : ℕ) (hi : i < G.n) (hj : j < G.n) (h : s^[i] x = s^[j] x) : i = j := by
  have hinj := tS_ham_inj s hs hn
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi h.symm (by omega)).symm
  rcases Nat.eq_or_lt_of_le hij with h' | h'
  · exact h'
  exfalso
  have : s^[j - i] x = x := by
    have h2 : s^[j] x = s^[i] (s^[j - i] x) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [h2] at h
    exact ((hinj.iterate i) h).symm
  have := tS_period s hs x (j - i) (by omega) this
  omega

theorem tS_iter_n (s : Fin G.n → Fin G.n) (hs : G.IsHam s) (hn : 2 ≤ G.n) (x : Fin G.n) :
    s^[G.n] x = x := by
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (G.n + 1) => s^[k] x) (by simp)
  have hinj := tS_ham_inj s hs hn
  wlog hlt : (a : ℕ) < b generalizing a b
  · exact this b a (Ne.symm hab) he.symm (by
      have : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
      omega)
  have h1 : s^[(b : ℕ) - a] x = x := by
    have h2 : s^[(b : ℕ)] x = s^[(a : ℕ)] (s^[(b : ℕ) - a] x) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [h2] at he
    exact ((hinj.iterate a) he).symm
  have := tS_period s hs x _ (by omega) h1
  have hb := b.isLt
  have : (b : ℕ) - a = G.n := by omega
  rw [this] at h1; exact h1

end TourBasics

section Tour

variable {G : Digraph} {s : Fin G.n → Fin G.n}

theorem tS_n_eq (hp : padN G.n = G.n) : G.n = 2 ^ tDelta G.n + 1 := by
  unfold padN at hp; omega

theorem tS_delta_pos (n : ℕ) : 1 ≤ tDelta n := le_max_left _ _

theorem tS_two_le (hp : padN G.n = G.n) : 3 ≤ G.n := by
  have h1 := tS_n_eq hp
  have h2 := tS_delta_pos G.n
  have : 2 ≤ 2 ^ tDelta G.n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2
  omega

theorem tS_tourV_lt (hp : padN G.n = G.n) (k : ℕ) : tourV G s k < G.n := by
  rw [tS_tourV_eq s (by have := tS_two_le hp; omega)]; exact Fin.isLt _

theorem tS_tourV_inj (hp : padN G.n = G.n) (hs : G.IsHam s) (i j : ℕ) (hi : i < G.n)
    (hj : j < G.n) (h : tourV G s i = tourV G s j) : i = j := by
  have h3 := tS_two_le hp
  rw [tS_tourV_eq s (by omega), tS_tourV_eq s (by omega)] at h
  exact tS_iter_inj s hs (by omega) _ i j hi hj (Fin.ext h)

theorem tS_tourV_n (hp : padN G.n = G.n) (hs : G.IsHam s) : tourV G s G.n = 0 := by
  have h3 := tS_two_le hp
  rw [tS_tourV_eq s (by omega), tS_iter_n s hs (by omega)]

theorem tS_tourV_zero : tourV G s 0 = 0 := rfl

theorem tS_tourV_surj (hp : padN G.n = G.n) (hs : G.IsHam s) (x : ℕ) (hx : x < G.n) :
    ∃ k < G.n, tourV G s k = x := by
  have hsub : (Finset.range G.n).image (tourV G s) ⊆ Finset.range G.n := by
    intro y hy; simp only [Finset.mem_image, Finset.mem_range] at hy ⊢
    obtain ⟨k, -, rfl⟩ := hy; exact tS_tourV_lt hp k
  have hcard : ((Finset.range G.n).image (tourV G s)).card = G.n := by
    rw [Finset.card_image_of_injOn]; · simp
    intro i hi j hj h
    exact tS_tourV_inj hp hs i j (by simpa using hi) (by simpa using hj) h
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  have : x ∈ (Finset.range G.n).image (tourV G s) := by rw [heq]; simpa using hx
  simpa using this

theorem tS_tourV_arc (hp : padN G.n = G.n) (hs : G.IsHam s) (k : ℕ) :
    G.IsArc (tourV G s k) (tourV G s (k + 1)) := by
  have h3 := tS_two_le hp
  rw [tS_tourV_eq s (by omega), tS_tourV_eq s (by omega), Function.iterate_succ_apply']
  exact hs.1 _

theorem tS_reach (hp : padN G.n = G.n) (hs : G.IsHam s) (j m : ℕ) :
    tourV G s (j + m) ∈ reachLe G m (tourV G s j) := by
  induction m with
  | zero => simp [reachLe]
  | succ m ih =>
    unfold reachLe at ih ⊢
    rw [Function.iterate_succ_apply']
    apply Finset.mem_union_right
    obtain ⟨w, hw⟩ := tS_tourV_arc hp hs (j + m)
    have key : ∀ S : Finset ℕ, tourV G s (j + m) ∈ S → tourV G s (j + m + 1) ∈ outNbrs G S := by
      intro S hS
      unfold outNbrs
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨_, List.mem_filter.2 ⟨hw, by simpa using hS⟩, rfl⟩
    exact key _ ih

end Tour

section Triples

variable {G : Digraph} {s : Fin G.n → Fin G.n}

theorem tS_pow_split (δ ℓ : ℕ) (hℓ : ℓ < δ) : 2 ^ (δ - ℓ) = 2 * 2 ^ (δ - ℓ - 1) := by
  rw [← pow_succ']; congr 1; omega

theorem tS_list_eq_map_range {α : Type*} (L : List α) (d : α) (m : ℕ) (f : ℕ → α)
    (hl : L.length = m) (hf : ∀ i < m, L.getD i d = f i) : L = (List.range m).map f := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have := hf i (by omega)
  rw [List.getD_eq_getElem _ _ h1] at this
  simpa using this

theorem tS_tri_eq (δ ℓ : ℕ) (hℓ : ℓ < δ) :
    tri δ ℓ = (List.range (2 ^ ℓ)).map fun i =>
      (i * 2 ^ (δ - ℓ), i * 2 ^ (δ - ℓ) + 2 ^ (δ - ℓ - 1), (i + 1) * 2 ^ (δ - ℓ)) :=
  tS_list_eq_map_range _ _ _ _ (tri_getD δ ℓ hℓ).1 (tri_getD δ ℓ hℓ).2

theorem tS_mem_tDom (ℓ p q u v w : ℕ) :
    (u, v, w) ∈ tDom G ℓ p q ↔ u < G.n ∧ v < G.n ∧ w < G.n ∧ v % tZ G.n = p ∧ w % tZ G.n = q ∧
      u ≠ v ∧ v ≠ w ∧ v ∈ reachLe G (2 ^ (tDelta G.n - ℓ - 1)) u ∧
      w ∈ reachLe G (2 ^ (tDelta G.n - ℓ - 1)) v ∧
      (ℓ = 0 → u = 0 ∧ (w, 0) ∈ G.arcs.map fun a => (a.1, a.2.1)) := by
  unfold tDom
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨u', hu, v', hv, w', ⟨hw, h⟩, rfl, rfl, rfl⟩; exact ⟨hu, hv, hw, h⟩
  · rintro ⟨hu, hv, hw, h⟩; exact ⟨u, hu, v, hv, w, ⟨hw, h⟩, rfl, rfl, rfl⟩

/-- The tour triple at position `i` of level `ℓ`. -/
def tS_tt (G : Digraph) (s : Fin G.n → Fin G.n) (ℓ i : ℕ) : ℕ × ℕ × ℕ :=
  (tourV G s (i * 2 ^ (tDelta G.n - ℓ)),
    tourV G s (i * 2 ^ (tDelta G.n - ℓ) + 2 ^ (tDelta G.n - ℓ - 1)),
    tourV G s ((i + 1) * 2 ^ (tDelta G.n - ℓ)))

theorem tS_tourTri_eq (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) :
    tourTri G s ℓ = (List.range (2 ^ ℓ)).map (tS_tt G s ℓ) := by
  unfold tourTri; rw [tS_tri_eq _ _ hℓ, List.map_map]; rfl

theorem tS_mem_tourTri (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) (t : ℕ × ℕ × ℕ) :
    t ∈ tourTri G s ℓ ↔ ∃ i < 2 ^ ℓ, tS_tt G s ℓ i = t := by
  rw [tS_tourTri_eq ℓ hℓ]; simp

theorem tS_pos_bound (δ ℓ i : ℕ) (hℓ : ℓ < δ) (hi : i < 2 ^ ℓ) :
    (i + 1) * 2 ^ (δ - ℓ) ≤ 2 ^ δ := by
  calc (i + 1) * 2 ^ (δ - ℓ) ≤ 2 ^ ℓ * 2 ^ (δ - ℓ) := Nat.mul_le_mul_right _ hi
    _ = 2 ^ δ := by rw [← pow_add]; congr 1; omega

theorem tS_tt_mem_dom (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ i : ℕ) (hℓ : ℓ < tDelta G.n)
    (hi : i < 2 ^ ℓ) :
    tS_tt G s ℓ i ∈ tDom G ℓ ((tS_tt G s ℓ i).2.1 % tZ G.n) ((tS_tt G s ℓ i).2.2 % tZ G.n) := by
  have hn := tS_n_eq hp
  have hb := tS_pos_bound _ _ _ hℓ hi
  have hsp := tS_pow_split _ _ hℓ
  have hc : 0 < 2 ^ (tDelta G.n - ℓ - 1) := by positivity
  set c := 2 ^ (tDelta G.n - ℓ - 1)
  set A := i * 2 ^ (tDelta G.n - ℓ)
  have hlast : (i + 1) * 2 ^ (tDelta G.n - ℓ) = A + c + c := by
    simp only [A]; rw [add_mul, hsp]; ring
  unfold tS_tt
  refine (tS_mem_tDom _ _ _ _ _ _).2 ⟨tS_tourV_lt hp _, tS_tourV_lt hp _, tS_tourV_lt hp _, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := tS_tourV_inj hp hs _ _ (by omega) (by omega) h; omega
  · intro h; have := tS_tourV_inj hp hs _ _ (by omega) (by omega) h; omega
  · exact tS_reach hp hs _ _
  · rw [hlast]; exact tS_reach hp hs _ _
  · intro h0
    subst h0
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp only [zero_mul, tS_tourV_zero, true_and]
    have h2 : (0 + 1) * 2 ^ (tDelta G.n - 0) = 2 ^ tDelta G.n := by simp
    rw [h2]
    obtain ⟨w, hw⟩ := tS_tourV_arc hp hs (2 ^ tDelta G.n)
    rw [← hn, tS_tourV_n hp hs] at hw
    exact List.mem_map.2 ⟨_, hw, rfl⟩

end Triples

section TourZ

variable {G : Digraph} {s : Fin G.n → Fin G.n}

theorem tS_tt_eq (ℓ i : ℕ) (hℓ : ℓ < tDelta G.n) :
    tS_tt G s ℓ i = (tourV G s (2 * i * 2 ^ (tDelta G.n - ℓ - 1)),
      tourV G s ((2 * i + 1) * 2 ^ (tDelta G.n - ℓ - 1)),
      tourV G s ((2 * i + 2) * 2 ^ (tDelta G.n - ℓ - 1))) := by
  unfold tS_tt; rw [tS_pow_split _ _ hℓ]
  congr 2 <;> ring_nf

theorem tS_pos_lt (hp : padN G.n = G.n) (ℓ i k : ℕ) (hℓ : ℓ < tDelta G.n) (hi : i < 2 ^ ℓ)
    (hk : k ≤ 2 * i + 2) : k * 2 ^ (tDelta G.n - ℓ - 1) < G.n := by
  have hn := tS_n_eq hp
  have hb := tS_pos_bound _ _ _ hℓ hi
  rw [tS_pow_split _ _ hℓ] at hb
  have : k * 2 ^ (tDelta G.n - ℓ - 1) ≤ (2 * i + 2) * 2 ^ (tDelta G.n - ℓ - 1) :=
    Nat.mul_le_mul_right _ hk
  have : (2 * i + 2) * 2 ^ (tDelta G.n - ℓ - 1) = (i + 1) * (2 * 2 ^ (tDelta G.n - ℓ - 1)) := by
    ring
  omega

theorem tS_tt_inj (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ : ℕ) (hℓ : ℓ < tDelta G.n)
    (i j : ℕ) (hi : i < 2 ^ ℓ) (hj : j < 2 ^ ℓ) :
    ((tS_tt G s ℓ i).2.1 = (tS_tt G s ℓ j).2.1 → i = j) ∧
      ((tS_tt G s ℓ i).2.2 = (tS_tt G s ℓ j).2.2 → i = j) ∧
      (tS_tt G s ℓ i).2.1 ≠ (tS_tt G s ℓ j).2.2 := by
  have hc : 0 < 2 ^ (tDelta G.n - ℓ - 1) := by positivity
  rw [tS_tt_eq ℓ i hℓ, tS_tt_eq ℓ j hℓ]
  simp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := tS_tourV_inj hp hs _ _ (tS_pos_lt hp ℓ i _ hℓ hi (by omega))
      (tS_pos_lt hp ℓ j _ hℓ hj (by omega)) h
    have := Nat.eq_of_mul_eq_mul_right hc this; omega
  · have := tS_tourV_inj hp hs _ _ (tS_pos_lt hp ℓ i _ hℓ hi (by omega))
      (tS_pos_lt hp ℓ j _ hℓ hj (by omega)) h
    have := Nat.eq_of_mul_eq_mul_right hc this; omega
  · have := tS_tourV_inj hp hs _ _ (tS_pos_lt hp ℓ i _ hℓ hi (by omega))
      (tS_pos_lt hp ℓ j _ hℓ hj (by omega)) h
    have := Nat.eq_of_mul_eq_mul_right hc this; omega

theorem tS_tourTri_nodup (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ : ℕ) (hℓ : ℓ < tDelta G.n) :
    (tourTri G s ℓ).Nodup := by
  rw [tS_tourTri_eq ℓ hℓ]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj h
  exact (tS_tt_inj hp hs ℓ hℓ i j (by simpa using hi) (by simpa using hj)).1 (by rw [h])

theorem tS_dom_grp (ℓ p q : ℕ) (t : ℕ × ℕ × ℕ) (ht : t ∈ tDom G ℓ p q) :
    t.2.1 % tZ G.n = p ∧ t.2.2 % tZ G.n = q := by
  obtain ⟨u, v, w⟩ := t
  have := (tS_mem_tDom ℓ p q u v w).1 ht
  exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩

theorem tS_mem_tourZ (ℓ p q : ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ tourZ G s ℓ p q ↔ t ∈ tDom G ℓ p q ∧ t ∈ tourTri G s ℓ := by
  unfold tourZ
  simp only [List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, ⟨hi, h⟩, rfl⟩
    exact ⟨by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi, h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h1
    exact ⟨i, ⟨hi, by rw [List.getD_eq_getElem _ _ hi]; exact h2⟩,
      by rw [List.getD_eq_getElem _ _ hi]⟩

theorem tS_mem_tourZ' (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ p q : ℕ) (hℓ : ℓ < tDelta G.n)
    (t : ℕ × ℕ × ℕ) :
    t ∈ tourZ G s ℓ p q ↔ t ∈ tourTri G s ℓ ∧ t.2.1 % tZ G.n = p ∧ t.2.2 % tZ G.n = q := by
  rw [tS_mem_tourZ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, tS_dom_grp ℓ p q t h1⟩
  · rintro ⟨h2, rfl, rfl⟩
    refine ⟨?_, h2⟩
    obtain ⟨i, hi, rfl⟩ := (tS_mem_tourTri ℓ hℓ t).1 h2
    exact tS_tt_mem_dom hp hs ℓ i hℓ hi

theorem tS_tourZ_nodup (ℓ p q : ℕ) : (tourZ G s ℓ p q).Nodup := by
  unfold tourZ
  refine List.Nodup.map_on ?_ (List.Nodup.filter _ (List.nodup_reverse.2 List.nodup_range))
  intro i hi j hj h
  simp only [List.mem_filter, List.mem_reverse, List.mem_range] at hi hj
  rw [List.getD_eq_getElem _ _ hi.1, List.getD_eq_getElem _ _ hj.1] at h
  exact (List.Nodup.getElem_inj_iff (tDom_nodup G ℓ p q)).1 h

theorem tS_tourZ_perm (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ p q : ℕ) (hℓ : ℓ < tDelta G.n) :
    (tourZ G s ℓ p q).Perm ((tourTri G s ℓ).filter fun t =>
      decide (t.2.1 % tZ G.n = p ∧ t.2.2 % tZ G.n = q)) := by
  rw [List.perm_ext_iff_of_nodup (tS_tourZ_nodup ℓ p q)
    ((tS_tourTri_nodup hp hs ℓ hℓ).filter _)]
  intro t
  rw [tS_mem_tourZ' hp hs ℓ p q hℓ, List.mem_filter, decide_eq_true_eq]

end TourZ

section Sums

theorem tS_sum_filter_cons {α : Type*} (f : α → Bool) (F : α → ℕ) (t : α) (L : List α) :
    (((t :: L).filter f).map F).sum = (if f t then F t else 0) + ((L.filter f).map F).sum := by
  rw [List.filter_cons]; split <;> simp

theorem tS_sum_split {α : Type*} (L : List α) (g : α → ℕ) (z : ℕ) (hz : ∀ t ∈ L, g t < z)
    (P : α → Prop) [DecidablePred P] (F : α → ℕ) :
    ∑ q ∈ range z, ((L.filter fun t => decide (P t ∧ g t = q)).map F).sum =
      ((L.filter fun t => decide (P t)).map F).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [tS_sum_filter_cons, Finset.sum_add_distrib]
    rw [ih (fun t ht => hz t (List.mem_cons_of_mem _ ht))]
    congr 1
    have := hz t (List.mem_cons_self)
    by_cases hP : P t
    · simp only [hP, true_and, decide_eq_true_eq]
      rw [Finset.sum_ite_eq]; simp [this]
    · simp [hP]

theorem tS_listSum_range (z : ℕ) (f : ℕ → ℕ) :
    ((List.range z).map f).sum = ∑ i ∈ range z, f i := by
  induction z with
  | zero => simp
  | succ z ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

end Sums

theorem tS_sum_split0 {α : Type*} (L : List α) (g : α → ℕ) (z : ℕ) (hz : ∀ t ∈ L, g t < z)
    (F : α → ℕ) :
    ∑ q ∈ range z, ((L.filter fun t => decide (g t = q)).map F).sum = (L.map F).sum := by
  have := tS_sum_split L g z hz (fun _ => True) F
  simpa using this

theorem tS_len_eq_sum {α : Type*} (L : List α) : L.length = (L.map fun _ => 1).sum := by simp

theorem tS_mem_allLists (k B : ℕ) (L : List ℕ) :
    L ∈ allLists k B ↔ L.length = k ∧ ∀ x ∈ L, x ≤ B := by
  induction k generalizing L with
  | zero => cases L <;> simp [allLists]
  | succ k ih =>
    cases L with
    | nil => simp [allLists]
    | cons a L =>
      simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨b, hb, M, hM, rfl, rfl⟩
        have := (ih M).1 hM
        exact ⟨by omega, by omega, this.2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨a, by omega, L, (ih L).2 ⟨by omega, h3⟩, rfl, rfl⟩

theorem tS_bList_length (δ z : ℕ) : (bList δ z).length = δ * z * z := by
  unfold bList
  simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

theorem tS_tZ_pos (n : ℕ) (hn : 1 ≤ n) : 0 < tZ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simp; omega
  | some z =>
    simp only [Option.getD_some]
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · subst h0; simp at this; omega
    · exact h0

section Guess

variable {G : Digraph} {s : Fin G.n → Fin G.n}

theorem tS_bIdx_lt (δ z ℓ p q : ℕ) (hℓ : ℓ < δ) (hp : p < z) (hq : q < z) :
    bIdx z ℓ p q < δ * z * z := by
  unfold bIdx
  have h1 : ℓ * z + p < δ * z := by nlinarith
  nlinarith

theorem tS_rAt_tourGuess (ℓ p q : ℕ) (hℓ : ℓ < tDelta G.n) (hpz : p < tZ G.n) (hqz : q < tZ G.n) :
    rAt (tZ G.n) (tourGuess G s) ℓ p q = (tourZ G s ℓ p q).length := by
  have hb := bList_getD (tDelta G.n) (tZ G.n) ℓ p q hℓ hpz hqz
  have hlt := tS_bIdx_lt _ _ _ _ _ hℓ hpz hqz
  unfold rAt tourGuess
  rw [List.getD_eq_getElem _ _ (by simp [tS_bList_length]; exact hlt), List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by rw [tS_bList_length]; exact hlt)] at hb
  rw [hb.2.1]

theorem tS_tourZ_length (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ p q : ℕ) (hℓ : ℓ < tDelta G.n) :
    (tourZ G s ℓ p q).length = ((tourTri G s ℓ).filter fun t =>
      decide (t.2.1 % tZ G.n = p ∧ t.2.2 % tZ G.n = q)).length :=
  (tS_tourZ_perm hp hs ℓ p q hℓ).length_eq

theorem tS_grp_bound (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ h : ℕ) (hℓ : ℓ < tDelta G.n) :
    ((tourTri G s ℓ).filter fun t => decide (t.2.1 % tZ G.n = h ∨ t.2.2 % tZ G.n = h)).length ≤
      grpCard G.n (tZ G.n) h := by
  set L := (tourTri G s ℓ).filter fun t => decide (t.2.1 % tZ G.n = h ∨ t.2.2 % tZ G.n = h)
  let ψ : ℕ × ℕ × ℕ → ℕ := fun t => if t.2.1 % tZ G.n = h then t.2.1 else t.2.2
  have hnd : (L.map ψ).Nodup := by
    refine List.Nodup.map_on ?_ ((tS_tourTri_nodup hp hs ℓ hℓ).filter _)
    intro t ht t' ht' he
    have ht1 := (List.mem_filter.1 ht).1
    have ht1' := (List.mem_filter.1 ht').1
    obtain ⟨i, hi, rfl⟩ := (tS_mem_tourTri ℓ hℓ t).1 ht1
    obtain ⟨j, hj, rfl⟩ := (tS_mem_tourTri ℓ hℓ _).1 ht1'
    have I1 := tS_tt_inj (s := s) hp hs ℓ hℓ i j hi hj
    have I2 := tS_tt_inj (s := s) hp hs ℓ hℓ j i hj hi
    simp only [ψ] at he
    split_ifs at he
    · rw [I1.1 he]
    · exact absurd he I1.2.2
    · exact absurd he.symm I2.2.2
    · rw [I1.2.1 he]
  have hsub : (L.map ψ).toFinset ⊆ (range G.n).filter fun v => v % tZ G.n = h := by
    intro v hv
    simp only [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    have ht2 := List.mem_filter.1 ht
    simp only [decide_eq_true_eq] at ht2
    obtain ⟨i, hi, rfl⟩ := (tS_mem_tourTri ℓ hℓ t).1 ht2.1
    simp only [Finset.mem_filter, Finset.mem_range, ψ]
    unfold tS_tt at ht2 ⊢
    split_ifs with hh
    · exact ⟨tS_tourV_lt hp _, hh⟩
    · exact ⟨tS_tourV_lt hp _, by tauto⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
  exact this

theorem tS_guess_mem (hp : padN G.n = G.n) (hs : G.IsHam s) : tourGuess G s ∈ tGuesses G := by
  have h3 := tS_two_le hp
  have hz := tS_tZ_pos G.n (by omega)
  unfold tGuesses
  rw [List.mem_filter, tS_mem_allLists, decide_eq_true_eq]
  refine ⟨⟨by simp [tourGuess, tS_bList_length], ?_⟩, ?_⟩
  · intro x hx
    simp only [tourGuess, List.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    have hb' : b.1 < tDelta G.n := by
      simp only [bList, List.mem_flatMap, List.mem_map, List.mem_range] at hb
      obtain ⟨ℓ, hℓ, p, -, q, -, rfl⟩ := hb; exact hℓ
    rw [tS_tourZ_length hp hs _ _ _ hb']
    refine (List.length_filter_le _ _).trans ?_
    rw [tS_tourTri_eq _ hb', List.length_map, List.length_range]
    have := tS_pos_bound (tDelta G.n) b.1 0 hb' (by positivity)
    have h1 : 2 ^ b.1 ≤ 2 ^ (tDelta G.n) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have := tS_n_eq hp
    omega
  · intro ℓ hℓ
    have hgrp : ∀ t ∈ tourTri G s ℓ, t.2.1 % tZ G.n < tZ G.n ∧ t.2.2 % tZ G.n < tZ G.n :=
      fun t _ => ⟨Nat.mod_lt _ hz, Nat.mod_lt _ hz⟩
    constructor
    · rw [Finset.sum_congr rfl fun p hp' => Finset.sum_congr rfl fun q hq' =>
        (tS_rAt_tourGuess ℓ p q hℓ (by simpa using hp') (by simpa using hq')).trans
          ((tS_tourZ_length hp hs ℓ p q hℓ).trans (tS_len_eq_sum _))]
      rw [Finset.sum_congr rfl fun p _ => tS_sum_split (tourTri G s ℓ) (fun t => t.2.2 % tZ G.n)
        (tZ G.n) (fun t ht => (hgrp t ht).2) (fun t => t.2.1 % tZ G.n = p) (fun _ => 1)]
      rw [tS_sum_split0 _ (fun t => t.2.1 % tZ G.n) _ (fun t ht => (hgrp t ht).1)]
      rw [← tS_len_eq_sum, tS_tourTri_eq _ hℓ]; simp
    · intro h hh
      have key : ∀ p ∈ range (tZ G.n), ∀ q ∈ range (tZ G.n),
          (if p = h ∨ q = h then rAt (tZ G.n) (tourGuess G s) ℓ p q else 0) =
          (((tourTri G s ℓ).filter fun t => decide (((t.2.1 % tZ G.n = h ∨ t.2.2 % tZ G.n = h) ∧
            t.2.1 % tZ G.n = p) ∧ t.2.2 % tZ G.n = q)).map fun _ => 1).sum := by
        intro p hp' q hq'
        rw [← tS_len_eq_sum]
        split_ifs with hpq
        · rw [tS_rAt_tourGuess ℓ p q hℓ (by simpa using hp') (by simpa using hq'),
            tS_tourZ_length hp hs ℓ p q hℓ]
          congr 1
          apply List.filter_congr
          intro t _
          simp only [decide_eq_decide]
          constructor
          · rintro ⟨rfl, rfl⟩; tauto
          · tauto
        · symm
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro t _
          simp only [decide_eq_true_eq]
          rintro ⟨⟨h1, rfl⟩, rfl⟩
          tauto
      rw [Finset.sum_congr rfl fun p hp' => Finset.sum_congr rfl (key p hp')]
      rw [Finset.sum_congr rfl fun p _ => tS_sum_split (tourTri G s ℓ) (fun t => t.2.2 % tZ G.n)
        (tZ G.n) (fun t ht => (hgrp t ht).2) _ (fun _ => 1)]
      rw [tS_sum_split (tourTri G s ℓ) (fun t => t.2.1 % tZ G.n) _ (fun t ht => (hgrp t ht).1),
        ← tS_len_eq_sum]
      exact tS_grp_bound hp hs ℓ h hℓ

end Guess

section CvalTour

variable {G : Digraph} {s : Fin G.n → Fin G.n}

theorem tS_mem_bList (δ z ℓ p q : ℕ) : (ℓ, p, q) ∈ bList δ z ↔ ℓ < δ ∧ p < z ∧ q < z := by
  unfold bList
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩; exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩; exact ⟨ℓ, ha, p, hb, q, hc, rfl, rfl, rfl⟩

/-- The selected tour triples of level `ℓ` with last vertex in group `h`. -/
def tS_FL (G : Digraph) (s : Fin G.n → Fin G.n) (ℓ h : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (tZ G.n)).flatMap fun p => tourZ G s ℓ p h

/-- The selected tour triples of level `ℓ` with middle vertex in group `h`. -/
def tS_FM (G : Digraph) (s : Fin G.n → Fin G.n) (ℓ h : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (tZ G.n)).flatMap fun q => tourZ G s ℓ h q

theorem tS_FL_perm (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ h : ℕ) (hℓ : ℓ < tDelta G.n)
    (hh : h < tZ G.n) :
    (tS_FL G s ℓ h).Perm ((tourTri G s ℓ).filter fun t => decide (t.2.2 % tZ G.n = h)) := by
  have hz : 0 < tZ G.n := by omega
  have hnd : (tS_FL G s ℓ h).Nodup := by
    unfold tS_FL
    rw [List.nodup_flatMap]
    refine ⟨fun p _ => tS_tourZ_nodup ℓ p h, List.nodup_range.imp ?_⟩
    intro p p' hne t ht ht'
    exact hne ((tS_dom_grp ℓ p h t ((tS_mem_tourZ ℓ p h t).1 ht).1).1.symm.trans
      (tS_dom_grp ℓ p' h t ((tS_mem_tourZ ℓ p' h t).1 ht').1).1)
  rw [List.perm_ext_iff_of_nodup hnd ((tS_tourTri_nodup hp hs ℓ hℓ).filter _)]
  intro t
  unfold tS_FL
  simp only [List.mem_flatMap, List.mem_range, tS_mem_tourZ' hp hs _ _ _ hℓ, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨p, -, h1, -, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, Nat.mod_lt _ hz, h1, rfl, h2⟩

theorem tS_FM_perm (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ h : ℕ) (hℓ : ℓ < tDelta G.n)
    (hh : h < tZ G.n) :
    (tS_FM G s ℓ h).Perm ((tourTri G s ℓ).filter fun t => decide (t.2.1 % tZ G.n = h)) := by
  have hz : 0 < tZ G.n := by omega
  have hnd : (tS_FM G s ℓ h).Nodup := by
    unfold tS_FM
    rw [List.nodup_flatMap]
    refine ⟨fun q _ => tS_tourZ_nodup ℓ h q, List.nodup_range.imp ?_⟩
    intro q q' hne t ht ht'
    exact hne ((tS_dom_grp ℓ h q t ((tS_mem_tourZ ℓ h q t).1 ht).1).2.symm.trans
      (tS_dom_grp ℓ h q' t ((tS_mem_tourZ ℓ h q' t).1 ht').1).2)
  rw [List.perm_ext_iff_of_nodup hnd ((tS_tourTri_nodup hp hs ℓ hℓ).filter _)]
  intro t
  unfold tS_FM
  simp only [List.mem_flatMap, List.mem_range, tS_mem_tourZ' hp hs _ _ _ hℓ, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨q, -, h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, Nat.mod_lt _ hz, h1, h2, rfl⟩

theorem tS_mem_FL (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ h : ℕ) (hℓ : ℓ < tDelta G.n)
    (hh : h < tZ G.n) (t : ℕ × ℕ × ℕ) :
    t ∈ tS_FL G s ℓ h ↔ t ∈ tourTri G s ℓ ∧ t.2.2 % tZ G.n = h := by
  rw [(tS_FL_perm hp hs ℓ h hℓ hh).mem_iff, List.mem_filter, decide_eq_true_eq]

theorem tS_mem_FM (hp : padN G.n = G.n) (hs : G.IsHam s) (ℓ h : ℕ) (hℓ : ℓ < tDelta G.n)
    (hh : h < tZ G.n) (t : ℕ × ℕ × ℕ) :
    t ∈ tS_FM G s ℓ h ↔ t ∈ tourTri G s ℓ ∧ t.2.1 % tZ G.n = h := by
  rw [(tS_FM_perm hp hs ℓ h hℓ hh).mem_iff, List.mem_filter, decide_eq_true_eq]

theorem tS_count_range (m k : ℕ) :
    (List.range m).countP (fun i => decide (2 * i + 1 = k)) +
      (List.range m).countP (fun i => decide (2 * i + 2 = k)) =
      if k = 0 ∨ 2 * m < k then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    have : ∀ a b c d : ℕ, a + b + (c + d) = (a + c) + (b + d) := by intros; ring
    rw [this, ih]
    split_ifs <;> omega

theorem tS_sum_pairs (m : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ range (2 * m), f k = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem tS_hamWt_eq (hp : padN G.n = G.n) (hs : G.IsHam s) :
    G.hamWt s = ∑ k ∈ range G.n, G.arcWt (tourV G s k) (tourV G s (k + 1)) := by
  have h3 := tS_two_le hp
  set x0 : Fin G.n := ⟨0, by omega⟩
  have himg : (range G.n).image (fun k => s^[k] x0) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn, Finset.card_range, Fintype.card_fin]
    intro i hi j hj h
    exact tS_iter_inj s hs (by omega) x0 i j (by simpa using hi) (by simpa using hj) h
  unfold Digraph.hamWt
  rw [← himg, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro k _
    rw [tS_tourV_eq s (by omega), tS_tourV_eq s (by omega), Function.iterate_succ_apply']
  · intro i hi j hj h
    exact tS_iter_inj s hs (by omega) x0 i j (by simpa using hi) (by simpa using hj) h

theorem tS_tt_parent (ℓ j : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < tDelta G.n) :
    (tS_tt G s ℓ (2 * j)).1 = (tS_tt G s (ℓ - 1) j).1 ∧
      (tS_tt G s ℓ (2 * j)).2.2 = (tS_tt G s (ℓ - 1) j).2.1 ∧
      (tS_tt G s ℓ (2 * j + 1)).1 = (tS_tt G s (ℓ - 1) j).2.1 ∧
      (tS_tt G s ℓ (2 * j + 1)).2.2 = (tS_tt G s (ℓ - 1) j).2.2 := by
  have e1 : 2 ^ (tDelta G.n - (ℓ - 1)) = 2 * 2 ^ (tDelta G.n - ℓ) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : 2 ^ (tDelta G.n - (ℓ - 1) - 1) = 2 ^ (tDelta G.n - ℓ) := by congr 1; omega
  unfold tS_tt
  simp only [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> rw [tS_pow_split _ _ hℓ] <;> ring

theorem tS_tsat_of_tour (hp : padN G.n = G.n) (hs : G.IsHam s) (r : List ℕ) (φ : ℕ → ℕ)
    (hb : ∀ b ∈ bList (tDelta G.n) (tZ G.n), bSet G r φ b = some (tourZ G s b.1 b.2.1 b.2.2)) :
    tSat G r φ (G.hamWt s) := by
  have h3 := tS_two_le hp
  have hn := tS_n_eq hp
  have hδ := tS_delta_pos G.n
  have hz := tS_tZ_pos G.n (by omega)
  have hsel : ∀ ℓ p q, ℓ < tDelta G.n → p < tZ G.n → q < tZ G.n →
      (bSet G r φ (ℓ, p, q)).getD [] = tourZ G s ℓ p q := by
    intro ℓ p q hℓ hp' hq'
    rw [hb _ ((tS_mem_bList _ _ _ _ _).2 ⟨hℓ, hp', hq'⟩)]; rfl
  set W2 : ℕ × ℕ × ℕ → ℕ := fun t => G.arcWt t.1 t.2.1 + G.arcWt t.2.1 t.2.2
  set W0 : ℕ × ℕ × ℕ → ℕ := fun t => G.arcWt t.2.2 0
  have hval : ∀ h < tZ G.n, cval G r φ h = some (((tS_FL G s (tDelta G.n - 1) h).map W2).sum +
      ((tS_FL G s 0 h).map W0).sum) := by
    intro h hh
    have eL : ∀ ℓ < tDelta G.n, ((List.range (tZ G.n)).flatMap fun p =>
        (bSet G r φ (ℓ, p, h)).getD []) = tS_FL G s ℓ h := fun ℓ hℓ =>
      List.flatMap_congr fun p hp' => hsel ℓ p h hℓ (by simpa using hp') hh
    have eM : ∀ ℓ < tDelta G.n, ((List.range (tZ G.n)).flatMap fun q =>
        (bSet G r φ (ℓ, h, q)).getD []) = tS_FM G s ℓ h := fun ℓ hℓ =>
      List.flatMap_congr fun q hq' => hsel ℓ h q hℓ hh (by simpa using hq')
    unfold cval
    dsimp only
    rw [if_pos]
    · rw [eL _ (by omega), eL _ (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro b hbm
      rw [hb b (List.mem_filter.1 hbm).1]; rfl
    · intro ℓ hℓ hℓ1 t ht
      have hℓ' : ℓ < tDelta G.n := by simpa using hℓ
      rw [eL ℓ hℓ', tS_mem_FL hp hs ℓ h hℓ' hh] at ht
      rw [eM (ℓ - 1) (by omega), eL (ℓ - 1) (by omega)]
      obtain ⟨⟨i, hi, rfl⟩, hth⟩ := And.imp_left (tS_mem_tourTri ℓ hℓ' t).1 ht
      have hpow : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by rw [← pow_succ']; congr 1; omega
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · have P := tS_tt_parent (s := s) ℓ j hℓ1 hℓ'
        left
        refine ⟨tS_tt G s (ℓ - 1) j, (tS_mem_FM hp hs _ h (by omega) hh _).2
          ⟨(tS_mem_tourTri _ (by omega) _).2 ⟨j, by omega, rfl⟩, by rw [← P.2.1]; exact hth⟩,
          P.1.symm, P.2.1.symm⟩
      · have P := tS_tt_parent (s := s) ℓ j hℓ1 hℓ'
        right
        refine ⟨tS_tt G s (ℓ - 1) j, (tS_mem_FL hp hs _ h (by omega) hh _).2
          ⟨(tS_mem_tourTri _ (by omega) _).2 ⟨j, by omega, rfl⟩, by rw [← P.2.2.2]; exact hth⟩,
          P.2.2.1.symm, P.2.2.2.symm⟩
    · intro a ha hah
      have ha' : a < G.n := by simpa using ha
      rw [eM _ (by omega), eL _ (by omega), (tS_FM_perm hp hs _ h (by omega) hh).countP_eq,
        (tS_FL_perm hp hs _ h (by omega) hh).countP_eq, List.countP_filter, List.countP_filter]
      have c1 : ((tourTri G s (tDelta G.n - 1)).countP fun t =>
          decide (t.2.1 = a) && decide (t.2.1 % tZ G.n = h)) =
          (tourTri G s (tDelta G.n - 1)).countP fun t => decide (t.2.1 = a) := by
        apply List.countP_congr; intro t _; simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hah⟩
      have c2 : ((tourTri G s (tDelta G.n - 1)).countP fun t =>
          decide (t.2.2 = a) && decide (t.2.2 % tZ G.n = h)) =
          (tourTri G s (tDelta G.n - 1)).countP fun t => decide (t.2.2 = a) := by
        apply List.countP_congr; intro t _; simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, hah⟩
      rw [c1, c2, tS_tourTri_eq _ (by omega), List.countP_map, List.countP_map]
      obtain ⟨k, hk, rfl⟩ := tS_tourV_surj hp hs a ha'
      have hm : 2 * 2 ^ (tDelta G.n - 1) = 2 ^ tDelta G.n := by
        rw [← pow_succ']; congr 1; omega
      have e0 : tDelta G.n - (tDelta G.n - 1) - 1 = 0 := by omega
      have d1 : ((List.range (2 ^ (tDelta G.n - 1))).countP ((fun t => decide (t.2.1 = tourV G s k))
          ∘ tS_tt G s (tDelta G.n - 1))) =
          (List.range (2 ^ (tDelta G.n - 1))).countP fun i => decide (2 * i + 1 = k) := by
        apply List.countP_congr; intro i hi
        have hi' : i < 2 ^ (tDelta G.n - 1) := by simpa using hi
        simp only [Function.comp, tS_tt_eq _ i (show tDelta G.n - 1 < tDelta G.n by omega), e0,
          pow_zero, mul_one, decide_eq_true_eq]
        exact ⟨fun h => tS_tourV_inj hp hs _ _ (by omega) hk h, fun h => by rw [h]⟩
      have d2 : ((List.range (2 ^ (tDelta G.n - 1))).countP ((fun t => decide (t.2.2 = tourV G s k))
          ∘ tS_tt G s (tDelta G.n - 1))) =
          (List.range (2 ^ (tDelta G.n - 1))).countP fun i => decide (2 * i + 2 = k) := by
        apply List.countP_congr; intro i hi
        have hi' : i < 2 ^ (tDelta G.n - 1) := by simpa using hi
        simp only [Function.comp, tS_tt_eq _ i (show tDelta G.n - 1 < tDelta G.n by omega), e0,
          pow_zero, mul_one, decide_eq_true_eq]
        exact ⟨fun h => tS_tourV_inj hp hs _ _ (by omega) hk h, fun h => by rw [h]⟩
      rw [d1, d2, tS_count_range]
      have hk0 : tourV G s k = 0 ↔ k = 0 := ⟨fun h => tS_tourV_inj hp hs _ _ hk (by omega) h,
        fun h => by rw [h]; rfl⟩
      by_cases h0 : k = 0
      · simp [h0, tS_tourV_zero]
      · rw [if_neg (by omega), if_neg (by rwa [hk0])]
  refine ⟨fun h hh => by rw [hval h hh]; rfl, ?_⟩
  rw [Finset.sum_congr rfl fun h hh => by rw [hval h (by simpa using hh)]]
  simp only [Option.getD_some]
  rw [Finset.sum_add_distrib]
  have sL : ∀ ℓ < tDelta G.n, ∀ F : ℕ × ℕ × ℕ → ℕ,
      ∑ h ∈ range (tZ G.n), ((tS_FL G s ℓ h).map F).sum = ((tourTri G s ℓ).map F).sum := by
    intro ℓ hℓ F
    rw [Finset.sum_congr rfl fun h hh =>
      ((tS_FL_perm hp hs ℓ h hℓ (by simpa using hh)).map F).sum_eq]
    exact tS_sum_split0 _ (fun t => t.2.2 % tZ G.n) _ (fun t _ => Nat.mod_lt _ hz) F
  rw [sL _ (by omega), sL _ (by omega), tS_tourTri_eq _ (by omega), tS_tourTri_eq _ (by omega),
    List.map_map, List.map_map, tS_listSum_range, tS_listSum_range, tS_hamWt_eq hp hs]
  have hm : 2 ^ tDelta G.n = 2 * 2 ^ (tDelta G.n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e0 : tDelta G.n - (tDelta G.n - 1) - 1 = 0 := by omega
  rw [hn, Finset.sum_range_succ, ← hn, hm, tS_sum_pairs, ← hm, tS_tourV_n hp hs]
  simp only [Finset.sum_range_one, Function.comp_def, W2, W0]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    rw [tS_tt_eq _ i (show tDelta G.n - 1 < tDelta G.n by omega), e0]
    simp only [pow_zero, mul_one]
  · simp [tS_tt]

end CvalTour

section Codes

variable {G : Digraph} {s : Fin G.n → Fin G.n}

theorem tS_eq_of_gt (l₁ l₂ : List ℕ) (h₁ : l₁.Pairwise (· > ·)) (h₂ : l₂.Pairwise (· > ·))
    (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  have n₁ : l₁.Nodup := h₁.imp fun h => by omega
  have n₂ : l₂.Nodup := h₂.imp fun h => by omega
  exact List.Perm.eq_of_pairwise (fun a b _ _ h h' => by omega) h₁ h₂
    ((List.perm_ext_iff_of_nodup n₁ n₂).2 hm)

/-- The index list of `tourZ`. -/
def tS_J (G : Digraph) (s : Fin G.n → Fin G.n) (ℓ p q : ℕ) : List ℕ :=
  (List.range (tDom G ℓ p q).length).reverse.filter fun i =>
    decide ((tDom G ℓ p q).getD i (0, 0, 0) ∈ tourTri G s ℓ)

theorem tS_J_pairwise (ℓ p q : ℕ) : (tS_J G s ℓ p q).Pairwise (· > ·) :=
  (List.pairwise_reverse.2 List.pairwise_lt_range).filter _

theorem tS_bVal_eq (r : List ℕ) (φ : ℕ → ℕ) (b : ℕ × ℕ × ℕ) (vs : List ℕ)
    (hl : vs.length = bBits G r b) (hφ : ∀ i < bBits G r b, φ (bOff G r b + i) = vs.getD i 0) :
    bVal G r φ b = ofBitsL vs := by
  unfold bVal; congr 1
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [hφ i (by simpa using h1), List.getD_eq_getElem _ _ h2]

theorem tS_code_exists (hp : padN G.n = G.n) (hs : G.IsHam s) (b : ℕ × ℕ × ℕ)
    (hb : b ∈ bList (tDelta G.n) (tZ G.n)) :
    ∃ vs : List ℕ, vs.length = bBits G (tourGuess G s) b ∧ (∀ v ∈ vs, v < 2) ∧
      ∀ φ : ℕ → ℕ, (∀ i < bBits G (tourGuess G s) b, φ (bOff G (tourGuess G s) b + i) = vs.getD i 0) →
        bSet G (tourGuess G s) φ b = some (tourZ G s b.1 b.2.1 b.2.2) := by
  obtain ⟨ℓ, p, q⟩ := b
  obtain ⟨hℓ, hpz, hqz⟩ := (tS_mem_bList _ _ _ _ _).1 hb
  set D := tDom G ℓ p q
  set rr := rAt (tZ G.n) (tourGuess G s) ℓ p q
  have hrr : rr = (tourZ G s ℓ p q).length := tS_rAt_tourGuess ℓ p q hℓ hpz hqz
  have hZ : tourZ G s ℓ p q = (tS_J G s ℓ p q).map fun i => D.getD i (0, 0, 0) := rfl
  have hJlt : ∀ i ∈ tS_J G s ℓ p q, i < D.length := by
    intro i hi; unfold tS_J at hi; simp only [List.mem_filter, List.mem_reverse, List.mem_range] at hi
    exact hi.1
  have hJnd : (tS_J G s ℓ p q).Nodup := (tS_J_pairwise ℓ p q).imp fun h => by omega
  have hJlen : (tS_J G s ℓ p q).length = rr := by rw [hrr, hZ, List.length_map]
  have hmem : (tS_J G s ℓ p q).toFinset ∈ (range D.length).powersetCard rr := by
    rw [Finset.mem_powersetCard, List.toFinset_card_of_nodup hJnd, hJlen]
    refine ⟨fun i hi => ?_, rfl⟩
    rw [List.mem_toFinset] at hi; simpa using hJlt i hi
  obtain ⟨c, hc, hce⟩ := (SC.unrankSub_bijOn D.length rr).surjOn hmem
  have hc' : c < D.length.choose rr := hc
  have hU := SC.unrankSub_spec D.length rr c hc'
  have hUJ : unrankSub D.length rr c = tS_J G s ℓ p q := by
    apply tS_eq_of_gt _ _ hU.2.1 (tS_J_pairwise ℓ p q)
    intro x
    have := congrArg (x ∈ ·) hce
    simpa using this
  have hcb : c < 2 ^ bBits G (tourGuess G s) (ℓ, p, q) :=
    lt_of_lt_of_le hc' (SC.choose_le_two_pow_blkBits _ _)
  obtain ⟨vs, ⟨hvl, hv2⟩, hvc⟩ := (SC.ofBitsL_bijOn _).surjOn hcb
  refine ⟨vs, hvl, hv2, fun φ hφ => ?_⟩
  have hbv := tS_bVal_eq _ φ _ vs hvl hφ
  rw [hvc] at hbv
  unfold bSet
  rw [if_pos (by rw [hbv]; exact hc'), hbv]
  simp only
  rw [hUJ, hZ]

end Codes

theorem tS_sound_aux (G : Digraph) (hp : padN G.n = G.n) (s : Fin G.n → Fin G.n) (hs : G.IsHam s) :
    ∃ φ : ℕ → ℕ, (∀ x, φ x ≤ 1) ∧ (∀ x, tNv G (tourGuess G s) ≤ x → φ x = 0) ∧
      ∀ b ∈ bList (tDelta G.n) (tZ G.n),
        bSet G (tourGuess G s) φ b = some (tourZ G s b.1 b.2.1 b.2.2) := by
  classical
  set r := tourGuess G s
  have hex : ∀ b : ℕ × ℕ × ℕ, ∃ vs : List ℕ, b ∈ bList (tDelta G.n) (tZ G.n) →
      vs.length = bBits G r b ∧ (∀ v ∈ vs, v < 2) ∧
      ∀ φ : ℕ → ℕ, (∀ i < bBits G r b, φ (bOff G r b + i) = vs.getD i 0) →
        bSet G r φ b = some (tourZ G s b.1 b.2.1 b.2.2) := by
    intro b
    by_cases hb : b ∈ bList (tDelta G.n) (tZ G.n)
    · obtain ⟨vs, h⟩ := tS_code_exists hp hs b hb; exact ⟨vs, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hb⟩
  choose V hV using hex
  let φ : ℕ → ℕ := fun x =>
    if h : ∃ b ∈ bList (tDelta G.n) (tZ G.n), bOff G r b ≤ x ∧ x < bOff G r b + bBits G r b then
      (V h.choose).getD (x - bOff G r h.choose) 0 else 0
  have hφb : ∀ b ∈ bList (tDelta G.n) (tZ G.n), ∀ i < bBits G r b,
      φ (bOff G r b + i) = (V b).getD i 0 := by
    intro b hb i hi
    have hex : ∃ b' ∈ bList (tDelta G.n) (tZ G.n), bOff G r b' ≤ bOff G r b + i ∧
        bOff G r b + i < bOff G r b' + bBits G r b' := ⟨b, hb, by omega, by omega⟩
    simp only [φ]
    rw [dif_pos hex]
    obtain ⟨hc0, hc1, hc2⟩ := hex.choose_spec
    have heq : hex.choose = b := by
      by_contra hne
      have := (bOff_disjoint G r _ _ hc0 hb).2 hne
      omega
    rw [heq, Nat.add_sub_cancel_left]
  refine ⟨φ, ?_, ?_, fun b hb => (hV b hb).2.2 φ (hφb b hb)⟩
  · intro x
    simp only [φ]
    split_ifs with h
    · have hc := h.choose_spec
      have := (hV _ hc.1).2.1
      by_cases hl : x - bOff G r h.choose < (V h.choose).length
      · rw [List.getD_eq_getElem _ _ hl]
        have := this _ (List.getElem_mem hl); omega
      · rw [List.getD_eq_default _ _ (by omega)]; omega
    · omega
  · intro x hx
    simp only [φ]
    rw [dif_neg]
    rintro ⟨b, hb, h1, h2⟩
    have := (bOff_disjoint G r b b hb hb).1
    omega

theorem tour_sound (G : Digraph) (hwf : G.WellFormed) (hp : padN G.n = G.n)
    (s : Fin G.n → Fin G.n) (hs : G.IsHam s) :
    tourGuess G s ∈ tGuesses G ∧ ∃ φ : ℕ → ℕ, (∀ x, φ x ≤ 1) ∧ (∀ x, tNv G (tourGuess G s) ≤ x → φ x = 0) ∧
      tSat G (tourGuess G s) φ (G.hamWt s) ∧
      ∀ b ∈ bList (tDelta G.n) (tZ G.n),
        bSet G (tourGuess G s) φ b = some (tourZ G s b.1 b.2.1 b.2.2) := by
  obtain ⟨φ, h1, h2, h3⟩ := tS_sound_aux G hp s hs
  exact ⟨tS_guess_mem hp hs, φ, h1, h2, tS_tsat_of_tour hp hs _ φ h3, h3⟩

end RingCSP.Cont
