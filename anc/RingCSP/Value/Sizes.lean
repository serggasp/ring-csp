module

public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- The length of `encNats l`. -/
private def Sizes_E (l : List ℕ) : ℕ := (l.map fun k => 2 * Nat.size k + 1).sum

private theorem Sizes_E_cons (a : ℕ) (l : List ℕ) :
    Sizes_E (a :: l) = 2 * Nat.size a + 1 + Sizes_E l := by
  simp [Sizes_E]

private theorem Sizes_E_append (l l' : List ℕ) : Sizes_E (l ++ l') = Sizes_E l + Sizes_E l' := by
  simp [Sizes_E]

private theorem Sizes_encNats_len (l : List ℕ) : (encNats l).length = Sizes_E l := by
  have hb : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih]; ring
  have he : ∀ k, (encNat k).length = 2 * Nat.size k + 1 := by
    intro k
    simp [encNat, hb, Nat.size_eq_bits_len]
  simp [encNats, List.length_flatMap, he, Sizes_E]

private theorem Sizes_len_le (l : List ℕ) : l.length ≤ Sizes_E l := by
  induction l with
  | nil => simp [Sizes_E]
  | cons a l ih => rw [Sizes_E_cons]; simp; omega

private theorem Sizes_sum_size_le (l : List ℕ) : (l.map Nat.size).sum ≤ Sizes_E l := by
  induction l with
  | nil => simp [Sizes_E]
  | cons a l ih => rw [Sizes_E_cons]; simp; omega

private theorem Sizes_E_sub {l l' : List ℕ} (hs : List.Sublist l l') : Sizes_E l ≤ Sizes_E l' :=
  (hs.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

private theorem Sizes_size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.mpr (Nat.lt_two_pow_self)

private theorem Sizes_sizeL (l : List ℕ) : size l = (l.map fun k => Nat.size k + 2).sum + 1 := rfl

private theorem Sizes_sizeL_le (l : List ℕ) : size l ≤ 2 * Sizes_E l + 1 := by
  rw [Sizes_sizeL, Sizes_E, ← List.sum_map_mul_left]
  have := List.sum_le_sum (l := l) (f := fun k => Nat.size k + 2)
    (g := fun k => 2 * (2 * Nat.size k + 1)) (fun i _ => by omega)
  omega

private theorem Sizes_sum_mul {α : Type} (l : List α) (f : α → ℕ) (k : ℕ) :
    (l.map fun x => f x * k).sum = (l.map f).sum * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_mul]

private theorem Sizes_card (X : List ℕ) (hX : X.Nodup) (t : List ℕ) :
    ((List.range X.length).filter fun i => t.contains (X.getD i 0)).length ≤ t.length := by
  set s := (List.range X.length).filter fun i => t.contains (X.getD i 0) with hs
  have hsn : s.Nodup := (List.nodup_range).filter _
  have hinj : (s.map fun i => X.getD i 0).Nodup := by
    refine hsn.map_on ?_
    intro i hi j hj hij
    simp only [hs, List.mem_filter, List.mem_range] at hi hj
    simp only [List.getD_eq_getElem _ _ hi.1, List.getD_eq_getElem _ _ hj.1] at hij
    exact (hX.getElem_inj_iff).mp hij
  have hsub : (s.map fun i => X.getD i 0).toFinset ⊆ t.toFinset := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_map, hs, List.mem_filter] at hy ⊢
    obtain ⟨i, ⟨_, hi⟩, rfl⟩ := hy
    simpa using hi
  calc s.length = (s.map fun i => X.getD i 0).length := by simp
    _ = (s.map fun i => X.getD i 0).toFinset.card := (List.toFinset_card_of_nodup hinj).symm
    _ ≤ t.toFinset.card := Finset.card_le_card hsub
    _ ≤ t.length := List.toFinset_card_le t

/-- **V14.** -/
theorem prep_size : ∃ a : ℕ, ∀ (h : ℕ) (I : VInst), I.WellFormed → ∀ p : VPrep,
    vPrepT (h, toVT I) = .inr p →
    size p ≤ a * ((vInput h I).length + 1) ^ 2 ∧
      (vWord p).length ≤ a * ((vInput h I).length + 1) ^ 2 := by
  refine ⟨100, ?_⟩
  intro h I hI p hp
  obtain ⟨-, -, -, rfl⟩ := vPrepT_inr hp
  have hC : (toVT I).2.2 = I.C.map (fun c => (c.scope, c.cost)) := rfl
  have hD : (toVT I).2.1 = I.dom := rfl
  rw [hC, hD, vInput, Sizes_encNats_len]
  have hh' : h - kapV h I.dom (I.C.map (fun c => (c.scope, c.cost))) ≤ h := Nat.sub_le _ _
  generalize h - kapV h I.dom (I.C.map (fun c => (c.scope, c.cost))) = h' at hh' ⊢
  -- sums over `R`
  have hR : ∀ g : VCon → ℕ, ((remV h' I.dom (I.C.map (fun c => (c.scope, c.cost)))).map g).sum ≤
      (I.C.map fun c0 => g (effScope I.dom c0.scope, capT h' c0.cost)).sum := by
    intro g
    rw [remV, List.map_map]
    refine ((List.filter_sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans
      (le_of_eq ?_)
    rw [List.map_map]
    rfl
  generalize remV h' I.dom (I.C.map (fun c => (c.scope, c.cost))) = R at hR ⊢
  clear hp hC hD
  -- the input
  set A := Sizes_E I.dom with hA
  set S := (I.C.map fun c0 => Sizes_E (c0.scope.length :: c0.scope ++ c0.cost)).sum with hS
  set L := Sizes_E (h :: I.nats) with hLdef
  have hEflat : ∀ ls : List (List ℕ), Sizes_E ls.flatten = (ls.map Sizes_E).sum := by
    intro ls
    induction ls with
    | nil => simp [Sizes_E]
    | cons a ls ih => simp [Sizes_E_append, ih]
  have hL : 2 * Nat.size h + 1 + A + S ≤ L := by
    rw [hLdef, Sizes_E_cons, VInst.nats, Sizes_E_append, Sizes_E_append, Sizes_E_append, hEflat,
      List.map_map]
    have : S = (I.C.map (Sizes_E ∘ fun c => c.scope.length :: c.scope ++ c.cost)).sum := rfl
    omega
  have hEr : ∀ c0 ∈ I.C, Sizes_E c0.scope + Sizes_E c0.cost + 1 ≤
      Sizes_E (c0.scope.length :: c0.scope ++ c0.cost) ∧
      c0.scope.length + 1 ≤ Sizes_E (c0.scope.length :: c0.scope ++ c0.cost) := by
    intro c0 _
    rw [Sizes_E_append, Sizes_E_cons]
    have := Sizes_len_le c0.scope
    omega
  have hdomlen : I.dom.length ≤ A := Sizes_len_le _
  have hRlen : R.length ≤ S := by
    have h1 := hR (fun _ => 1)
    have h2 := List.sum_le_sum (l := I.C) (f := fun _ => 1)
      (g := fun c0 => Sizes_E (c0.scope.length :: c0.scope ++ c0.cost))
      (fun c0 hc0 => by have := (hEr c0 hc0).2; omega)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h1 h2
    omega
  -- the kept variables
  have hXlen : (kvars I.dom R).length ≤ I.dom.length := by
    unfold kvars
    exact (List.length_filter_le _ _).trans (by simp)
  have hXnd : (kvars I.dom R).Nodup := (List.nodup_range).filter _
  have hdom' : List.Sublist ((kvars I.dom R).map (domL I.dom)) I.dom := by
    have : (List.range I.dom.length).map (domL I.dom) = I.dom := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [domL, List.getElem?_eq_getElem h2]
    conv => rhs; rw [← this]
    exact List.filter_sublist.map _
  have hdomE : Sizes_E ((kvars I.dom R).map (domL I.dom)) ≤ A := Sizes_E_sub hdom'
  have hdomS : size ((kvars I.dom R).map (domL I.dom)) ≤ size I.dom := by
    rw [Sizes_sizeL, Sizes_sizeL]
    have := (hdom'.map (fun k => Nat.size k + 2)).sum_le_sum (fun _ _ => Nat.zero_le _)
    omega
  -- the scopes of the reduced shape
  set X := kvars I.dom R with hX
  set gs : VCon → List ℕ := fun c => (List.range X.length).filter fun i => c.1.contains (X.getD i 0)
    with hgs
  have hgs_len : ∀ c, (gs c).length ≤ c.1.length := fun c => Sizes_card X hXnd c.1
  have hgs_mem : ∀ c, ∀ i ∈ gs c, i < A := by
    intro c i hi
    simp only [hgs, List.mem_filter, List.mem_range] at hi
    omega
  have hsc_size : ∀ c, size (gs c) ≤ c.1.length * (A + 2) + 1 := by
    intro c
    rw [Sizes_sizeL]
    have h1 := List.sum_le_sum (l := gs c) (f := fun k => Nat.size k + 2) (g := fun _ => A + 2)
      (fun i hi => by have := hgs_mem c i hi; have := Sizes_size_le_self i; omega)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h1
    have := Nat.mul_le_mul_right (A + 2) (hgs_len c)
    omega
  have hsc_E : ∀ c, Sizes_E ((gs c).length :: gs c) ≤ c.1.length * (2 * A + 4) + 1 := by
    intro c
    rw [Sizes_E_cons, Sizes_E]
    have h1 := List.sum_le_sum (l := gs c) (f := fun k => 2 * Nat.size k + 1)
      (g := fun _ => 2 * A + 1)
      (fun i hi => by have := hgs_mem c i hi; have := Sizes_size_le_self i; omega)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h1
    have := Nat.mul_le_mul_right (2 * A + 1) (hgs_len c)
    have := Sizes_size_le_self (gs c).length
    have := hgs_len c
    nlinarith
  have hsumR : ∀ k : ℕ, (R.map fun c => c.1.length * k + 2).sum ≤ S * (k + 2) := by
    intro k
    refine (hR _).trans ?_
    rw [← Sizes_sum_mul]
    refine List.sum_le_sum (fun c0 hc0 => ?_)
    have := (hEr c0 hc0).2
    have : (effScope I.dom c0.scope).length ≤ c0.scope.length := List.length_filter_le _ _
    simp only
    nlinarith
  -- the shape data
  have hsd : size (sdV I.dom R) = (Nat.size X.length + 1) + ((Nat.size R.length + 1) +
      (size (X.map (domL I.dom)) + ((R.map fun c => size (gs c) + 1).sum + 1))) := by
    show _ + (_ + (_ + ((R.map gs).map fun s => size s + 1).sum + 1)) = _
    rw [List.map_map]
    rfl
  have hscS : (R.map fun c => size (gs c) + 1).sum ≤ S * (A + 4) := by
    refine (List.sum_le_sum (g := fun c => c.1.length * (A + 2) + 2)
      (fun c _ => by have := hsc_size c; omega)).trans ?_
    exact hsumR (A + 2)
  have hsdS : size (sdV I.dom R) ≤ S * (A + 4) + 3 * A + S + 4 := by
    rw [hsd]
    have := Sizes_size_le_self X.length
    have := Sizes_size_le_self R.length
    have := Sizes_sizeL_le I.dom
    omega
  have hword : (vWord (sdV I.dom R, R, I.dom, KV (sdV I.dom R), h', NV (KV (sdV I.dom R)) R.length h')).length
      ≤ S * (2 * A + 6) + 3 * A + 2 * S + 2 := by
    show (encNats (sdNats (sdV I.dom R))).length ≤ _
    rw [Sizes_encNats_len, sdNats]
    show Sizes_E ([X.length, R.length] ++ X.map (domL I.dom) ++
      ((R.map gs).map fun s => s.length :: s).flatten) ≤ _
    rw [Sizes_E_append, Sizes_E_append, hEflat, List.map_map, List.map_map]
    have h1 : (R.map ((Sizes_E ∘ fun s => s.length :: s) ∘ gs)).sum ≤ S * (2 * A + 6) := by
      refine (List.sum_le_sum (g := fun c => c.1.length * (2 * A + 4) + 2)
        (fun c _ => by have := hsc_E c; simp only [Function.comp]; omega)).trans ?_
      exact hsumR (2 * A + 4)
    have h2 : Sizes_E [X.length, R.length] = 2 * Nat.size X.length + 1 + (2 * Nat.size R.length + 1) := by
      simp [Sizes_E]
    have := Sizes_size_le_self X.length
    have := Sizes_size_le_self R.length
    omega
  -- the constraints
  have hRS : size R ≤ 3 * S + 1 := by
    have e : size R = (R.map fun c => size c.1 + size c.2 + 1).sum + 1 := rfl
    rw [e]
    have := (hR fun c => size c.1 + size c.2 + 1).trans
      (List.sum_le_sum (g := fun c0 => 3 * Sizes_E (c0.scope.length :: c0.scope ++ c0.cost))
        (fun c0 hc0 => by
          have h1 := (hEr c0 hc0).1
          have h2 := Sizes_sizeL_le (effScope I.dom c0.scope)
          have h3 := Sizes_E_sub (List.filter_sublist (p := fun x => decide (2 ≤ domL I.dom x))
            (l := c0.scope))
          have h4 : size (capT h' c0.cost) ≤ size c0.cost := by
            rw [Sizes_sizeL, Sizes_sizeL, capT, List.map_map]
            have := List.sum_le_sum (l := c0.cost)
              (f := (fun k => Nat.size k + 2) ∘ fun v => min v h') (g := fun k => Nat.size k + 2)
              (fun v _ => by simp only [Function.comp]; have := Nat.size_le_size (min_le_left v h'); omega)
            omega
          have h5 := Sizes_sizeL_le c0.cost
          simp only [effScope] at h2 ⊢
          omega))
    have hm : (I.C.map fun c0 => 3 * Sizes_E (c0.scope.length :: c0.scope ++ c0.cost)).sum =
        3 * S := List.sum_map_mul_left _ _ _
    omega
  -- `K`, `h'`, `N`
  have hK : KV (sdV I.dom R) ≤ A + 1 := by
    show ((X.map (domL I.dom)).map Nat.size).sum + 1 ≤ _
    have := Sizes_sum_size_le (X.map (domL I.dom))
    omega
  have hN : Nat.size (NV (KV (sdV I.dom R)) R.length h') ≤
      KV (sdV I.dom R) + R.length + Nat.size h := by
    rw [Nat.size_le, NV, pow_add, pow_add]
    have e1 := Nat.lt_two_pow_self (n := KV (sdV I.dom R))
    have e2 := Nat.lt_two_pow_self (n := R.length)
    have e3 : h' < 2 ^ Nat.size h := lt_of_le_of_lt hh' (Nat.lt_size_self h)
    have e4 : R.length * h' + 1 ≤ 2 ^ R.length * 2 ^ Nat.size h := by nlinarith
    calc KV (sdV I.dom R) * (R.length * h' + 1) < 2 ^ KV (sdV I.dom R) * (R.length * h' + 1) :=
          Nat.mul_lt_mul_of_pos_right e1 (by omega)
      _ ≤ 2 ^ KV (sdV I.dom R) * (2 ^ R.length * 2 ^ Nat.size h) := Nat.mul_le_mul_left _ e4
      _ = _ := by ring
  have hsz : size (sdV I.dom R, R, I.dom, KV (sdV I.dom R), h', NV (KV (sdV I.dom R)) R.length h') =
      size (sdV I.dom R) + (size R + (size I.dom + ((Nat.size (KV (sdV I.dom R)) + 1) +
        ((Nat.size h' + 1) + (Nat.size (NV (KV (sdV I.dom R)) R.length h') + 1))))) := rfl
  have hh's := Nat.size_le_size hh'
  have hKs := Sizes_size_le_self (KV (sdV I.dom R))
  have hdS := Sizes_sizeL_le I.dom
  have hAS : S * (A + 4) ≤ L * (L + 4) := Nat.mul_le_mul (by omega) (by omega)
  have hAS' : S * (2 * A + 6) ≤ L * (2 * L + 6) := Nat.mul_le_mul (by omega) (by omega)
  rw [hsz]
  have q1 : 100 * (L + 1) ^ 2 = 100 * (L * L) + 200 * L + 100 := by ring
  have q2 : L * (L + 4) = L * L + 4 * L := by ring
  have q3 : L * (2 * L + 6) = 2 * (L * L) + 6 * L := by ring
  constructor <;> omega

end RingCSP.Value
