module

public import RingCSP.Circ.MDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Helpers -/

theorem zdecC_zcode (a : ℤ) : zdecC (zcode a) = a := by
  unfold zdecC zcode
  by_cases h : 0 ≤ a
  · have e1 : (2 * a.natAbs) % 2 = 0 := by omega
    have e2 : (2 * a.natAbs) / 2 = a.natAbs := by omega
    simp [h, e1, e2, Int.natAbs_of_nonneg h]
  · have hneg : a < 0 := lt_of_not_ge h
    have hn : 1 ≤ a.natAbs := Int.natAbs_pos.2 (by omega)
    have e1 : ¬ ((2 * a.natAbs - 1) % 2 = 0) := by omega
    have e2 : (2 * a.natAbs - 1 + 1) / 2 = a.natAbs := by omega
    simp [h, e1, e2, Int.ofNat_natAbs_of_nonpos hneg.le]

private theorem R1_chunks_cons (s f : ℕ) (l : List ℕ) (hl : l ≠ []) :
    chunks s (f + 1) l = l.take s :: chunks s f (l.drop s) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => rfl

/-- Cutting a concatenation of blocks of length `s > 0` returns the blocks. -/
private theorem R1_chunks (s : ℕ) (hs : 0 < s) : ∀ (f : ℕ) (ms : List (List ℕ)),
    ms.length ≤ f → (∀ c ∈ ms, c.length = s) → chunks s f ms.flatten = ms := by
  intro f ms
  induction ms generalizing f with
  | nil => intro _ _; cases f <;> simp [chunks]
  | cons c ms ih =>
    intro hf hc
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [List.length_cons] at hf; omega⟩
    have hc0 : c.length = s := hc c (by simp)
    have hcne : c ++ ms.flatten ≠ [] := by
      intro h
      have h1 := congrArg List.length h
      simp only [List.length_append, List.length_nil] at h1
      omega
    rw [List.flatten_cons, R1_chunks_cons _ _ _ hcne, List.take_left' hc0, List.drop_left' hc0,
      ih f' (by simp only [List.length_cons] at hf; omega)
        (fun c' hc' => hc c' (by simp [hc']))]

private theorem R1_flat_len (c : ℕ) : ∀ (ms : List (List ℕ)), (∀ l ∈ ms, l.length = c) →
    ms.flatten.length = ms.length * c
  | [], _ => by simp
  | l :: ms, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h l (by simp), R1_flat_len c ms (fun l' hl' => h l' (by simp [hl']))]
    ring

private theorem R1_entCnt (d k L : ℕ) (hd : 1 ≤ d) (h : 4 ^ k * (2 * d) ≤ L) :
    entCnt d k L = 4 ^ k * (2 * d) := by
  have h1 : 2 ^ k ≤ L := by
    have h2 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have h3 : 4 ^ k ≤ 4 ^ k * (2 * d) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : k ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by norm_num) h1
  unfold entCnt
  rw [min_eq_left (by omega)]

/-- One gate of the input: the gates after it are the list `rest`. -/
private theorem R1_step (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (qs : List ℕ) (hqs : qs.length = k)
    (ms : List (List ℕ)) (hms : ms.length = 4 ^ k) (hms2 : ∀ c ∈ ms, c.length = 2 * d)
    (R : List ℕ) (g F : ℕ) (hF : (k :: (qs ++ (ms.flatten ++ R))).length ≤ F + 1) :
    parseGates d (F + 1) (g + 1) (k :: (qs ++ (ms.flatten ++ R))) =
      ⟨qs, ms.map (decEntry d)⟩ :: parseGates d F g R := by
  have hE : ms.flatten.length = 4 ^ k * (2 * d) := by
    rw [R1_flat_len (2 * d) ms hms2, hms]
  have hdrop : (k :: (qs ++ (ms.flatten ++ R))).drop (1 + k) = ms.flatten ++ R := by
    have e : k :: (qs ++ (ms.flatten ++ R)) = (k :: qs) ++ (ms.flatten ++ R) := by simp
    rw [e]
    apply List.drop_left'
    rw [List.length_cons, hqs]
    omega
  have htake : (qs ++ (ms.flatten ++ R)).take k = qs := List.take_left' hqs
  have hcnt : entCnt d k (ms.flatten ++ R).length = 4 ^ k * (2 * d) := by
    apply R1_entCnt d k _ hd
    rw [List.length_append, hE]
    exact Nat.le_add_right _ _
  have hms_le : ms.length ≤ F + 1 := by
    have h1 : ms.length ≤ ms.flatten.length := by
      rw [R1_flat_len (2 * d) ms hms2]
      exact Nat.le_mul_of_pos_right _ (by omega)
    simp only [List.length_cons, List.length_append] at hF
    omega
  have htake2 : (ms.flatten ++ R).take (entCnt d k (ms.flatten ++ R).length) = ms.flatten := by
    rw [hcnt]
    exact List.take_left' hE
  have hdrop2 : (ms.flatten ++ R).drop (entCnt d k (ms.flatten ++ R).length) = R := by
    rw [hcnt]
    exact List.drop_left' hE
  have hd1 : (k :: (qs ++ (ms.flatten ++ R))).drop 1 = qs ++ (ms.flatten ++ R) := rfl
  rw [parseGates]
  rw [List.headD_cons, hd1, htake, hdrop, htake2, hdrop2, R1_chunks (2 * d) (by omega) (F + 1) ms
    hms_le hms2]

private theorem R1_gates {α : Type} (d : ℕ) (hd : 1 ≤ d) (enc : α → List ℕ) :
    ∀ (gs : List (RingCSPSpecCircuits.Gate α)) (F : ℕ) (rest : List ℕ),
      (∀ g ∈ gs, g.mat.length = 4 ^ g.qubits.length ∧ ∀ a ∈ g.mat, (enc a).length = 2 * d) →
      ((gs.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten ++
          rest).length ≤ F →
      parseGates d F gs.length
          ((gs.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten ++
            rest) =
        gs.map fun g =>
          (⟨g.qubits, g.mat.map fun a => decEntry d (enc a)⟩ : RingCSPSpecCircuits.Gate (List (ℤ × ℕ))) := by
  intro gs
  induction gs with
  | nil => intro F rest _ _; cases F <;> simp [parseGates]
  | cons g gs ih =>
    intro F rest hsh hF
    obtain ⟨hmat, henc⟩ := hsh g (by simp)
    have hlist : ((g :: gs).map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten
          ++ rest =
        g.qubits.length :: (g.qubits ++ ((g.mat.map enc).flatten ++
          ((gs.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten ++ rest))) := by
      simp [List.append_assoc]
    rw [hlist] at hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := by
      cases F with
      | zero => simp at hF
      | succ F' => exact ⟨F', rfl⟩
    have hms : (g.mat.map enc).length = 4 ^ g.qubits.length := by simp [hmat]
    have hms2 : ∀ c ∈ g.mat.map enc, c.length = 2 * d := by
      intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      exact henc a ha
    rw [hlist, List.map_cons, List.length_cons]
    rw [R1_step d hd g.qubits.length g.qubits rfl (g.mat.map enc) hms hms2
      ((gs.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten ++ rest)
      gs.length F' hF]
    rw [ih F' rest (fun g' hg' => hsh g' (by simp [hg']))]
    · simp [List.map_map, Function.comp_def]
    · simp only [List.length_cons, List.length_append] at hF ⊢
      omega

private theorem R1_bits (x : List Bool) :
    (x.map fun b : Bool => if b then (1 : ℕ) else 0).map (fun b : ℕ => b == 1) = x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [ih]

private theorem R1_flatRat_len (e : List ℚ) : (e.flatMap ratNats).length = 2 * e.length := by
  induction e with
  | nil => rfl
  | cons q e ih => simp [ratNats, ih]; ring

private theorem R1_decEntry_exact (d : ℕ) (e : List ℚ) (he : e.length = d) :
    decEntry d (e.flatMap ratNats) = e.map fun q => (q.num, q.den) := by
  have hflat : e.flatMap ratNats = (e.map ratNats).flatten := rfl
  unfold decEntry
  rw [hflat, R1_chunks 2 (by norm_num) d (e.map ratNats) (by simp [he])
    (by intro c hc; obtain ⟨q, _, rfl⟩ := List.mem_map.1 hc; simp [ratNats])]
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  simp [ratNats, zdecC_zcode]

private theorem R1_decEntry_pair (a : ℤ × ℤ) :
    decEntry 1 [zcode a.1, zcode a.2] = [(a.1, zcode a.2)] := by
  unfold decEntry
  simp [chunks, zdecC_zcode]

/-- The parse of the number list of a circuit, for any entry encoding `enc`. -/
private theorem R1_nats {α : Type} (d : ℕ) (hd : 1 ≤ d) (enc : α → List ℕ) (C : Circ α)
    (hC : C.Shape) (hcl : ∀ g ∈ C.gates, ∀ a ∈ g.mat, (enc a).length = 2 * d) :
    cParseL d (C.nats enc) = ⟨C.n, C.x, C.y, C.gates.map fun g =>
      (⟨g.qubits, g.mat.map fun a => decEntry d (enc a)⟩ : RingCSPSpecCircuits.Gate (List (ℤ × ℕ)))⟩ := by
  obtain ⟨hx, hy, hgs⟩ := hC
  have hsh : ∀ g ∈ C.gates,
      g.mat.length = 4 ^ g.qubits.length ∧ ∀ a ∈ g.mat, (enc a).length = 2 * d :=
    fun g hg => ⟨(hgs g hg).2.2, hcl g hg⟩
  have hX : (C.x.map fun b : Bool => if b then (1 : ℕ) else 0).length = C.n := by simp [hx]
  have hY : (C.y.map fun b : Bool => if b then (1 : ℕ) else 0).length = C.n := by simp [hy]
  have hN : C.nats enc = (([C.n, C.gates.length] ++ C.x.map fun b : Bool => if b then (1 : ℕ) else 0)
      ++ C.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
      (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten := rfl
  have hlenG : (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten.length
      ≤ (C.nats enc).length := by
    rw [hN, List.length_append]
    exact Nat.le_add_left _ _
  have e1 : (C.nats enc).headD 0 = C.n := by rw [hN]; rfl
  have e5 : ((C.nats enc).drop 1).headD 0 = C.gates.length := by rw [hN]; rfl
  have e2 : ((C.nats enc).drop 2).take C.n = C.x.map fun b : Bool => if b then (1 : ℕ) else 0 := by
    have : (C.nats enc).drop 2 =
        (C.x.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          ((C.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten) := by
      rw [hN, show ([C.n, C.gates.length] ++ C.x.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          (C.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten =
          [C.n, C.gates.length] ++ ((C.x.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          ((C.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten)) by
        simp only [List.append_assoc]]
      apply List.drop_left'
      rfl
    rw [this]
    exact List.take_left' hX
  have e3 : ((C.nats enc).drop (2 + C.n)).take C.n = C.y.map fun b : Bool => if b then (1 : ℕ) else 0 := by
    have : (C.nats enc).drop (2 + C.n) =
        (C.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten := by
      rw [hN, show ([C.n, C.gates.length] ++ C.x.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          (C.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten =
          ([C.n, C.gates.length] ++ C.x.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          ((C.y.map fun b : Bool => if b then (1 : ℕ) else 0) ++
          (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten) by
        simp only [List.append_assoc]]
      apply List.drop_left'
      simp only [List.length_append, List.length_cons, List.length_nil, hX]
    rw [this]
    exact List.take_left' hY
  have e4 : (C.nats enc).drop (2 + 2 * C.n) =
      (C.gates.map fun g => g.qubits.length :: g.qubits ++ (g.mat.map enc).flatten).flatten := by
    rw [hN]
    apply List.drop_left'
    simp only [List.length_append, List.length_cons, List.length_nil, hX, hY]
    omega
  have hR := R1_gates d hd enc C.gates ((C.nats enc).length + 1) []
    (fun g hg => hsh g hg) (by rw [List.append_nil]; omega)
  rw [List.append_nil] at hR
  unfold cParseL
  rw [e1, e2, e3, e4, e5, R1_bits, R1_bits, hR]

theorem cParse_exactInput (d : ℕ) (hd : 1 ≤ d) (C : Circ (List ℚ)) (hC : C.Shape)
    (hcl : CoordsLen d C) : cParse d (exactInput C) = toParsed C := by
  unfold cParse exactInput
  rw [RingCSP.Group3.decNats_encNats]
  rw [R1_nats d hd (fun l => l.flatMap ratNats) C hC
    (fun g hg a ha => by rw [R1_flatRat_len, hcl g hg a ha])]
  unfold toParsed Circ.map
  congr 1
  apply List.map_congr_left
  intro g hg
  congr 1
  apply List.map_congr_left
  intro e he
  exact R1_decEntry_exact d e (hcl g hg e he)

theorem cParseL_approx (s p : ℕ) (A : Circ (ℤ × ℤ)) (hA : A.Shape) :
    cParseL 1 ((RingCSP.Group3.decNats (approxInput s p A)).drop 2) =
      A.map (fun a => [(a.1, zcode a.2)]) := by
  have h1 : RingCSP.Group3.decNats (approxInput s p A) =
      s :: p :: A.nats (fun a => [zcode a.1, zcode a.2]) := by
    unfold approxInput
    rw [RingCSP.Group3.decNats_encNats]
  rw [h1]
  show cParseL 1 (A.nats (fun a => [zcode a.1, zcode a.2])) = _
  rw [R1_nats 1 le_rfl (fun a => [zcode a.1, zcode a.2]) A hA (by intro g _ a _; simp)]
  unfold Circ.map
  simp only [R1_decEntry_pair, Gate.map]

end RingCSP.Circ
