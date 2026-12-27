import Ooc.Sqs
/-
Cyclic Steiner quadruple systems, without asking for the mirror image.

`IsCSQS n B`       : the delayed copies of the words of `B` are the blocks of such a system on the points 0, …, n - 1
`isCSQS_of_check`  : a fast test that proves `IsCSQS n (csystem n C H q)`

Besides words with all n delays (`C`), the system may have words that are their own delay by n/2 (`H`),
which give only n/2 blocks, and the block {0, n/4, n/2, 3n/4} (`q`). The test reads the pairs of delays
as in `Ooc.Sqs`: a word of `H` gives 12 of them, the block of `q` gives 6.
-/
namespace Ooc

/-- The blocks are the words of `B` with every delay; so the system is cyclic by construction. -/
structure IsCSQS (n : Nat) (B : List (List Nat)) : Prop where
  /-- every block has four different points -/
  word : ∀ w ∈ B, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n
  /-- any three different points are together in a block -/
  some : ∀ x y z, x < n → y < n → z < n → x ≠ y → x ≠ z → y ≠ z →
    ∃ w ∈ B, ∃ t, t < n ∧ x ∈ shift n t w ∧ y ∈ shift n t w ∧ z ∈ shift n t w
  /-- and in only one: two blocks with three common points have the same points -/
  one : ∀ w ∈ B, ∀ w' ∈ B, ∀ t t', 3 ≤ common (shift n t w) (shift n t' w') → ∀ u, u ∈ shift n t w ↔ u ∈ shift n t' w'

/-- The systems of `Ooc.Sqs` are also systems in this sense. -/
theorem IsSQS.csqs {n : Nat} {B : List (List Nat)} (h : IsSQS n B) : IsCSQS n B := ⟨h.word, h.some, h.one⟩

/-! ### Words that are their own delay by n/2 -/

/-- The pairs of delays seen from the first two points of the word. -/
def keysF (n : Nat) (w : List Nat) : List Nat := ((triples w).take 12).map (key n)

/-- Three points moved by `n / 2`. -/
def half (n : Nat) (p : Nat × Nat × Nat) : Nat × Nat × Nat := ((p.1 + n / 2) % n, (p.2.1 + n / 2) % n, (p.2.2 + n / 2) % n)

def sameT (p q : Nat × Nat × Nat) : Bool := Nat.beq p.1 q.1 && Nat.beq p.2.1 q.2.1 && Nat.beq p.2.2 q.2.2

theorem sameT_eq {p q : Nat × Nat × Nat} (h : sameT p q = true) : p = q := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  simp only [sameT, Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]

/-- The word is its own delay by `n / 2`, its pairs of delays are read from its first two points,
and two of its triples with the same pair of delays are equal or differ by `n / 2`. -/
def halfOk (n : Nat) (w : List Nat) : Bool :=
  wordOk n w && w.all (fun x => w.contains ((x + n / 2) % n)) &&
  (triples w).all (fun p => (keysF n w).contains (key n p)) &&
  (triples w).all (fun p => (triples w).all fun p' => !Nat.beq (key n p) (key n p') || sameT p' p || sameT p' (half n p))

/-- For such a word, the delays `n / 2 + t` and `t` give the same block. -/
theorem half_same {n t : Nat} {w : List Nat} (hn : 2 * (n / 2) = n) (hc : ∀ x ∈ w, (x + n / 2) % n ∈ w) (u : Nat) :
    u ∈ shift n (n / 2 + t) w ↔ u ∈ shift n t w := by
  simp only [shift, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x + n / 2) % n, hc x hx, by rw [Nat.mod_add_mod, Nat.add_assoc]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(y + n / 2) % n, hc y hy, ?_⟩
    rw [Nat.mod_add_mod, show y + n / 2 + (n / 2 + t) = y + t + n by omega, Nat.add_mod_right]

/-! ### The test -/

/-- The words of `C`, the words of `H` and, if `q`, the block `{0, n/4, n/2, 3n/4}`. -/
def csystem (n : Nat) (C H : List (List Nat)) (q : Bool) : List (List Nat) := C ++ H ++ if q then [quarter n] else []

def checkC (n : Nat) (C H : List (List Nat)) (q : Bool) : Bool :=
  Nat.ble 4 n && Nat.beq (2 * (n / 2)) n && C.all (wordOk n) && H.all (halfOk n) &&
  scan 0 (C.flatMap (keys n) ++ H.flatMap (keysF n) ++ if q then keysH n (quarter n) else []) &&
  Nat.beq (24 * C.length + 12 * H.length + if q then 6 else 0) ((n - 1) * (n - 2)) &&
  (!q || (Nat.beq (4 * (n / 4)) n && (triples (quarter n)).all fun p => (keysH n (quarter n)).contains (key n p)))

theorem isCSQS_of_check {n : Nat} {C H : List (List Nat)} {q : Bool} (h : checkC n C H q = true) : IsCSQS n (csystem n C H q) := by
  simp only [checkC, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, hE⟩, h1⟩, hH⟩, h2⟩, h4⟩, h5⟩ := h
  have n4 : 4 ≤ n := Nat.le_of_ble_eq_true h0
  have nE : 2 * (n / 2) = n := Nat.eq_of_beq_eq_true hE
  have wC : ∀ w ∈ C, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n := fun w hw => word_of_ok (List.all_eq_true.1 h1 w hw)
  have oH : ∀ w ∈ H, halfOk n w = true := fun w hw => List.all_eq_true.1 hH w hw
  have wH : ∀ w ∈ H, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n := fun w hw => by
    have := oH w hw
    simp only [halfOk, Bool.and_eq_true] at this
    exact word_of_ok this.1.1.1
  have cH : ∀ w ∈ H, ∀ x ∈ w, (x + n / 2) % n ∈ w := fun w hw x hx => by
    have := oH w hw
    simp only [halfOk, Bool.and_eq_true] at this
    simpa using List.all_eq_true.1 this.1.1.2 x hx
  have kH : ∀ w ∈ H, ∀ p ∈ triples w, key n p ∈ keysF n w := fun w hw p hp => by
    have := oH w hw
    simp only [halfOk, Bool.and_eq_true] at this
    simpa using List.all_eq_true.1 this.1.2 p hp
  have tH : ∀ w ∈ H, ∀ p ∈ triples w, ∀ p' ∈ triples w, key n p = key n p' → p' = p ∨ p' = half n p := fun w hw p hp p' hp' e => by
    have := oH w hw
    simp only [halfOk, Bool.and_eq_true] at this
    have D : (!Nat.beq (key n p) (key n p') || sameT p' p || sameT p' (half n p)) = true :=
      List.all_eq_true.1 (List.all_eq_true.1 this.2 p hp) p' hp'
    rw [e, Nat.beq_refl] at D
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at D
    exact D.imp sameT_eq sameT_eq
  have hq : q = true → 4 * (n / 4) = n ∧ ∀ p ∈ triples (quarter n), key n p ∈ keysH n (quarter n) := fun e => by
    subst e
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h5
    exact ⟨Nat.eq_of_beq_eq_true h5.1, fun p hp => by simpa using List.all_eq_true.1 h5.2 p hp⟩
  have wQ : q = true → (quarter n).length = 4 ∧ (quarter n).Nodup ∧ ∀ x ∈ quarter n, x < n := fun e => by
    have := (hq e).1
    refine ⟨rfl, ?_, ?_⟩
    · simp only [quarter, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      omega
    · intro x hx
      simp only [quarter, List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  have sys : ∀ w, w ∈ csystem n C H q ↔ w ∈ C ∨ w ∈ H ∨ (q = true ∧ w = quarter n) := fun w => by
    cases q <;> simp [csystem, or_assoc]
  have valid : ∀ w ∈ csystem n C H q, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n := fun w hw => by
    rcases (sys w).1 hw with hw | hw | ⟨e, rfl⟩
    · exact wC w hw
    · exact wH w hw
    · exact wQ e
  have nd := (scan_spec _ _ h2).1
  obtain ⟨nCH, _, dis⟩ := List.pairwise_append.1 nd
  obtain ⟨nC, nH, disCH⟩ := List.pairwise_append.1 nCH
  have nC := List.pairwise_flatMap.1 nC
  have nH := List.pairwise_flatMap.1 nH
  have inC : ∀ w ∈ C, ∀ p ∈ triples w, key n p ∈ C.flatMap (keys n) := fun w hw p hp =>
    List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨p, hp, rfl⟩⟩
  have inH : ∀ w ∈ H, ∀ p ∈ triples w, key n p ∈ H.flatMap (keysF n) := fun w hw p hp =>
    List.mem_flatMap.2 ⟨w, hw, kH w hw p hp⟩
  have inQ : q = true → ∀ p ∈ triples (quarter n), key n p ∈ (if q then keysH n (quarter n) else []) := fun e p hp => by
    rw [if_pos e]; exact (hq e).2 p hp
  have ofK : ∀ k ∈ C.flatMap (keys n) ++ H.flatMap (keysF n) ++ (if q then keysH n (quarter n) else []),
      ∃ w ∈ csystem n C H q, ∃ p ∈ triples w, key n p = k := fun k hk => by
    rcases List.mem_append.1 hk with hk | hk
    · rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨w, hw, hk⟩ := List.mem_flatMap.1 hk
        obtain ⟨p, hp, e⟩ := List.mem_map.1 hk
        exact ⟨w, (sys w).2 (.inl hw), p, hp, e⟩
      · obtain ⟨w, hw, hk⟩ := List.mem_flatMap.1 hk
        obtain ⟨p, hp, e⟩ := List.mem_map.1 hk
        exact ⟨w, (sys w).2 (.inr (.inl hw)), p, List.mem_of_mem_take hp, e⟩
    · by_cases e : q = true
      · rw [if_pos e] at hk
        obtain ⟨p, hp, e'⟩ := List.mem_map.1 hk
        exact ⟨quarter n, (sys _).2 (.inr (.inr ⟨e, rfl⟩)), p, List.mem_of_mem_take hp, e'⟩
      · rw [if_neg e] at hk; cases hk
  have len : (C.flatMap (keys n) ++ H.flatMap (keysF n) ++ (if q then keysH n (quarter n) else [])).length =
      24 * C.length + 12 * H.length + if q then 6 else 0 := by
    have h24 : ∀ D : List (List Nat), (∀ w ∈ D, w.length = 4) → (D.flatMap (keys n)).length = 24 * D.length := by
      intro D; induction D with
      | nil => intro _; rfl
      | cons w D ih =>
        intro hD
        have l : (keys n w).length = 24 := by
          have := hD w (by simp)
          match w, this with
          | [a, b, c, d], _ => rfl
        rw [List.flatMap_cons, List.length_append, l, ih fun v hv => hD v (by simp [hv]), List.length_cons]; omega
    have h12 : ∀ D : List (List Nat), (∀ w ∈ D, w.length = 4) → (D.flatMap (keysF n)).length = 12 * D.length := by
      intro D; induction D with
      | nil => intro _; rfl
      | cons w D ih =>
        intro hD
        have l : (keysF n w).length = 12 := by
          have := hD w (by simp)
          match w, this with
          | [a, b, c, d], _ => rfl
        rw [List.flatMap_cons, List.length_append, l, ih fun v hv => hD v (by simp [hv]), List.length_cons]; omega
    rw [List.length_append, List.length_append, h24 C fun w hw => (wC w hw).1, h12 H fun w hw => (wH w hw).1]
    cases q <;> rfl
  refine ⟨valid, ?_, ?_⟩
  · intro x y z hx hy hz xy xz yz
    have D := key_div (y := y) (z := z) hx
    have K := cover nd (fun k hk => by
        obtain ⟨w, hw, p, hp, e⟩ := ofK k hk
        have W := valid w hw
        have S := triples_spec W hp
        have l1 := W.2.2 _ S.1.1; have l2 := W.2.2 _ S.1.2.1; have l3 := W.2.2 _ S.1.2.2
        have := key_div (y := p.2.1) (z := p.2.2) l1
        rw [← e, show key n p = key n (p.1, p.2.1, p.2.2) from rfl, this.1, this.2]
        exact ⟨dif_pos l1 l2 S.2.1, dif_lt l1, dif_pos l1 l3 S.2.2.1, fun e => S.2.2.2 (dif_inj l1 l2 l3 e.symm)⟩)
      (by rw [len, Nat.eq_of_beq_eq_true h4]; exact Nat.le_refl _)
      (dif_pos hx hy xy) (dif_lt hx) (dif_pos hx hz xz) (dif_lt hx) (fun e => yz (dif_inj hx hy hz e.symm))
    obtain ⟨w, hw, p, hp, e⟩ := ofK _ K
    have W := valid w hw
    have S := triples_spec W hp
    have l1 := W.2.2 _ S.1.1; have l2 := W.2.2 _ S.1.2.1; have l3 := W.2.2 _ S.1.2.2
    have P := key_div (y := p.2.1) (z := p.2.2) l1
    have e : key n (p.1, p.2.1, p.2.2) = key n (x, y, z) := e
    have e1 : dif n p.1 p.2.1 = dif n x y := by rw [← P.1, e, D.1]
    have e2 : dif n p.1 p.2.2 = dif n x z := by rw [← P.2, e, D.2]
    exact ⟨w, hw, dif n p.1 x, dif_lt l1, List.mem_map.2 ⟨_, S.1.1, add_dif l1 hx⟩,
      List.mem_map.2 ⟨_, S.1.2.1, move l1 l2 hx hy e1⟩, List.mem_map.2 ⟨_, S.1.2.2, move l1 l3 hx hz e2⟩⟩
  · intro w hw w' hw' t t' c
    obtain ⟨p, hp, p', hp', e, s⟩ := meet2 (valid w hw) (valid w' hw') c
    rcases (sys w).1 hw with hw | hw | ⟨eq, rfl⟩ <;> rcases (sys w').1 hw' with hw' | hw' | ⟨eq', rfl⟩
    · have : w = w' := by
        rcases pair_cases nC.2 hw hw' with h | h | h
        · exact h
        · exact absurd e (h _ (List.mem_map.2 ⟨p, hp, rfl⟩) _ (List.mem_map.2 ⟨p', hp', rfl⟩))
        · exact absurd e.symm (h _ (List.mem_map.2 ⟨p', hp', rfl⟩) _ (List.mem_map.2 ⟨p, hp, rfl⟩))
      subst this
      have := inj_of_nodup_map (nC.1 w hw) hp hp' e
      subst this
      have : shift n t w = shift n t' w := List.map_congr_left fun u _ => same_delay s u
      rw [this]; exact fun _ => Iff.rfl
    · exact absurd e (disCH _ (inC w hw p hp) _ (inH w' hw' p' hp'))
    · exact absurd e (dis _ (List.mem_append_left _ (inC w hw p hp)) _ (inQ eq' p' hp'))
    · exact absurd e.symm (disCH _ (inC w' hw' p' hp') _ (inH w hw p hp))
    · have : w = w' := by
        rcases pair_cases nH.2 hw hw' with h | h | h
        · exact h
        · exact absurd e (h _ (kH w hw p hp) _ (kH w' hw' p' hp'))
        · exact absurd e.symm (h _ (kH w' hw' p' hp') _ (kH w hw p hp))
      subst this
      rcases tH w hw p hp p' hp' e with rfl | rfl
      · have : shift n t w = shift n t' w := List.map_congr_left fun u _ => same_delay s u
        rw [this]; exact fun _ => Iff.rfl
      · have s' : (p.1 + t) % n = (p.1 + (n / 2 + t')) % n := by
          rw [s]
          show ((p.1 + n / 2) % n + t') % n = _
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have : shift n t w = shift n (n / 2 + t') w := List.map_congr_left fun u _ => same_delay s' u
        rw [this]; exact half_same nE (cH w hw)
    · exact absurd e (dis _ (List.mem_append_right _ (inH w hw p hp)) _ (inQ eq' p' hp'))
    · exact absurd e.symm (dis _ (List.mem_append_left _ (inC w' hw' p' hp')) _ (inQ eq p hp))
    · exact absurd e.symm (dis _ (List.mem_append_right _ (inH w' hw' p' hp')) _ (inQ eq p hp))
    · exact quarter_one (hq eq).1 (by have := (hq eq).1; omega) (triples_spec (wQ eq) hp).1.1 (triples_spec (wQ eq) hp').1.1 s

end Ooc
