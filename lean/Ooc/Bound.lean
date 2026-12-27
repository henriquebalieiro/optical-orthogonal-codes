/-
Optical orthogonal codes with four pulses per word, at most two common pulses.

`IsCode n C`        : C is an (n, 4, 2) optical orthogonal code
`IsCode.bound`      : the Johnson bound, 12 * |C| ≤ (n - 1) * ⌊(n - 2) / 2⌋, for every such code
`isCode_of_check`   : a fast test that proves `IsCode n C`, in `Check.lean`

No library is needed beyond Lean itself.
-/
namespace Ooc

/-- The word `w` delayed by `t` slots, in a cycle of `n` slots. -/
def shift (n t : Nat) (w : List Nat) : List Nat := w.map fun x => (x + t) % n

/-- How many positions of `a` are also positions of `b`. -/
def common (a b : List Nat) : Nat := (a.filter fun x => decide (x ∈ b)).length

/-- `(n, 4, 2)` optical orthogonal code: every word has four different positions below `n`; a word and any delayed copy
of itself have at most two positions in common; the same holds for two different words of the list and any delay. -/
structure IsCode (n : Nat) (C : List (List Nat)) : Prop where
  word : ∀ w ∈ C, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n
  auto : ∀ w ∈ C, ∀ t, 0 < t → t < n → common (shift n t w) w ≤ 2
  cross : C.Pairwise fun w w' => ∀ t, t < n → common (shift n t w) w' ≤ 2

/-! ### Counting -/

theorem length_le_of_subset : ∀ {l m : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, h, s => by
    have hx : x ∈ m := s x (by simp)
    have h' := List.nodup_cons.1 h
    have := length_le_of_subset (l := l) (m := m.erase x) h'.2 (fun y hy => by
      have : y ≠ x := fun e => h'.1 (e ▸ hy)
      exact (List.mem_erase_of_ne this).2 (s y (by simp [hy])))
    rw [List.length_erase_of_mem hx] at this
    have : 0 < m.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- A list of numbers between 1 and `k` in which every number appears at most `m` times has at most `k * m` entries. -/
theorem length_le_mul (m : Nat) : ∀ (k : Nat) (l : List Nat), (∀ x ∈ l, 1 ≤ x ∧ x ≤ k) →
    (∀ d, 1 ≤ d → d ≤ k → (l.filter fun x => decide (x = d)).length ≤ m) → l.length ≤ k * m
  | 0, l, h, _ => by
    cases l with
    | nil => simp
    | cons x l => have := h x (by simp); omega
  | k + 1, l, h, hd => by
    have h1 := hd (k + 1) (by omega) (by omega)
    have h2 := length_le_mul m k (l.filter fun x => !decide (x = k + 1)) (fun x hx => by
        have hx := List.mem_filter.1 hx
        have := h x hx.1
        have : x ≠ k + 1 := by simpa using hx.2
        omega) (fun d h1 h2 => by
        refine Nat.le_trans ?_ (hd d h1 (by omega))
        rw [List.filter_filter]
        refine Nat.le_of_eq (congrArg List.length (List.filter_congr fun x _ => ?_))
        by_cases e : x = d
        · have : x ≠ k + 1 := by omega
          simp [e]; omega
        · simp [e])
    have h3 : l.length = (l.filter fun x => decide (x = k + 1)).length + (l.filter fun x => !decide (x = k + 1)).length := by
      clear h hd h1 h2
      induction l with
      | nil => rfl
      | cons x l ih => by_cases e : x = k + 1 <;> simp [e] <;> omega
    rw [Nat.succ_mul]; omega

/-! ### Differences modulo n -/

/-- The delay that takes `x` to `y`. -/
def dif (n x y : Nat) : Nat := (y + n - x) % n

theorem add_dif {n x y : Nat} (hx : x < n) (hy : y < n) : (x + dif n x y) % n = y := by
  unfold dif
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show x + (y + n - x) = y + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

theorem dif_lt {n x y : Nat} (hx : x < n) : dif n x y < n := Nat.mod_lt _ (by omega)

theorem dif_pos {n x y : Nat} (hx : x < n) (hy : y < n) (h : x ≠ y) : 0 < dif n x y := by
  refine Nat.pos_of_ne_zero fun e => h ?_
  have := add_dif hx hy
  rwa [e, Nat.add_zero, Nat.mod_eq_of_lt hx] at this

theorem dif_inj {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) (h : dif n x y = dif n x z) : y = z := by
  rw [← add_dif hx hy, ← add_dif hx hz, h]

theorem move {n x y x' y' : Nat} (hx : x < n) (hy : y < n) (hx' : x' < n) (hy' : y' < n) (h : dif n x y = dif n x' y') :
    (y + dif n x x') % n = y' := by
  have e : (y + dif n x x') % n = ((x + dif n x x') % n + dif n x y) % n := by
    conv => lhs; rw [← add_dif hx hy]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((x + dif n x x') % n), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [e, add_dif hx hx', h, add_dif hx' hy']

theorem dif_shift {n x y t : Nat} (hx : x < n) : dif n ((x + t) % n) ((y + t) % n) = dif n x y := by
  unfold dif
  have h1 := Nat.div_add_mod (x + t) n
  have h2 := Nat.div_add_mod (y + t) n
  have h3 : (x + t) % n < n := Nat.mod_lt _ (by omega)
  have : (y + n - x) + n * ((x + t) / n) = ((y + t) % n + n - (x + t) % n) + n * ((y + t) / n) := by
    generalize n * ((x + t) / n) = A at *; generalize n * ((y + t) / n) = B at *; omega
  rw [← Nat.add_mul_mod_self_left (y + n - x) n ((x + t) / n), this, Nat.add_mul_mod_self_left]

theorem three_le {n t : Nat} {w w' : List Nat} {x y z : Nat} (hx : x ∈ w) (hy : y ∈ w) (hz : z ∈ w)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hx' : (x + t) % n ∈ w') (hy' : (y + t) % n ∈ w') (hz' : (z + t) % n ∈ w') :
    3 ≤ common (shift n t w) w' := by
  unfold common shift
  rw [List.filter_map, List.length_map]
  exact length_le_of_subset (l := [x, y, z]) (by simp [xy, xz, yz]) (by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> simp_all [List.mem_filter])

/-! ### The bound -/

/-- All ordered pairs `x, y` of a word, followed by the two other points. -/
def arr : List Nat → List (Nat × Nat × Nat × Nat)
  | [a, b, c, d] => [(a, b, c, d), (a, c, b, d), (a, d, b, c), (b, a, c, d), (b, c, a, d), (b, d, a, c),
                     (c, a, b, d), (c, b, a, d), (c, d, a, b), (d, a, b, c), (d, b, a, c), (d, c, a, b)]
  | _ => []

structure Good (n : Nat) (w : List Nat) (q : Nat × Nat × Nat × Nat) : Prop where
  m1 : q.1 ∈ w
  m2 : q.2.1 ∈ w
  m3 : q.2.2.1 ∈ w
  m4 : q.2.2.2 ∈ w
  n12 : q.1 ≠ q.2.1
  n13 : q.1 ≠ q.2.2.1
  n14 : q.1 ≠ q.2.2.2
  n23 : q.2.1 ≠ q.2.2.1
  n24 : q.2.1 ≠ q.2.2.2
  n34 : q.2.2.1 ≠ q.2.2.2

theorem arr_spec {n : Nat} {w : List Nat} (h : w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n) :
    (arr w).length = 12 ∧ (∀ q ∈ arr w, Good n w q) ∧ (arr w).Pairwise fun q q' => ¬(q.1 = q'.1 ∧ q.2.1 = q'.2.1) := by
  match w, h with
  | [a, b, c, d], ⟨_, h, _⟩ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at h
    obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := h
    refine ⟨rfl, ?_, ?_⟩
    · intro q hq
      simp only [arr, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> simp [ab, ac, ad, bc, bd, cd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd]
    · simp [arr, ab, ac, ad, bc, bd, cd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd]

/-- The two differences to the other points. -/
def rest (n : Nat) (q : Nat × Nat × Nat × Nat) : List Nat := [dif n q.1 q.2.2.1, dif n q.1 q.2.2.2]

theorem clash {n : Nat} {w w' : List Nat} (hw : ∀ x ∈ w, x < n) (hw' : ∀ x ∈ w', x < n) {x y z x' y' z' : Nat}
    (hx : x ∈ w) (hy : y ∈ w) (hz : z ∈ w) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (hx' : x' ∈ w') (hy' : y' ∈ w') (hz' : z' ∈ w')
    (e1 : dif n x y = dif n x' y') (e2 : dif n x z = dif n x' z') : 3 ≤ common (shift n (dif n x x') w) w' := by
  refine three_le hx hy hz xy xz yz ?_ ?_ ?_
  · rw [add_dif (hw _ hx) (hw' _ hx')]; exact hx'
  · rw [move (hw _ hx) (hw _ hy) (hw' _ hx') (hw' _ hy') e1]; exact hy'
  · rw [move (hw _ hx) (hw _ hz) (hw' _ hx') (hw' _ hz') e2]; exact hz'

theorem IsCode.bound {n : Nat} {C : List (List Nat)} (h : IsCode n C) : 12 * C.length ≤ (n - 1) * ((n - 2) / 2) := by
  have spec : ∀ w ∈ C, _ := fun w hw => arr_spec (h.word w hw)
  let Q := C.flatMap arr
  have len : Q.length = 12 * C.length := by
    have : ∀ D : List (List Nat), (∀ w ∈ D, (arr w).length = 12) → (D.flatMap arr).length = 12 * D.length := by
      intro D; induction D with
      | nil => intro _; rfl
      | cons w D ih =>
        intro hD
        rw [List.flatMap_cons, List.length_append, hD w (by simp), ih fun v hv => hD v (by simp [hv]), List.length_cons]; omega
    exact this C fun w hw => (spec w hw).1
  have good : ∀ q ∈ Q, ∃ w ∈ C, Good n w q := fun q hq => by
    obtain ⟨w, hw, hq⟩ := List.mem_flatMap.1 hq
    exact ⟨w, hw, (spec w hw).2.1 q hq⟩
  have sep : Q.Pairwise fun q q' => dif n q.1 q.2.1 = dif n q'.1 q'.2.1 → ∀ u ∈ rest n q, ∀ v ∈ rest n q', u ≠ v := by
    refine List.pairwise_flatMap.2 ⟨fun w hw => ?_, h.cross.imp_of_mem fun {w w'} hw hw' H q hq q' hq' e u hu v hv euv => ?_⟩
    · have W := h.word w hw
      refine (spec w hw).2.2.imp_of_mem fun {q q'} hq hq' ne e u hu v hv euv => ?_
      have g := (spec w hw).2.1 q hq; have g' := (spec w hw).2.1 q' hq'
      have key : ∀ z z', z ∈ w → z' ∈ w → q.1 ≠ z → q.2.1 ≠ z → dif n q.1 z = dif n q'.1 z' → False := fun z z' hz hz' n1 n2 e2 => by
        have c := clash W.2.2 W.2.2 g.m1 g.m2 hz g.n12 n1 n2 g'.m1 g'.m2 hz' e e2
        by_cases e0 : q.1 = q'.1
        · exact ne ⟨e0, dif_inj (W.2.2 _ g.m1) (W.2.2 _ g.m2) (W.2.2 _ g'.m2) (by rw [e, e0])⟩
        · have := h.auto w hw _ (dif_pos (W.2.2 _ g.m1) (W.2.2 _ g'.m1) e0) (dif_lt (W.2.2 _ g.m1)); omega
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact key _ _ g.m3 g'.m3 g.n13 g.n23 euv
      · exact key _ _ g.m3 g'.m4 g.n13 g.n23 euv
      · exact key _ _ g.m4 g'.m3 g.n14 g.n24 euv
      · exact key _ _ g.m4 g'.m4 g.n14 g.n24 euv
    · have W := h.word w hw; have W' := h.word w' hw'
      have g := (spec w hw).2.1 q hq; have g' := (spec w' hw').2.1 q' hq'
      have key : ∀ z z', z ∈ w → z' ∈ w' → q.1 ≠ z → q.2.1 ≠ z → dif n q.1 z = dif n q'.1 z' → False := fun z z' hz hz' n1 n2 e2 => by
        have c := clash W.2.2 W'.2.2 g.m1 g.m2 hz g.n12 n1 n2 g'.m1 g'.m2 hz' e e2
        have := H _ (dif_lt (y := q'.1) (W.2.2 _ g.m1)); omega
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact key _ _ g.m3 g'.m3 g.n13 g.n23 euv
      · exact key _ _ g.m3 g'.m4 g.n13 g.n23 euv
      · exact key _ _ g.m4 g'.m3 g.n14 g.n24 euv
      · exact key _ _ g.m4 g'.m4 g.n14 g.n24 euv
  rw [← len, ← List.length_map (f := fun q => dif n q.1 q.2.1)]
  refine length_le_mul _ _ _ (fun x hx => ?_) (fun d d1 d2 => ?_)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w, hw, g⟩ := good q hq
    have W := h.word w hw
    have := dif_pos (W.2.2 _ g.m1) (W.2.2 _ g.m2) g.n12
    have := dif_lt (y := q.2.1) (W.2.2 _ g.m1); omega
  · rw [List.filter_map, List.length_map]
    let Qd := Q.filter ((fun x => decide (x = d)) ∘ fun q => dif n q.1 q.2.1)
    show Qd.length ≤ _
    have mem : ∀ q ∈ Qd, q ∈ Q ∧ dif n q.1 q.2.1 = d := fun q hq => by simpa [Qd] using hq
    have two : ∀ D : List (Nat × Nat × Nat × Nat), (D.flatMap (rest n)).length = 2 * D.length := by
      intro D; induction D with
      | nil => rfl
      | cons q D ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp only [rest, List.length_cons, List.length_nil]; omega
    have nd : (0 :: d :: Qd.flatMap (rest n)).Nodup := by
      have range : ∀ u ∈ Qd.flatMap (rest n), u ≠ 0 ∧ u ≠ d := fun u hu => by
        obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
        obtain ⟨hq, ed⟩ := mem q hq
        obtain ⟨w, hw, g⟩ := good q hq
        have W := h.word w hw
        simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨Nat.ne_of_gt (dif_pos (W.2.2 _ g.m1) (W.2.2 _ g.m3) g.n13), fun e => g.n23 (dif_inj (W.2.2 _ g.m1) (W.2.2 _ g.m2) (W.2.2 _ g.m3) (by rw [ed, e]))⟩
        · exact ⟨Nat.ne_of_gt (dif_pos (W.2.2 _ g.m1) (W.2.2 _ g.m4) g.n14), fun e => g.n24 (dif_inj (W.2.2 _ g.m1) (W.2.2 _ g.m2) (W.2.2 _ g.m4) (by rw [ed, e]))⟩
      refine List.nodup_cons.2 ⟨fun h0 => ?_, List.nodup_cons.2 ⟨fun h0 => (range _ h0).2 rfl, ?_⟩⟩
      · rcases List.mem_cons.1 h0 with h0 | h0
        · omega
        · exact (range _ h0).1 rfl
      · refine List.pairwise_flatMap.2 ⟨fun q hq => ?_, (sep.filter _).imp_of_mem fun {q q'} hq hq' H u hu v hv => H ((mem q hq).2.trans (mem q' hq').2.symm) u hu v hv⟩
        obtain ⟨w, hw, g⟩ := good q (mem q hq).1
        have W := h.word w hw
        have : dif n q.1 q.2.2.1 ≠ dif n q.1 q.2.2.2 := fun e => g.n34 (dif_inj (W.2.2 _ g.m1) (W.2.2 _ g.m3) (W.2.2 _ g.m4) e)
        simp [rest, this]
    have le : (0 :: d :: Qd.flatMap (rest n)).length ≤ (List.range n).length := length_le_of_subset nd fun u hu => by
      rw [List.mem_range]
      rcases List.mem_cons.1 hu with rfl | hu
      · omega
      rcases List.mem_cons.1 hu with rfl | hu
      · omega
      obtain ⟨q, hq, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨w, hw, g⟩ := good q (mem q hq).1
      have W := h.word w hw
      simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> exact dif_lt (W.2.2 _ g.m1)
    simp only [List.length_cons, List.length_range, two] at le
    omega

end Ooc
