import Ooc.Check
/-
Cyclic Steiner quadruple systems equal to their mirror image.

`IsSQS n B`       : the delayed copies of the words of `B` are the blocks of such a system on the points 0, …, n - 1
`isSQS_of_check`  : a fast test that proves `IsSQS n B`
`isCode_of_checkSQS` : the same test also gives an optical orthogonal code

The test reads every pair of delays once and counts them. There are (n - 1)(n - 2) pairs of different delays,
so if none is repeated and the count is full, none is missing.
-/
namespace Ooc

/-- The word seen in the mirror: `x` goes to `-x`, modulo `n`. -/
def mirror (n : Nat) (w : List Nat) : List Nat := w.map fun x => (n - x) % n

/-- The blocks are the words of `B` with every delay; so the system is cyclic by construction. -/
structure IsSQS (n : Nat) (B : List (List Nat)) : Prop where
  /-- every block has four different points -/
  word : ∀ w ∈ B, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n
  /-- any three different points are together in a block -/
  some : ∀ x y z, x < n → y < n → z < n → x ≠ y → x ≠ z → y ≠ z →
    ∃ w ∈ B, ∃ t, t < n ∧ x ∈ shift n t w ∧ y ∈ shift n t w ∧ z ∈ shift n t w
  /-- and in only one: two blocks with three common points have the same points -/
  one : ∀ w ∈ B, ∀ w' ∈ B, ∀ t t', 3 ≤ common (shift n t w) (shift n t' w') → ∀ u, u ∈ shift n t w ↔ u ∈ shift n t' w'
  /-- the mirror image of a block is a block -/
  mirror : ∀ w ∈ B, ∃ w' ∈ B, ∃ t, t < n ∧ ∀ u, u ∈ shift n t w' ↔ u ∈ mirror n w

/-! ### Pairs of delays -/

theorem triples_spec {n : Nat} {w : List Nat} (h : w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n) {p : Nat × Nat × Nat} (hp : p ∈ triples w) :
    (p.1 ∈ w ∧ p.2.1 ∈ w ∧ p.2.2 ∈ w) ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
  match w, h with
  | [a, b, c, d], ⟨_, h, _⟩ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at h
    obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := h
    simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ab, ac, ad, bc, bd, cd, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd]

theorem key_div {n x y z : Nat} (hx : x < n) : key n (x, y, z) / n = dif n x y ∧ key n (x, y, z) % n = dif n x z := by
  have := dif_lt (y := z) hx
  unfold key
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt this]

/-- If no pair is repeated and there are at least `(n - 1) * (n - 2)`, every pair is there. -/
theorem cover {n : Nat} {K : List Nat} (nd : K.Nodup) (ok : ∀ k ∈ K, 0 < k / n ∧ k / n < n ∧ 0 < k % n ∧ k % n ≠ k / n)
    (len : (n - 1) * (n - 2) ≤ K.length) {i j : Nat} (i0 : 0 < i) (hi : i < n) (j0 : 0 < j) (hj : j < n) (ij : j ≠ i) : i * n + j ∈ K := by
  refine Decidable.byContradiction fun out => ?_
  have nd' : ((i * n + j) :: K).Nodup := List.nodup_cons.2 ⟨out, nd⟩
  have ok' : ∀ k ∈ (i * n + j) :: K, 0 < k / n ∧ k / n < n ∧ 0 < k % n ∧ k % n ≠ k / n := fun k hk => by
    rcases List.mem_cons.1 hk with rfl | hk
    · have e1 : (i * n + j) / n = i := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
      have e2 : (i * n + j) % n = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [e1, e2]; exact ⟨i0, hi, j0, ij⟩
    · exact ok k hk
  have := length_le_mul (n - 2) (n - 1) (((i * n + j) :: K).map (· / n)) (fun d hd => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hd
      have := ok' k hk; show 1 ≤ k / n ∧ k / n ≤ n - 1; omega) (fun d _ d2 => by
      rw [List.filter_map, List.length_map]
      have mem : ∀ k ∈ ((i * n + j) :: K).filter ((fun x => decide (x = d)) ∘ (· / n)), k ∈ (i * n + j) :: K ∧ k / n = d := fun k hk => by
        simpa using List.mem_filter.1 hk
      have ndd := nd'.filter ((fun x => decide (x = d)) ∘ (· / n))
      generalize ((i * n + j) :: K).filter ((fun x => decide (x = d)) ∘ (· / n)) = L at mem ndd ⊢
      have nd2 : (0 :: d :: L.map (· % n)).Nodup := by
        refine List.nodup_cons.2 ⟨fun h0 => ?_, List.nodup_cons.2 ⟨fun h0 => ?_, ?_⟩⟩
        · rcases List.mem_cons.1 h0 with h0 | h0
          · omega
          · obtain ⟨k, hk, e⟩ := List.mem_map.1 h0
            have := ok' k (mem k hk).1; have e : k % n = 0 := e; omega
        · obtain ⟨k, hk, e⟩ := List.mem_map.1 h0
          have := ok' k (mem k hk).1; have := (mem k hk).2; have e : k % n = d := e; omega
        · refine List.pairwise_map.2 (ndd.imp_of_mem fun {k k'} hk hk' ne e => ne ?_)
          have e : k % n = k' % n := e
          rw [← Nat.div_add_mod k n, ← Nat.div_add_mod k' n, (mem k hk).2, (mem k' hk').2, e]
      have := length_le_of_subset (m := List.range n) nd2 fun u hu => by
        rw [List.mem_range]
        rcases List.mem_cons.1 hu with rfl | hu
        · omega
        rcases List.mem_cons.1 hu with rfl | hu
        · omega
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hu
        exact Nat.mod_lt _ (by omega)
      simp only [List.length_cons, List.length_map, List.length_range] at this
      omega)
  rw [List.length_map, List.length_cons] at this
  omega

theorem pair_cases {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | c :: l, h, a, b, ha, hb => by
    have h := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with a1 | a1 <;> rcases List.mem_cons.1 hb with b1 | b1
    · exact .inl (a1.trans b1.symm)
    · exact .inr (.inl (a1 ▸ h.1 b b1))
    · exact .inr (.inr (b1 ▸ h.1 a a1))
    · exact pair_cases h.2 a1 b1

/-- Equal delays of one point are equal delays of all. -/
theorem same_delay {n x t t' : Nat} (e : (x + t) % n = (x + t') % n) (u : Nat) : (u + t) % n = (u + t') % n := by
  have h1 := Nat.div_add_mod (x + t) n
  have h2 := Nat.div_add_mod (x + t') n
  have : u + t + n * ((x + t') / n) = u + t' + n * ((x + t) / n) := by omega
  rw [← Nat.add_mul_mod_self_left (u + t) n ((x + t') / n), this, Nat.add_mul_mod_self_left]

/-! ### The block with a quarter orbit -/

/-- The block `{0, n/4, n/2, 3n/4}`, used when `n` is a multiple of 4. -/
def quarter (n : Nat) : List Nat := [0, n / 4, 2 * (n / 4), 3 * (n / 4)]

theorem mem_quarter {m t u : Nat} (hm : 0 < m) : u ∈ shift (4 * m) t [0, m, 2 * m, 3 * m] ↔ u < 4 * m ∧ u % m = t % m := by
  have ht : ∀ k, (k + t) % (4 * m) = (k + t % (4 * m)) % (4 * m) := fun k => by rw [Nat.add_mod_mod]
  have hT : t % (4 * m) < 4 * m := Nat.mod_lt _ (by omega)
  have hr : t % (4 * m) % m = t % m := Nat.mod_mod_of_dvd _ ⟨4, by omega⟩
  simp only [shift, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rw [ht 0, ht m, ht (2 * m), ht (3 * m), ← hr]
  generalize t % (4 * m) = T at hT
  have hd : ∀ a, a < 4 * m → ∃ q, q < 4 ∧ a = m * q + a % m := fun a ha =>
    ⟨a / m, (Nat.div_lt_iff_lt_mul hm).2 (by omega), (Nat.div_add_mod a m).symm⟩
  have red : ∀ k, k < 8 * m → (k % (4 * m) = k ∧ k < 4 * m) ∨ (k % (4 * m) = k - 4 * m ∧ 4 * m ≤ k) := fun k hk => by
    by_cases h : k < 4 * m
    · exact .inl ⟨Nat.mod_eq_of_lt h, h⟩
    · exact .inr ⟨by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)], by omega⟩
  have r0 := red (0 + T) (by omega); have r1 := red (m + T) (by omega)
  have r2 := red (2 * m + T) (by omega); have r3 := red (3 * m + T) (by omega)
  constructor
  · intro h
    have key : ∀ k, (k * m + T) % (4 * m) < 4 * m ∧ (k * m + T) % (4 * m) % m = T % m := fun k =>
      ⟨Nat.mod_lt _ (by omega), by rw [Nat.mod_mod_of_dvd _ ⟨4, by omega⟩, Nat.mul_comm, Nat.mul_add_mod]⟩
    rcases h with rfl | rfl | rfl | rfl
    · simpa using key 0
    · simpa using key 1
    · exact key 2
    · exact key 3
  · rintro ⟨hu, e⟩
    obtain ⟨q, hq, eq⟩ := hd u hu
    obtain ⟨p, hp, ep⟩ := hd T hT
    rw [e] at eq
    have hrm : T % m < m := Nat.mod_lt _ hm
    generalize T % m = r at eq ep hrm
    have q4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    have p4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    rcases q4 with rfl | rfl | rfl | rfl <;> rcases p4 with rfl | rfl | rfl | rfl <;> omega

theorem quarter_one {n t t' a b : Nat} (hn : 4 * (n / 4) = n) (h0 : 0 < n / 4) (ha : a ∈ quarter n) (hb : b ∈ quarter n)
    (e : (a + t) % n = (b + t') % n) (u : Nat) : u ∈ shift n t (quarter n) ↔ u ∈ shift n t' (quarter n) := by
  have M : ∀ t u, u ∈ shift n t (quarter n) ↔ u < n ∧ u % (n / 4) = t % (n / 4) := fun t u => by
    have := @mem_quarter (n / 4) t u h0
    rw [hn] at this; exact this
  have h1 := ((M t _).1 (List.mem_map.2 ⟨a, ha, rfl⟩)).2
  have h2 := ((M t' _).1 (List.mem_map.2 ⟨b, hb, rfl⟩)).2
  rw [M, M, ← h1, ← h2, e]

/-! ### The test -/

/-- The pairs of delays seen from the first pulse only. -/
def keysH (n : Nat) (w : List Nat) : List Nat := ((triples w).take 6).map (key n)

/-- The word is a delay of its own mirror image. -/
def selfMirror (n : Nat) : List Nat → Bool
  | [a, b, c, d] => Nat.beq (a + d) (b + c) || Nat.beq (a + b + n) (c + d) || (Nat.beq a 0 && Nat.beq (b + d) n && Nat.beq (c + c) n)
  | _ => false

/-- The mirror image of a word that starts at 0, in increasing order. -/
def flip (n : Nat) : List Nat → List Nat
  | [0, b, c, d] => [0, n - d, n - c, n - b]
  | _ => []

def same : List Nat → List Nat → Bool
  | [a, b, c, d], [a', b', c', d'] => Nat.beq a a' && Nat.beq b b' && Nat.beq c c' && Nat.beq d d'
  | _, _ => false

theorem same_eq : ∀ {v w : List Nat}, same v w = true → v = w
  | [a, b, c, d], [a', b', c', d'], h => by
    simp only [same, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1.1.1, Nat.eq_of_beq_eq_true h.1.1.2, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]

/-- Every word is a delay of its own mirror image, or stands next to its mirror image. -/
def paired (n : Nat) : List (List Nat) → Bool
  | [] => true
  | [w] => selfMirror n w
  | w :: v :: l => (selfMirror n w && paired n (v :: l)) || (same (flip n w) v && same (flip n v) w && paired n l)

theorem paired_spec {n : Nat} : ∀ l : List (List Nat), paired n l = true → ∀ w ∈ l, selfMirror n w = true ∨ flip n w ∈ l
  | [], _, w, hw => by cases hw
  | [v], h, w, hw => by
    rw [List.mem_singleton.1 hw]; exact .inl h
  | v :: v' :: l, h, w, hw => by
    rw [paired, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact .inl h1
      · exact (paired_spec (v' :: l) h2 w hw).imp id (List.mem_cons_of_mem _)
    · rcases List.mem_cons.1 hw with rfl | hw
      · rw [same_eq h1]; exact .inr (by simp)
      rcases List.mem_cons.1 hw with rfl | hw
      · rw [same_eq h2]; exact .inr (by simp)
      · exact (paired_spec l h3 w hw).imp id fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The words of `C` and, if `q`, the block `{0, n/4, n/2, 3n/4}`. -/
def system (n : Nat) (C : List (List Nat)) (q : Bool) : List (List Nat) := C ++ if q then [quarter n] else []

def checkSQS (n : Nat) (C : List (List Nat)) (q : Bool) : Bool :=
  Nat.ble 4 n && C.all (wordOk n) && scan 0 (C.flatMap (keys n) ++ if q then keysH n (quarter n) else []) &&
  paired n C &&
  Nat.beq (24 * C.length + if q then 6 else 0) ((n - 1) * (n - 2)) &&
  (!q || (Nat.beq (4 * (n / 4)) n && (triples (quarter n)).all fun p => (keysH n (quarter n)).contains (key n p)))

/-- Two blocks with three common points: the same pair of delays, seen from the same point. -/
theorem meet2 {n t t' : Nat} {w w' : List Nat} (hw : w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n) (hw' : w'.length = 4 ∧ w'.Nodup ∧ ∀ x ∈ w', x < n)
    (h : 3 ≤ common (shift n t w) (shift n t' w')) :
    ∃ p ∈ triples w, ∃ q ∈ triples w', key n p = key n q ∧ (p.1 + t) % n = (q.1 + t') % n := by
  unfold common at h
  rw [show shift n t w = w.map fun x => (x + t) % n from rfl, List.filter_map, List.length_map] at h
  have nd : (w.filter ((fun x => decide (x ∈ shift n t' w')) ∘ fun x => (x + t) % n)).Nodup := hw.2.1.filter _
  have mem : ∀ x ∈ w.filter ((fun x => decide (x ∈ shift n t' w')) ∘ fun x => (x + t) % n), x ∈ w ∧ ∃ x' ∈ w', (x' + t') % n = (x + t) % n := fun x hx => by
    have := List.mem_filter.1 hx
    exact ⟨this.1, List.mem_map.1 (show (x + t) % n ∈ shift n t' w' by simpa using this.2)⟩
  match w.filter ((fun x => decide (x ∈ shift n t' w')) ∘ fun x => (x + t) % n), h, nd, mem with
  | x :: y :: z :: l, _, nd, mem =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    obtain ⟨⟨xy, xz, _⟩, ⟨yz, _⟩, _⟩ := nd
    obtain ⟨X, x', X', ex⟩ := mem x (by simp)
    obtain ⟨Y, y', Y', ey⟩ := mem y (by simp)
    obtain ⟨Z, z', Z', ez⟩ := mem z (by simp)
    have lx := hw.2.2 x X; have ly := hw.2.2 y Y; have lz := hw.2.2 z Z; have lx' := hw'.2.2 x' X'
    refine ⟨(x, y, z), mem_triples hw.1 X Y Z xy xz yz, (x', y', z'), mem_triples hw'.1 X' Y' Z' ?_ ?_ ?_, ?_, ex.symm⟩
    · rintro rfl; exact shift_inj lx ly xy (ex.symm.trans ey)
    · rintro rfl; exact shift_inj lx lz xz (ex.symm.trans ez)
    · rintro rfl; exact shift_inj ly lz yz (ey.symm.trans ez)
    · have e1 : dif n x y = dif n x' y' := by rw [← dif_shift (t := t) lx, ← ex, ← ey, dif_shift lx']
      have e2 : dif n x z = dif n x' z' := by rw [← dif_shift (t := t) lx, ← ex, ← ez, dif_shift lx']
      simp only [key]; rw [e1, e2]

theorem refl_shift {n a d : Nat} (ha : a < n) (hd : d < n) : (a + (2 * n - (a + d)) % n) % n = (n - d) % n := by
  rw [Nat.add_mod_mod, show a + (2 * n - (a + d)) = (n - d) + n by omega, Nat.add_mod_right]

theorem mirror_of_self {n : Nat} {w : List Nat} (hw : ∀ x ∈ w, x < n) (h : selfMirror n w = true) :
    ∃ t, t < n ∧ ∀ u, u ∈ shift n t w ↔ u ∈ mirror n w := by
  match w, hw, h with
  | [a, b, c, d], hw, h =>
    have ha := hw a (by simp); have hb := hw b (by simp); have hc := hw c (by simp); have hd := hw d (by simp)
    simp only [selfMirror, Bool.or_eq_true, Bool.and_eq_true] at h
    have mm : ∀ t u, (u ∈ shift n t [a, b, c, d] ↔ u = (a + t) % n ∨ u = (b + t) % n ∨ u = (c + t) % n ∨ u = (d + t) % n) ∧
        (u ∈ mirror n [a, b, c, d] ↔ u = (n - a) % n ∨ u = (n - b) % n ∨ u = (n - c) % n ∨ u = (n - d) % n) := fun t u => by
      simp [shift, mirror]
    rcases h with (h | h) | ⟨⟨h0, h1⟩, h2⟩
    · have h := Nat.eq_of_beq_eq_true h
      refine ⟨(2 * n - (a + d)) % n, Nat.mod_lt _ (by omega), fun u => ?_⟩
      rw [(mm _ u).1, (mm 0 u).2, refl_shift ha hd, show a + d = d + a by omega, refl_shift hd ha, show d + a = b + c by omega, refl_shift hb hc,
        show b + c = c + b by omega, refl_shift hc hb]
      generalize (n - a) % n = A; generalize (n - b) % n = B; generalize (n - c) % n = C; generalize (n - d) % n = D; omega
    · have h := Nat.eq_of_beq_eq_true h
      refine ⟨(2 * n - (a + b)) % n, Nat.mod_lt _ (by omega), fun u => ?_⟩
      have e : (2 * n - (a + b)) % n = (2 * n - (c + d)) % n := by rw [show 2 * n - (a + b) = 2 * n - (c + d) + n by omega, Nat.add_mod_right]
      have e1 := refl_shift ha hb
      have e2 := refl_shift hb ha
      have e3 := refl_shift hc hd
      have e4 := refl_shift hd hc
      rw [show b + a = a + b by omega] at e2; rw [← e] at e3; rw [show d + c = c + d by omega, ← e] at e4
      rw [(mm _ u).1, (mm 0 u).2, e1, e2, e3, e4]
      generalize (n - a) % n = A; generalize (n - b) % n = B; generalize (n - c) % n = C; generalize (n - d) % n = D; omega
    · have h0 := Nat.eq_of_beq_eq_true h0; have h1 := Nat.eq_of_beq_eq_true h1; have h2 := Nat.eq_of_beq_eq_true h2
      refine ⟨0, by omega, fun u => ?_⟩
      rw [(mm _ u).1, (mm 0 u).2, show n - b = d + 0 by omega, show n - d = b + 0 by omega, show n - c = c + 0 by omega, show (n - a) % n = (a + 0) % n by
        rw [h0, Nat.sub_zero, Nat.mod_self]; rfl]
      generalize (a + 0) % n = A; generalize (b + 0) % n = B; generalize (c + 0) % n = C; generalize (d + 0) % n = D; omega

theorem mirror_of_flip {n : Nat} {w : List Nat} {C : List (List Nat)} (hC : ∀ w ∈ C, w.length = 4) (h : flip n w ∈ C) :
    ∀ u, u ∈ shift n 0 (flip n w) ↔ u ∈ mirror n w := by
  match w, h with
  | [0, b, c, d], _ =>
    intro u
    have e : (n - 0) % n = (0 + 0) % n := by rw [Nat.sub_zero, Nat.mod_self]; rfl
    simp only [flip, shift, mirror, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero, e]
    generalize (n - b) % n = B; generalize (n - c) % n = C; generalize (n - d) % n = D; generalize 0 % n = A; omega
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_ + 1, _, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h => exact absurd (hC _ h) (by simp [flip])

theorem isSQS_of_check {n : Nat} {C : List (List Nat)} {q : Bool} (h : checkSQS n C q = true) : IsSQS n (system n C q) := by
  simp only [checkSQS, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have n4 : 4 ≤ n := Nat.le_of_ble_eq_true h0
  have wC : ∀ w ∈ C, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n := fun w hw => word_of_ok (List.all_eq_true.1 h1 w hw)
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
  have sys : ∀ w, w ∈ system n C q ↔ w ∈ C ∨ (q = true ∧ w = quarter n) := fun w => by cases q <;> simp [system]
  have valid : ∀ w ∈ system n C q, w.length = 4 ∧ w.Nodup ∧ ∀ x ∈ w, x < n := fun w hw => by
    rcases (sys w).1 hw with hw | ⟨e, rfl⟩
    · exact wC w hw
    · exact wQ e
  have nd := (scan_spec _ _ h2).1
  obtain ⟨nC, _, dis⟩ := List.pairwise_append.1 nd
  have nC := List.pairwise_flatMap.1 nC
  have inC : ∀ w ∈ C, ∀ p ∈ triples w, key n p ∈ C.flatMap (keys n) := fun w hw p hp =>
    List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨p, hp, rfl⟩⟩
  have inQ : q = true → ∀ p ∈ triples (quarter n), key n p ∈ (if q then keysH n (quarter n) else []) := fun e p hp => by
    rw [if_pos e]; exact (hq e).2 p hp
  have ofK : ∀ k ∈ C.flatMap (keys n) ++ (if q then keysH n (quarter n) else []), ∃ w ∈ system n C q, ∃ p ∈ triples w, key n p = k := fun k hk => by
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨w, hw, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hk
      exact ⟨w, (sys w).2 (.inl hw), p, hp, e⟩
    · by_cases e : q = true
      · rw [if_pos e] at hk
        obtain ⟨p, hp, e'⟩ := List.mem_map.1 hk
        exact ⟨quarter n, (sys _).2 (.inr ⟨e, rfl⟩), p, List.mem_of_mem_take hp, e'⟩
      · rw [if_neg e] at hk; cases hk
  have len : (C.flatMap (keys n) ++ (if q then keysH n (quarter n) else [])).length = 24 * C.length + if q then 6 else 0 := by
    have : ∀ D : List (List Nat), (∀ w ∈ D, w.length = 4) → (D.flatMap (keys n)).length = 24 * D.length := by
      intro D; induction D with
      | nil => intro _; rfl
      | cons w D ih =>
        intro hD
        have h24 : (keys n w).length = 24 := by
          have := hD w (by simp)
          match w, this with
          | [a, b, c, d], _ => rfl
        rw [List.flatMap_cons, List.length_append, h24, ih fun v hv => hD v (by simp [hv]), List.length_cons]; omega
    rw [List.length_append, this C fun w hw => (wC w hw).1]
    cases q <;> rfl
  refine ⟨valid, ?_, ?_, ?_⟩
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
    rcases (sys w).1 hw with hw | ⟨eq, rfl⟩ <;> rcases (sys w').1 hw' with hw' | ⟨eq', rfl⟩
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
    · exact absurd e (dis _ (inC w hw p hp) _ (inQ eq' p' hp'))
    · exact absurd e.symm (dis _ (inC w' hw' p' hp') _ (inQ eq p hp))
    · exact quarter_one (hq eq).1 (by have := (hq eq).1; omega) (triples_spec (wQ eq) hp).1.1 (triples_spec (wQ eq) hp').1.1 s
  · intro w hw
    rcases (sys w).1 hw with hC | ⟨e, rfl⟩
    · rcases paired_spec C h3 w hC with h | h
      · obtain ⟨t, ht, H⟩ := mirror_of_self (wC w hC).2.2 h
        exact ⟨w, hw, t, ht, H⟩
      · exact ⟨flip n w, (sys _).2 (.inl h), 0, by omega, mirror_of_flip (fun w hw => (wC w hw).1) h⟩
    · refine ⟨quarter n, hw, 0, by omega, fun u => ?_⟩
      have := (hq e).1
      have e0 : (n - 0) % n = 0 % n := by rw [Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
      have e1 : n - n / 4 = 3 * (n / 4) := by omega
      have e2 : n - 2 * (n / 4) = 2 * (n / 4) := by omega
      have e3 : n - 3 * (n / 4) = n / 4 := by omega
      simp only [quarter, shift, mirror, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero, e0, e1, e2, e3]
      generalize 0 % n = A; generalize (n / 4) % n = B; generalize (2 * (n / 4)) % n = C; generalize (3 * (n / 4)) % n = D; omega

/-- The words of `C` are also an optical orthogonal code. -/
theorem isCode_of_checkSQS {n : Nat} {C : List (List Nat)} {q : Bool} (h : checkSQS n C q = true) : IsCode n C := by
  simp only [checkSQS, Bool.and_eq_true] at h
  exact isCode_of_nodup (fun w hw => word_of_ok (List.all_eq_true.1 h.1.1.1.1.2 w hw)) (List.pairwise_append.1 (scan_spec _ _ h.1.1.1.2).1).1

end Ooc
